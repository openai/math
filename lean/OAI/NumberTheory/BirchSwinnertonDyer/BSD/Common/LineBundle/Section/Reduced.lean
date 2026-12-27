module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.NatHom.Tangent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Dimension
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineBundle.Flags
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BasicOpen
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineGen

/-!
# Reduced zeros by pencils

A high-degree line bundle on a curve has sections with simple
zeros, avoiding any prescribed finite set. We use Riemann–Roch
and the local étale criterion. A corollary produces sections with
prescribed zeros and the remaining zeros simple.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Filter BSD.Common

namespace BSD.Common

namespace LineBundle.Section

open Sch PowerSeries

variable {K : Type} [Field K] {X : Sch K} {L : LineBundle X}

/-- The ratio s/t on D(t). -/
def ratioHom (s t : L.Section) : t.basicOpen.obj ⟶ (GS.Ga K).space where
  app _ x :=
    let h : t.SpansAt x.val := x.property
    h.total.coord s
  naturality := by
    intro A B _ _ f g i e x
    let h : t.SpansAt x.val := x.property
    let h' := h.map i e rfl
    change h'.total.coord s = i (h.total.coord s)
    rw [← mapTotal_coord _ i e, h.total_map h' i e rfl]


attribute [local instance] smooth_ga

lemma order_pencil [SmoothOfRelativeDimension 1 X.scheme.hom]
    (s t : L.Section) (x : t.basicOpen.obj.pts K) (a : K)
    (h : (s - a • t).app x.val = 0) :
    (s - a • t).order x.val = (s.ratioHom t).ramification x := by
  let j := t.basicOpen.ι
  have : SmoothOfRelativeDimension 1 t.basicOpen.obj.scheme.hom := smooth_dim_etale j
  obtain ⟨p⟩ := t.basicOpen.obj.nonempty_param x
  let ht : t.SpansAt p.arc.val := p.arc.property
  let y : K⟦X⟧ := (s.ratioHom t).onPts K⟦X⟧ p.arc
  have he : (s - a • t).order x.val = (y - C a).order := by
    refine ((s - a • t).order_param_smooth (j.mapParam p) ht.frame).trans ?_
    have et : L.taylor p.arc.val ht.frame t = 1 := ht.coord
    change (L.taylor p.arc.val ht.frame _).order = _
    rw [map_sub, map_smul, et, Algebra.smul_def, mul_one]
    rfl
  have hc := Section.one_le_order_iff.mpr h
  rw [he, one_le_order_iff_constCoeff_eq_zero, map_sub, constantCoeff_C, sub_eq_zero] at hc
  rw [NatHom.ramification_eq _ p, he, arcOrder_ga, show constantCoeff y = a from hc]


lemma ramification_ratioHom [SmoothOfRelativeDimension 1 X.scheme.hom]
    (s t : L.Section) (x : t.basicOpen.obj.pts K) (h : s.order x.val = 1) :
    (s.ratioHom t).ramification x = 1 := by
  rw [← s.order_pencil t x 0]
  · rwa [zero_smul, sub_zero]
  · rw [zero_smul, sub_zero]
    exact one_le_order_iff.mp h.ge


attribute [local instance] smooth_dim_curve

section Closed
variable [X.IsCurve] [IsAlgClosed K]

lemma exists_simple_avoiding (L : LineBundle X)
    (hd : 2 * (X.genus : ℤ) < L.degree)
    {D : Set (X.pts K)} (hD : D.Finite) :
    ∃ s : L.Section, s ≠ 0 ∧ (∀ x, s.order x ≤ 1) ∧ (∀ x ∈ D, s.app x ≠ 0) := by
  let x : X.pts K := Classical.ofNonempty
  obtain ⟨s,hs⟩ := L.exists_order_at x 1 (by omega)
  have hs' : s ≠ 0 := by rintro rfl; simp at hs
  obtain ⟨t,ht⟩ := L.exists_avoid hd.le (s.finite_vanish hs')
  let y : t.basicOpen.obj.pts K :=
    ⟨x,(t.mem_basicOpen_field x).mpr (ht x (one_le_order_iff.mp hs.ge))⟩
  let f := s.ratioHom t
  have : SmoothOfRelativeDimension 1 t.basicOpen.obj.scheme.hom :=
    smooth_dim_etale t.basicOpen.ι
  obtain ⟨U,hy,hf⟩ := f.exists_etale_open y (s.ramification_ratioHom t y hs)

  let j := U.ι ≫ t.basicOpen.ι
  have : IsOpenImmersion j.scheme.left := by
    rw [scheme_comp, Over.comp_left]
    infer_instance
  have : SmoothOfRelativeDimension 1 U.obj.scheme.hom := smooth_dim_etale j
  obtain ⟨a,ha⟩ := exists_avoid_pencil
    ((hD.insert x).union (finite_compl_range j ⟨y,hy⟩))
    s t (fun _ _ hz => ht _ hz)
  refine ⟨_,fun he => ha x (.inl (Set.mem_insert ..)) (by rw [he];rfl), ?_,
    fun z hz => ha z (.inl (Set.mem_insert_of_mem x hz))⟩
  intro z
  by_cases hz : (s - a • t).app z = 0
  · have : z ∈ Set.range (j.onPts K) :=
      of_not_not fun he => ha z (.inr he) hz
    obtain ⟨w,rfl⟩ := this
    have e := (U.ι ≫ f).ramification_of_etale w
    rw [NatHom.ramification_comp_smooth, U.ι.ramification_of_etale, one_mul] at e
    exact ((s.order_pencil t (U.ι.onPts K w) a hz).trans e).le
  · rw [order_eq_zero.mpr hz]
    exact bot_le

lemma extend_realizes (L : LineBundle X) {I : Type*} [Fintype I]
    {x : I → X.pts K} (hx : Function.Injective x) (m : I → ℕ) (n : ℕ)
    (hd : L.degree = ↑(∑ i, m i) + n) (hn : 2 * X.genus < n)
    {D : Set (X.pts K)} (hD : D.Finite) :
    ∃ (s : L.Section) (z : Fin n → X.pts K),
      s.Realizes (Sum.elim x z) (Sum.elim m (fun _ => 1)) ∧
      ∀ i, z i ∉ D := by
  obtain ⟨M,v,hv⟩ := exists_realizes hx m
  obtain ⟨N,⟨e⟩⟩ := exists_residual L M
  have he := e.degree_eq
  rw [hd, degree_mul, hv.degree, add_right_inj] at he
  obtain ⟨t,ht,hs,ha⟩ := exists_simple_avoiding N (by omega)
    (hD.union (Set.finite_range x))
  obtain ⟨z,hz⟩ := realizes_simple ht n he hs
  have h (j : Fin n) := hz.vanish j Nat.zero_lt_one
  exact ⟨_, _, (hv.mul hz (fun i j eq => ha _ (.inr ⟨i,eq⟩) (h j))).iso e,
    fun j hD => ha _ (.inl hD) (h j)⟩


end Closed

section Family

variable {I : Type} [Fintype I] (b : Module.Basis I K L.Section)
    (t : L.Section)

def familyRatio :
    (affineSpace K I).prod t.basicOpen.obj ⟶ (GS.Ga K).space where
  app f z := ∑ i, z.1 i * ((b i).ratioHom t).app f z.2
  naturality := by
    intro A B _ _ f g j e z
    change ∑ i, j (z.1 i) * ((b i).ratioHom t).app _ (t.basicOpen.obj.map j e z.2) =
      j (∑ i, z.1 i * ((b i).ratioHom t).app f z.2)
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [NatHom.naturality, map_mul]
    rfl

lemma familyRatio_app (s : L.Section) {A : Type} [CommRing A]
    (f : K →+* A) (x : t.basicOpen.obj.pt f) :
    (familyRatio b t).app f (fun i => f (b.repr s i), x) =
      (s.ratioHom t).app f x := by
  let h : t.SpansAt x.val := x.property
  change (∑ i, f _ * h.total.coord _) = h.total.coord s
  conv_rhs => rw [← b.sum_repr s]
  simp only [Total.coord_sum, Total.coord_smul]

def familyGraph :
    (affineSpace K I).prod t.basicOpen.obj ⟶ (affineSpace K I).prod (GS.Ga K).space :=
  prodLift (prodFst _ _) (familyRatio b t)

lemma familyGraph_zero (s : L.Section) (u : I → K) (x : t.basicOpen.obj.pts K) :
    (familyGraph b t).onPts K (u,x) = ((fun i => b.repr s i), (0 : K)) ↔ u = b.repr s ∧ s.app x.val = 0 := by
  change (u, (familyRatio b t).app _ _) = ((fun i => b.repr s i), (0:K)) ↔ _
  rw [Prod.mk.injEq]
  apply and_congr_right
  rintro rfl
  let h : t.SpansAt x.val := x.property
  rw [show (familyRatio b t).app (algebraMap K K) (b.repr s,x) = h.frame.coord (s.app x.val)
      from familyRatio_app b t s (algebraMap K K) x]
  exact h.frame.coord.map_eq_zero_iff

lemma familyGraph_etale [SmoothOfRelativeDimension 1 X.scheme.hom]
    (s : L.Section) (x : t.basicOpen.obj.pts K) (h : s.order x.val = 1) :
    ∃ U : ((affineSpace K I).prod t.basicOpen.obj).OpenSub,
      U.contains (a := algebraMap K K) (b.repr s, x) ∧
      Etale (U.ι ≫ familyGraph b t).scheme.left := by
  have : SmoothOfRelativeDimension 1 t.basicOpen.obj.scheme.hom :=
    smooth_dim_etale t.basicOpen.ι
  refine (s.ratioHom t).exists_etale_prod x (s.ramification_ratioHom t x h)
    (Nat.card I) (b.repr s) (familyRatio b t) ?_
  intro A _ _ y
  have e : (affineSpace K I).extend K A (b.repr s) =
      fun i => algebraMap K A (b.repr s i) := rfl
  rw [e]
  exact familyRatio_app b t s (algebraMap _ _) y

end Family
end LineBundle.Section
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
