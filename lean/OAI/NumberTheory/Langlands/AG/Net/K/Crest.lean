module

public import OAI.NumberTheory.Langlands.AG.BComplex.Cone

/-!
# At the top of a perfect complex
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open BComplex Function

namespace Net.K
variable {A B : Type} [CommRing A] [CommRing B]
  {P Q : BComplex A} {n : ℤ}

/-- No terms below n. -/
def Base (P : BComplex A) (n : ℤ) : Prop := ∀ i, i < n → ∀ x, P.p i x = 0

lemma Base.mono (h : Base P n) {l} (e : l ≤ n) : Base P l :=
  fun i t => h i (t.trans_le e)

lemma Base.van (h : Base P n) (i) (e : i < n) : P.Vanish i :=
  vanishes (h i e)

lemma Base.cone {f : Hom P Q} (p : Base P (n+1)) (q : Base Q n) : Base (cone f) n := by
  intro i e
  rintro ⟨x, y⟩
  exact Prod.ext (q i e x) (p (i+1) (by omega) y)

lemma Base.single {F : ModuleCat.{0} A} : Base (single F n) n := by
  intro i e x
  simp [BComplex.single, e.ne]

lemma Base.ascend {σ : A →+* B} {R : BComplex B} {f : Map σ P R}
    (p : Base P n) (h : IsBC f.m) :
    Base R n := by
  intro i e
  have eq : R.p i = 0 := h.ext fun x => by rw [f.p_m, p i e]; simp
  rw [eq]
  exact fun _ => rfl

lemma cycles_step (p : P.IsPerf) (v : P.Vanish (n+1))
    (fp : FiniteProjective A (P.cycles (n+1))) : FiniteProjective A (P.cycles n) := by
  let d := (P.d.comp (P.p n)).codRestrict (P.cycles (n+1))
    (fun x => ⟨(deg_p P n x).d, P.d_d _⟩)
  have surj : Surjective d := by
    rintro ⟨x, h⟩
    obtain ⟨y, t, e⟩ := cl_eq_zero' (v (cl x h)) n rfl
    exact ⟨y, Subtype.ext ((congrArg P.d t.eq).trans e)⟩
  have := fp.projective
  obtain ⟨s, sec⟩ := Module.projective_lifting_property d LinearMap.id surj
  let g := LinearMap.id - s.comp d
  let t := ((P.p n).comp g).codRestrict (P.cycles n) fun x => ⟨deg_p .., by
    suffices d (g x) = 0 from congrArg Subtype.val this
    exact (map_sub d _ _).trans (sub_eq_zero.mpr (LinearMap.congr_fun sec (d x)).symm)⟩
  refine p.retract (P.cycles n).subtype t (LinearMap.ext ?_)
  rintro ⟨x, h⟩
  change P.Cy n x at h
  have dz : d x = 0 := Subtype.ext ((congrArg P.d h.deg.eq).trans h.d)
  refine Subtype.ext ?_
  change P.p n (x - s (d x)) = x
  rw [dz, map_zero, sub_zero, h.deg.eq]

lemma cycles_fp (p : P.IsPerf) (v : ∀ i, n < i → P.Vanish i) :
    FiniteProjective A (P.cycles n) := by
  obtain ⟨_, u, g⟩ := P.bound
  suffices ∀ d : ℕ, ∀ i, n ≤ i → u < i + d → FiniteProjective A (P.cycles i) from
    this (u-n+1).toNat n le_rfl (by omega)
  intro d
  induction d with
  | succ d ih =>
    intro i e t
    exact cycles_step p (v (i+1) (by omega)) (ih _ (by omega) (by omega))
  | zero =>
    intro i _ t
    refine p.retract (P.cycles i).subtype 0 (LinearMap.ext fun x => Subtype.ext ?_)
    exact ((Cy.deg x.property).eq.symm.trans (g i (.inr (by omega)) _)).symm

lemma cls_surj : Surjective (P.cls n) := by
  intro a
  obtain ⟨x, h, t⟩ := exists_cl a
  exact ⟨⟨x, h⟩, t⟩

lemma crest_fin (p : P.IsPerf) (v : ∀ i, n < i → P.Vanish i) :
    Module.Finite A (P.H n) :=
  have := (cycles_fp p v).finite
  Module.Finite.of_surjective _ cls_surj

lemma crest_fp (p : P.IsPerf) (v : ∀ i, n < i → P.Vanish i)
    (b : Base P n) : FiniteProjective A (P.H n) := by
  refine (cycles_fp p v).equiv (LinearEquiv.ofBijective (P.cls n)
    ⟨(injective_iff_map_eq_zero _).mpr ?_, cls_surj⟩)
  rintro ⟨x, h⟩ e
  change cl x h = 0 at e
  obtain ⟨y, t, rfl⟩ := cl_eq_zero' e (n-1) (by omega)
  exact Subtype.ext ((congrArg P.d (t.eq.symm.trans (b _ (by omega) _))).trans (map_zero _))

variable {f : Hom P Q}

lemma conn_zero (v : Injective (f.H (n+1))) (x) :
    (outCone f).conn n x = 0 := by
  apply v
  rw [map_zero]
  exact ((les_cone f).at1 n _).mpr ⟨x, rfl⟩

lemma in_surj (v : Injective (f.H (n+1))) :
    Surjective ((inCone f).H n) :=
  fun x => ((les_cone f).at3 n _).mp (conn_zero v x)

lemma inj_van {g : Hom P Q} (v : P.Vanish n) : Injective (g.H n) :=
  fun x y _ => (v x).trans (v y).symm

lemma in_bij (v : P.Vanish n) (w : P.Vanish (n+1)) :
    Bijective ((inCone f).H n) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr ?_, in_surj (inj_van w)⟩
  intro y e
  obtain ⟨x, rfl⟩ := ((les_cone f).at2 n _).mp e
  rw [v x, map_zero]

lemma fin_coker (p : P.IsPerf) (q : Q.IsPerf)
    (v : ∀ i, n < i → Bijective (f.H i)) :
    Module.Finite A ((Q.H n) ⧸ (f.H n).range) := by
  have := crest_fin (n := n) (perf_cone f p q) fun i t =>
    ((les_cone f).criterion i).mpr ⟨(v _ t).2, (v _ (by omega)).1⟩
  exact Module.Finite.equiv (((les_cone f).at2 n).linearEquivOfSurjective
    (in_surj (v _ (by omega)).1)).symm

lemma fin_ker (p : P.IsPerf) (q : Q.IsPerf)
    (v : ∀ i, n < i → Bijective (f.H i)) (w : Surjective (f.H n)) :
    Module.Finite A (f.H n).ker ∧
    (Base P n → Base Q n → FiniteProjective A (f.H n).ker) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℤ, n = m + 1 := ⟨n-1, by omega⟩
  have t i (h : m < i) : (cone f).Vanish i := by
    refine ((les_cone f).criterion i).mpr ⟨?_, (v _ (by omega)).1⟩
    rcases (show m+1 ≤ i by omega).eq_or_lt with rfl | e
    · exact w
    exact (v _ e).2
  have perf := perf_cone f p q
  have ex := (les_cone f).at1 m
  let g := ((outCone f).conn m).codRestrict (f.H (m+1)).ker (fun x => (ex _).mpr ⟨x, rfl⟩)
  have surj : Surjective g := by
    intro a
    obtain ⟨x, e⟩ := (ex a.val).mp a.property
    exact ⟨x, Subtype.ext e⟩
  have := crest_fin perf t
  refine ⟨Module.Finite.of_surjective _ surj, fun l b =>
    (crest_fp perf t (l.cone (b.mono (by omega)))).equiv
      (LinearEquiv.ofBijective g ⟨(injective_iff_map_eq_zero _).mpr ?_, surj⟩)⟩
  intro x e
  obtain ⟨y, rfl⟩ := ((les_cone f).at3 m x).mp (congrArg Subtype.val e)
  rw [b.van m (by omega) y, map_zero]

end Net.K
end OAI.NumberTheory.Langlands.AG
