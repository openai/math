module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerFiltrations.ROT
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentSeries.Window

/-! # Tangent lattices on the two charts -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Function LaurentSeries

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Depth

open La

lemma chart_dense {k : Type} [CommRing k] (n : ℕ) :
    Surjective ((cut (u k ^ n)).comp Polynomial.coeToPowerSeries.ringHom) := by
  intro y
  obtain ⟨x,rfl⟩ := cut_surj _ y
  refine ⟨PowerSeries.trunc n x, Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ?_)⟩
  rw [u,PowerSeries.X_pow_dvd_iff]
  change ∀ i, i < n → PowerSeries.coeff i ((↑(PowerSeries.trunc n x) : PowerSeries k) - x) = 0
  intro i hi
  rw [map_sub,Polynomial.coeff_coe,PowerSeries.coeff_trunc, ite_eq_left hi,sub_self]

variable {k : Type} [CommRing k]

lemma invU_pow (n : ℕ) : invU k (u k ^ n) = HahnSeries.single (n : ℤ) 1 := by
  rw [map_pow, show invU k (u k) = HahnSeries.single (1 : ℤ) 1 from PowerSeries.coe_X,
    HahnSeries.single_pow,one_pow,nsmul_one]

lemma order_eq (y : K k) (n : ℕ) :
    HasOrder y n ↔ ∃ z, y = invU k (u k ^ n * z) := by
  simp only [map_mul,invU_pow]
  constructor
  · intro h
    obtain ⟨z,hz⟩ := h.exists_single_mul_eq
    exact ⟨z,hz.symm⟩
  · rintro ⟨z,rfl⟩
    rw [hasOrder_single_one_mul_iff,sub_self]
    exact hasOrder_coe _

variable {p : ℕ} [Fact p.Prime] {d : ℕ}

lemma jt (p : ℕ) [Fact p.Prime] :
    (Line.win p).j.pt (Sp.pt (RingHom.id _)) = tt p := by
  apply Scheme.pt.ext
  change CategoryTheory.CategoryStruct.comp (Sp.map _) _ = _
  rw [Sp.map_id,CategoryTheory.Category.id_comp]

namespace Both

variable (f : Family (Line.win p)) (b : f.A.TanBasis (Fin d))

abbrev C (v) := TO f.N.G (pp p v)
abbrev V := TO f.N.G (tt p)
abbrev r (v) : C f v →+ V f := rOH _ (UT_le p v)
abbrev g (v) := f.grid b (ar p v)

def global : V f ≃+ (Fin d → G p) :=
  (toc _ _).trans ((f.aU.tanPt (jt p)).symm.trans (b.coord _)).toAddEquiv

lemma global_ι (v) (y : V f) :
    ι v ∘ (global f b y) =
      (g f b v).e (f.N.G.tanMap _ (tt_ar p v) (toc _ _ y)) := by
  let x := (f.aU.tanPt (jt p)).symm (toc _ _ y)
  change ι v ∘ (b.coord _ x) =
    b.coord _ ((f.aU.tanPt (ar p v).comm).symm _)
  have e : (Sp.pt (RingHom.id _)).map (ι v) = Sp.pt (ar p v).r :=
    Sp.pt_map ..
  rw [← b.coord_tanMap (ι v) e x]
  apply congrArg
  rw [LinearEquiv.eq_symm_apply, f.aU.tan_tanMap (jt p) (ar p v).comm
    (ι v) e (tt_ar p v)]
  rw [show f.aU.tanPt (jt p) x = _ from LinearEquiv.apply_symm_apply ..]

lemma r_inj (v) : Injective (r f v) := by
  intro x y e
  replace e := congrArg (toc _ _) e
  rw [r,toc_res _ _ (pp_tt p v),toc_res _ _ (pp_tt p v)] at e
  exact (toc _ _).injective (chart_inj _ _ e)

abbrev Q (v) (j) := f.N.G.Tan (ar p v).s ⧸ (g f b v).lattice j

def q (v) (j) : C f v →+ Q f b v j :=
  ((g f b v).lattice j).mkQ.toAddMonoidHom.comp <|
    (f.N.G.tanMap _ (pp_ar p v)).toAddMonoidHom.comp (toc _ _).toAddMonoidHom

lemma q_surj (v) (j) : Surjective (q f b v j) := by
  intro y
  obtain ⟨z,rfl⟩ := ((g f b v).lattice j).mkQ_surjective y
  let n := j + f.slack b v
  let w := u (ZMod p) ^ n
  have h : Surjective (fun t =>
      f.N.G.tanMap (cut w) rfl (f.N.G.tanMap _ (pp_ar p v) t)) := by
    simp only [AGp.tanMap_tanMap]
    exact (f.N.G.isBC_tanMap ..).surjective (chart_dense n)
  obtain ⟨t,ht⟩ := h (f.N.G.tanMap (cut w) rfl z)
  obtain ⟨x,rfl⟩ := (toc _ _).surjective t
  refine ⟨x, (Submodule.Quotient.eq _).mpr ?_⟩
  rw [← sub_eq_zero,← map_sub,tan_cut_eq_zero] at ht
  obtain ⟨t,e⟩ := ht
  change f.N.G.tanMap _ (pp_ar p v) (toc _ _ x) - z ∈ _
  rw [e]
  exact (f.slack_spec b v).1.lattice_mem le_rfl _

lemma q_kernel (v) {j} {x} (h : q f b v j x = 0) :
    ∀ i, HasOrder (ι v (global f b (r f v x) i)) j := by
  obtain ⟨z,hz⟩ := Grid.mem_lattice.mp ((Submodule.Quotient.mk_eq_zero _).mp h)
  intro i
  rw [← comp_apply (f := ⇑(ι v)),global_ι,r,toc_res _ _ (pp_tt p v),chart_sq]
  exact (order_eq ..).mpr ⟨z i,hz i⟩

lemma kernel_lift (v) {j} (hj : f.slack b v ≤ j) (y : V f)
    (hy : ∀ i, HasOrder (ι v (global f b y i)) j) :
    ∃ x, q f b v j x = 0 ∧ r f v x = y := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hj
  choose z hz using fun i => (order_eq ..).mp (hy i)
  obtain ⟨t,ht⟩ := (f.slack_spec b v).1.up (u (ZMod p) ^ m • z)
  replace ht := (Grid.at_add_iff m).mpr ht
  have e : (g f b v).coord t = ι v ∘ global f b y :=
    funext fun i => (ht i).trans (hz i).symm
  rw [global_ι] at e
  obtain ⟨t',hy',ht'⟩ := chart_glue _ v _ _ ((g f b v).e.injective e.symm)
  obtain ⟨x,rfl⟩ := (toc _ _).surjective t'
  refine ⟨x, (Submodule.Quotient.mk_eq_zero _).mpr ⟨z,?_⟩,
    (toc _ _).injective (by rw [r,toc_res _ _ (pp_tt p v),hy'])⟩
  exact (ht' ▸ ht :
    (g f b v).At _ (f.N.G.tanMap _ (pp_ar p v) (toc _ _ x)) z)

end OAI.AlgebraicGeometry.FunctionFieldBSD.Depth.Both
