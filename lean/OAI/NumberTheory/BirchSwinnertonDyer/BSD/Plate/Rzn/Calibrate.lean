module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Periods.Rank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Ops
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Hom


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn
noncomputable section

open BSDSpec.Periods Module TensorProduct ExtQ

variable {V : Type} [AddCommGroup V] [Module ℚ V]
variable {W : Type} [AddCommGroup W] [Module ℚ W]
variable {X : Rzn V} {Y : Rzn W}
variable {z : ℂ} {l : Filter (GalAbs ℚ)}

lemma row_dual (e : Dual ℚ V) (v : ℂ ⊗[ℚ] V) :
    BC.row e v = e.baseChange ℂ v := by
  induction v with
  | tmul a x =>
    rw [BC.row_tmul, Dual.baseChange_apply_tmul]
    simp [Algebra.smul_def, mul_comm]
  | add x y hx hy => simp only [map_add, hx, hy]

abbrev sheet (X : Rzn V) : Set (ℂ ⊗[ℚ] V) := X.D

lemma period_spec : X.Period z ↔ BSDSpec.Periods.Period X.sheet z := by
  constructor
  · rintro ⟨e, v, hv, rfl⟩
    exact ⟨e, v, hv, (row_dual ..).symm⟩
  · rintro ⟨e, v, hv, rfl⟩
    exact ⟨e, v, hv, row_dual ..⟩

lemma Hom.image_sheet {f : V →ₗ[ℚ] W}
    (hf : X.Hom Y f l) (h : Function.Surjective f) :
    f.baseChange ℂ '' X.sheet = Y.sheet :=
  Set.Subset.antisymm (Set.image_subset_iff.mpr hf.d)
    (fun _ => hf.surj_D h)

lemma Hom.presented_iff {n : ℕ} {f : V →ₗ[ℚ] W}
    (hf : X.Hom Y f l) (h : Function.Bijective f) :
    Presented X.sheet n ↔ Presented Y.sheet n := by
  let e := LinearEquiv.ofBijective f h
  have hD : e.baseChange ℚ ℂ V W '' (X.sheet : Set _) = Y.sheet :=
    hf.image_sheet h.surjective
  refine ⟨fun h => h.transport e hD, fun h => h.transport e.symm ?_⟩
  rw [← hD]
  exact (e.baseChange ℚ ℂ V W).toEquiv.symm_image_image _

/-! ### Purity certificate -/

private def pairing (m : V →ₗ[ℚ] W →ₗ[ℚ] ℚ) :
    ℂ ⊗[ℚ] V →ₗ[ℂ] ℂ ⊗[ℚ] W →ₗ[ℂ] ℂ :=
  (ext₂ ℂ m).compr₂ (aug ℂ).toLinearMap

private lemma pairing_emb (m : V →ₗ[ℚ] W →ₗ[ℚ] ℚ) (x : V) (y : W) :
    pairing m (emb ℂ x) (emb ℂ y) = m x y := by
  change aug ℂ (ext₂ ℂ m (emb ℂ x) (emb ℂ y)) = _
  rw [ext₂_emb, aug_emb]

private lemma pairing_right (m : V →ₗ[ℚ] W →ₗ[ℚ] ℚ) (v : ℂ ⊗[ℚ] V) (y : W) :
    pairing m v (emb ℂ y) = Dual.baseChange ℂ (m.flip y) v := by
  induction v using induction_emb with
  | emb x => rw [pairing_emb, ← row_dual, row_emb]; rfl
  | add v w hv hw => rw [map_add, map_add, LinearMap.add_apply, hv, hw]
  | smul a v hv => rw [map_smul, map_smul, LinearMap.smul_apply, hv]

private lemma pairing_nondeg (m : V →ₗ[ℚ] W →ₗ[ℚ] ℚ)
    (hm : ∀ x, (∀ y, m x y = 0) → x = 0) (v) (hv : ∀ w, pairing m v w = 0) :
    v = 0 := by
  apply BC.coeff_ext
  intro p
  rw [map_zero]
  apply hm
  intro y
  change (m.flip y) (BC.coeff p v) = 0
  rw [dual_coeff, ← pairing_right, hv, map_zero]

lemma Pair.paired {d : ℕ} {m : V →ₗ[ℚ] W →ₗ[ℚ] ℚ}
    (h : X.Pair Y (tate (-d)) m l) (hm : ∀ x, (∀ y, m x y = 0) → x = 0) :
    Paired X.sheet Y.sheet d := by
  refine ⟨pairing m, (fun x y => ⟨_, pairing_emb m x y⟩), pairing_nondeg m hm, ?_⟩
  intro v hv w hw
  have ha : tau ^ (-(d : ℤ)) * pairing m v w ∈ alg :=
    (tate_D _).mp (h.d hv hw)
  refine ⟨_, mem_alg.mp ha, ?_⟩
  rw [zpow_neg, zpow_natCast, mul_inv_cancel_left₀ (pow_ne_zero d tau_ne_zero)]

lemma Pair.certified {n n' d : ℕ} {m : V →ₗ[ℚ] W →ₗ[ℚ] ℚ}
    (h : X.Pair Y (tate (-d)) m l) (hm : ∀ x, (∀ y, m x y = 0) → x = 0)
    (hn : n + n' = 2 * d) (hy : Presented Y.sheet n') :
    Certified X.sheet n :=
  ⟨W, _, _, Y.sheet, n', d, hy, hn, h.paired hm⟩

/-! ### Subquotients -/

lemma Piece.tatePeriod (h : X.Piece Y) (hz : TatePeriod X.sheet z) :
    TatePeriod Y.sheet z := by
  obtain ⟨A,i,p,hi,hp,inj,sur⟩ := h
  have hk : Subcomparison A.X.sheet (LinearMap.ker p) := hp.ker.d.ge
  exact (hz.comap p (fun _ => hp.surj_D sur) hk).map i hi.d inj

lemma Period.tau_mul {m : ℤ} (h : (X.twist m).Period z) :
    X.Period (tau ^ m * z) := by
  obtain ⟨e, v, hv, rfl⟩ := h
  exact ⟨e, tau ^ m • v, hv, map_smul ..⟩

variable {n b : ℕ}

lemma Piece.tatePeriod_mem {m : ℤ}
    (h : X.Piece (Y.twist m)) (hy : Presented Y.sheet n)
    (hz : TatePeriod X.sheet z) : z ∈ field b :=
  mem_field_of_twist m (((h.tatePeriod hz).twist m (fun _ h => h)).mem_field hy)

/-! ### Period coverage by subfields -/

/-- The given field contains all periods. -/
def Covered (X : Rzn V) (F : IntermediateField ℚ ℂ) : Prop :=
  ∀ ⦃z⦄, X.Period z → z ∈ F

lemma covered_low (h : Presented X.sheet n) (hn : n ≤ 2*b - 2) : X.Covered (field b) :=
  fun _ hz => (period_spec.mp hz).mem_field h (.inl hn)

lemma Covered.twist (h : X.Covered (field b)) (m : ℤ) : (X.twist m).Covered (field b) :=
  fun _ hz => mem_field_of_twist m (h hz.tau_mul)

variable {F : IntermediateField ℚ ℂ}

lemma Covered.piece (h : Y.Covered F) (hp : X.Piece Y) : X.Covered F :=
  fun _ hz => h (hp.period hz)

lemma Covered.of_inj (h : Y.Covered F) {f : V →ₗ[ℚ] W}
    (hf : X.Hom Y f l) (hi : Function.Injective f) : X.Covered F :=
  fun _ hz => h (hf.period_of_inj hi hz)

/-- Separating maps to covered systems, all periods covered. -/
lemma covered_of_separates
    (h : ∀ x : V, x ≠ 0 → ∃ (T : Obj) (f : V →ₗ[ℚ] T.V) (l : Filter (GalAbs ℚ)),
      X.Hom T.X f l ∧ f x ≠ 0 ∧ T.X.Covered F) :
    X.Covered F := by
  refine fun _ hz => periods_mem_of_separates ?_ (period_spec.mp hz)
  intro x hx
  obtain ⟨T,f,_,hf,hx,hT⟩ := h x hx
  exact separating_row x f hx hf.d (fun _ h => hT (period_spec.mpr h))

lemma covered_of_zero (h : ∀ x : V, x = 0) : X.Covered F :=
  covered_of_separates fun x hx => (hx (h x)).elim

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn
