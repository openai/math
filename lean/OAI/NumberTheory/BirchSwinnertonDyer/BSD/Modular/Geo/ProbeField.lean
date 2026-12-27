module

import Mathlib.Analysis.Normed.Field.Instances
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.DiskSplit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Fresh
import Mathlib.RingTheory.Valuation.Quotient
import Mathlib.RingTheory.Valuation.ExtendToLocalization
import Mathlib.Analysis.Normed.Field.Dense
import Mathlib.Analysis.Complex.Cardinality

/-!
# One large ambient field
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open Cardinal Common

/-!
We will do pointwise algebra in an algebraically closed field Ω, also a
complete valued field with large residue.
Here we construct such a field containing an isometric copy of the disk
fraction field E, and fix also an interior embedding by evaluating at
a small transcendental.

Choose a set of labels of cardinality greater than the continuum.
For each finite subset of labels, assign
an integral element of E to each label, using distinct residues within
the subset. This is possible because E has infinite residue field.
Take an ultrafilter containing every final segment of the finite subsets.
The tuples for any two distinct labels then have distance one in the
ultralimit seminorm. Their residues remain distinct as we quotient
by its kernel, take fractions, complete, pass to an algebraic closure
and complete again.
-/

namespace MakeProbe

structure Package (q : Nat.Primes) where
  carrier : Type
  [field : NontriviallyNormedField carrier]
  [ultra : IsUltrametricDist carrier]
  [complete : CompleteSpace carrier]
  [ac : IsAlgClosed carrier]
  big : 𝔠 < #(Res carrier)
  emb : DiskFrac q →+* carrier
  norm_emb (x) : ‖emb x‖ = ‖x‖

/-! ### Building the field -/

variable {q : Nat.Primes} {K : Type}

/-- Input: field extension with large residue. -/
private structure Ready [NormedField K] [IsUltrametricDist K] (j : DiskFrac q →+* K) :
    Prop where
  big : 𝔠 < #(Res K)
  norm (x) : ‖j x‖ = ‖x‖

section Lift

open UniformSpace

variable [NontriviallyNormedField K] [IsUltrametricDist K] {j : DiskFrac q →+* K}

private lemma Ready.up (h : Ready j) {F : Type} [NormedField F] [IsUltrametricDist F]
    (g : K →+* F) (hg : ∀ x, ‖g x‖ = ‖x‖) : Ready (g.comp j) where
  norm x := (hg _).trans (h.norm x)
  big := h.big.trans_le (mk_le_of_injective (Res.map g hg).injective)
private local instance : NontriviallyNormedField (Completion K) where
  non_trivial := by
    obtain ⟨x,hx⟩ := NormedField.exists_one_lt_norm K
    exact ⟨algebraMap _ _ x, by rwa [norm_algebraMap']⟩

private local instance : IsUltrametricDist (Completion K) := by
  rw [isUltrametricDist_iff_forall_norm_natCast_le_one]
  intro n
  rw [← map_natCast (algebraMap K (Completion K)), norm_algebraMap']
  exact isUltrametricDist_iff_forall_norm_natCast_le_one.mp inferInstance n


private lemma Ready.final [IsAlgClosed K] (h : Ready j) : Nonempty (Package q) := by
  let j' := (algebraMap K (Completion K)).comp j
  have h' : Ready j' := h.up _ (norm_algebraMap' _)
  have := field_charZero q (DiskFrac q)
  have := charZero_of_injective_ringHom j'.injective
  exact ⟨{
    carrier := Completion K
    ac := IsAlgClosed.of_denseRange (K := K) Completion.denseRange_coe
    big := h'.big, emb := j', norm_emb := h'.norm
  }⟩

private lemma Ready.ac [CompleteSpace K] (h : Ready j) : Nonempty (Package q) := by
  let F := AlgebraicClosure K
  let := spectralNorm.nontriviallyNormedField K F
  have : IsUltrametricDist F :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
      (isNonarchimedean_spectralNorm (K := K) (L := F))
  exact (h.up (algebraMap K F) (spectralNorm_extends (K := K) (L := F))).final

private lemma Ready.lift (h : Ready j) : Nonempty (Package q) :=
  (h.up (algebraMap K (Completion K)) (norm_algebraMap' _)).ac

end Lift

open scoped NNReal nonZeroDivisors

private lemma realizeDomain {R : Type} [CommRing R] [IsDomain R]
    (v : Valuation R ℝ≥0) (hv : v.supp = 0) :
    ∃ (F : Type) (_ : NormedField F) (_ : IsUltrametricDist F) (j : R →+* F),
      ∀ x, ‖j x‖ = v x := by
  have hn : R⁰ ≤ v.supp.primeCompl := by
    intro x hx h
    exact nonZeroDivisors.ne_zero hx (by simpa [hv] using h)
  let w : Valuation (FractionRing R) ℝ≥0 := v.extendToLocalization hn _
  let a : AbsoluteValue (FractionRing R) ℝ := {
    toFun x := w x
    nonneg' _ := NNReal.coe_nonneg _
    eq_zero' x := by rw [NNReal.coe_eq_zero,← not_iff_not]; exact w.ne_zero_iff
    map_mul' x y := congrArg NNReal.toReal (map_mul w x y)
    add_le' x y := NNReal.coe_le_coe.mpr <| (w.map_add _ _).trans
      (max_le le_self_add le_add_self)
  }
  let := a.toNormedField
  have hu : IsUltrametricDist (FractionRing R) :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
      fun x y => NNReal.coe_le_coe.mpr (w.map_add x y)
  exact ⟨_,inferInstance,hu,algebraMap _ _,fun _ =>
    congrArg NNReal.toReal (Valuation.extendToLocalization_apply_map_apply v hn ..)⟩

private lemma realize {R : Type} [CommRing R] (v : Valuation R ℝ≥0) :
    ∃ (F : Type) (_ : NormedField F) (_ : IsUltrametricDist F) (j : R →+* F),
      ∀ x, ‖j x‖ = v x := by
  obtain ⟨F,hF,hu,j,hj⟩ := realizeDomain (v.onQuot le_rfl) v.supp_quot_supp
  exact ⟨F,hF,hu,j.comp (Ideal.Quotient.mk v.supp),fun x => hj (Ideal.Quotient.mk _ x)⟩

section Ultra

open Filter

variable [NormedField K] [IsUltrametricDist K] {I : Type}

/-- Ultralimit of norms. -/
private lemma ultra (u : Ultrafilter I) :
    ∃ (F : Type) (_ : NormedField F) (_ : IsUltrametricDist F)
      (j : (I → LocalInt K) →+* F),
      ∀ x, Tendsto (fun i => ‖x i‖) u (nhds ‖j x‖) := by
  have hex (x : I → LocalInt K) : ∃ a : ℝ≥0, Tendsto (fun i => ‖x i‖₊) u (nhds a) := by
    obtain ⟨a,-,ha⟩ := (isCompact_Icc (a := 0) (b := 1)).ultrafilter_le_nhds
      (u.map (fun i => ‖x i‖₊)) (le_principal_iff.mpr
        (show ∀ᶠ i in u, 0 ≤ ‖x i‖₊ ∧ ‖x i‖₊ ≤ 1 from
          Eventually.of_forall fun i => ⟨by positivity,(x i).property⟩))
    exact ⟨a,ha⟩
  choose f hf using hex
  let v : Valuation (I → LocalInt K) ℝ≥0 := {
    toFun := f
    map_zero' := tendsto_nhds_unique (hf _) (by simp)
    map_one' := tendsto_nhds_unique (hf _) (by simp)
    map_mul' x y := tendsto_nhds_unique_of_eventuallyEq (hf _) ((hf x).mul (hf y)) (by simp)
    map_add_le_max' x y := le_of_tendsto_of_tendsto' (hf _) ((hf x).max (hf y)) fun i =>
      NNReal.coe_le_coe.mp (IsUltrametricDist.norm_add_le_max (x i) (y i))
  }
  obtain ⟨F,hF,hu,j,hj⟩ := realize v
  refine ⟨F,hF,hu,j,fun x => ?_⟩
  rw [hj]
  exact (NNReal.continuous_coe.tendsto _).comp (hf x)

private lemma wide [Infinite (Res K)] (ι : Type) :
    ∃ (F : Type) (_ : NormedField F) (_ : IsUltrametricDist F)
      (j : K →+* F), (∀ x, ‖j x‖ = ‖x‖) ∧ #ι ≤ #(Res F) := by
  classical
  let u : Ultrafilter (Finset ι) := Ultrafilter.of atTop
  obtain ⟨F,hF,hu,j,hj⟩ := ultra (K := K) u
  let g := j.comp (Pi.constRingHom _ _)
  have hg (x) : ‖g x‖ = ‖x‖ := tendsto_nhds_unique (hj (fun _ => x)) tendsto_const_nhds
  have hi := (AddMonoidHomClass.isometry_of_norm g hg).injective
  refine ⟨F,hF,hu,IsFractionRing.lift hi,fun x => ?_,?_⟩
  · obtain ⟨x,y,-,rfl⟩ := IsFractionRing.div_surjective (LocalInt K) x
    rw [map_div₀,norm_div,norm_div,IsFractionRing.lift_algebraMap,
      IsFractionRing.lift_algebraMap,hg,hg]; rfl
  have hex (s : Finset ι) : ∃ f : ι → LocalInt K,
      ∀ i ∈ s, ∀ k ∈ s, i ≠ k → ‖f i - f k‖ = 1 := by
    let e : s ↪ Res K := by
      exact ((Fintype.equivFin s).toEmbedding.trans (Fin.valEmbedding)).trans
        (Infinite.natEmbedding (Res K))
    choose a ha using fun i => redHom_surjective K (e i)
    refine ⟨fun i => if h : i ∈ s then a ⟨i,h⟩ else 0,
      fun i hi k hk h => ?_⟩
    beta_reduce
    rw [_root_.dite_eq_left hi,_root_.dite_eq_left hk]
    exact (red_int (a ⟨i,hi⟩ - a ⟨k,hk⟩)).norm (by
      rw [map_sub,ha,ha,sub_ne_zero]
      exact e.injective.ne (fun e => h (congrArg Subtype.val e)))
  choose f hf using hex
  let x i s := f s i
  have hx (i) : ‖j (x i)‖ ≤ 1 := le_of_tendsto' (hj _) fun s => (x i s).property
  have hb (i : ι) : ∀ᶠ s in (u : Filter (Finset ι)), i ∈ s :=
    (eventually_finset_mem_atTop i).filter_mono (Ultrafilter.of_le _)
  refine mk_le_of_injective (f := fun i => red (j (x i))) (fun i k e => ?_)
  by_contra h
  have ha : ‖j (x i - x k)‖ = 1 :=
    tendsto_nhds_unique_of_eventuallyEq (hj _) tendsto_const_nhds <|
      ((hb i).and (hb k)).mono (fun s hs => hf s i hs.1 k hs.2 h)
  rw [map_sub] at ha
  exact ((red_eq (hx i) (hx k)).mp e).ne ha

end Ultra

theorem exists_package (q : Nat.Primes) : Nonempty (Package q) := by
  have := Infinite.of_injective _ (algebraMap (kq q) (Res (DiskFrac q))).injective
  obtain ⟨F,hF,hu,j,hj,hb⟩ := wide (K := DiskFrac q) (Set ℂ)
  let : NontriviallyNormedField F := {
    non_trivial := by
      obtain ⟨x,hx⟩ := NormedField.exists_one_lt_norm (DiskFrac q)
      exact ⟨j x, by rwa [hj]⟩
  }
  exact Ready.lift (j := j) ⟨(show 𝔠 < #(Set ℂ) by simpa using (cantor #ℂ)).trans_le hb,hj⟩

def pkg (q : Nat.Primes) := (exists_package q).some

end MakeProbe

open MakeProbe

/-- An auxiliary large complete algebraically closed valued field. -/
def ProbeField (q : Nat.Primes) := (pkg q).carrier

namespace ProbeField

variable {q : Nat.Primes}

instance : NontriviallyNormedField (ProbeField q) := (pkg q).field
instance : IsUltrametricDist (ProbeField q) := (pkg q).ultra
instance : CompleteSpace (ProbeField q) := (pkg q).complete
instance : IsAlgClosed (ProbeField q) := (pkg q).ac

variable (q) in
lemma residue_big : 𝔠 < #(Res (ProbeField q)) := (pkg q).big

variable (q) in
lemma big : 𝔠 < #(ProbeField q) :=
  (residue_big q).trans_le (mk_le_of_surjective (f := red) fun a =>
    let ⟨x,h⟩ := red_lift a; ⟨x,h.eq⟩)

instance : Algebra (Cp q) (ProbeField q) :=
  ((show DiskFrac q →+* ProbeField q from (pkg q).emb).comp (algebraMap (Cp q) _)).toAlgebra

/-- Isometric ("boundary") embedding. -/
def boundary : DiskFrac q →ₐ[Cp q] ProbeField q where
  toRingHom := (pkg q).emb
  commutes' _ := rfl

lemma norm_boundary (x : DiskFrac q) : ‖boundary x‖ = ‖x‖ :=
  (pkg q).norm_emb _

instance : NormedAlgebra (Cp q) (ProbeField q) where
  norm_smul_le a x := by
    rw [Algebra.smul_def,norm_mul,← boundary.commutes,norm_boundary,norm_algebraMap']

instance : Algebra ℂ (ProbeField q) := archAlgebra q _
instance : IsScalarTower ℂ (Cp q) (ProbeField q) := archTower q _
instance : CharZero (ProbeField q) := field_charZero q _
instance : CharP (Res (ProbeField q)) q := Res.charP q _

end ProbeField

variable {q : Nat.Primes}

namespace DiskFrac

variable (q)

/-- Disk coordinate. -/
def slot : DiskFrac q := algebraMap (Disk q) _ Disk.X

lemma pos_X : algebraMap (DiskPos q) (DiskFrac q) DiskPos.X = slot q := by
  rw [IsScalarTower.algebraMap_apply _ (Disk q),DiskPos.toDisk_X]; rfl

lemma fresh_slot : Fresh q (slot q) := by
  refine fresh_of_sub (by simp [slot]) (fun x _ => ?_)
  rw [slot,IsScalarTower.algebraMap_apply (Cp q) (Disk q),← map_sub,norm_disk]
  exact le_trans (by simp [Disk.coeff_X,Disk.coeff_algebraMap])
    (Disk.norm_coeff_le _ 1)

variable {q}
@[simp] lemma gq_slot (σ : Gq q) : σ • slot q = slot q := by
  rw [← pos_X,gq_pos,DiskPos.gq_X]

end DiskFrac

lemma fresh_map {F K : Type*} [NormedField F] [NormedField K]
    [IsUltrametricDist F] [IsUltrametricDist K]
    [NormedAlgebra (Cp q) F] [NormedAlgebra (Cp q) K]
    (f : F →ₐ[Cp q] K) (iso : ∀ x, ‖f x‖ = ‖x‖) {x : F} :
    Fresh q (f x) ↔ Fresh q x := by
  rw [fresh_iff,fresh_iff]
  simp only [← f.commutes,← map_sub,iso]

namespace ProbeField

variable (q)

/-- Boundary generic element. -/
def z : ProbeField q := boundary (DiskFrac.slot q)

lemma fresh_z : Fresh q (z q) := (fresh_map boundary norm_boundary).mpr (DiskFrac.fresh_slot q)

/-- Interior coordinate. -/
def a : ProbeField q := q.val * z q

lemma small : ‖a q‖ < 1 := by
  rw [a,norm_mul,(fresh_z q).norm,mul_one,norm_char_field]
  simpa [norm_char] using norm_char_lt q

lemma trans : Transcendental (Cp q) (a q) := by
  rw [trans_iff]
  intro x e
  apply trans_iff.mp (fresh_z q).trans (x / q.val)
  rw [map_div₀,map_natCast,← e,a,mul_div_cancel_left₀]
  exact Nat.cast_ne_zero.mpr q.2.ne_zero

lemma trans_complex : Transcendental ℂ (a q) := fun h => trans q (h.tower_top _)

lemma a_ne : a q ≠ 0 := by simpa using trans_iff.mp (trans q) 0

def arg : IsLocalRing.maximalIdeal (LocalInt (ProbeField q)) := smallArg _ (small q)

@[simp] lemma arg_val : (arg q).val.val = a q := rfl

variable {q}

/-- Interior embedding along our small transcendental. -/
def interior : DiskFrac q →ₐ[Cp q] ProbeField q :=
  DiskFrac.eval _ (small q) (trans q)

lemma interior_slot : interior (DiskFrac.slot q) = a q := by
  rw [interior, DiskFrac.slot,DiskFrac.eval_disk,Disk.eval_X]

open scoped LocalIntAlgebra in
lemma interior_pos (x : DiskPos q) :
    interior (algebraMap _ _ x) = (DiskPos.eval (arg q) x).val :=
  DiskFrac.eval_pos ..

end ProbeField

open ProbeField

/-- The action at the interior spot base; ambient automorphisms need not
be continuous. -/
def ProbeCore (σ : Gq q) (g : ProbeField q ≃+* ProbeField q) : Prop :=
  ∀ x, g (interior x) = interior (σ • x)

namespace ProbeCore

variable {σ τ : Gq q} {g h : ProbeField q ≃+* ProbeField q}

lemma mul (hg : ProbeCore σ g) (hh : ProbeCore τ h) :
    ProbeCore (σ * τ) (g * h) := by
  intro x
  change g (h _) = _
  rw [hh _,hg _,mul_smul]

lemma one : ProbeCore (1 : Gq q) 1 := by
  intro x; rw [one_smul]; rfl

lemma symm (hg : ProbeCore σ g) : ProbeCore σ⁻¹ g.symm := by
  intro x
  apply g.injective
  rw [RingEquiv.apply_symm_apply,hg _,smul_inv_smul]

lemma inv (hg : ProbeCore σ g) : ProbeCore σ⁻¹ g⁻¹ := hg.symm

lemma cp (hg : ProbeCore σ g) (x : Cp q) :
    g (algebraMap _ _ x) = algebraMap _ _ (σ • x) := by
  rw [← interior.commutes,hg _,DiskFrac.gq_algebraMap,interior.commutes]

lemma above (hg : ProbeCore σ g) : Above σ g :=
  (over_atGal_iff q g σ).mpr hg.cp

lemma complex (hg : ProbeCore 1 g) (x : ℂ) : g (algebraMap _ _ x) = algebraMap _ _ x :=
  (above_one q).mp hg.above x

lemma fixed (hg : ProbeCore σ g) : g (a q) = a q := by
  rw [← interior_slot,hg _,DiskFrac.gq_slot]

open scoped LocalIntAlgebra in
lemma eval (hg : ProbeCore σ g) (f : DiskPos q) :
    g (DiskPos.eval (arg q) f).val = (DiskPos.eval (arg q) (σ • f)).val := by
  rw [← interior_pos,hg _,DiskFrac.gq_pos,interior_pos]

end ProbeCore
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
