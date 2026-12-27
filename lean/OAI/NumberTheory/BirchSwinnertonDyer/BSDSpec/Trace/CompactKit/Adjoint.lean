module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Rho.Rep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.CompactKit.SVD
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.CompactKit.Energy
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.CompactKit.Coefficient
import OAI.NumberTheory.BirchSwinnertonDyer.Representation.Characters
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.RingTheory.FiniteType

/-!
# Adjoint stability

We conjugate a semisimple tuple to a balanced one, and then a reductive
subgroup to one stable under adjoint.
To find one change of basis for the whole group, we impose finitely
many regular equations and balance a tuple that contains the elements
tested by those equations and spans the linear span of the group.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.CompactKit

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Matrix

variable {n : Type} [Fintype n] [DecidableEq n]
  {M : Subgroup (GL n ℂ)} {G : Type} [Group G]

@[expose] public section

abbrev twist (c : GL n ℂ) : GL n ℂ ≃* GL n ℂ := MulAut.conj c

def turn (c : GL n ℂ) (M : Subgroup (GL n ℂ)) : Subgroup (GL n ℂ) :=
  M.map (twist c)

lemma twist_l (c x : GL n ℂ) : twist c⁻¹ (twist c x) = x :=
  (twist c).symm_apply_apply x

lemma twist_r (c x : GL n ℂ) : twist c (twist c⁻¹ x) = x :=
  (twist c).apply_symm_apply x

lemma mem_turn (c : GL n ℂ) {x : GL n ℂ} :
    x ∈ turn c M ↔ twist c⁻¹ x ∈ M := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    change twist c⁻¹ (twist c y) ∈ M
    rwa [twist_l]
  · exact fun h => ⟨_,h,twist_r c x⟩

lemma twist_mem (c : GL n ℂ) {x : GL n ℂ} (h : x ∈ M) : twist c x ∈ turn c M :=
  ⟨x, h, rfl⟩

lemma turn_zclosed (c : GL n ℂ) (hM : ZClosed (M : Set (GL n ℂ))) :
    ZClosed (turn c M : Set (GL n ℂ)) := by
  have eq : (turn c M : Set (GL n ℂ)) = (twist c⁻¹) ⁻¹' (M : Set (GL n ℂ)) :=
    Set.ext fun _ => mem_turn c
  rw [eq]
  exact (hM.preimage_mul_right _).preimage_mul_left _

/-- Adjoint-stable coordinates. -/
structure SelfDual (M : Subgroup (GL n ℂ)) : Prop where
  closed : ZClosed (M : Set (GL n ℂ))
  adjoint {x : GL n ℂ} : x ∈ M → star x ∈ M

end

section
variable {σ τ : G →* GL n ℂ}

lemma iso_iff :
    (Rho.ofGL σ).Iso (Rho.ofGL τ) ↔ ∃ c, ∀ g, twist c (σ g) = τ g := by
  let f : GL n ℂ ≃* (n → ℂ) ≃ₗ[ℂ] (n → ℂ) :=
    GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv _ _)
  have link (c : GL n ℂ) (g : G) : twist c (σ g) = τ g ↔
      (f c).toLinearMap.comp ((Rho.ofGL σ).ρ g) =
        ((Rho.ofGL τ).ρ g).comp (f c).toLinearMap := by
    change c * σ g * c⁻¹ = τ g ↔ _
    rw [mul_inv_eq_iff_eq_mul, Units.ext_iff, Units.val_mul, Units.val_mul,
      ← toLin'.injective.eq_iff, toLin'_mul, toLin'_mul]
    rfl
  constructor
  · rintro ⟨e⟩
    obtain ⟨c,hc⟩ := f.surjective e.toLinearEquiv
    exact ⟨c, fun g => (link c g).mpr (hc.symm ▸ e.isIntertwining' g)⟩
  · rintro ⟨c,hc⟩
    exact ⟨.mk (f c) (fun g => (link c g).mp (hc g))⟩

/-- Criterion via orthogonal projectors, to apply both for a balanced
tuple and for a unitary representation. -/
lemma semisimple_of_proj
    (h : ∀ W : Submodule ℂ (n → ℂ), (∀ g, Keeps (σ g).val W) →
      ∀ P : Mat n, (∀ A, Keeps A W → Keeps Aᴴ W → Commute A P) →
        ∀ g, Commute (σ g).val P) :
    (Rho.ofGL σ).Semisimple := by
  apply Representation.IsSemisimpleRepresentation.of_leftInverse
  intro W
  obtain ⟨P, hm, hf, he⟩ := projector W.toSubmodule
  have hc := h W.toSubmodule (fun g _ hx => W.apply_mem_toSubmodule g hx) P he
  let p := (toLin' P).codRestrict W.toSubmodule hm
  refine ⟨.ofLinearMap p (fun g x => Subtype.ext ?_), fun y => Subtype.ext (hf y.val y.property)⟩
  change P *ᵥ (σ g).val *ᵥ x = (σ g).val *ᵥ P *ᵥ x
  rw [mulVec_mulVec, mulVec_mulVec, (hc g).eq]

lemma semisimple_unitary (h : ∀ g, star (σ g) = (σ g)⁻¹) : (Rho.ofGL σ).Semisimple := by
  apply semisimple_of_proj
  intro W hW P hp g
  apply hp _ (hW g)
  change Keeps (star (σ g)).val W
  rw [h, ← map_inv]
  exact hW _

public lemma semisimple_unitary_conjugate {c : GL n ℂ}
    (h : ∀ g, star (twist c (σ g)) = (twist c (σ g))⁻¹) :
    (Rho.ofGL σ).Semisimple := by
  let τ : G →* GL n ℂ := (twist c).toMonoidHom.comp σ
  obtain ⟨e⟩ := (iso_iff (σ := σ) (τ := τ)).mpr ⟨c, fun _ => rfl⟩
  exact (semisimple_unitary (σ := τ) h).congr e.symm

end

/-! ## Tuples and free-group representations -/

open FreeGroup (of lift_apply_of)
variable {ι : Type}

def rho (x : ι → GL n ℂ) := Rho.ofGL (FreeGroup.lift x)

lemma Balanced.ss [Fintype ι] {x : ι → GL n ℂ} (b : Balanced fun i => (x i).val) :
    (rho x).Semisimple := by
  apply semisimple_of_proj
  intro W hW P hp
  have hx i : Keeps (x i).val W := by simpa using hW (of i)
  intro g
  induction g using FreeGroup.induction_on with
  | one => rw [map_one]; exact Commute.one_left _
  | of i =>
    rw [lift_apply_of]
    exact hp _ (hx i) (b.reduces hx i)
  | inv_of _ ih =>
    rw [map_inv]
    exact ih.units_inv_left
  | mul _ _ ih jh =>
    rw [map_mul]
    exact ih.mul_left jh

lemma continuous_char :
    Continuous fun x : ι → GL n ℂ => (rho x).char := by
  apply continuous_pi
  intro g
  simp only [rho, Rho.char_ofGL]
  have h : Continuous (fun x : ι → GL n ℂ => FreeGroup.lift x g) := by
    induction g using FreeGroup.induction_on with
    | one => simp only [map_one]; exact continuous_const
    | of i => simp only [lift_apply_of]; exact continuous_apply i
    | inv_of _ ih => simp only [map_inv]; exact ih.inv
    | mul _ _ ih jh => simp only [map_mul]; exact ih.mul jh
  fun_prop

lemma char_conjugate (x : ι → GL n ℂ) (c : GL n ℂ) :
    (rho (fun i => c * x i * c⁻¹)).char = (rho x).char := by
  have e : FreeGroup.lift (fun i => c * x i * c⁻¹) =
      (twist c).toMonoidHom.comp (FreeGroup.lift x) := by
    apply FreeGroup.ext_hom
    intro i
    rw [MonoidHom.comp_apply, lift_apply_of, lift_apply_of]
    rfl
  funext g
  simp only [rho, Rho.char_ofGL, e, MonoidHom.comp_apply]
  exact trace_units_conj _ _

/-- Minimize in a character fiber. The resulting balanced tuple is
semisimple by balance reduction, hence conjugate, not just of the
same character. -/
lemma balanced_conjugate [Fintype ι] (x : ι → GL n ℂ) (ss : (rho x).Semisimple) :
    ∃ c, Balanced fun i => (twist c (x i)).val := by
  obtain ⟨y, hy, b⟩ := exists_balanced (S := {y | (rho y).char = (rho x).char}) ⟨x,rfl⟩
    (isClosed_eq continuous_char continuous_const) (fun y h c => (char_conjugate y c).trans h)
  obtain ⟨c, hc⟩ := iso_iff.mp (ss.equiv_of_character_eq b.ss (Eq.symm hy))
  have he i : twist c (x i) = y i := by simpa using hc (of i)
  exact ⟨c, by simp only [he]; exact b⟩

/-! ## Finite conditions -/

lemma capture (R : Type) {E : Type} [Semiring R] [AddCommMonoid E] [Module R E]
    [IsNoetherian R E] (P : ι → Set E) :
    ∃ s : Finset ι, ∀ V : Submodule R E, (∀ i ∈ s, P i ⊆ V) → ∀ i, P i ⊆ V := by
  let f i := Submodule.span R (P i)
  have h := (Submodule.fg_iff_compact _).mp (IsNoetherian.noetherian (⨆ i, f i))
  obtain ⟨s,hs⟩ := IsCompactElement.exists_finset_of_le_iSup h f le_rfl
  refine ⟨s, fun V hV i => Submodule.span_le.mp ?_⟩
  exact (le_iSup f i).trans (hs.trans (iSup₂_le fun j hj => Submodule.span_le.mpr (hV j hj)))

def keepSpace (W : Submodule ℂ (n → ℂ)) : Submodule ℂ (Mat n) where
  carrier := {A | Keeps A W}
  zero_mem' := fun x _ => by simp
  add_mem' {A B} h k := fun x hx => by
    rw [add_mulVec]; exact W.add_mem (h x hx) (k x hx)
  smul_mem' c _ h := fun x hx => by
    rw [smul_mulVec]; exact W.smul_mem _ (h x hx)

lemma capture_keep (M : Subgroup (GL n ℂ)) :
    ∃ s : Finset M, ∀ W, (∀ x ∈ s, Keeps x.val.val W) → ∀ x : M, Keeps x.val.val W := by
  obtain ⟨s,hs⟩ := capture ℂ (fun x : M => {x.val.val})
  exact ⟨s, fun W h x => hs (keepSpace W)
    (fun y hy => Set.singleton_subset_iff.mpr (h y hy)) x rfl⟩

lemma noetherian_regGL : IsNoetherianRing (regGL n) := by
  have : Algebra.FiniteType ℂ (regGL n) := by
    rw [← Subalgebra.fg_iff_finiteType, Subalgebra.fg_def]
    unfold regGL regAlong
    exact ⟨_, (Set.finite_range _).union (Set.finite_range _), rfl⟩
  exact Algebra.FiniteType.isNoetherianRing ℂ _

public lemma capture_closed (S : ι → Set (GL n ℂ)) (hS : ∀ i, ZClosed (S i)) :
    ∃ s : Finset ι, ∀ x, (∀ i ∈ s, x ∈ S i) → ∀ i, x ∈ S i := by
  let : IsNoetherianRing (regGL n) := noetherian_regGL
  obtain ⟨s, hs⟩ := capture (regGL n)
    (fun i => {f : regGL n | ∀ y ∈ S i, f.val y = 0})
  refine ⟨s, fun x hx i => hS i fun f hf hv => ?_⟩
  let e := (Pi.evalRingHom _ x).comp (regGL n).val.toRingHom
  exact hs (RingHom.ker e) (fun j hj _ h => h x (hx j hj)) i (a := ⟨f,hf⟩) hv

lemma adj_test (c x : GL n ℂ) :
    star (twist c x) ∈ turn c M ↔ (star c * c)⁻¹ * star x * (star c * c) ∈ M := by
  simp only [mem_turn, twist, MulAut.conj_apply, star_mul, star_inv, inv_inv, _root_.mul_inv_rev,
    mul_assoc]

lemma capture_adjoint (hM : ZClosed (M : Set (GL n ℂ))) :
    ∃ s : Finset M, ∀ c, (∀ x ∈ s, star (twist c x.val) ∈ turn c M) →
      SelfDual (turn c M) := by
  let test (x : M) (p) := p⁻¹ * star x.val * p
  have cl (x : M) : ZClosed ((test x) ⁻¹' (M : Set (GL n ℂ))) := by
    apply hM.preimage
    apply regAlong_mul_le _ le_rfl
    apply regAlong_mul_le _ (regAlong_const_le _ _)
    exact (regAlong_inv id).le
  obtain ⟨s,hs⟩ := capture_closed _ cl
  refine ⟨s, fun c h => ⟨turn_zclosed _ hM, ?_⟩⟩
  rintro _ ⟨x,hx,rfl⟩
  apply (adj_test c x).mpr
  exact hs _ (fun y hy => (adj_test _ _).mp (h y hy)) ⟨x,hx⟩

lemma ss_span (hM : IsReductive M) (x : ι → GL n ℂ) (hx : ∀ i, x i ∈ M)
    (hspan : ∀ W, (∀ i, Keeps (x i).val W) → ∀ a : M, Keeps a.val.val W) :
    (rho x).Semisimple := by
  have hm (g : FreeGroup ι) : FreeGroup.lift x g ∈ M := by
    induction g using FreeGroup.induction_on with
    | one => rw [map_one]; exact M.one_mem
    | of i => rw [lift_apply_of]; exact hx i
    | inv_of i ih => rw [map_inv]; exact M.inv_mem ih
    | mul _ _ ih jh => rw [map_mul]; exact M.mul_mem ih jh
  have keeps (W : Subrepresentation (rho x).ρ) (a : M) : Keeps a.val.val W.toSubmodule := by
    apply hspan
    intro i
    rw [← show FreeGroup.lift x (of i) = x i from lift_apply_of]
    exact fun _ hv => W.apply_mem_toSubmodule (of i) hv
  let e : Subrepresentation (Rho.ofGL M.subtype).ρ ≃o Subrepresentation (rho x).ρ :=
    { toFun W := ⟨W.toSubmodule,
        fun g _ hv => W.apply_mem_toSubmodule ⟨_, hm g⟩ hv⟩
      invFun W := ⟨W.toSubmodule, fun a _ hv => keeps W a _ hv⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_rel_iff' := Iff.rfl }
  exact e.complementedLattice_iff.mp hM.2

/-- Make the group adjoint-stable by balancing a tuple.
Include enough elements that invariance implies invariance for all,
and enough to test the adjoint-stability condition (this is a set
of Zariski closed conditions *on the Gram matrix*).
The balanced tuple passes the test by `Balanced.adjoint_mem`. -/
public lemma exists_selfDual (hM : IsReductive M) : ∃ c, SelfDual (turn c M) := by
  classical
  obtain ⟨s,hs⟩ := capture_keep M
  obtain ⟨t,ht⟩ := capture_adjoint hM.1
  let u := s ∪ t
  let x (i : u) := i.val.val
  have hx (i : u) : x i ∈ M := i.val.property
  have ss := ss_span hM x hx (fun W h => hs W (fun y hy => h ⟨y,Finset.mem_union_left _ hy⟩))
  obtain ⟨c,b⟩ := balanced_conjugate x ss
  refine ⟨c, ht c (fun y hy => ?_)⟩
  exact b.adjoint_mem (turn_zclosed c hM.1)
    (fun i => twist_mem c (hx i)) ⟨y,Finset.mem_union_right _ hy⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.CompactKit
