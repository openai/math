module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Zoom.Steam
import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Iso

/-!
# Temperature functor

On an archimedean Cloud, zoom at unit size and quotient out what's
of order 1/Q, allowing buffers up to quasi-polynomials in both
cutoffs. This is functorial, and we'll see the length agrees
with rank for clouds of finite rank.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

open Set Filter
open scoped ENNReal NNReal Topology

namespace OAI.NumberTheory.Langlands.BlochKato.TP.ACloud

open Function Scale

variable {E : Point}
  {X : Type} [AddCommGroup X] [Module E.R X]
  (A : ACloud E X) (T : Zoom E)

abbrev warm := T.ice (fun _ => A) 1

abbrev cold := T.ice (fun _ => A) Q.intReal⁻¹

theorem cold_le_warm : A.cold T ≤ A.warm T :=
  T.ice_mono _ (inv_le_one_of_one_le₀ (by growth unfold [Q, q] [huge_N]))

def cool : Submodule T.target.R (A.warm T) :=
  (A.cold T).comap (A.warm T).subtype

/-- Temperature module of A at the zoom T. -/
abbrev Temp := (A.warm T) ⧸ A.cool T

/-- Projection from warm vectors to the temperature module. -/
def pack : A.warm T →ₗ[T.target.R] A.Temp T :=
  (A.cool T).mkQ

theorem pack_surjective : Surjective (A.pack T) :=
  (A.cool T).mkQ_surjective

theorem pack_eq_zero (x) : A.pack T x = 0 ↔ x.val ∈ A.cold T :=
  Submodule.Quotient.mk_eq_zero _

section

variable {Y : Type} [AddCommGroup Y] [Module E.R Y]
    (B : ACloud E Y) (f : A.tame →ₗ[E.R] B.tame)

theorem automatic_tBound {c : ℝ} (hc : 0 < c) : ∃ K, A.TBound B f K c := by
  obtain ⟨K, _, fee⟩ := A.automatic_modulus B f (ENNReal.ofReal_pos.mpr hc)
  refine ⟨K, fun r hr x hx => ?_⟩
  rcases hr.eq_or_lt with e|p
  · subst r
    rw [Real.toNNReal_zero, A.sep, mem_singleton_iff] at hx
    rw [show x = 0 from Subtype.ext hx, map_zero]
    exact (B.fee_free (B.zero _)).le.trans bot_le
  have h := fee x _ (Real.toNNReal_pos.mpr p)
  rw [A.fee_free hx, zero_add] at h
  rw [Real.toNNReal_mul K.coe_nonneg, Real.toNNReal_coe]
  exact h

theorem brew_const {x r} (hx : x ∈ T.ice (fun _ => A) r) :
    T.brew (fun _ => A) (fun _ => B) (fun _ => f) x ∈ T.ice (fun _ => B) r := by
  obtain ⟨K, h⟩ := A.automatic_tBound B f one_pos
  exact T.brew_ice_qp _ _ _ (K := fun _ => K) (qp_std _) (Eventually.of_forall fun _ => h) hx

theorem warm_tame (x : A.warm T) : x.val ∈ T.tame (fun _ => A) :=
  T.ice_tame _ _ x.property

def wmap : A.warm T →ₗ[T.target.R] B.warm T where
  toFun x := ⟨_, A.brew_const T B f x.property⟩
  map_add' x y := Subtype.ext (T.brew_add _ _ _ (A.warm_tame T x) (A.warm_tame T y))
  map_smul' _ x := Subtype.ext (T.brew_smul _ _ _ _ (A.warm_tame T x))

theorem wmap_val (x) :
    (A.wmap T B f x).val = T.brew (fun _ => A) (fun _ => B) (fun _ => f) x.val :=
  rfl

theorem rep_wmap (x) :
    ∀ᶠ ω in T.env, ∃ h, T.rep (A.wmap T B f x).val ω = (f ⟨T.rep x.val ω, h⟩).val :=
  T.rep_brew _ _ _ (A.warm_tame T x)

/-- Temperature functor applied to a map on tames. -/
def tmap : A.Temp T →ₗ[T.target.R] B.Temp T :=
  (A.cool T).mapQ _ (A.wmap T B f) (fun _ => A.brew_const T B f)

theorem tmap_pack (x) : A.tmap T B f (A.pack T x) = B.pack T (A.wmap T B f x) :=
  rfl

theorem tmap_id : A.tmap T A LinearMap.id = LinearMap.id := by
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := A.pack_surjective T x
  rw [tmap_pack, LinearMap.id_apply]
  exact congrArg _ (Subtype.ext (T.brew_id _ (A.warm_tame T y)))

theorem tmap_comp
    {Z : Type} [AddCommGroup Z] [Module E.R Z] (C : ACloud E Z)
    (g : B.tame →ₗ[E.R] C.tame) :
    A.tmap T C (g ∘ₗ f) = B.tmap T C g ∘ₗ A.tmap T B f := by
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := A.pack_surjective T x
  rw [LinearMap.comp_apply, tmap_pack, tmap_pack, tmap_pack]
  exact congrArg _ (Subtype.ext
    (T.brew_comp _ (fun _ => B) (fun _ => f) _ (fun _ => g) (A.warm_tame T y)))

theorem tmap_zero : A.tmap T B 0 = 0 := by
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := A.pack_surjective T x
  rw [LinearMap.zero_apply, tmap_pack]
  have : A.wmap T B 0 y = 0 := by
    apply Subtype.ext
    rw [wmap_val]
    apply T.brew_unique
    filter_upwards [T.rep_zero (X := fun _ => Y), (T.mem_tame _).mp (A.warm_tame T y)] with _ e h
    exact ⟨h, e⟩
  rw [this, map_zero]

theorem tmap_sub (g : A.tame →ₗ[E.R] B.tame) :
    A.tmap T B (f-g) = A.tmap T B f - A.tmap T B g := by
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := A.pack_surjective T x
  rw [LinearMap.sub_apply, tmap_pack, tmap_pack, tmap_pack, ← map_sub]
  refine congrArg _ (Subtype.ext ?_)
  rw [Submodule.coe_sub]
  apply T.ext
  filter_upwards [A.rep_wmap T B (f-g) y, A.rep_wmap T B f y, A.rep_wmap T B g y,
    T.rep_sub (A.wmap T B f y).val (A.wmap T B g y).val]
    with _ ⟨_, h⟩ ⟨_, i⟩ ⟨_, j⟩ e
  rw [e, h, i, j]
  rfl

end

end OAI.NumberTheory.Langlands.BlochKato.TP.ACloud
