module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Shape

/-!
# The model criterion
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open Common

/-- Residue spots, `none` for infinity. For any field over Cp, within
a spot we will use its local coordinate. -/
abbrev Spot (q : Nat.Primes) := Option (kq q)

variable {q : Nat.Primes}

namespace Spot

variable {F : Type*} [Field F] [Algebra (Cp q) F]

/-- Express the global coordinate in terms of the local one. -/
def global : Spot q → F → F
| none => (·⁻¹)
| some r => fun x => algebraMap _ F (teich r) + x

/-- The local coordinate. -/
def coord : Spot q → F → F
| none => (·⁻¹)
| some r => fun x => x - algebraMap _ F (teich r)

@[simp] lemma global_none (x : F) : global (q := q) none x = x⁻¹ := rfl

@[simp] lemma coord_none (x : F) : coord (q := q) none x = x⁻¹ := rfl

@[simp] lemma global_some (r : kq q) (x : F) :
    global (some r) x = algebraMap _ F (teich r) + x := rfl

@[simp] lemma coord_some (r : kq q) (x : F) :
    coord (some r) x = x - algebraMap _ F (teich r) := rfl

variable (i : Spot q)

@[simp] lemma coord_global (x : F) : i.coord (i.global x) = x := by cases i <;> simp
@[simp] lemma global_coord (x : F) : i.global (i.coord x) = x := by cases i <;> simp

/-- Action on spot centers. -/
def turn (σ : Gq q) : Spot q := i.map (σ • ·)

@[simp] lemma turn_none (σ : Gq q) : turn none σ = none := rfl
@[simp] lemma turn_some (r : kq q) (σ : Gq q) : turn (some r) σ = some (σ • r) := rfl

lemma turn_I {σ : Gq q} (h : σ ∈ Iq q) : i.turn σ = i := by
  cases i <;> simp [kq.smul_Iq h]

lemma turn_one : i.turn 1 = i := turn_I _ (one_mem _)

lemma turn_mul (σ τ : Gq q) : i.turn (σ * τ) = (i.turn τ).turn σ := by
  cases i <;> simp [mul_smul]

variable {E : Type*} [Field E] [Algebra (Cp q) E]

lemma global_semi {H : Type*} [FunLike H F E] [RingHomClass H F E]
    (f : H) (σ : Gq q)
    (h : ∀ a : Cp q, f (algebraMap _ _ a) = algebraMap _ _ (σ • a)) (x : F) :
    f (i.global x) = (i.turn σ).global (f x) := by
  cases i <;> simp [teich_gq,h]

lemma map_global (f : F →ₐ[Cp q] E) (x : F) : f (i.global x) = i.global (f x) := by
  cases i <;> simp

lemma map_coord (f : F →ₐ[Cp q] E) (x : F) : f (i.coord x) = i.coord (f x) := by
  cases i <;> simp

lemma trans_global {x : F} (hx : Transcendental (Cp q) x) :
    Transcendental (Cp q) (i.global x) := by
  rw [trans_iff]
  intro a e
  apply trans_iff.mp hx (i.coord a)
  have := i.map_coord (Algebra.ofId (Cp q) F) a
  change algebraMap _ _ _ = i.coord (algebraMap _ _ a) at this
  rw [this,← e,coord_global]

lemma fresh_global {K : Type*} [NormedField K] [IsUltrametricDist K]
    [NormedAlgebra (Cp q) K] {x : K} (hx : Fresh q x) : Fresh q (i.global x) := by
  cases i with
  | none => exact hx.inv
  | some r => rw [global_some,add_comm]; exact hx.add _ (teich_red r).le

/-- Disk expansion of global coordinate. -/
def disk : DiskFrac q := i.global (DiskFrac.slot q)

lemma fresh_disk : Fresh q i.disk := i.fresh_global (DiskFrac.fresh_slot q)

lemma disk_gq (σ : Gq q) : σ • i.disk = (i.turn σ).disk := by
  have := i.global_semi (MulSemiringAction.toRingHom (Gq q) (DiskFrac q) σ)
    σ (DiskFrac.gq_algebraMap σ) (DiskFrac.slot q)
  change σ • i.global _ = (i.turn σ).global (σ • DiskFrac.slot q) at this
  rwa [DiskFrac.gq_slot] at this

/-- The value used to test points at this spot. -/
def seed : ProbeField q := i.global (ProbeField.a q)

@[simp] lemma coord_seed : i.coord i.seed = ProbeField.a q := coord_global ..

lemma seed_trans : Transcendental (Cp q) i.seed :=
  i.trans_global (ProbeField.trans q)

lemma seed_eq {x : ProbeField q} : x = i.seed ↔ i.coord x = ProbeField.a q :=
  ⟨fun h => h ▸ i.coord_seed, fun h => by rw [seed,← h,global_coord]⟩

lemma seed_disk : ProbeField.interior i.disk = i.seed := by
  rw [disk,map_global,ProbeField.interior_slot,seed]

lemma red_seed (r : kq q) :
    Red (seed (some r)) (algebraMap (kq q) _ r) := by
  rw [seed,global_some]
  simpa using ((teich_red r).map_alg (ProbeField q)).add
    (Red.lt_iff.mpr (ProbeField.small q))

variable (q) in
lemma seed_inf : 1 < ‖seed (q := q) none‖ := by
  rw [seed,global_none,norm_inv]
  exact (one_lt_inv₀ (norm_pos_iff.mpr (ProbeField.a_ne q))).mpr (ProbeField.small q)

end Spot

lemma ProbeCore.seed {σ : Gq q} {h : ProbeField q ≃+* ProbeField q}
    (hh : ProbeCore σ h) (i : Spot q) :
    h i.seed = (i.turn σ).seed := by
  rw [← i.seed_disk,hh _,i.disk_gq,Spot.seed_disk]

/-- A pointed chart with parameter taking the specified interior value. -/
structure SpotChart (q : Nat.Primes) where
  shape : Shape q
  f : shape.R
  parameter : shape.Parameter f
  point : shape.Point
  value : point.readout f = ProbeField.a q

variable {L : Type} [CommRing L] [Algebra ℂ L]

namespace SpotChart

variable (D : SpotChart q)

/-- Our test asks that the field-extension point and chart point have
the same stabilizer over the base disk fraction field. -/
def Accepts (φ : L →ₐ[ℂ] ProbeField q) : Prop :=
  ∀ h : ProbeField q ≃+* ProbeField q, ProbeCore 1 h →
    ((∀ a, h (φ a) = φ a) ↔ h D.point.x = D.point.x)

/-- Orbit of the chart point coordinate. -/
def orbit : Set (ProbeField q) :=
  {x | ∃ h : ProbeField q ≃+* ProbeField q, ProbeCore 1 h ∧ h D.point.x = x}

/-- The annulus symmetry test. -/
def Lock (σ : Gq q) (g : L ≃+* L) (i : Spot q) (φ : L →ₐ[ℂ] ProbeField q) : Prop :=
  D.shape ≠ .disk →
    i.turn σ = i ∧ Function.Injective (D.shape.ord D.f) ∧
    ∃ h : ProbeField q ≃+* ProbeField q, ProbeCore σ h ∧ ∀ a, h (φ a) = φ (g a)

/-- Standard thickness test. -/
def Thin : Prop :=
  D.shape = .disk ∨ D.shape = .ann (.prime q)

/-- Test used to recognize a possible vertex at a side. -/
def Signals (φ : L →ₐ[ℂ] ProbeField q) (b : D.shape.Side) (v : Widget q L) : Prop :=
  ∀ (t : L) (α : Cp q) (_ : ‖α‖ ≤ 1) (w : D.shape.R),
    φ t = algebraMap _ _ α + D.point.readout w → 0 < D.shape.ord w b →
    v.Gauss t

/-- Guarding test: annulus touches some designated outer vertex. -/
def Guard (s : L) (outer : Widget q L → Prop) (φ : L →ₐ[ℂ] ProbeField q) : Prop :=
  D.shape ≠ .disk →
    ∃ b : D.shape.Side, ∀ v : Widget q L, v.Gauss s → D.Signals φ b v → outer v

lemma guard_all (s : L) (φ : L →ₐ[ℂ] ProbeField q) :
    D.Guard s (fun _ => True) φ := fun _ => ⟨Classical.ofNonempty, fun _ _ _ => trivial⟩

lemma guard_gauss (s t : L) (φ : L →ₐ[ℂ] ProbeField q)
    (b : D.shape.Side) (α : Cp q) (ha : ‖α‖ ≤ 1) (w : D.shape.R)
    (he : φ t = algebraMap _ _ α + D.point.readout w) (hw : 0 < D.shape.ord w b) :
    D.Guard s (fun v => v.Gauss t) φ :=
  fun _ => ⟨b,fun _ _ hv => hv _ _ ha w he hw⟩

end SpotChart

/-- The pointwise model criterion with optional extra tests.
For each spot and each point over it, exhibit a chart accepting the point. -/
def Models (s : L) (extra : Spot q → (L →ₐ[ℂ] ProbeField q) → SpotChart q → Prop) : Prop :=
  ∀ (i : Spot q) (φ : L →ₐ[ℂ] ProbeField q), φ s = i.seed →
    ∃ D : SpotChart q, D.Accepts φ ∧ extra i φ D

namespace Models

abbrev Bare (q : Nat.Primes) (s : L) : Prop :=
  Models s (fun (_ : Spot q) _ _ => True)

abbrev Disks (q : Nat.Primes) (s : L) : Prop :=
  Models s (fun (_ : Spot q) _ D => D.shape = .disk)

abbrev Thin (q : Nat.Primes) (s : L) : Prop :=
  Models s (fun (_ : Spot q) _ D => D.Thin)

abbrev Locked (s : L) (σ : Gq q) (g : L ≃+* L) : Prop :=
  Models s (fun i φ D => D.Lock σ g i φ)

abbrev Guarded (s : L) (outer : Widget q L → Prop) : Prop :=
  Models s (fun _ φ D => D.Guard s outer φ)

variable {s : L}
  {P Q : Spot q → (L →ₐ[ℂ] ProbeField q) → SpotChart q → Prop}

lemma mono (h : Models s P) (f : ∀ i φ D, P i φ D → Q i φ D) :
    Models s Q :=
  fun i φ e => (h i φ e).imp (fun D => And.imp_right (f i φ D))

lemma bare (h : Models s P) : Bare q s :=
  h.mono (fun _ _ _ _ => trivial)

lemma guarded (h : Models s P) : Guarded s (fun _ : Widget q L => True) :=
  h.mono (fun _ _ D _ => D.guard_all _ _)

end Models
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
