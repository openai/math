module

public import OAI.NumberTheory.Langlands.LatticeModifications.TerrainSignet
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Shed.Mine
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.Credible
import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Shipment.Coin
import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Shipment.SageRaw

/-!
# Year assessments in a shed
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten
open Filter LatticeModifications Epic Mirror
open scoped Ac

open Supply EN Lab
open scoped _root_.Topology

namespace Drawer

open CategoryTheory.Langlands

variable {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {K : LabelKit} {R : RateAtlas K}
    {M : Type*} [GenericKit.{0}]

section Year

variable
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C]
    {ρ : KitRep K (FB C)} (q : Gears) (x : Shed l y R ρ) (w : Sigils)

abbrev Bundle (_x : Shed l y R ρ) (w : Sigils) := shed_bundle S R ρ w

abbrev Dust (H : ℝ) := Sb (win H (Bundle x w))

/-- A shelved offering; when the zoomed word `w` is given, the
poses are fetched for `T = w.forget.slots`. -/
def stall (T : Finset ℕ) {g : Gear} {Y : g.N} (σ : Stamp g Y (Bundle x w))
    (site : x.Pose T → M) : Stall g M Y where
  Pose := x.Pose T
  tier n := {v | x.Allows w n v ∧ x.Moored n v}
  tag := site
  seed v := σ.red (x.rect w v)
  width := 1
  mass := σ.factor * w.mass
  unit := σ.factor * x.t.unit q w
  width_pos := zero_lt_one
  mass_pos := mul_pos σ.pos w.mass_pos
  unit_pos := mul_pos σ.pos (Terrain.unit_pos ..)

abbrev Spots := ∀ {T}, x.Pose T → M

def Grade (site : Spots (M := M) x) (a : M → ℝ) (r : ℝ)
    {H} (E : Dust x w H) (n : ℕ) : Prop :=
  let ε := 1 / (((Nat.unpair n).2 : ℝ)+1)
  (∀ v : x.Pose w.forget.slots,
    (x.Allows w (Nat.unpair n).1 v ∧ x.Moored (Nat.unpair n).1 v) →
    gap (genTail H (a (site v)) (x.rect w v)) E ≤ ε * w.mass) ∧
    rk E ≤ (r + ε) * x.t.unit q w

def choose (site : Spots (M := M) x) (a : M → ℝ) (r : ℝ)
    {H} (P : Dust x w H → Prop) : Dust x w H :=
  (exists_best P (Grade q x w site a r) ⊥ w.serial).choose

lemma best (site : Spots (M := M) x) (a : M → ℝ) (r : ℝ)
    {H} (P : Dust x w H → Prop) :
    Best P (Grade q x w site a r) w.serial (choose q x w site a r P) :=
  (exists_best _ _ ⊥ _).choose_spec

lemma choose_good (site : Spots (M := M) x) (a : M → ℝ) (r : ℝ)
    {H} {P : Dust x w H → Prop} (h : ∃ E, P E) :
    P (choose q x w site a r P) := by
  obtain ⟨E,hE⟩ := h
  exact (best q x w site a r P 0 (Nat.zero_le _) E hE (by simp)).1

end Year

variable {I : Type} {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
    [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
    [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
    {ρ : ∀ i, KitRep K (FB (C i))}
    (q : Gears) (x : ∀ i, Shed l y R (ρ i)) (z : I → Badge → ℕ)
    (A : Badges) (site : ∀ i, Spots (M := M) (x i))

abbrev mine := Shed.mine q x z A (fun i => site i)

lemma grade_score {H : I → ℝ} (a : M → ℝ) (r : ℝ) (i : I) :
    Grade q (x i) (A.withZoom (z i)) (site i) a r =
      Score (mine q x z A site) H a r i := by
  ext E n
  unfold Grade Score
  rw [Badges.forget_withZoom, Shed.cap_mass, Shed.cap_unit]
  exact Iff.rfl

lemma chosen_credible {U : UFrame I} {f : Face} (on : Terrain.On U f A z)
    (ne : A.Nonempty) {H : I → ℝ} {a : M → ℝ} {r : ℝ}
    {P : ∀ i, Dust (x i) (A.withZoom (z i)) (H i) → Prop}
    {E} (ce : Credible (mine q x z A site) U H a r E)
    (pe : ∀ᶠ i in U.f, P i (E i)) :
    Credible (mine q x z A site) U H a r
      (fun i => choose q (x i) _ (site i) a r (P i)) := by
  refine credible_of_best (on.flight.serial ne) (.of_forall fun i => ?_) ce pe
  rw [←grade_score]
  exact best q (x i) _ (site i) a r (P i)

variable {g : I → Gear} {Y : ∀ i, (g i).N}
    (σ : ∀ i, Stamp (g i) (Y i) (Bundle (x i) (A.withZoom (z i))))

abbrev vessel : Shipment g Y (Shed.cap q x z A) := ⟨σ⟩

lemma stall_eq (i : I) :
    stall q (x i) _ A.slots (σ i) (site i) =
      (vessel q x z A σ).stall (mine q x z A site).store i := by
  unfold stall Shipment.stall
  simp only [Shed.cap_mass, Shed.cap_unit]
  rfl

abbrev dust (H : I → ℝ) := Nugget (Shed.cap q x z A) H
abbrev Holds (U : UFrame I) (H : I → ℝ) (a : M → ℝ) (r : ℝ) :=
  Credible (mine q x z A site) U H a r
abbrev crate (U : UFrame I) : Crate U g M Y :=
  ⟨fun i => stall q (x i) _ A.slots (σ i) (site i)⟩
abbrev paint := (vessel q x z A σ).coin

lemma crate_eq (U : UFrame I) :
    crate q x z A site σ U =
      (vessel q x z A σ).crate (mine q x z A site).store U := by
  unfold crate Shipment.crate
  exact congrArg _ (funext (stall_eq q x z A site σ))

lemma room_iff {U : UFrame I} {a} :
    (crate q x z A site σ U).Room a ↔ Admits U (Shipment.depth g) a := by
  rw [crate_eq,Shipment.room_iff]

variable {q x z A site σ} {U : UFrame I} {a : M → ℝ} {r : ℝ}

lemma full_iff (hp : (crate q x z A site σ U).Healthy)
    (adm : Admits U (Shipment.depth g) a)
    (value : (crate q x z A site σ U).value a = r) (E) :
    (crate q x z A site σ U).Full a (paint q x z A σ E) ↔
      Holds q x z A site U (Shipment.depth g) a r E := by
  rw [crate_eq] at hp value ⊢
  exact (credible_coin _ hp adm value).symm

lemma exists_paint_full (hp : (crate q x z A site σ U).Healthy)
    (room : (crate q x z A site σ U).Room a) :
    ∃ E, (crate q x z A site σ U).Full a (paint q x z A σ E) := by
  rw [crate_eq] at hp room ⊢
  exact Shipment.exists_sp_full _ hp room

abbrev drawn (q : Gears) (x : ∀ i, Shed l y R (ρ i)) (z : I → Badge → ℕ)
    (A : Badges) (site : ∀ i, Spots (M := M) (x i))
    (H : I → ℝ) (a : M → ℝ) (r : ℝ)
    (P : ∀ i, Dust (x i) (A.withZoom (z i)) (H i) → Prop) :
    dust q x z A H :=
  fun i => choose q (x i) _ (site i) a r (P i)

lemma success (hp : (crate q x z A site σ U).Healthy)
    (adm : Admits U (Shipment.depth g) a)
    (value : (crate q x z A site σ U).value a = r)
    {f} (on : Terrain.On U f A z) (ne : A.Nonempty)
    (P : ∀ i, Dust (x i) (A.withZoom (z i)) ((g i).c.W) → Prop)
    (wit : ∃ E, (∀ᶠ i in U.f, P i (E i)) ∧
      (crate q x z A site σ U).Full a (paint q x z A σ E)) :
    Holds q x z A site U _ a r (drawn q x z A site _ a r P) := by
  obtain ⟨_, pe, fe⟩ := wit
  exact chosen_credible q x z A site on ne ((full_iff hp adm value _).mp fe) pe

end Drawer

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten
