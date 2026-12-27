module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Residue
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CountCat.Rule
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Proof.Residue

/-!
# Local slot literal lists
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

namespace Count

theorem residue_equiv (F : Level) (v : FPlace F) (m : ℕ) :
    Nonempty (residue F v m ≃+ (Fin v.localDegree → ZMod ((v.p : ℕ) ^ m))) := by
  exact Proof.residue_equiv F v m

def finitePacket (σ : Scale) (F : Level) (v : FPlace F) (d : ℝ) : Packet σ where
  word n := residue F v (tailLog F v (σ.k n) d)
  idx := Fin v.localDegree
  radix n := (v.p : ℕ) ^ tailLog F v (σ.k n) d
  radix_pos _ := pow_pos v.p.property.pos _
  equiv _ := residue_equiv ..
  width := d⁺
  width_nonneg := posPart_nonneg _
  limit := limit_tailLog ..

def slotPacket (σ : Scale) (F : Level) (v : Place F) (d : ℝ) : Packet σ :=
  match v with
  | .finite v => finitePacket σ F v d
  | .infinite v => digitPacket σ (Fin v.localDegree) d

/-- Local slot with ceiling h, duration d (nonpositive duration gives a zero object).
Only its realization depends on h; the object itself has standard underlying groups
at this duration. -/
def slot {σ : Scale} (c : Coords σ) (F : Level) (v : Place F) (_h d : ℝ) : CountCat σ :=
  (slotPacket σ F v d).tape c

variable {σ : Scale} (c : Coords σ) (F : Level)

theorem weight_slot (v : Place F) (h d : ℝ) :
    (slot c F v h d).weight = ENNReal.ofReal (c.volume * v.localDegree * d⁺) := by
  rw [slot, Packet.weight_tape]
  cases v with
  | finite v => conv_rhs => rw [Place.localDegree, ← Fintype.card_fin v.localDegree]
                rfl
  | infinite v => conv_rhs => rw [Place.localDegree, ← Fintype.card_fin v.localDegree]
                  rfl

/-- Digit decoder for archimedean slots, also zero at negative durations. -/
def archLift (v : IPlace F) (h d : ℝ) (σ : Scale) (n : ℕ)
    (z : Fin v.localDegree → Digit (σ.k n) d) : v.Completion :=
  (Module.finBasis ℝ v.Completion).equivFun.symm
    (fun i => ((z i).val : ℝ) * σ.rad n (h - d))

def slotLift (v : Place F) (h d : ℝ) (n : ℕ) :
    slot c F v h d n → c n → v.Completion :=
  match v with
  | .finite v => fun z j =>
    let a : residue F v (tailLog F v (σ.k n) d) := z j
    rho F v (σ.k n) h * (a.out : v.Completion)
  | .infinite v => fun z j => archLift F v h d σ n (z j)

/-- Precision error plus negligible-range error. -/
def Near (σ : Scale) {I A : ℕ → Type} {K : Type} [SeminormedAddCommGroup K]
    (r : ℝ) (x : Lists I A K) : Prop :=
  ∃ y, LocalBB σ r y ∧ cost σ (x-y) = 0

variable (v : Place F) (h d : ℝ) (I : Index)

def slotDecode (z : ∀ n, I n → slot c F v h d n) : Lists I c v.Completion :=
  fun n i => slotLift c F v h d n (z n i)

open Classical in
/-- Read a locally bounded list as a slot test. -/
def slotRead (x : Lists I c v.Completion) : (slot c F v h d).Test I :=
  if g : ∃ z, Near σ (h-d) (x - slotDecode c F v h d I z) then
    (slot c F v h d).test I g.choose
  else 0

structure SlotRealization : Prop where
  bound (z) : LocalBB σ h (slotDecode c F v h d I z)
  carry (z z') : Near σ (h-d) (slotDecode c F v h d I (z+z') -
    (slotDecode c F v h d I z + slotDecode c F v h d I z'))
  cover {x : Lists I c v.Completion} (hx : LocalBB σ h x) :
    ∃ z, Near σ (h-d) (x - slotDecode c F v h d I z)
  faithful (z) (hz : Near σ (h-d) (slotDecode c F v h d I z)) : cost σ z = 0


open CategoryTheory

/-- Local matrix action when respecting ceiling and precision. -/
def slotMap (c c' : Coords σ) (F : Level) (v : Place F) (h d h' d' : ℝ)
    (M : Mat c c' v.Completion) :
    slot c F v h d ⟶ slot c' F v h' d' :=
  CountCat.byRule fun I u u' =>
    ∃ x, LocalBB σ h x ∧ slotRead c F v h d I x = u ∧
      slotRead c' F v h' d' I (run M x) = u'

open Classical in
/-- Comparison when h ≤ h' and h−d ≤ h'−d'. -/
def slotComp (h' d' : ℝ) : slot c F v h d ⟶ slot c F v h' d' :=
  slotMap c c F v h d h' d' 1

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count
