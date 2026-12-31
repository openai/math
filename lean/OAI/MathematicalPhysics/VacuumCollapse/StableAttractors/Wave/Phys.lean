module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyLinearDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobPeriodicPhys

/-!
# Wave states and physical fields

At level `s` the complex Sobolev scale `Y` of wave states has continuous projections to:

* displacement and velocity spectra, the latter at level `s-1`;
* above threshold, for finitely many components, the pair of real physical-space fields.

Here we bundle these and the reverse maps for use in calculus. In the second case,
the composite on states is projection onto real states (`State.realState_phys`),
not the identity. The composite on fields is the identity (`YData.phys_realState`).

We also package the physical-space slots (where the wave symbol reads the fields
and their spatial derivatives) as a single bounded linear map on states, `Y.slots`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave

set_option autoImplicit false

open Torus
open scoped Accelerate FastAdditive

/-- Spatial Sobolev scale for sequences with the given components (e.g.,
Fourier coefficients of an acceleration). -/
abbrev Acc (ι : Type) [Countable ι] := (tor 3).pi ι

variable {ι : Type}

/-- State → physical fields: real part after synthesis. Intended when the
Fourier series are summable, e.g. at state level `s > 2.5`. -/
def State.phys (y : State ι) : YData (ι → ℝ) :=
  (synrPi y.1, synrPi y.2)

namespace Y
open HScale

variable [Countable ι] {s : ℝ}

theorem bdFst {x : State ι} {r : ℝ} (h : (Y ι).Bd s x r) :
    (Acc ι).Bd s x.1 r :=
  Bd.fst h

theorem bdSnd {x : State ι} {r : ℝ} (h : (Y ι).Bd s x r) :
    (Acc ι).Bd (s-1) x.2 r :=
  (shift_bd (c := -1)).mp (Bd.snd h)

theorem bdPair {x y : ι → D 3} {p q : ℝ}
    (hx : (Acc ι).Bd s x p) (hy : (Acc ι).Bd (s-1) y q) :
    (Y ι).Bd s (x, y) (p+q) :=
  hx.prod ((shift_bd (c := -1)).mpr hy)

theorem has_pair {x : State ι} :
    (Y ι).Has s x ↔ (Acc ι).Has s x.1 ∧ (Acc ι).Has (s-1) x.2 :=
  ⟨fun h => ⟨(bdFst h.bd).has, (bdSnd h.bd).has⟩, fun h => (bdPair h.1.bd h.2.bd).has⟩

/-- Displacement spectrum. -/
def fst : (Y ι).Space s →L[ℂ] (Acc ι).Space s :=
  LinearMap.mkContinuous {
    toFun x := ⟨_, (has_pair.mp x.property).1⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
  } 1 (fun x => by rw [one_mul]; exact (bdFst x.property.bd).norm_le)

/-- Velocity spectrum. -/
def snd : (Y ι).Space s →L[ℂ] (Acc ι).Space (s-1) :=
  LinearMap.mkContinuous {
    toFun x := ⟨_, (has_pair.mp x.property).2⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
  } 1 (fun x => by rw [one_mul]; exact (bdSnd x.property.bd).norm_le)

/-- Package displacement and velocity spectra. -/
def pair {t : ℝ} (ht : s - 1 ≤ t) :
    (Acc ι).Space s × (Acc ι).Space t →L[ℂ] (Y ι).Space s :=
  LinearMap.mkContinuous {
    toFun x := ⟨(x.1.val, x.2.val), has_pair.mpr ⟨x.1.property, x.2.property.lower ht⟩⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
  } 2 (fun x => by
    rw [two_mul]
    exact (bdPair x.1.property.bd (x.2.property.bd.lower ht)).norm_le.trans
      (add_le_add (norm_fst_le x) (norm_snd_le x)))

/-- Injection as velocity. -/
def inVel {t : ℝ} (ht : s - 1 ≤ t) :
    (Acc ι).Space t →L[ℂ] (Y ι).Space s :=
  pair ht ∘L .inr _ _ _

@[simp] theorem val_fst (x : (Y ι).Space s) : (fst x).val = x.val.1 := rfl
@[simp] theorem val_snd (x : (Y ι).Space s) : (snd x).val = x.val.2 := rfl
@[simp] theorem val_pair {t : ℝ} (ht : s - 1 ≤ t)
    (x : (Acc ι).Space s × (Acc ι).Space t) :
    (pair ht x).val = (x.1.val, x.2.val) := rfl
@[simp] theorem val_inVel {t : ℝ} (ht : s - 1 ≤ t) (x : (Acc ι).Space t) :
    (inVel ht x).val = (0, x.val) := rfl

end Y

variable [Fintype ι] {s : ℝ}

theorem Y.above_wave (hs : 2.5 < s) :
    ((3 : ℕ) : ℝ)/2 < s ∧ ((3 : ℕ) : ℝ)/2 < s-1 := by
  have h : ((3 : ℕ) : ℝ)/2 < s-1 := lt_sub_iff_add_lt.mpr (lt_of_le_of_lt (by norm_num) hs)
  exact ⟨h.trans (sub_lt_self _ zero_lt_one), h⟩

/-- `YData.realState`, bundled. -/
def Y.ofPhys :
    Fld 3 s (ι → ℝ) × Fld 3 (s-1) (ι → ℝ) →L[ℝ] (Y ι).Space s :=
  (Y.pair le_rfl).restrictScalars ℝ ∘L fcrPiCLM.prodMap fcrPiCLM

/-- `State.phys`, bundled. -/
def Y.toPhys (hs : 2.5 < s) :
    (Y ι).Space s →L[ℝ] Fld 3 s (ι → ℝ) × Fld 3 (s-1) (ι → ℝ) :=
  (synrPiCLM (Y.above_wave hs).1 ∘L Y.fst.restrictScalars ℝ).prod
    (synrPiCLM (Y.above_wave hs).2 ∘L Y.snd.restrictScalars ℝ)

@[simp] theorem Y.val_ofPhys (p : Fld 3 s (ι → ℝ) × Fld 3 (s-1) (ι → ℝ)) :
    (ofPhys p).val = YData.realState (p.1.val, p.2.val) := rfl
@[simp] theorem Y.val_toPhys_fst (hs : 2.5 < s) (x : (Y ι).Space s) :
    (toPhys hs x).1.val = x.val.phys.1 := rfl
@[simp] theorem Y.val_toPhys_snd (hs : 2.5 < s) (x : (Y ι).Space s) :
    (toPhys hs x).2.val = x.val.phys.2 := rfl

theorem State.phys_has {y : State ι} (hy : (Y ι).Has s y) (hs : 2.5 < s) :
    Has s y.phys.1 ∧ Has (s-1) y.phys.2 :=
  ⟨(Y.toPhys hs ⟨y, hy⟩).1.has, (Y.toPhys hs ⟨y, hy⟩).2.has⟩

theorem State.realState_phys {y : State ι} (hy : (Y ι).Has s y) (hs : 2.5 < s) :
    y.phys.realState = (Y ι).re y :=
  Prod.ext
    ((Y.has_pair.mp hy).1.fcrPi_synrPi (Y.above_wave hs).1)
    ((Y.has_pair.mp hy).2.fcrPi_synrPi (Y.above_wave hs).2)

theorem YData.has_realState {p : YData (ι → ℝ)} (h₁ : Has s p.1) (h₂ : Has (s-1) p.2) :
    (Y ι).Has s p.realState :=
  (Y.ofPhys (⟨_, h₁⟩, ⟨_, h₂⟩)).property

theorem YData.phys_realState {p : YData (ι → ℝ)}
    (h₁ : Has s p.1) (h₂ : Has (s-1) p.2) (hs : 2.5 < s) :
    p.realState.phys = p :=
  Prod.ext (h₁.synrPi_fcrPi (Y.above_wave hs).1)
    (h₂.synrPi_fcrPi (Y.above_wave hs).2)

theorem YData.bar_realState (p : YData (ι → ℝ)) :
    (Y ι).bar p.realState = p.realState :=
  Prod.ext (bar_fcrPi p.1) (bar_fcrPi p.2)

namespace Y

/-- Preparing to fill slots: read `f` (displacement), components of its formal
space-time gradient (including `g`, velocity), or spatial derivatives of that gradient. -/
def slotPart (hs : 3.5 < s) {t : ℝ} (ht : t ≤ s-2)
    (k : Option (Fin 4) ⊕ Fin 3 × Fin 4) :
    (Y ι).Space s →L[ℝ] Fld 3 t (ι → ℝ) :=
  have step (r : ℝ) : r-1 ≤ r := sub_le_self _ zero_le_one
  have hs' : 2.5 < s := lt_trans (by norm_num) hs
  let U := toPhys (ι := ι) hs'
  let f := ContinuousLinearMap.fst _ _ _ ∘L U
  let g := ContinuousLinearMap.snd _ _ _ ∘L U
  have ok' : ((3 : ℕ) : ℝ)/2+1 < s-1 := lt_sub_iff_add_lt.mpr (lt_of_le_of_lt (by norm_num) hs)
  have ok := ok'.trans_le (step s)
  let grad (i : Fin 4) := Fin.cases g (fun j => Fld.partialOp ok le_rfl j ∘L f) i
  have ht' : t ≤ s-1-1 := by simpa only [sub_sub, one_add_one_eq_two] using ht
  have ht'' := ht'.trans (step _)
  match k with
  | .inl none => Fld.lower (ht''.trans (step _)) ∘L f
  | .inl (some j) => Fld.lower ht'' ∘L grad j
  | .inr (i, j) => Fld.partialOp ok' ht' i ∘L grad j

/-- Slots as a single field. Loses two levels of regularity in space. -/
def slots (hs : 3.5 < s) {t : ℝ} (ht : t ≤ s-2) :
    (Y ι).Space s →L[ℝ] Fld 3 t (Slot ι → ℝ) :=
  let S := fun k : Slot ι => Fld.map (.proj k.2) ∘L slotPart hs ht k.1
  Fld.recast (Fld.pi ∘L .pi S) (fun u => u.val.phys.slots) (by
    intro u x
    funext ⟨k, i⟩
    change ((slotPart hs ht k) u) x i = _
    rcases k with (_ | j) | ⟨_, j⟩
    · rfl
    · cases j using Fin.cases <;> rfl
    · cases j using Fin.cases <;> rfl)

@[simp] theorem val_slots (hs : 3.5 < s) {t : ℝ} (ht : t ≤ s-2)
    (u : (Y ι).Space s) :
    (slots hs ht u).val = u.val.phys.slots := rfl

end Y

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave
