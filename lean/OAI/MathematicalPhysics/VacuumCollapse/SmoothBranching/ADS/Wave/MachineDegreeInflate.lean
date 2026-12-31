module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineFitTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineDegreeCore

/-!
# Inflation and packet subspaces

Reflecting proof, ADS.

To use divided coordinates at a given aperture, the canopy has to
be trimmed so that it fits there: drop the satellite if it does not.
Use actual satellites (nonzero inflation) only where not dropped.
The width condition on the divided data then ensures the inflated
packets are in the requisite tubes.

Our cuts are *external* conditions on sites; done only in geometry,
not on jointly lifted amplitude arrays.

Here also: action compatibility of inflation; setting up inflation
of wave states.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Request] [Design] [Block] [Loom]

/-! ## Trimming -/

open Classical in
/-- Suppress the satellite if necessary to fit the tier. -/
def Canopy.trim (C : Canopy) (p : ℝ) : Canopy :=
  if C.Fits p then C else C.drop

def Tray.trim (plate : Tray) (p : ℝ) : Tray :=
  fun i => (plate i).trim p

/-- Activation support condition. Used both for occupation and amplitude. -/
def Tray.Stays (plate : Tray) (p : ℝ) (z : Dose) : Prop :=
  ∀ i, z i ≠ 0 → (plate i).Fits p

namespace Canopy
variable {C : Canopy} {b e : Bool} {p q : ℝ}

theorem trim_of_fits (h : C.Fits p) : C.trim p = C :=
  ite_eq_left h

theorem trim_of_not (h : ¬ C.Fits p) : C.trim p = C.drop :=
  ite_eq_right h

theorem drop_of_inactive (h : C.flag 0 = 0) : C.drop = C := by
  rw [drop, ← h, Function.update_eq_self]

theorem trim_of_inactive (h : C.flag 0 = 0) (p : ℝ) : C.trim p = C := by
  rw [trim, drop_of_inactive h, ite_self]

theorem trim_fits (h : C.drop.Fits p) : (C.trim p).Fits p := by
  rw [trim]
  split
  · assumption
  · exact h

theorem trim_rotate (r : KS3) (C : Canopy) (p : ℝ) :
    (C.rotate r).trim p = (C.trim p).rotate r := by
  by_cases h : C.Fits p
  · rw [trim_of_fits (h.rotate _), trim_of_fits h]
  · rw [trim_of_not ((rotate_fits r).not.mpr h), trim_of_not h]; rfl

theorem Basic.trim (h : C.Basic b) (p : ℝ) : (C.trim p).Basic b := by
  rw [Canopy.trim]
  split
  · exact h
  · exact h.drop

theorem Generic.trim (h : C.Generic) (p : ℝ) : (C.trim p).Generic := by
  rw [Canopy.trim]
  split
  · exact h
  · exact h.drop

theorem Valid.trim (h : C.Valid b q) (hf : C.drop.Fits p) : (C.trim p).Valid b p :=
  ⟨h.basic.trim p, trim_fits hf, fun hp => (h.generic hp).trim p⟩

theorem Buffered.trim (h : C.Buffered e p) : (C.trim p).Ready e p :=
  let ⟨_, hb, he⟩ := h.base
  ⟨h.tier, ⟨_, hb.trim p, he⟩, trim_fits h.low⟩

end Canopy

namespace Tray
variable {plate : Tray} {p q : ℝ} {z z' : Dose}

theorem trim_of_fits (h : ∀ i, (plate i).Fits p) : plate.trim p = plate :=
  funext fun i => Canopy.trim_of_fits (h i)

theorem trim_rotate (r : KS3) (plate : Tray) (p : ℝ) :
    (plate.rotate r).trim p = (plate.trim p).rotate r :=
  funext fun i => Canopy.trim_rotate r (plate i) p

theorem stays_of_fits (h : ∀ i, (plate i).Fits p) (z : Dose) : plate.Stays p z :=
  fun i _ => h i

theorem Stays.mono (h : plate.Stays p z) (hq : p ≤ q) : plate.Stays q z :=
  fun i hi => (h i hi).mono hq

theorem Stays.rotate (h : plate.Stays p z) (r : KS3) : (plate.rotate r).Stays p z :=
  fun i hi => (h i hi).rotate r

@[simp] theorem stays_sq : plate.Stays p (z^2) ↔ plate.Stays p z := by
  simp only [Stays, Pi.pow_apply, ne_eq, sq_eq_zero_iff]

theorem stays_iff :
    plate.Stays p z ↔ ∀ i, ¬(plate i).Fits p → z i = 0 :=
  forall_congr' fun _ => not_imp_comm

theorem Stays.subset (h : plate.Stays p z) (he : ∀ i, z i = 0 → z' i = 0) :
    plate.Stays p z' :=
  fun i hi => h i (mt (he i) hi)

theorem Stays.root (h : plate.Stays p z) : plate.Stays p (Degree.root z) :=
  h.subset (fun i hi => by rw [Degree.root, hi, K.sqrt_zero])

end Tray

theorem Grid.Valid.trim {g : Grid} {plate : Tray} {p q : ℝ}
    (h : g.Valid plate q) (hf : ∀ i, g.u i ≠ 0 → (plate i).drop.Fits p) :
    g.Valid (plate.trim p) p := fun i hi => (h i hi).trim (hf i hi)

/-! ## Membership and actions on sheaves -/

namespace Sheaf
variable {C : Canopy} {ext : Bool} {p : ℝ} {x : Sheaf} {z : K}

theorem inflate_smulC (z : K) (x : Sheaf) (a : KC) :
    inflate z (a • x) = a • x.inflate z :=
  funext fun w => smul_comm (z ^ satDeg w) a (x w)

theorem inflate_at_zero (x : Sheaf) : x.inflate 0 = x.unsat :=
  unsat_eq.symm

theorem inflate_eq_self (hx : ∀ w, x w ≠ 0 → w 0 = 0) (z : K) :
    x.inflate z = x := by
  funext w
  by_cases hw : x w = 0
  · rw [inflate_apply, hw, smul_zero]
  exact inflate_neutral _ _ (hx w hw)

theorem Fits.inflate_inactive (h : Fits C ext p x) (hn : C.flag 0 = 0) (z : K) :
    x.inflate z = x :=
  inflate_eq_self (fun _ hw => by_contra fun hw' => ((h.shot hw).1.uses hw').2.1 hn) z

theorem AlgebraLaws.inflate {P : Sheaf → Prop} (h : AlgebraLaws P) (hx : P x) (z : K) :
    P (x.inflate z) :=
  h.scale hx (liftsOn_pow_satDeg.comp (.pair (.const z) .id) (fun _ h => h))

theorem act_inflate (r : KS3) (φ : Word) (z : K) (x : Sheaf) :
    act r φ (x.inflate z) = inflate z (act r φ x) :=
  funext fun w => congrFun (act_smul r φ x (z ^ satDeg w)) w

theorem rPhase_inflate (φ : Word) (z : K) (x : Sheaf) :
    rPhase φ (x.inflate z) = inflate z (rPhase φ x) :=
  funext fun w => congrFun (rPhase_smul φ x (z ^ satDeg w)) w

variable [FitTheory]

theorem Plain.inflate (h : Plain x) (z : K) : Plain (x.inflate z) :=
  plainAlgebra.inflate h z

theorem Tight.inflate (h : Tight C ext p x) (z : K) : Tight C ext p (x.inflate z) :=
  tightAlgebra.inflate h z

theorem Fits.inflate (h : Fits C ext p x) (z : K) : Fits C ext p (x.inflate z) :=
  fitsAlgebra.inflate h z

theorem Fits.inflate_trim (h : Fits C ext p x) (hz : z ≠ 0 → C.Fits p) :
    Tight (C.trim p) ext p (x.inflate z) := by
  rw [Canopy.trim]
  split
  · next hf => exact (h.tight hf).inflate z
  · next hf =>
    rw [show z = 0 from by_contra fun hn => hf (hz hn), inflate_at_zero]
    exact h.unsat

theorem Tight.untrim (h : Tight (C.trim p) ext p x) : Tight C ext p x := by
  rw [Canopy.trim] at h
  split at h
  · exact h
  · exact h.undrop

theorem Fits.inflate_tight (h : Fits C ext p x) (hz : z ≠ 0 → C.Fits p) :
    Tight C ext p (x.inflate z) :=
  (h.inflate_trim hz).untrim

theorem Plain.rTime_inflate (h : Plain x) (u z : K) :
    rTime u (x.inflate z) = Sheaf.inflate z (rTime u x) :=
  funext fun w => congrFun ((linear_rTime u).smul h (z ^ satDeg w)) w

theorem Plain.rTurn_inflate (h : Plain x) (a : Fin 3 → K) (z : K) :
    rTurn a (x.inflate z) = Sheaf.inflate z (rTurn a x) :=
  funext fun w => congrFun ((linear_rTurn a).smul h (z ^ satDeg w)) w

end Sheaf

/-! ## Whole-bank versions -/

namespace Bank
variable {g : Grid} {plate : Tray} {ext : Bool} {p : ℝ} {x : Bank} {z : Dose}

theorem AlgebraLaws.inflate {P : Bank → Prop} (h : AlgebraLaws P) (hx : P x) (hz : Lifts z) :
    P (x.inflate z) :=
  h.scale hx (a := fun t => z t.1 ^ satDeg t.2) (liftsOn_pow_satDeg.comp
    (.pair (LiftsOn.comp hz (.fst .id) (fun _ _ => Set.mem_univ _)) (.snd .id))
    (fun _ h => h))

theorem act_inflate (r : KS3) (φ : Phase) (z : Dose) (x : Bank) :
    act r φ (x.inflate z) = inflate z (act r φ x) :=
  funext fun _ => Sheaf.act_inflate ..

theorem rPhase_inflate (φ : Phase) (z : Dose) (x : Bank) :
    rPhase φ (x.inflate z) = inflate z (rPhase φ x) :=
  funext fun _ => Sheaf.rPhase_inflate ..

theorem divU_inflate (g : Grid) (z : Dose) (x : Bank) :
    g.divU (x.inflate z) = inflate z (g.divU x) :=
  funext fun _ => (Sheaf.inflate_smul ..).symm

/-- Inflation with a fixed array as an observation, e.g. commuting with
arc derivatives on solid subspaces. -/
def eyeInflate (hz : Price 0 z) : Eye Bank Bank where
  view := inflate z
  add := inflate_add z
  smul _ _ := inflate_smul ..
  price := price_inflate hz
  arc := arc_inflate (.const z)

variable [FitTheory]

theorem Plain.inflate (h : Plain x) (hz : Lifts z) : Plain (x.inflate z) :=
  plainAlgebra.inflate h hz

theorem Tight.inflate (h : Tight plate ext p x) (hz : Lifts z) :
    Tight plate ext p (x.inflate z) :=
  tightAlgebra.inflate h hz

theorem Fits.inflate (h : Fits plate ext p x) (hz : Lifts z) :
    Fits plate ext p (x.inflate z) :=
  fitsAlgebra.inflate h hz

theorem MatchGrid.inflate (h : MatchGrid g plate ext p x) (hz : Lifts z) :
    MatchGrid g plate ext p (x.inflate z) :=
  h.algebra.inflate h hz

theorem Fits.inflate_trim (h : Fits plate ext p x) (hz : Lifts z)
    (hs : plate.Stays p z) :
    Tight (plate.trim p) ext p (x.inflate z) :=
  ⟨fun i => (h.site i).inflate_trim (hs i), (h.inflate hz).lifts⟩

theorem Tight.untrim (h : Tight (plate.trim p) ext p x) :
    Tight plate ext p x :=
  ⟨fun i => (h.site i).untrim, h.lifts⟩

theorem Fits.inflate_tight (h : Fits plate ext p x) (hz : Lifts z)
    (hs : plate.Stays p z) :
    Tight plate ext p (x.inflate z) :=
  (h.inflate_trim hz hs).untrim

theorem Plain.rTime_inflate (h : Plain x) (g : Grid) (z : Dose) :
    rTime g (x.inflate z) = Bank.inflate z (rTime g x) := by
  funext i
  rw [inflate_apply, rTime, inflate_apply, (h.site i).rTime_inflate, ← Sheaf.inflate_smul]
  rfl

theorem Plain.rTurn_inflate (h : Plain x) (a : Fin 3 → K) (z : Dose) :
    rTurn a (x.inflate z) = Bank.inflate z (rTurn a x) :=
  funext fun i => (h.site i).rTurn_inflate ..

end Bank

/-! ## Inflation of wave states -/

namespace Boat

/-- Change only the packets. -/
def inflate (v : Boat) (z : Dose) : Boat := { v with x := v.x.inflate z }

theorem inflate_mul (v : Boat) (z t : Dose) :
    v.inflate (z*t) = (v.inflate t).inflate z := by
  simp only [inflate, Bank.inflate_mul]

theorem inflate_one (v : Boat) : v.inflate 1 = v := by
  rw [inflate, Bank.inflate_one]

variable {z : Dose} {v v' : Boat} {p : ℝ}

theorem Cabin.inflate (h : v.Cabin) (hz : Price 0 z) : (v.inflate z).Cabin :=
  ⟨h.1, Bank.price_inflate hz h.2.1, h.2.2⟩

theorem Near.inflate (h : v.Near v' p) (hz : Price 0 z) :
    (v.inflate z).Near (v'.inflate z) p :=
  ⟨h.q, h.u, h.speed, by
    simp only [Boat.inflate, ← Bank.inflate_sub]
    exact Bank.price_inflate hz h.x⟩

theorem Joint.inflate {X R : Type} [Reps X R] {V : X → Boat} {U : Set X} {z : X → Dose}
    (h : Joint V U)
    (hz : LiftsOn (fun t : X × Site => z t.1 t.2) {t | t.1 ∈ U}) :
    Joint (fun t => (V t).inflate (z t)) U :=
  ⟨h.grid, h.speed, h.x.inflate hz⟩

theorem Move.inflate {V : K → Boat} {z : K → Dose} (h : Move V) (hz : Arc z) :
    Move (fun t => (V t).inflate (z t)) :=
  ⟨h.grid, h.speed, Bank.arc_inflate hz h.x⟩

theorem kg_inflate [FitTheory] (h : Bank.Plain v.x) (z : Dose) :
    (v.inflate z).kg = Bank.inflate z v.kg := by
  funext i
  rw [Bank.inflate_apply, kg_site, kg_site]
  simp only [inflate, Bank.inflate_apply, (h.site i).rTime_inflate,
    (h.site i).rTurn_inflate, Sheaf.rPhase_inflate, Sheaf.inflate_smulC,
    Sheaf.inflate_add, Sheaf.inflate_sub, Sheaf.inflate_smul]

end Boat

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
