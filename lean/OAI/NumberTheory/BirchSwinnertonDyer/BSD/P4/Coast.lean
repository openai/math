module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Panel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Soundings.Raft


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory Limits Category Subobject
open P2 P3.Paired Local

set_option maxHeartbeats 30000

variable {R : Realization}

namespace Shore

variable (X : Shore R) (p q : Nat.Primes)

/-- Union over cutoffs, with a specified lower bound on depth. -/
def coast (d : ℝ) : Subobject ((reefswell R p q).obj X) := ⨆ r, X.beach p q r d

/-- Union over cutoffs and depths. -/
def oceanic : Subobject ((reefswell R p q).obj X) := ⨆ d, X.coast p q d

/-- Open condition according to omission set. -/
def inlet (S : Finset Nat.Primes) : Subobject ((reefswell R p q).obj X) :=
  if q ∈ S then X.oceanic p q else X.coast p q 0

lemma beach_le_coast (r d : ℝ) : X.beach p q r d ≤ X.coast p q d :=
  le_iSup (fun u => X.beach p q u d) r

lemma coast_anti : Antitone (X.coast p q) :=
  fun _ _ h => iSup_mono fun _ => X.beach_anti p q _ h

lemma coast_le_oceanic (d : ℝ) : X.coast p q d ≤ X.oceanic p q :=
  le_iSup (X.coast p q) d

lemma coast_le_inlet (S : Finset Nat.Primes) : X.coast p q 0 ≤ X.inlet p q S := by
  unfold inlet
  split
  · exact X.coast_le_oceanic p q 0
  · exact le_rfl

lemma inlet_le_oceanic (S : Finset Nat.Primes) : X.inlet p q S ≤ X.oceanic p q := by
  unfold inlet
  split
  · exact le_rfl
  · exact X.coast_le_oceanic p q 0

namespace Hom

variable {X} {Y : Shore R}

lemma Allows.coast {f : X ⟶ Y} {d e : ℝ} (h : f.Allows q d e) :
    MapsTo ((reefswell R p q).map f) (X.coast p q d) (Y.coast p q e) := by
  apply MapsTo.iSup_left_iff.mpr
  intro r
  obtain ⟨_, hr⟩ := f.reaches r
  exact (hr.beach p q h).mono_right (Y.beach_le_coast p q _ _)

lemma mapsTo_oceanic (f : X ⟶ Y) :
    MapsTo ((reefswell R p q).map f) (X.oceanic p q) (Y.oceanic p q) := by
  apply MapsTo.iSup_left_iff.mpr
  intro d
  obtain ⟨_, h⟩ := f.low q d
  exact (h.coast p q).mono_right (Y.coast_le_oceanic p q _)

lemma mapsTo_inlet {S : Finset Nat.Primes} {f : X ⟶ Y}
    (h : q ∉ S → f.Allows q 0 0) :
    MapsTo ((reefswell R p q).map f) (X.inlet p q S) (Y.inlet p q S) := by
  unfold inlet
  split
  · exact mapsTo_oceanic p q f
  · rename_i hq
    exact (h hq).coast p q

end Hom
end Shore

namespace Soundings
open Shore Splice

variable (s : Soundings) (S : Finset Nat.Primes)
variable (X : Pair (Shore R) ℤ) (p q : Nat.Primes)

def shallows (i : ℤ) : Subobject ((basin X p q).R i) :=
  (X.R i).coast p q (s.depth S i q)

def dune (i : ℤ) : Subobject ((basin X p q).R i) :=
  (X.R i).inlet p q S

def trench (i : ℤ) : Subobject ((basin X p q).R i) :=
  (X.R i).oceanic p q

lemma edge_le_shallows : s.edge S X p q ≤ s.shallows S X p q :=
  fun i => (X.R i).beach_le_coast p q _ _

lemma shallows_le_dune : s.shallows S X p q ≤ dune S X p q :=
  fun i => (X.R i).coast_anti p q (s.depth_nonneg S i q) |>.trans
    ((X.R i).coast_le_inlet p q S)

lemma dune_le_trench : dune S X p q ≤ trench X p q :=
  fun i => (X.R i).inlet_le_oceanic p q S

lemma shallows_anti : Antitone (fun t => shallows t S X p q) := by
  intro s t h i
  apply (X.R i).coast_anti
  unfold Soundings.depth
  split
  · exact h q i
  · exact le_rfl

lemma stable_trench : Stable (basin X p q) (trench X p q) := by
  intro k i
  erw [Blocks.map_get]
  exact (X.blocks.get k i).mapsTo_oceanic p q

variable {s S X}

lemma Seas.stable_dune (h : Seas X S) :
    Stable (basin X p q) (dune S X p q) := by
  intro k i
  erw [Blocks.map_get]
  exact Hom.mapsTo_inlet p q ((h.get k i) q)

lemma Brisk.stable_shallows (h : s.Brisk X) (e : Seas X S) :
    Stable (basin X p q) (s.shallows S X p q) := by
  intro k i
  erw [Blocks.map_get]
  exact ((h.stream k i).depth (e.get k i) q).coast p q

variable {p q} (x : Raft X p)

include x in
lemma Raft.shallows_eq (ne : q ≠ p) :
    s.shallows S X p q = s.edge S X p q :=
  le_antisymm (fun i => iSup_le fun _ => (x.edge_off ne i _).le)
    (edge_le_shallows s S X p q)

variable {x} in
lemma Chart.shallows_eq_slot (h : s.Chart S x) (i : ℤ) :
    s.shallows S X p p i = ⨆ r, (x.slot.lane i).U r 0 := by
  show (X.R i).coast p p _ = ⨆ r, ((x.m i).slot _).U r 0
  rw [← h.l]
  simp_rw [Mobile.slot_base]
  rfl

lemma Raft.trench_eq_slot (i : ℤ) :
    trench X p p i = ⨆ t, ⨆ r, (x.slot.lane i).U r t := by
  show (X.R i).oceanic p p = ⨆ t, ⨆ r, ((x.m i).slot _).U r t
  simp_rw [Mobile.slot_U]
  refine le_antisymm (iSup_le fun d => ?_) (iSup_le fun t => (X.R i).coast_le_oceanic p p _)
  let t := (d - x.l i) / Real.log (p : ℕ)
  have lt : Splice.depth p (x.l i) t = d := by
    unfold Splice.depth t
    rw [div_mul_cancel₀ _ (Local.log_pos p).ne']
    ring
  apply le_iSup_of_le t
  rw [lt]
  exact le_rfl

variable {x} in
lemma Chart.shallows_total (h : s.Chart S x) (i : ℤ) :
    (basin X p p).totals (s.shallows S X p p) i = ⨆ r, (x.slot.term i).U r 0 := by
  rw [Pair.totals, Sums.total, h.shallows_eq_slot, h.shallows_eq_slot, BinSum.subobj_iSup]
  rfl

lemma Raft.trench_total (i : ℤ) :
    (basin X p p).totals (trench X p p) i = ⨆ t, ⨆ r, (x.slot.term i).U r t := by
  rw [Pair.totals, Sums.total, x.trench_eq_slot, x.trench_eq_slot]
  simp_rw [BinSum.subobj_iSup]
  rfl

variable (S X p q)

local notation "J" => Pair.totals (basin X p q) (dune S X p q) 1

/-- Enter the open condition from cutoff zero, new lane. -/
def launch : (X.R 1).floe p 0 0 ⟶ (J : R.sat.RAb) :=
  (J).factorThru ((X.R 1).flarp p q 0 0 ≫ biprod.inr) (by
    have h : imageSubobject ((X.R 1).flarp p q 0 0) ≤ dune S X p q 1 := by
      refine le_trans ?_ (((X.R 1).beach_le_coast p q 0 0).trans ((X.R 1).coast_le_inlet p q S))
      rw [image_le_iff]
      simpa using (X.R 1).flare_depth p q 0 0
    rw [← image_le_iff, image_comp]
    exact (push_mono _ h).trans ((std (basin X p q).R 1).mapsTo_inr _ _))

@[reassoc]
lemma launch_arrow :
    launch S X p q ≫ (J).arrow = (X.R 1).flarp p q 0 0 ≫ biprod.inr :=
  factorThru_arrow ..

end Soundings
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
