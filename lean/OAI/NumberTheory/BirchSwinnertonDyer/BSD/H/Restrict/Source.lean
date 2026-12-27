module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Specialist
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Silver
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Criterion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Slot.Build
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Slot.Local
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Caption
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Slot.Displays
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Fiber

/-!
# The criterion in the model worlds

Obtain pairs of bodies at each level in the universal model
and check all hypotheses. Assemble the specialized primary package.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict

open P2 Count Primary SharedCat _root_.CategoryTheory CategoryTheory
open Slot Model

variable {F : Level} {σ : Scale}

lemma part {s : Sector} (hs : s.Here F) {v} (hv : v ∈ s.district F) :
    InPart v s := by
  rw [Sector.mem_district] at hv
  cases s with
  | whole p =>
    rw [Sector.pole,Pole.down_atBase] at hv
    split at hv
    · rename_i e
      exact v.below_rat.symm.trans (Place.finite.inj e)
    · contradiction
  | single E w =>
    have h : (Sector.single E w).Here E := le_rfl
    rw [h.atLevel.down_of_le hs, Sector.pole, Pole.down_place] at hv
    split at hv
    · exact ⟨hs,by assumption⟩
    · contradiction

section
open H2

variable {G : Rig} {U : Anchored (places F) G σ}
  {Q : Bouquet U} (R : Realm Q (CC σ))
  (X : CountCat σ)

lemma reduce (x : R.atlas.Emit X) (v : FPlace F) {d} (hd : 0 ≤ d) :
    (R.body X).red v d x =
      R.patch v hd (R.atlas.red v d x.ofDual) :=
  (R.link.loc_reduce v hd x).symm

lemma checked :
    Body.Checked (F := F) (R.body X) (tests (F := F) R.atlas X) where
  cost h := by
    erw [← Cost.enn_le_ofReal h.1, ← R.link.ht]
    exact h.2
  span hs _ _ _ h v hv d hd := by
    erw [reduce R X _ v hd,reduce R X _ v hd,reduce R X _ v hd,
      ← Realm.patch_sup, Realm.patch_le]
    exact h v (part hs hv) d hd
  le hs _ hd _ _ h v hv := by
    erw [reduce R X _ v hd.le, reduce R X _ v hd.le, Realm.patch_le]
    exact h v (part hs hv) _ hd.le le_rfl

end

/-! ## Assembly -/

noncomputable abbrev jump (F : Level) (v : FPlace F) := logPeriod v.p

structure Setup (c : Coords σ) (F : Level)
    (r : Option Level → ℝ) (k : ℕ) (W : ℝ) where
  w : World σ F
  p : Body (Subobject (w.tape c W))ᵒᵈ (shares F)
  checked : p.Checked (w.loc c W)
  good : w.Good
  displays : w.Displays r k (p.effects (jump F))
  tests : w.Local r c
  Y : Type
  [lattice : CompleteLattice Y]
  [metric : MetricSpace Y]
  [length : LengthLattice Y]
  [complete : CompleteSpace Y]
  b : Body Y (shares F)
  twin : Twin p b
  acceptable : b.Acceptable

attribute [instance] Setup.lattice Setup.metric Setup.length Setup.complete

lemma setups :
    ∃ r : Option Level → ℝ, 0 ≤ r ∧ ∃ k : ℕ,
    ∀ (F : Level) {σ : Scale} (c : Coords σ), cap F c = 1 →
    ∀ W : ℝ, 0 < W → Nonempty (Setup c F r k W) := by
  obtain ⟨t,hu⟩ := universal
  obtain ⟨k,hk⟩ := displays t
  refine ⟨t.r,fun i => (t.r_pos i).le,k,?_⟩
  intro F σ c hc W hW
  obtain ⟨o,warm,mark,model⟩ := hu F
  obtain ⟨G,U,onSys,Q,d,R,L,hL⟩ := model σ
  obtain ⟨S⟩ := hL.fleet
  let X := wire F c W
  let A := ((CC σ).obj X).label
  exact ⟨{
    w := S.world
    p := R.body X
    checked := checked R X
    good := S.good
    displays := hk S hc hW _ (R.link.panel (X := X) (jump F))
    tests := S.local c hc
    Y := H2.Inds (U.gen.pt (U.F.obj A))
    b := U.ambient (U.F.obj A)
    twin := R.twin X (d A)
    acceptable := acceptable_ambient Q warm onSys (mark _ onSys) d A
  }⟩

public theorem package : specialist.Package := by
  obtain ⟨r,hr,k,hk⟩ := setups
  refine ⟨r,hr, fun W hW => ⟨k,?_⟩⟩
  intro σ F c _ hf hc
  let s (n) := Classical.choice (hk (F n) (c n) (hc n) W (Nat.cast_pos.mpr hW))
  exact ⟨fun n => (s n).w,fun n => (s n).p.effects (jump (F n)),
    fun n => ⟨(s n).good,(s n).displays,(s n).tests⟩,
    criterion_primal (fun n => (s n).twin) (fun n => (s n).checked)
      (fun n => (s n).acceptable) hf (fun n => jump (F n)) W⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict
