module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Thread
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CapsuleExposure.Private
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CapsuleExposureLaw
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ResponseSwitchStatement
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CascadeTransport.CoordinateAndHistoryLemmas
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ChronologicalExpansion.Warrant
import OAI.Analysis.AsymptoticField.Entropy.Basic
import OAI.Analysis.AsymptoticField.SeparatedParameters.Separated


open OAI.Analysis.AsymptoticField.Entropy OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates
open scoped OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

/-!
## Replica arrays

We regularly need to exhibit an array of arrays (and velocities
thereof), indexed by the product of passengers with settings.
Also: how to generate the GS test array for a sheet-local cost.
-/

namespace StableCascade.ControllerOperation
open Analysis.AsymptoticField RegularStages CascadeTransport Set Function

variable [Scale] {X Y : Type} {X₀ Y₀ : RepresentativeSequence Type}
  [Model X X₀] [Model Y Y₀] {S : Set X}

namespace Almanac

variable {I J : RepresentativeSequence Type}

abbrev Index (I J : RepresentativeSequence Type) := fun i => I i × J i
abbrev row := Ultra.map (ι := Index I J) fun _ => Prod.fst
abbrev page := Ultra.map (ι := Index I J) fun _ => Prod.snd

section

omit [Scale]

lemma ni_row : NearlyInternal (row (I := I) (J := J)) := Ultra.ni_map _
lemma ni_page : NearlyInternal (page (I := I) (J := J)) := Ultra.ni_map _

lemma projections (a : Ultra I) (b : Ultra J) :
    row (Ultra.pair a b) = a ∧ page (Ultra.pair a b) = b :=
  ⟨represents_reprSeq a, represents_reprSeq b⟩

end

variable [∀ i, Fintype (I i)] [∀ i, Fintype (J i)] {E : RepresentativeSequence Type}
  [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

def fill (x : Ultra I → Dot (ColArray J E)) : Dot (ColArray (Index I J) E) :=
  tile fun p => dget (x (row p)) (page p)

def slice (y : Dot (ColArray (Index I J) E)) (a : Ultra I) : Dot (ColArray J E) :=
  tile fun b => dget y (Ultra.pair a b)

omit [Scale] [∀ i, Fintype (I i)] [∀ i, Fintype (J i)] in
private lemma pair {f : X → Ultra I} {g : X → Ultra J}
    (hf : NearlyInternalOn f S) (hg : NearlyInternalOn g S) :
    NearlyInternalOn (fun x => Ultra.pair (f x) (g x)) S :=
  Ultra.ni_pair.after (hf.prod hg)

variable [∀ i, Nonempty (J i)]

lemma ni_slice {y : X → Dot (ColArray (Index I J) E)} {a : X → Ultra I}
    (hy : NearlyInternalOn y S) (ha : NearlyInternalOn a S) :
    NearlyInternalOn (fun x => slice (y x) (a x)) S := by
  have m : MapsTo Prod.fst (S ×ˢ (univ : Set (Ultra J))) S := fun _ h => h.1
  have b := hy.comp NearlyInternalOn.id.fst m
  have n := pair (ha.comp NearlyInternalOn.id.fst m) NearlyInternalOn.id.snd
  exact niOn_tile (ni_dget b n)

lemma dget_slice (y : Dot (ColArray (Index I J) E)) (a : Ultra I) (b : Ultra J) :
    dget (slice y a) b = dget y (Ultra.pair a b) := by
  exact dget_tile (ni_dget (NearlyInternalOn.const _)
    (pair (NearlyInternalOn.const _) NearlyInternalOn.id)) b

variable [∀ i, Nonempty (I i)]

lemma dget_fill {x : Ultra I → Dot (ColArray J E)} (n : NearlyInternal x)
    (a : Ultra I) (b : Ultra J) :
    dget (fill x) (Ultra.pair a b) = dget (x a) b := by
  refine (dget_tile (ni_dget (n.after ni_row) ni_page) _).trans ?_
  rw [(projections a b).1, (projections a b).2]

lemma slice_fill {x : Ultra I → Dot (ColArray J E)} (n : NearlyInternal x) :
    slice (fill x) = x := by
  funext a
  have e (b) : dget (slice (fill x) a) b = dget (x a) b :=
    (dget_slice ..).trans (dget_fill n a b)
  exact Prod.ext
    (ColArray.ext fun b => congrArg Prod.fst (e b))
    (ColArray.ext fun b => congrArg Prod.snd (e b))

lemma ni_fill {f : X → Ultra I → Dot (ColArray J E)} (n : NearlyInternalOn (uncurry f) (S ×ˢ univ)) :
    NearlyInternalOn (fun x => fill (f x)) S := by
  have a : NearlyInternalOn (fun p : X × Ultra (Index I J) => row p.2) (S ×ˢ univ) :=
    ni_row.after NearlyInternalOn.id.snd
  have b : NearlyInternalOn (fun p : X × Ultra (Index I J) => page p.2) (S ×ˢ univ) :=
    ni_page.after NearlyInternalOn.id.snd
  have t := n.comp (NearlyInternalOn.id.fst.prod a) (fun _ h => ⟨h.1, mem_univ _⟩)
  exact niOn_tile (ni_dget t b)

end Almanac

/-! Assemble GS tests from amplified settings. -/

namespace Probe
open Almanac
open ResponseSwitch (app app_represents)

variable (B : ResponseInvariance.Bank)

abbrev Sheets := Ultra B.Sheet
abbrev Key := Ultra (Index B.Sheet B.Bits)
abbrev Counter := B.Settings → Sheets B → 𝓡

/-- Copy this string into every sheet. -/
def copy : Key B → B.Settings :=
  Ultra.map (fun _ p _ => p.2)

omit [Scale] in
lemma ni_copy : NearlyInternal (copy B) := Ultra.ni_map _

def test (m : Counter B) : B.Test :=
  ColArray.ofFn fun k => m (copy B k) (row k)

def Local (m : Counter B) : Prop :=
  ∀ (t t' : B.Settings) (s : Sheets B), app t s = app t' s → m t s = m t' s

lemma ni_test {m : X → Counter B}
    (n : NearlyInternalOn (fun p : X × B.Settings × Sheets B => m p.1 p.2.1 p.2.2) (S ×ˢ univ)) :
    NearlyInternalOn (fun x => test B (m x)) S := by
  apply ColArray.niOn_ofFn
  exact n.comp (f := fun p : X × Key B => (p.1, copy B p.2, row p.2))
    (NearlyInternalOn.id.fst.prod (((ni_copy B).prod ni_row).after NearlyInternalOn.id.snd))
    (fun _ h => ⟨h.1, mem_univ _⟩)

omit [Scale] in
lemma entry (t : B.Settings) (s : ∀ i, B.Sheet i) :
    let k := Ultra.mk fun i => (s i, reprSeq t i (s i))
    app t (Ultra.mk s) = app (copy B k) (Ultra.mk s) :=
  (app_represents (represents_reprSeq t) (Ultra.represents_mk s)).eq
    (app_represents (s₀ := fun i _ => reprSeq t i (s i))
      (Ultra.represents_mk _) (Ultra.represents_mk s))

lemma zero {m : Counter B} (n : NearlyInternal (uncurry m)) (h : Local B m) (t : B.Settings) :
    B.Pass t (test B m) ↔ ∀ s, m t s = 0 := by
  have get : cget (test B m) = (fun k => m (copy B k) (row k)) :=
    ColArray.cget_ofFn
      (n.after ((ni_copy B).prod ni_row))
  have e (s : ∀ i, B.Sheet i) :
      cget (test B m) (Ultra.mk fun i => (s i, reprSeq t i (s i))) = m t (Ultra.mk s) := by
    rw [get]
    exact (h _ _ _ (entry B t s)).symm
  exact ⟨fun a u => Ultra.inductionOn u fun s => (e s).symm.trans (a s),
    fun a s => (e s).trans (a _)⟩

end Probe

omit [Scale] in
lemma ni_section {Z : Type} {Z₀ : RepresentativeSequence Type} [Model Z Z₀]
    {f : X → Y → Z} (n : NearlyInternalOn (uncurry f) (S ×ˢ univ)) {x : X} (hx : x ∈ S) :
    NearlyInternal (f x) :=
  n.comp (f := fun y => (x, y))
    ((NearlyInternalOn.const x).prod NearlyInternalOn.id) (fun _ h => ⟨hx, h⟩)

end StableCascade.ControllerOperation

/-!
## Catalog

Paper IV GS. The GS test universe that **precedes** seed selection.
For a book in question:
* Cheap possibilities for the departure payload array: replicas
  over all settings. With tangents.
* Propagate 'cheap' through whole arrays, leg by leg. This uses a
  single assigned roster even before we know the experiments.
* At the destination, measure up and price replay discrepancies.
  These make the GS tests.

In particular the test universe does **not** pay for enumerating
settings as possible test parameters. Every array handles all
settings. (A different issue is the number of tests actually
requested together—charged in `Replay`.)
-/

namespace StableCascade.ControllerOperation.Catalog
open Analysis.AsymptoticField RegularStages CascadeTransport CapsuleExposure ExchangeMoments Set
open ChronologicalExpansion Almanac Function
open ResponseSwitch (Phase)

-- Room to derive Fintype of a passenger catalogue (keys include settings).
set_option synthInstance.maxSize 1024

section
variable [Scale] [p : Params] [Width]

abbrev bank (b : Book) := ResponseSwitch.bank b.bank Width.panel
abbrev Test (b : Book) := (bank b).Test
/-- Replica array at a dock, flattened to a single list (settings × passengers). -/
abbrev Manifest (b : Book) (d : Dock) :=
  Dot (ChronologicalExpansion.Papers (Index (bank b).Setting (Idx b.crew)) d)
/-- Same but sliced, not asserting near-internality. -/
abbrev Mail (b : Book) (d : Dock) := Setting b.bank → Dot (Batch d b.crew).X

abbrev drawn := (Shelf.minus : Set PVM.X) ×ˢ (Shelf.minus : Set PVM.X)
abbrev drawn2 := (Shelf.main : Set PVP.X) ×ˢ (Shelf.main : Set PVP.X)

/-- Weather, Enter, Flash (even though e.g. we may also have kept Exit). -/
abbrev Record3 (h : Phase) := Weather h ×ₚ Fax ×ₚ Fax

abbrev wax (x : Dot PVM.X) : Dot Wax.X := ⦗x.l, x.r.r⦘

abbrev record3 (x : Dot PVM.X) : Dot (Record3 .late).X := ⦗x.l, x.r.l, x.r.r.l⦘

/-- Low-entropy possibilities for the public record at arrival. -/
def shelf : (h : Phase) → Set (Dot (Record3 h).X)
  | .late => record3 '' drawn
  | .early => drawn2

variable [Gates]

abbrev reduced (b : Book) (x : Dot Wax.X) (s : Setting b.bank) :=
  (Gates.mint b.hall b.crew s).run x

def CanMint (b : Book) (x : Dot Wax.X) : Prop :=
  ∀ s, (Gates.mint b.hall b.crew s).Ok x.val

/-- Departure array possibilities. -/
def leaves (b : Book) : Set (Manifest b .send) :=
  (fun x => fill (reduced b x)) '' ((wax '' drawn) ∩ {x | CanMint b x})

section
variable [Locator]

def roster (b : Book) (k : Leg)
    (j : Ultra (Index (bank b).Setting (Idx b.crew))) :=
  Locator.pick (route k) b.crew (page j)

/-- Propagate a set of replicas through one leg by hauling. -/
def crosses (k : Leg) (b : Book) (C : Set (Manifest b (embarks k))) :
    Set (Manifest b (CascadeTransport.lands k)) :=
  {y | ∃ x ∈ C, Hauls (roster b k) x y}

abbrev rounds (b : Book) :=
  crosses .arrive b (crosses .issue b (crosses .sail b (leaves b)))

/-- Low-entropy possibilities at arrival. -/
def arrives : (b : Book) → Set (Manifest b (CapsuleExposure.landing b.hall))
  | .side => rounds .side
  | .backup => rounds .backup
  | .direct => crosses .toMain .direct (leaves .direct)
end

abbrev Landing (b : Book) :=
  Dot (Record3 b.hall).X × Manifest b (CapsuleExposure.landing b.hall)

abbrev listen (b : Book) (x : Dot (Record3 b.hall).X) (y) :=
  (Gates.survey b.hall b.crew).run ⦗x.l, x.r.l, y⦘

def Allowed (b : Book) (z : Landing b) : Prop :=
  ∀ s, (Gates.survey b.hall b.crew).Ok (z.1.l.val, z.1.r.l.val, (Almanac.slice z.2 s).val) ∧
    b.Clear z.1.l z.1.r.r (listen b z.1 (Almanac.slice z.2 s))

variable [Private]

abbrev score (b : Book) (z : Landing b) : Probe.Counter (bank b) :=
  fun s => Private.test b z.1.l z.1.r.r (listen b z.1 (Almanac.slice z.2 s))

def mark (b : Book) (z : Landing b) : Test b :=
  Probe.test (bank b) (score b z)

/-- Low-entropy test universe, charging hauled arrays and public records only. -/
def ledger [Locator] (b : Book) : Set (Test b) :=
  mark b '' ((shelf b.hall ×ˢ arrives b) ∩ {z | Allowed b z})

class Saved [Locator] [Seeds] : Prop where
  late : (bank .side).Reserve testBill (ledger .side) Seeds.late
  early : (bank .backup).Reserve testBill (ledger .backup ∪ ledger .direct) Seeds.early

end

/-! ### Nearly-internal operations -/

section

variable [Scale] [p : Params]

lemma ni_wax : NearlyInternal wax := Asymptotic.NIOn.playPair (Asymptotic.NIOn.playL
    NearlyInternalOn.id) (Asymptotic.NIOn.playR (Asymptotic.NIOn.playR NearlyInternalOn.id))

lemma ni_record3 : NearlyInternal record3 :=
  Asymptotic.NIOn.playPair (Asymptotic.NIOn.playL NearlyInternalOn.id)
    (Asymptotic.NIOn.playPair (Asymptotic.NIOn.playL (Asymptotic.NIOn.playR NearlyInternalOn.id))
    (Asymptotic.NIOn.playL (Asymptotic.NIOn.playR (Asymptotic.NIOn.playR NearlyInternalOn.id))))

section
variable [Width] [Gates] [Private] [Medley]

lemma ni_reduced (b : Book) :
    NearlyInternalOn (uncurry (reduced b)) ({x | CanMint b x} ×ˢ univ) :=
  (Medley.mintNI ..).comp (f := fun x : Dot Wax.X × _ => (x.2, x.1))
    (NearlyInternalOn.id.snd.prod NearlyInternalOn.id.fst) (fun _ h => h.1 _)

variable [CapsuleExposure.Regular]

lemma ni_score (b : Book) :
    NearlyInternalOn (fun p : Landing b × (bank b).Settings × Sheet => score b p.1 p.2.1 p.2.2)
      ({z | Allowed b z} ×ˢ univ) := by
  let U := ({z | Allowed b z} ×ˢ (univ : Set ((bank b).Settings × Sheet)))
  have z : NearlyInternalOn (fun p => p.1.1) U := NearlyInternalOn.id.fst.fst
  have sl : NearlyInternalOn (fun p : Landing b × _ × _ => Almanac.slice p.1.2 p.2.1) U :=
    ni_slice NearlyInternalOn.id.fst.snd NearlyInternalOn.id.snd.fst
  have berth := Asymptotic.NIOn.playPair (Asymptotic.NIOn.playL z)
    (Asymptotic.NIOn.playPair (Asymptotic.NIOn.playL (Asymptotic.NIOn.playR z)) sl)
  have cue := (Regular.survey b.hall b.crew).reg.ni_run.comp berth
    (fun _ h => (h.1 _).1)
  have assemble := (Asymptotic.NIOn.playL z).prod
    ((Asymptotic.NIOn.playR (Asymptotic.NIOn.playR z)).prod (cue.prod NearlyInternalOn.id.snd.snd))
  have n := (Medley.ni b).comp assemble (fun _ h => (h.1 _).2)
  exact n

lemma ni_score_at {b z} (h : Allowed b z) : NearlyInternal (uncurry (score b z)) :=
  ni_section (f := fun x => uncurry (score b x)) (ni_score b) h

lemma ni_mark (b : Book) : NearlyInternalOn (mark b) {z | Allowed b z} :=
  Probe.ni_test (bank b) (ni_score b)

end

/-! ### Low entropy -/

variable [Separated p]

section
omit [Scale]
lemma bill_pos : 0 ≤ testBill := by unfold testBill; separate

private lemma bill_holds : p.B 998 ≤ testBill := by unfold testBill; separate

private lemma passes : 100 * p.B 998.6 ≤ testBill := by unfold testBill; separate
end

variable [Width]

section
variable [Locator] [Freight]

private lemma low_crosses {k b C} (h : LowBits testBill C) :
    LowBits testBill (crosses k b C) :=
  Freight.low ((Locator.ni (route k) b.crew).after ni_page) passes h

end

section
omit [Width]
variable [ShelfLaw]

private lemma low_drawn : LowBits testBill drawn :=
  (ShelfLaw.minus_bits.prod ShelfLaw.minus_bits).mono bill_holds

private lemma low_shelf (h) : LowBits testBill (shelf h) := by
  cases h
  · exact low_drawn.image (ni_record3.mono (subset_univ _))
  · exact (ShelfLaw.main_bits.prod ShelfLaw.main_bits).mono bill_holds

end

variable [ShelfLaw] [Gates] [Private] [Medley]

private lemma low_leaves (b) : LowBits testBill (leaves b) :=
  ((low_drawn.image (ni_wax.mono (subset_univ _))).subset inter_subset_left).image
    ((ni_fill (ni_reduced b)).mono inter_subset_right)

variable [Locator] [Freight]

private lemma low_rounds (b) : LowBits testBill (rounds b) :=
  low_crosses (low_crosses (low_crosses (low_leaves b)))

private lemma low_arrives (b) : LowBits testBill (arrives b) := by
  cases b
  · exact low_rounds _
  · exact low_rounds _
  · exact low_crosses (low_leaves _)

private lemma low [CapsuleExposure.Regular] (b) : LowBits testBill (ledger b) :=
  (((low_shelf b.hall).prod (low_arrives b)).subset inter_subset_left).image
    ((ni_mark b).mono inter_subset_right)

end

theorem reserve [ResponseInvariance.Theory] [ChronologicalExpansion.Freight] :
    WStep (ResponseSwitch.Stocked Medley Locator ShelfLaw CapsuleExposure.Regular)
      (Seeds : Saved) := by
  filter_upwards [eventually_isSeparated] with p hp
  intros
  obtain ⟨x, a⟩ := ResponseInvariance.exists_reserve
    (ResponseSwitch.Stocked.feasible .late) (low .side)
  obtain ⟨y, b⟩ := ResponseInvariance.exists_reserve (ResponseSwitch.Stocked.feasible .early)
    ((low .backup).union (low .direct))
  let z : Seeds := ⟨x, y⟩
  exact ⟨z, a, b⟩

end StableCascade.ControllerOperation.Catalog

end

end OAI.MathematicalPhysics.NavierStokes
