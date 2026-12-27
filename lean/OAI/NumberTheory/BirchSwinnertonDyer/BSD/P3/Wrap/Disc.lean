module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Wrap.Studio
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Tests.Wire.Precision

/-!
# Integral recovery, via precision tests

Take models for all finite prefixes of precisions; independent allowable
choices. Use quiz measurements on the test diagram at all precisions,
a finite prefix at a time. Take a candidate passing the integral screen:
test presheaf identified with the limit. Recover by composition detection.

Last part: specialization to localization diagrams and simultaneous reads.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Wrap
open _root_.CategoryTheory CategoryTheory Limits Opposite
open BSD.Common BSD.SharedCat Replay Engine Cascade Layers Tests BSDSpec.Laurent.Layers Unwire

variable {J : Type*} [Category.{0} J]
  {K : Type} [Field K] [NumberField K] [Places K]
  {S : Finset Nat.Primes}
  {D : Type 1} [LargeCategory D] [Abelian D]
  {W : Modules ℤ ⥤ D} [W.Additive]
  {p : Nat.Primes}
  (r : Ref K) (a : Tag J K S)
  (hp : p ∈ S) (x : J ⥤ LatticeBd K S p)

/-! ## Feeding a tower -/

namespace Disc

section
variable {E : Type*} [Category* E] [Preadditive E]
  (A : J ⥤ Engine E (Modules ℤ_[p]))
  (X : J ⥤ Bd E)
  {E' : Type*} [Category* E'] [Preadditive E']
  (U : E' ⥤ E) [U.Additive] (Y : J ⥤ ℕᵒᵖ ⥤ Bd E')

abbrev play :=
  feed (CategoryTheory.Prod.fst J ℕᵒᵖ ⋙ A) (Functor.uncurry.obj Y ⋙ Bd.map U)

lemma row_map {i j : J} (f : i ⟶ j) (m : ℕᵒᵖ) :
    ((Wire.row Wire.rows (play A U Y)).obj m).map f =
      (runStep (A.map f)).app _ ≫
        (A.obj j).run.map ((Bd.map U).map ((Y.map f).app m)) := by
  change _ ≫ (A.obj j).run.map ((Bd.map U).map
    ((Functor.uncurry.obj Y).map (Prod.mkHom f (𝟙 m)))) = _
  rw [Functor.uncurry_obj_map, (Y.obj j).map_id, Category.comp_id]
  rfl

lemma transition {m n : ℕᵒᵖ} (e : m ⟶ n) (j : J) :
    ((Wire.row Wire.rows (play A U Y)).map e).app j =
      (A.obj j).run.map ((Bd.map U).map ((Y.obj j).map e)) := by
  change (runStep (A.map (𝟙 j))).app _ ≫ (A.obj j).run.map ((Bd.map U).map
    ((Functor.uncurry.obj Y).map (Prod.mkHom (𝟙 j) e))) = _
  rw [A.map_id, runStep_id, NatTrans.id_app, Category.id_comp,
    Functor.uncurry_obj_map, Y.map_id, NatTrans.id_app, Category.id_comp]

lemma part_play (n : ℕ) :
    feed (CategoryTheory.Prod.fst .. ⋙ A ⋙ Engine.pre U) (Wire.part n ⋙ Functor.uncurry.obj Y) =
      Wire.part n ⋙ play A U Y := rfl

-- Rewriting the curried diagrams
set_option backward.isDefEq.respectTransparency false in
def tower
    (π : ∀ j m, X.obj j ⟶ (Bd.map U).obj ((Y.obj j).obj m))
    (nat : ∀ {i j} (f : i ⟶ j) m,
      X.map f ≫ π j m = π i m ≫ (Bd.map U).map ((Y.map f).app m))
    (h : ∀ j, Stable _ (Y.obj j ⋙ Bd.map U ⋙ (A.obj j).run)
      (fun n => (A.obj j).run.map (π j (op n)))) :
    Wire.Tower (feed A X) (play A U Y) where
  fin jm i := (h jm.1).finite jm.2.unop i
  q m := {
    app j := (A.obj j).run.map (π j m)
    naturality i j f := by
      rw [feed_map, row_map, Category.assoc, ← Functor.map_comp, nat, Functor.map_comp,
        ← (runStep (A.map f)).naturality_assoc]
  }
  lim j k := by
    simp_rw [transition]
    exact (h j).tower.limit k
  surj n j k := by
    rw [transition]
    exact (h j).tower.surjective n k

end

/-- Ground result. -/
abbrev target := feed (ground ℤ_[p] r a) (x ⋙ Bd.map (LRep.forget p (GalS K S)))

include hp in
lemma modest : Modest .lattice (target r a x) := by
  intro j k
  exact (ground_settled r a hp j (x.obj j)).fg k

def film := x ⋙ paper K hp

def sound := play (ground ℤ_[p] r a) (EFin.incl K S ℤ_[p]) (film hp x)

def groundTower : Wire.Tower (target r a x) (sound r a hp x) :=
  tower _ _ _ _
    (fun j m => (q K S p m.unop).app (x.obj j))
    (fun f m => (q K S p m.unop).naturality (x.map f))
    (fun j => ground_settled r a hp j (x.obj j))


/-! ## Prefix tickets -/

def slice (n : ℕ) := Wire.part n ⋙ Functor.uncurry.obj (film hp x)

def tag (n : ℕ) : Tag (J × Wire.Level n) K S :=
  a.map (fun b => CategoryTheory.Prod.fst .. ⋙ b)

lemma tag_small (n : ℕ) :
    small ℤ_[p] r (tag a n) =
      CategoryTheory.Prod.fst .. ⋙ ground ℤ_[p] r a ⋙ Engine.pre (EFin.incl K S ℤ_[p]) := by
  cases a <;> rfl

lemma slice_feed (n : ℕ) :
    feed (small ℤ_[p] r (tag a n)) (slice hp x n) =
      Wire.part n ⋙ sound r a hp x := by
  rw [tag_small]
  exact part_play _ _ _ _

end Disc

open Disc
variable {r}

/-- Integral readout. Uses only lengths on individual quiz-solution objects.
Recovery criterion even for large shapes; mathematical, not finitary. -/
def DiscScreen (len : D → ℝ) (T : ∀ n, Net (J × Wire.Level n) ℤ_[p] D) :=
  Wire.FitsReport .lattice (Wire.scanTower (tally len) T)

variable {len : D → ℝ} {fin : D → Prop}

lemma screen_dq {T : ∀ n, Net (J × Wire.Level n) ℤ_[p] D}
    {X Y : Chain J ℤ_[p]} (h : DQRel X Y) :
    DiscScreen len T X ↔ DiscScreen len T Y := by
  induction h with
  | step _ h => exact Wire.fitsReport_iff _ h
  | trans _ _ h k => exact h.trans k
  | symm _ h => exact h.symm

lemma DiscScreen.key [FinitePast J] {T : ∀ n, Net (J × Wire.Level n) ℤ_[p] D}
    {X Y : Chain J ℤ_[p]} (h : DiscScreen len T X) :
    DiscScreen len T Y ↔ DQRel X Y := by
  refine ⟨fun k => ?_, fun e => (screen_dq e).mp h⟩
  obtain ⟨_, f, g, hf, hg⟩ := Wire.FitsReport.recover FinitePast.finite h k
  exact (DQRel.step f hf).symm.trans (.step g hg)

variable (t : Almanac S r) (d : ℤ)

/-- Independent choices per finite prefix. -/
abbrev Spindle := ∀ n, Ticket t d (tag a n) (slice hp x n)

variable {t d} {pg : Side (eRes S r) D} {e : Route (art S r W) pg}
  (s : Studio t e d len fin)

namespace Studio
include s

lemma spindle [FinitePast J] : Nonempty (Spindle a hp x t d) :=
  ⟨fun _ => (s.ticket ..).some⟩

variable {a hp x} (b : Spindle a hp x t d)

/-- Capture for each prefix. -/
def disc (n : ℕ) := s.net (b n)

variable [PreservesFiniteLimits W] [PreservesFiniteColimits W]

lemma disc_pin (n : ℕ) :
    Pins W (s.disc b n) (Wire.part n ⋙ sound r a hp x) := by
  rw [← slice_feed]
  exact s.pins (b n)

/-- Recovery for both tasks. The ground result passes the criterion;
with finite past, `DiscScreen.key` gives equivalence with correct recovery. -/
theorem integral : DiscScreen len (s.disc b) (target r a x) :=
  Wire.tower_fits W (meter s.measures) (groundTower r a hp x)
    (modest r a hp x) (fun n => (s.disc_pin b n).relates)

section Localization
variable [FinitePast J] {y : Inputs K S ℤ_[p] J} {lo hi : J → ℤ}
  {bd : Bound y lo hi} {h : IntegralInput y}

abbrev latticeList (bd : Bound y lo hi) (h : IntegralInput y) :=
  fan K S (mold bd (latticeCoeff p _) h)

/-- Localization: the criterion matches the Replay recovery predicate. -/
theorem integral_screen
    (tick : Spindle (listenAll K S J) hp (latticeList bd h) t d)
    (Y : Chain (J × Arms K S) ℤ_[p]) :
    DiscScreen len (s.disc tick) Y ↔ Reads r bd none Y := by
  unfold Reads
  rw [loc_feed]
  exact (s.integral tick).key

end Localization

/-! ## Two examples -/

theorem disc_length (j : J) {lo hi : ℤ} (u : Scope (x.obj j) lo hi) (i : ℤ) :
    let h : Gauge := fun k n =>
      len (((s.disc b n).diag.obj (j,op (Fin.last n))).homology k) / Real.log p.val
    Normal (((target r a x).obj j).homology i)
      (fun t => ⌊h.multiplicity (lo-1) i t⌋₊) (h.slope i) :=
  ((ground_settled r a hp j).capsule u).read
    (fun k n => congrArg (· / Real.log p.val)
      ((s.disc_pin b n).size s.measures (j,op (Fin.last n)) k).2) i

open Book

variable (hp)

/-- Read the whole book: triangle archives. -/
theorem integral_book (I : Type) [Category.{0} I] [FinitePast I] :
    let P := fun M : Domain K S ℤ_[p] => latticeCoeff p _ M
    let bd := taut_bound I P
    let slot := slots (Book I P) I
    let inputs := latticeList (bd.reindex slot) ((taut_integral K S I p).reindex slot)
    let ticks := Spindle (listenAll K S _) hp inputs t d
    Nonempty ticks ∧ ∀ b : ticks,
      (∃ Y, DiscScreen len (s.disc b) Y) ∧
      ∀ Y, DiscScreen len (s.disc b) Y →
        Matches (localizationTriangle r bd none) (((standard _ _).amplify _).obj Y) := by
  intro P bd slot inputs ticks
  exact ⟨s.spindle .., fun b =>
    ⟨⟨_, s.integral b⟩, fun Y h => Reads.allTri bd ((s.integral_screen b Y).mp h)⟩⟩

end Studio
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Wrap
