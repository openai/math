module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.RealStage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets.Trained
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.RealFactorial
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Classified
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Decompose
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Canvas.Display
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.JetBound
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.FitGeo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.RadicalArith
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Accessor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Zoom

/-!
# Comparison on global wires

The concrete synthetic wire matches reference on programs, via
calibration and the Joint-package display law. This gives regularity
and comparison with literal models whose lengths match the same
reference. We also check field classification of the global convolutions
we'll need.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Jets
open BSD.P2 BSD.SharedCat

namespace TermReading

variable {I L M : Type*} [CompleteLattice L] [CompleteLattice M]
variable [MetricSpace L] [MetricSpace M] [LengthLattice L] [LengthLattice M]
variable [CompleteSpace L] [CompleteSpace M]
variable (v : I → Score L) (w : I → Score M)

/-- Flags (weak levels) both given by one term. -/
def Reads (f : ℝ → L) (g : ℝ → M) : Prop :=
  ∃ e : Term I, f = (e.eval v).level ∧ g = (e.eval w).level

/-- Same, at threshold zero. -/
def Pair (x : L) (y : M) : Prop :=
  ∃ e : Term I, x = (e.eval v).level 0 ∧ y = (e.eval w).level 0

lemma combine_score (f g : Score L) : combine f.level g.level = (f+g).level := by
  funext t
  apply le_antisymm
  · exact Score.le_level_add_iff.mpr fun a _ h =>
      (combine_le _ _ t a).trans (sup_le_sup le_rfl (g.antitone (by linarith)))
  · exact le_combine_iff.mpr fun a => Score.level_add_le_sup (by linarith)

/-- Size comparison as the sole input. -/
def Compares (r : ℝ) : Prop := ∀ (e : Term I) t,
  size ((e.eval w).level t) = r * size ((e.eval v).level t)

variable {v w} {r : ℝ}

lemma Pair.inf {x x' y y'} (hx : Pair v w x x') (hy : Pair v w y y') :
    Pair v w (x ⊓ y) (x' ⊓ y') := by
  obtain ⟨e,rfl,rfl⟩ := hx
  obtain ⟨f,rfl,rfl⟩ := hy
  exact ⟨e.inf f,rfl,rfl⟩

namespace Compares

variable (h : Compares v w r)

include h in
lemma eq {x y} (hx : Pair v w x y) : size y = r * size x := by
  obtain ⟨e,rfl,rfl⟩ := hx
  exact h _ _

def correspondence : Correspondence L M where
  pair := Pair v w
  flags := Reads v w
  top := ⟨.const 0,by simp [Term.eval],by simp [Term.eval]⟩
  bot := ⟨.const (-1),by norm_num [Term.eval],by norm_num [Term.eval]⟩
  inf := Pair.inf
  transfer hx hy le := by
    apply inf_eq_left.mp
    apply eq_of_le_of_size_eq inf_le_left
    rw [h.eq (hx.inf hy), inf_eq_left.mpr le, h.eq hx]
  level hf t := by
    obtain ⟨e,rfl,rfl⟩ := hf
    exact ⟨e.shift (-t),by simp [Term.eval],by simp [Term.eval]⟩
  left hf := by
    obtain ⟨e,rfl,rfl⟩ := hf
    exact ⟨(e.eval _).left,(e.eval _).left⟩
  affine hf b a ha := by
    obtain ⟨e,rfl,rfl⟩ := hf
    refine ⟨(e.shift (-b)).scale a⁻¹,?_,?_⟩ <;>
      funext t <;> rw [Term.eval, Score.level_scale _ (by positivity), Term.eval, Score.level_shift,
        sub_neg_eq_add, div_inv_eq_mul, mul_comm t, add_comm b]
  flags_inf hf hg := by
    obtain ⟨e,rfl,rfl⟩ := hf
    obtain ⟨g,rfl,rfl⟩ := hg
    exact ⟨e.inf g,rfl,rfl⟩
  conv hf hg := by
    obtain ⟨e,rfl,rfl⟩ := hf
    obtain ⟨g,rfl,rfl⟩ := hg
    rw [combine_score, combine_score]
    exact ⟨e.add g,rfl,rfl⟩

lemma atom (i : I) : h.correspondence.flags (v i).level (w i).level :=
  ⟨.atom i,rfl,rfl⟩

end Compares
end TermReading

variable {ι : Type}

namespace Program

variable (A : Program ι)

public lemma arith (i : ι) : (A.P i).IsArith :=
  ((Pencil.fit_iff _).mp (A.fit i)).radical.isArith

variable [Fintype ι] [DecidableEq ι] (u : Factorial) (F : Level) (p : Pole)

abbrev mark := (A.canvas u F).mark A.P A.a p

lemma mark_pin {F : Level} {p d : Pole} (hp : p.Valid F) (hd : d.Valid F) (pos : 0 < d) :
    (A.mark u F p (.pin d)).level =
      (fun t => Count.roomCut (A.coords u F) F p (p - t⁺ • d)) :=
  funext fun _ => Count.pinScore_level hp hd pos _

public lemma size_eval {F : Level} {p : Pole} (hp : p.Valid F)
    (e : Term (P2.Marker A.P)) (he : ∀ m ∈ e.vars, m.AtLevel F) (t : ℝ) :
    size ((e.eval ((A.canvas u F).mark A.P A.a p)).level t) =
      reference u A.P A.a p.width e t := by
  have := A.arith
  rw [Canvas.size_eval _ hp he, div_self (A.canvas u F).c_pos.ne', one_mul]

end Program

namespace Theatre
open _root_.CategoryTheory CategoryTheory

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
variable {K : ProCompletion C} (T : Theatre K)
variable [Fintype ι] [DecidableEq ι]

structure Drill (u : Factorial) (A : Program ι) where
  scores (p : Pole) : P2.Marker A.P → Score (Subobject (T.W.obj p))
  jet (p : Pole) (i : ι) (b : (A.P i).Point) :
    (scores p (.jet i b)).level = T.jet p (A.index i b)
  pin (p : Pole) {d : Pole} (hd : d.IsPin) (pos : 0 < d) :
    (scores p (.pin d)).level = (fun t => T.W.cut (rebate p pos.le t))
  law (p : Pole) (e : Term (P2.Marker A.P)) (t : ℝ) :
    size ((e.eval (scores p)).level t) =
      T.factor * reference u A.P A.a p.width e t

variable {T} {u : Factorial} {A : Program ι} {F : Level} {p q : Pole}

namespace Drill
open TermReading

variable (g : T.Drill u A)

lemma compares (hp : p.Valid F) (eq : p.width = q.width) :
    Compares
      (fun m : {m : P2.Marker A.P // m.AtLevel F} => A.mark u F p m)
      (fun m => g.scores q m)
      T.factor := by
  intro e t
  rw [← e.eval_rename Subtype.val, ← e.eval_rename Subtype.val, g.law, A.size_eval _ hp, eq]
  intro m h
  obtain ⟨k,_,rfl⟩ := (Term.mem_vars_rename ..).mp h
  exact k.property

def global (hp : p.Valid F) (eq : p.width = q.width) : T.GlobalComparison u A F p q where
  toCorrespondence := (g.compares hp eq).correspondence
  valid := hp
  size_eq h := (g.compares hp eq).eq h
  jet i b hb := by
    rw [← g.jet]
    exact (g.compares hp eq).atom ⟨.jet i b,hb⟩
  pin d hd pos := by
    rw [← g.pin _ hd.1 pos, ← A.mark_pin u hp hd pos]
    exact (g.compares hp eq).atom ⟨.pin d,fun _ => hd.2⟩

omit [Fintype ι] [DecidableEq ι] in
include g in
lemma size_jet (p : Pole) (i : ι) (b : (A.P i).Point) (s) :
    size (T.jet p (A.index i b) s) =
      T.factor * reference u A.P A.a p.width (.atom (.jet i b)) s := by
  rw [← g.jet]
  exact g.law p (.atom (.jet i b)) s

omit [DecidableEq ι] in
include g in
lemma regular (i : ι) (b : (A.P i).Point) : T.Regular (A.index i b) where
  invariant e s := by rw [g.size_jet, g.size_jet, e]
  bound s := by
    have := A.arith
    obtain ⟨B,h⟩ := reference_jet_bound u A.P A.pos i b
    refine ⟨T.factor * B, fun p => ?_⟩
    rw [g.size_jet, T.len_obj, mul_comm _ T.factor, mul_left_comm _ T.factor,
      ← mul_sub, abs_mul, abs_of_nonneg T.factor_nonneg]
    exact mul_le_mul_of_nonneg_left (h _ _) T.factor_nonneg

end Drill

end Theatre
end BSD.P3.Jets

namespace BSD.P2.Realization
open _root_.CategoryTheory CategoryTheory SharedCat
open BSD.P3.Jets

variable {R : Realization} [R.World] {u : Factorial} {J : Joint u}
variable {D : R.Rect} {x : ℝ} {p : Pole}
variable (m : ℕ) [NeZero m]

namespace Zoom
variable (z : Zoom J D x p)

lemma theatreScale :
    SensorScale (J.W.readout p (J.j p))
      (z.testMap m : _ → Subobject ((R.theatreWith D x m).W.obj p))
      (R.theatreWith D x m).factor := by
  apply z.scale m (R.theatreWith D x m).factor_nonneg
  rw [← mul_comm, J.standard]
  exact (R.theatreWith D x m).len_obj p

lemma map_jet (j t) :
    z.testMap m ((J.j p j).level t) = (R.theatreWith D x m).jet p j t :=
  z.test_jet m j t

lemma map_pin {d : Pole} (pos : 0 < d) (t) :
    z.testMap m ((J.W.depth p d).level t) =
      (R.theatreWith D x m).W.cut (Theatre.rebate p pos.le t) := by
  rw [(J.standard.below p).depth_level pos, z.test_cut, theatreWith_lower]

end Zoom

lemma joint_readable (j) : Readable (J.W.readout p (J.j p)) (J.j p j) :=
  Readable.atom (J.W.readout p (J.j p)) (.inr j)

variable {ι : Type}

lemma marks_readable (A : Program ι) (b) :
    Readable (J.W.readout p (J.j p)) (J.marks A.s p b) := by
  cases b with
  | jet i b => exact joint_readable (A.index i b)
  | pin d =>
    unfold Joint.marks
    by_cases h : d.IsPin
    · rw [Wire.mark_pin _ _ _ _ h]
      exact (J.standard.below p).readable_depth _ d
    · rw [Wire.mark_pin_of_neg _ _ _ _ (fun hh => h hh.1)]
      exact Readable.zero _

namespace Link

variable (L : R.Link J.W J.j) (full : J.Full)

include full in
def drill [Finite ι] (D : R.Rect) (x : ℝ) (A : Program ι) :
    (R.theatreWith D x m).Drill u A where
  scores p b := ((L.zoom D x p).theatreScale m).map (marks_readable A b)
  jet p i b := by
    funext t
    rw [SensorScale.level_map]
    exact (L.zoom D x p).map_jet m (A.index i b) t
  pin p _ hd pos := by
    funext t
    rw [SensorScale.level_map, Joint.marks, Wire.mark_pin _ _ _ _ hd]
    exact (L.zoom D x p).map_pin m pos t
  law p e t := by
    have ha (i) : J.admits (A.emb i).P :=
      full.geom _ ((Pencil.fit_iff _).mp (A.fit i))
    have h : size ((e.eval (J.marks A.s p)).level t) = reference u A.P A.a p.width e t :=
      J.law A.emb ha p e t
    rw [← h]
    exact ((L.zoom D x p).theatreScale m).size_level_eval
      (J.restricts.readout_bounded p) (marks_readable A) (fun _ _ => rfl) e t

include L full in
lemma trained (D : R.Rect) (x : ℝ) : (R.theatreWith D x m).Trained u where
  regular j fit := (L.drill m full D x (Program.single _ fit)).regular () j.2
  exists_global A _ _ _ hp e := ⟨(L.drill m full D x A).global hp e⟩

end Link

public lemma trainedWith_impl (R : Realization) [R.World] (D : R.Rect) (x : ℝ)
    (m : ℕ) [NeZero m] : (R.theatreWith D x m).Trained R.factorial := by
  obtain ⟨u,J,full,e,⟨L⟩⟩ := R.linked_full
  have h (a b : Factorial) : a.u = b.u → a = b := by
    cases a; cases b; exact fun e => by cases e; rfl
  rw [h R.factorial u e]
  exact L.trained m full D x

/-! To classify a modJet we will need thickened jets on widening
wires. Each such cut is the test realization of a score level. -/

namespace Zoom
variable (z : Zoom J D x p)

lemma map_scaled {f : Score (Subobject (J.W.obj p))}
    (hf : Readable (J.W.readout p (J.j p)) f)
    {F : ℝ → Subobject ((R.theatreWith D x m).W.obj p)}
    (h : ∀ t, z.testMap m (f.level t) = F t)
    {a : ℝ} (ha : 0 < a) :
    ((z.theatreScale m).map (hf.scale a⁻¹)).level = (fun t => F (a*t)) := by
  funext t
  rw [SensorScale.level_map, Score.level_scale _ (by positivity), h,
    div_inv_eq_mul, mul_comm]

lemma map_thick (j : JetIndex) {d : Pole} (pos : 0 < d)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    z.testMap m ((((J.j p j).scale a⁻¹ + (J.W.depth p d).scale b⁻¹)).level t) =
      combine (fun s => (R.theatreWith D x m).jet p j (a*s))
        (fun s => (R.theatreWith D x m).W.cut (Theatre.rebate p pos.le (b*s))) t := by
  let tail (s) := (R.theatreWith D x m).W.cut (Theatre.rebate p pos.le s)
  rw [← z.map_scaled m (joint_readable j) (z.map_jet m j) ha,
    ← z.map_scaled m ((J.standard.below p).readable_depth _ d) (F := tail)
      (z.map_pin m pos) hb, TermReading.combine_score,
    ← (z.theatreScale m).map_add (J.restricts.readout_bounded p), SensorScale.level_map]

end Zoom

public lemma classified_thick (R : Realization) [R.World] (D : R.Rect) (x : ℝ) (p : Pole)
    (j : JetIndex) {d : Pole} (pos : 0 < d) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    R.Classified (D.update x p) (fun m _ =>
      combine (fun s => (R.theatreWith D x m).jet p j (a*s))
        (fun s => (R.theatreWith D x m).W.cut (Theatre.rebate p pos.le (b*s))) t) := by
  obtain ⟨u,J,_,⟨L⟩⟩ := R.linked
  let z := L.zoom D x p
  exact (z.classified _).congr (fun m _ => z.map_thick m j pos ha hb t)

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
