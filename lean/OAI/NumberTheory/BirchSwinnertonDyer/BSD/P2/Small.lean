module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Measure
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Prolong

@[expose] public section
noncomputable section

/-!
# Lens: Looking through sensor windows
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2
open _root_.CategoryTheory CategoryTheory Limits Category Preadditive
open SharedCat

-- uniform hypotheses

namespace GreenDiagram
open Twist
variable {I P S T : Type*} [Finite I]
variable [AddCommGroup T] [Lattice T] [IsOrderedAddMonoid T]
variable [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [Apart P] [Mass P T]
variable [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
  [Nulls S] [Mass S T]
variable {D E : Twist I P S} {i j : I} {p q : Cut P}

variable {C : Type*} [Category* C] [Preadditive C] {V : GreenDiagram I P S C}

lemma duo_transport {F : Twist I P S} (d : D.Green)
    (k : Completes p q (D.width i)) (e : E.Green) (f : F.Green)
    (h : E = D - unary i p.val) (l : F = D - unary i q.val)
    {a : E ≤ D} {b : F ≤ D}
    (t : Rect.Duo (V.inc e d a) (V.inc f d b)) :
    Rect.Duo (V.inU d i p (k.green d)) (V.inU d i q (k.symm.green d)) := by
  subst h l
  exact t

lemma ses_transport {I P S T : Type*} [Finite I] [AddCommGroup T] [Lattice T]
    [IsOrderedAddMonoid T] [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Apart P] [Mass P T] [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
    [Nulls S] [Mass S T] {D E : Twist I P S} {i : I} {p : Cut P}
    {C : Type*} [Category* C] [Preadditive C] {V : GreenDiagram I P S C}
    (d : D.Green) (dp : (D - unary i p.val).Green)
    (e : E.Green) (h : E = D - unary i p.val) {X : C} {π : V.sec d ⟶ X} {l : E ≤ D}
    (k : Rect.Ses (V.inc e d l) π) : Rect.Ses (V.inU d i p dp) π := by
  subst h
  exact k

lemma mask_transport {F : Twist I P S} (d : D.Green)
    (k : Completes p q (D.width i)) (e : E.Green) (f : F.Green)
    (h : E = D - unary i p.val) (l : F = D - unary i q.val)
    {a : E ≤ D} {b : F ≤ D} {g : V.sec d ⟶ V.sec d}
    (x : V.inc e d a ≫ g = V.inc e d a) (y : V.inc f d b ≫ g = 0) : FilterMask d k g := by
  subst h l
  exact ⟨x,y⟩

end GreenDiagram

namespace Widen
open Log Twist GreenDiagram

section Cut
variable {P : Type*} [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Controls P]
variable {I ι : Type} {u : ι → ℝ}

def evalCut (p : Cut (Ctrl u P)) (x : ι) : Cut P :=
  ⟨p.val x,p.2 x⟩

omit [IsOrderedAddMonoid P] [Controls P] in
@[simp] lemma coe_evalCut [IsOrderedAddMonoid P] [Controls P] {ι : Type} {u : ι → ℝ}
    (p : Cut (Ctrl u P)) (x : ι) : (evalCut p x).val = p.val x := rfl

@[simp] lemma evalCut_add (p q : Cut (Ctrl u P)) (x : ι) :
    evalCut (p+q) x = evalCut p x + evalCut q x := rfl

def constCut (p : Cut P) (u : ι → ℝ) : Cut (Ctrl u P) :=
  ⟨Ctrl.const u p.val, fun _ => p.2⟩

omit [IsOrderedAddMonoid P] [Controls P] in
@[simp] lemma coe_constCut [IsOrderedAddMonoid P] [Controls P] {ι : Type}
    (p : Cut P) (u : ι → ℝ) : (constCut p u).val = Ctrl.const u p.val := rfl

def reindexCut {κ : Type} {v : κ → ℝ} (p : Cut (Ctrl u P)) (f : κ → ι)
    (h : Bound.Lin v (u ∘ f)) : Cut (Ctrl v P) :=
  ⟨Ctrl.reindex f h p.val, fun x => p.2 (f x)⟩

omit [IsOrderedAddMonoid P] [Controls P] in
@[simp] lemma coe_reindexCut [IsOrderedAddMonoid P] [Controls P] {ι : Type} {u : ι → ℝ}
    {κ : Type} {v : κ → ℝ} (p : Cut (Ctrl u P)) (f : κ → ι)
    (h : Bound.Lin v (u ∘ f)) :
    (reindexCut p f h).val = Ctrl.reindex f h p.val := rfl

def evalDrop (a : Cut (Twist I (Ctrl u P) (Ctrl u Seam))) (x : ι) : Cut (Twist I P Seam) :=
  ⟨a.val.eval x, Twist.le_iff_eval.mp a.2 x⟩

omit [IsOrderedAddMonoid P] [Controls P] in
@[simp] lemma coe_evalDrop [IsOrderedAddMonoid P] [Controls P] {I ι : Type} {u : ι → ℝ}
    (a : Cut (Twist I (Ctrl u P) (Ctrl u Seam))) (x : ι) :
    (evalDrop a x).val = a.val.eval x := rfl

@[simp] lemma evalDrop_add (a b : Cut (Twist I (Ctrl u P) (Ctrl u Seam))) (x : ι) :
    evalDrop (a+b) x = evalDrop a x + evalDrop b x := rfl

omit [IsOrderedAddMonoid P] [Controls P] in
@[simp] lemma evalDrop_unary [IsOrderedAddMonoid P] [Controls P] {I ι : Type} {u : ι → ℝ}
    (i : I) (p : Cut (Ctrl u P)) (x : ι) :
    evalDrop (unaryCut i p) x = unaryCut i (evalCut p x) :=
  Subtype.ext (by simp)

omit [IsOrderedAddMonoid P] [Controls P] in
@[simp] lemma evalDrop_seam [IsOrderedAddMonoid P] [Controls P] {I ι : Type} {u : ι → ℝ}
    (i j : I) (s : Cut (Ctrl u Seam)) (x : ι) :
    evalDrop (P := P) (seamCut i j s) x = seamCut i j (evalCut s x) :=
  Subtype.ext (by simp)
end Cut

variable {A P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
variable [Mass P ℝ] [Apart P] [LatticeApart P] [Controls P] [ControlsMass P]
  [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
variable {R : Type*} [Ring R] {L : Plot R} {M : Support A R}
variable {r : P} {hr : 0 ≤ mass r}
variable {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
  [∀ j, Abelian (C j)] [∀ j, Length (C j)]
variable {I ι : Type} [Finite I]
variable {S : Seed L M hr C}

namespace Port
variable (w : Port S I ι)

omit [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P] in
lemma split [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
    {R : Type*} [Ring R] {L : Plot R} {M : Support A R} {r : P} {hr : 0 ≤ mass r}
    {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
    [∀ j, Abelian (C j)] [∀ j, Length (C j)]
    {I ι : Type} [Finite I] {S : Seed L M hr C} (w : Port S I ι) : w.green.Split := by
  intro D E d e h
  infer_instance

variable (x : ι) (a : J) {D E : w.twists}

omit [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P] in
lemma sense_inc [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
    {R : Type*} [Ring R] {L : Plot R} {M : Support A R} {r : P} {hr : 0 ≤ mass r}
    {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
    [∀ j, Abelian (C j)] [∀ j, Length (C j)]
    {I ι : Type} [Finite I] {S : Seed L M hr C} (w : Port S I ι)
    (x : ι) (a : J) {D E : w.twists} (d : D.Green) (e : E.Green) (h : D ≤ E) :
    (w.sense x a).map (w.green.inc d e h) =
      (S.view (w.k x) a).inc (d.eval x) (e.eval x) (Twist.le_iff_eval.mp h x) := rfl

omit [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P] in
lemma sense_lower [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
    {R : Type*} [Ring R] {L : Plot R} {M : Support A R} {r : P} {hr : 0 ≤ mass r}
    {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
    [∀ j, Abelian (C j)] [∀ j, Length (C j)]
    {I ι : Type} [Finite I] {S : Seed L M hr C} (w : Port S I ι)
    (x : ι) (a : J) {D : w.twists} (d : D.Green) (q : Cut w.twists) (dq : (D - q.val).Green) :
    (w.sense x a).map (w.green.lower d q dq) =
      (S.view (w.k x) a).lower (d.eval x) (evalDrop q x) (dq.eval x) := rfl

variable {i : I} {p q : Cut w.poles}

@[instance_reducible]
def senseSlice (X : w.green.Slice i p D) :
    (S.view (w.k x) a).Slice i (evalCut p x) (D.eval x) where
  d := X.d.eval x
  dp := by simpa using X.dp.eval x
  ob := (w.sense x a).obj X.ob
  π := (w.sense x a).map X.π
  ses := ses_transport _ _ (X.dp.eval x) (by simp)
    (l := Twist.le_iff_eval.mp (sub_le_self _ (unary_nonneg i p.2)) x)
    (X.ses.map _)

omit [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P] in
lemma sense_up [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
    {R : Type*} [Ring R] {L : Plot R} {M : Support A R} {r : P} {hr : 0 ≤ mass r}
    {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
    [∀ j, Abelian (C j)] [∀ j, Length (C j)]
    {I ι : Type} [Finite I] {S : Seed L M hr C} (w : Port S I ι)
    (x : ι) (a : J) {D E : w.twists} {i : I} {p : Cut w.poles}
    (X : w.green.Slice i p D) (Y : w.green.Slice i p E) (h : D ≤ E) :
    (w.sense x a).map (X.up Y h) =
      (w.senseSlice x a X).up (w.senseSlice x a Y) (Twist.le_iff_eval.mp h x) := by
  rw [← cancel_epi (w.senseSlice x a X).π, Slice.π_up]
  simpa only [Functor.map_comp] using! congrArg (w.sense x a).map (X.π_up Y h)

omit [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P] in
lemma completes [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
    {R : Type*} [Ring R] {L : Plot R} {M : Support A R} {r : P} {hr : 0 ≤ mass r}
    {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
    [∀ j, Abelian (C j)] [∀ j, Length (C j)]
    {I ι : Type} [Finite I] {S : Seed L M hr C} (w : Port S I ι)
    (x : ι) {D : w.twists} {i : I} {p q : Cut w.poles} (k : Completes p q (D.width i)) :
    Completes (evalCut p x) (evalCut q x) ((D.eval x).width i) :=
  ⟨k.apart x, by simpa using congrArg (fun y => y.val x) k.total⟩

lemma sense_mask (d : D.Green) (k : Completes p q (D.width i))
    (g : w.green.sec d ⟶ w.green.sec d) (hg : FilterMask d k g) :
    FilterMask (V := S.view (w.k x) a) (d.eval x) (w.completes x k)
      ((w.sense x a).map g) := by
  apply mask_transport _ _ ((k.green d).eval x) ((k.symm.green d).eval x) (by simp) (by simp)
    (a := Twist.le_iff_eval.mp (sub_le_self _ (unary_nonneg i p.2)) x)
    (b := Twist.le_iff_eval.mp (sub_le_self _ (unary_nonneg i q.2)) x)
  · simpa only [Functor.map_comp] using! congrArg (w.sense x a).map hg.fix
  · simpa only [Functor.map_comp,Functor.map_zero] using! congrArg (w.sense x a).map hg.kill

end Port

namespace Seed
variable (S : Seed L M hr C) (k : I ↪ A) (a : J)

lemma binary : (S.view k a).Binary := by
  intro D d i p q o e dp dq
  let w := Port.single S k
  let u : Cut w.poles := constCut p _
  let v : Cut w.poles := constCut q _
  let E : w.twists := D.const _
  have ed : E.Green := d.const _
  have k' : Completes u v (E.width i) :=
    ⟨fun _ => o, Ctrl.ext (funext fun _ => by simpa [u,v,E] using e)⟩
  exact duo_transport d ⟨o,e⟩ ((k'.green ed).eval ()) ((k'.symm.green ed).eval ())
    (by simp [E,u]) (by simp [E,v])
    (a := Twist.le_iff_eval.mp (sub_le_self E (unary_nonneg i u.2)) ())
    (b := Twist.le_iff_eval.mp (sub_le_self E (unary_nonneg i v.2)) ())
    ((Binary.duo w.binary ed k').map (w.sense () a))

lemma measured : (S.view k a).Measured (mass r) where
  binary := S.binary k a
  split := by
    intro D E d e h
    change IsSplitMono ((S.F.eval a).map ((S.W.rawGreen k).inc d e h))
    infer_instance
  pos := S.pos
  volume := S.data.volume k a

end Seed

namespace Port
variable (w : Port S I ι) {D E : w.twists}

lemma sec_len (x : ι) (a : J) (d : D.Green) :
    len ((w.sense x a).obj (w.green.sec d)) =
      WidthVol.vol (mass r) (D.eval x).width :=
  (S.measured (w.k x) a).length (d.eval x)

variable {i : I} {p : Cut w.poles}

lemma slice_len (x : ι) (a : J) (X : w.green.Slice i p D) :
    SharedCat.len ((w.sense x a).obj X.ob) =
      mass (p.val x) * WidthVol.jac (mass r) (D.eval x).width i :=
  (S.measured ..).slice_len (w.senseSlice x a X)

lemma π_iso (X : w.green.Slice i p D) (h : mass p.val = D.width i) : IsIso X.π := by
  have k : Completes p 0 (D.width i) :=
    ⟨Apart.symm (Apart.zero_left _), by simp [h]⟩
  have t := X.cover_iso w.binary k
  exact Rect.iso_right (by unfold inU; rw [inc_eq _ _ _ (by simp)]; infer_instance) t

lemma expand_inc (d : D.Green) (e : E.Green) (l : D ≤ E) :
    w.expand.map (w.green.inc d e l) =
      w.bump.green.inc (d.reindex _ w.bump_lin) (e.reindex _ w.bump_lin)
        ((Twist.reindexHom _ w.bump_lin).monotone' l) := rfl

@[instance_reducible]
def expandSlice (X : w.green.Slice i p D) :
    w.bump.green.Slice i (reindexCut p _ w.bump_lin) (D.reindex _ w.bump_lin) where
  d := X.d.reindex _ w.bump_lin
  dp := by simpa using X.dp.reindex _ w.bump_lin
  ob := w.expand.obj X.ob
  π := w.expand.map X.π
  ses := ses_transport _ _ (X.dp.reindex _ w.bump_lin) (by simp)
    (l := (Twist.reindexHom _ w.bump_lin).monotone' (sub_le_self _ (unary_nonneg i p.2)))
    (X.ses.map w.expand)

lemma expand_up (X : w.green.Slice i p D) (Y : w.green.Slice i p E) (h : D ≤ E) :
    w.expand.map (X.up Y h) =
      (w.expandSlice X).up (w.expandSlice Y) ((Twist.reindexHom _ w.bump_lin).monotone' h) := by
  rw [← cancel_epi (w.expandSlice X).π, Slice.π_up]
  simpa only [Functor.map_comp] using! congrArg w.expand.map (X.π_up Y h)

lemma sec_zero (d : D.Green) (h : D.width i = 0) :
    IsZero (w.green.sec d) := by
  let k : Completes (0 : Cut w.poles) 0 (D.width i) :=
    ⟨Apart.zero_left _,by simp [h]⟩
  have f := Binary.filterMask w.binary d k
  have a := f.fix
  rw [f.kill] at a
  have t : IsIso (w.green.inU d i 0 (k.green d)) := by
    unfold inU
    rw [inc_eq _ _ _ (by simp)]; infer_instance
  rw [IsZero.iff_id_eq_zero, ← cancel_epi (w.green.inU d i 0 (k.green d))]
  simp [← a]

end Port
/-- Contact shape relevant to changing the horizontal width
when neither cut is a horizontal pin. -/
inductive Port.Slant (w : Port S I ι) (i j : I) :
    Cut w.twists → Cut w.twists → Prop
  | seam {s : Cut w.seams} (hs : s.val ∈ nulls w.seams) (p : Cut w.poles) :
      Port.Slant w i j (seamCut i j s) (unaryCut j p)
  | disjoint {s t : Cut w.seams} (hs : s.val ∈ nulls w.seams)
      (ht : t.val ∈ nulls w.seams) (h : apart s.val t.val) :
      Port.Slant w i j (seamCut i j s) (seamCut i j t)

end Widen
end BSD.P2

/-!
# Small: Small errors in a family window
-/

namespace BSD.P2
open _root_.CategoryTheory CategoryTheory Limits Category Preadditive
open SharedCat

namespace Widen
open Log

-- uniform hypotheses on widening fields

open WidthVol _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Filter
variable {A P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
variable [Mass P ℝ] [Apart P] [LatticeApart P] [Controls P] [ControlsMass P]
  [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
variable {R : Type*} [Ring R] {L : Plot R} {M : Support A R}
variable {r : P} {hr : 0 ≤ mass r}
variable {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
  [∀ j, Abelian (C j)] [∀ j, Length (C j)]
variable {I ι : Type} [Finite I]
variable {S : Seed L M hr C}

namespace Port

variable (w : Port S I ι)

def Small (f : ι → ℝ) : Prop :=
  w.ρ.Small (fun x => ENNReal.ofReal (f x))

omit [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P] in
lemma small_zero [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
    {R : Type*} [Ring R] {L : Plot R} {M : Support A R} {r : P} {hr : 0 ≤ mass r}
    {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
    [∀ j, Abelian (C j)] [∀ j, Length (C j)]
    {I ι : Type} [Finite I] {S : Seed L M hr C} (w : Port S I ι) : w.Small 0 := by
  simpa [Small] using! w.ρ.zero

variable {w} {f g : ι → ℝ}

omit [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P] in
lemma Small.le [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
    {R : Type*} [Ring R] {L : Plot R} {M : Support A R} {r : P} {hr : 0 ≤ mass r}
    {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
    [∀ j, Abelian (C j)] [∀ j, Length (C j)]
    {I ι : Type} [Finite I] {S : Seed L M hr C} {w : Port S I ι}
    {f g : ι → ℝ} (hf : w.Small f) (e : ∀ x, g x ≤ f x) : w.Small g :=
  ErrorRate.Small.of_le hf (fun x => ENNReal.ofReal_le_ofReal (e x))

omit [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P] in
lemma Small.add [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
    {R : Type*} [Ring R] {L : Plot R} {M : Support A R} {r : P} {hr : 0 ≤ mass r}
    {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
    [∀ j, Abelian (C j)] [∀ j, Length (C j)]
    {I ι : Type} [Finite I] {S : Seed L M hr C} {w : Port S I ι}
    {f g : ι → ℝ} (hf : w.Small f) (hg : w.Small g) : w.Small (f+g) :=
  (ErrorRate.Small.add hf hg).of_le (fun _ => ENNReal.ofReal_add_le)

lemma Small.double (hf : w.Small f) : w.Small (fun x => 2 * f x) :=
  (hf.add hf).le (fun x => by simp [two_mul])

variable (w)

def eps (n : ℕ) (x : ι) := Real.exp (-n * w.u x)

omit [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P] in
lemma eps_pos [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
    {R : Type*} [Ring R] {L : Plot R} {M : Support A R} {r : P} {hr : 0 ≤ mass r}
    {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
    [∀ j, Abelian (C j)] [∀ j, Length (C j)]
    {I ι : Type} [Finite I] {S : Seed L M hr C} (w : Port S I ι)
    (n : ℕ) (x : ι) : 0 < w.eps n x := Real.exp_pos _

omit [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P] in
lemma eps_inv [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
    {R : Type*} [Ring R] {L : Plot R} {M : Support A R} {r : P} {hr : 0 ≤ mass r}
    {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
    [∀ j, Abelian (C j)] [∀ j, Length (C j)]
    {I ι : Type} [Finite I] {S : Seed L M hr C} (w : Port S I ι)
    (n : ℕ) : ExpLin w.u (fun x => (w.eps n x)⁻¹) := by
  simp only [eps, ← Real.exp_neg]
  exact (Lin.const_mul _ (Lin.refl w.u)).neg.exp

omit [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P] in
lemma eps_le_one [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
    {R : Type*} [Ring R] {L : Plot R} {M : Support A R} {r : P} {hr : 0 ≤ mass r}
    {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
    [∀ j, Abelian (C j)] [∀ j, Length (C j)]
    {I ι : Type} [Finite I] {S : Seed L M hr C} (w : Port S I ι) (n : ℕ) (x : ι) : w.eps n x ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (Nat.cast_nonneg _)) (w.b.u_pos x).le)

lemma small_eps (hf : ExpLin w.u f) :
    ∀ᶠ n : ℕ in atTop, w.Small (fun x => w.eps n x * f x) := by
  obtain ⟨c,c0,hc⟩ := hf
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*c + 1))]
    with n hn
  apply w.le
  refine ⟨Real.exp c, (Real.exp_pos _).le, fun x => ENNReal.ofReal_le_ofReal ?_⟩
  calc
    w.eps n x * f x ≤ w.eps n x * Real.exp (ell (f x)) :=
      mul_le_mul_of_nonneg_left (by rw [exp_ell]; linarith [le_abs_self (f x)]) (w.eps_pos n x).le
    _ ≤ Real.exp c * Real.exp (-w.u x) := by
      have h : 0 < w.u x := w.b.u_pos _
      specialize hc x
      rw [abs_of_nonneg (ell_nonneg _), abs_of_pos h] at hc
      rw [eps, ← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)

section

variable (v : I → Ctrl w.u ℝ)

/-- Width vector in a single sample. -/
abbrev sample (x : ι) (i : I) := v i x

abbrev volume (x : ι) := vol (mass r) (w.sample v x)
abbrev spectator (i j : I) (x : ι) := spect (mass r) (w.sample v x) i j

omit [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P] in
lemma vol_bound [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
    {R : Type*} [Ring R] {L : Plot R} {M : Support A R} {r : P} {hr : 0 ≤ mass r}
    {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
    [∀ j, Abelian (C j)] [∀ j, Length (C j)]
    {I ι : Type} [Finite I] {S : Seed L M hr C} (w : Port S I ι)
    (v : I → Ctrl w.u ℝ) : ExpLin w.u (w.volume v) := by
  classical
  cases nonempty_fintype I
  let d (i : I) (x : ι) := v i x / mass r
  suffices h : ∀ s : Finset I, ExpLin w.u (fun x => ∏ i ∈ s, d i x) by
    exact (h Finset.univ).congr (fun _ => by simp [volume,sample,vol,finprod_eq_prod_of_fintype,d])
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using ExpLin.const w.u 1
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    refine ExpLin.mul (f := d i) ?_ ih
    simp only [d, div_eq_mul_inv]
    exact (v i).expLin.mul (ExpLin.const ..)

lemma spect_bound (i j : I) : ExpLin w.u (w.spectator v i j) := by
  classical
  apply (w.vol_bound (Function.update (Function.update v j (Ctrl.const _ 1)) i
    (Ctrl.const _ 1))).congr
  intro x
  unfold volume spectator spect jac
  congr 1
  ext k
  simp only [sample, Function.update_apply]
  split
  · rfl
  · split <;> rfl

omit [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P] in
lemma eval_width [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
    {R : Type*} [Ring R] {L : Plot R} {M : Support A R} {r : P} {hr : 0 ≤ mass r}
    {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
    [∀ j, Abelian (C j)] [∀ j, Length (C j)]
    {I ι : Type} [Finite I] {S : Seed L M hr C} (w : Port S I ι) (D : w.twists) (x : ι) :
    (D.eval x).width = w.sample D.width x :=
  funext fun _ => by simp [sample]

end

section
variable {U V : w.Cat}

omit [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P] in
lemma Q_map_zero_of_rk [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
    {R : Type*} [Ring R] {L : Plot R} {M : Support A R} {r : P} {hr : 0 ≤ mass r}
    {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
    [∀ j, Abelian (C j)] [∀ j, Length (C j)]
    {I ι : Type} [Finite I] {S : Seed L M hr C} (w : Port S I ι)
    {f : ι → ℝ} {U V : w.Cat} (g : U ⟶ V) (hf : w.Small f)
    (h : ∀ x a, rk ((w.sense x a).map g) ≤ f x) : w.Q.map g = 0 := by
  apply (S.rank.map_eq_zero_iff w.ρ g).mpr
  apply ErrorRate.Small.of_le hf
  intro x
  change ENNReal.ofReal (S.rank.raw (g.raw x)) ≤ ENNReal.ofReal (f x)
  rw [← S.sound.measures]
  apply iSup_le
  intro a
  change S.F.len a _ ≤ _
  rw [S.sound.len_eq]
  exact ENNReal.ofReal_le_ofReal (h x a)

lemma Q_zero_of_len (U : w.Cat) (hf : w.Small f)
    (h : ∀ x a, len ((w.sense x a).obj U) ≤ f x) :
    IsZero (w.Q.obj U) := by
  rw [IsZero.iff_id_eq_zero, ← w.Q.map_id]
  exact w.Q_map_zero_of_rk _ hf (fun x a => by rw [CategoryTheory.Functor.map_id, rk_of_mono]; exact h x a)

lemma green_small_zero {D : w.twists} (d : D.Green)
    (h : w.Small (w.volume D.width)) :
    IsZero (w.Q.obj (w.green.sec d)) := by
  apply w.Q_zero_of_len _ h
  intro x a
  rw [sec_len, eval_width]

/-- If a map fixing a subspace has hardly larger rank, its near
image factors through that subspace. -/
lemma Q_factor (i : U ⟶ V) (split : IsSplitMono i) (p : V ⟶ V)
    (fix : i ≫ p = i) (hf : w.Small f)
    (h : ∀ x a, rk ((w.sense x a).map p) ≤ len ((w.sense x a).obj U) + f x) :
    ∃ g, g ≫ w.Q.map i = w.Q.map p := by
  use w.Q.map (p ≫ retraction i)
  let q := 𝟙 V - retraction i ≫ i
  have e : i ≫ q = 0 := by simp [q]
  rw [← Functor.map_comp, eq_comm, ← sub_eq_zero, ← Functor.map_sub, assoc,
    show p - p ≫ retraction i ≫ i = p ≫ q by simp [q]]
  apply w.Q_map_zero_of_rk _ hf
  intro x a
  rw [Functor.map_comp, rk_comp_eq_dirDist, dirDist, sub_le_iff_le_add']
  apply le_trans (h x a)
  rw [← rk_of_mono ((w.sense x a).map i)]
  apply add_le_add _ le_rfl
  change size (imageSubobject ((w.sense x a).map i)) ≤ _
  apply size_mono
  apply le_inf
  · have t := imageSubobject_comp_le ((w.sense x a).map i) ((w.sense x a).map p)
    rwa [← Functor.map_comp, fix] at t
  · rw [Subobject.image_le_kernel_iff, ← Functor.map_comp, e, Functor.map_zero]

lemma Q_iso (i : U ⟶ V) (split : IsSplitMono i) (hf : w.Small f)
    (h : ∀ x a, len ((w.sense x a).obj V) ≤ len ((w.sense x a).obj U) + f x) :
    IsIso (w.Q.map i) := by
  obtain ⟨g,hg⟩ := w.Q_factor i split (𝟙 _) (by simp) hf
    (fun x a => by rw [CategoryTheory.Functor.map_id, rk_of_mono]; apply h)
  rw [w.Q.map_id] at hg
  exact ⟨g, by rw [← cancel_mono (w.Q.map i), assoc, hg, id_comp, comp_id], hg⟩

lemma green_small_iso {D E : w.twists} (d : D.Green) (e : E.Green) (l : D ≤ E)
    (h : w.Small (w.volume E.width - w.volume D.width)) :
    IsIso (w.Q.map (w.green.inc d e l)) := by
  apply w.Q_iso _ (w.split _ _ _) h
  intro x a
  rw [sec_len, sec_len, eval_width, eval_width, Pi.sub_apply]
  exact (add_sub_cancel _ _).symm.le

end
end Port
end Widen
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
