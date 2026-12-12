import OAI.Geometry.ExoticSphere.Sweep.VacuumWindows
import OAI.Geometry.Skein.WeightedTangle.ParallelArrows

/-!
Specify elementary steps in a fixed chamber and give a support criterion for exchanging their order.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace Sweep

open Manifold.Gluing Set Function Filter _root_.Topology
open Skein.FramedFamily Skein.PhasedTangle Skein.WeightedTangle
open Skein.Cylinder (PlacementPiecewiseSmooth)
open Skein.TangleCategory (Frame pullFrame support)
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {X : Labels} {g : Prop} {P Q : Topology.Prism}
  {M N R : Manifold.Collars.CollaredPiece 2} {I : Type} {L : I → Manifold.Collars.CollaredPiece 2}
  {t : ∀ i, Skein.WeightedTangle.Site (L i)} {s : Skein.WeightedTangle.Site M}
    {u : Skein.WeightedTangle.Site N}
  {C : Interpretation X} {W : FunctorialAction C}

/-! Deterministic steps. Fixed chamber. Supports exchange of actions without naming their
backgrounds. `LocalStep` criterion. -/

structure Step (C : Interpretation X) (s : Skein.WeightedTangle.Site M) where
  strokes : Set (Arrow C s)
  deterministic {v w} : v ∈ strokes → w ∈ strokes → v.src = w.src → v = w

namespace Step

instance : Membership (Arrow C s) (Step C s) := ⟨fun a => (· ∈ a.strokes)⟩

variable {a b : Step C s} {v w : Arrow C s}

lemma ext (h : a.strokes = b.strokes) : a = b := by cases a; cases b; cases h; rfl

lemma unique (a : Step C s) (f : v ∈ a) (g : w ∈ a)
    (h : v.src = w.src) : v = w :=
  a.deterministic f g h

instance : PartialOrder (Step C s) := PartialOrder.lift strokes (fun _ _ => ext)

lemma le : (∀ v ∈ a, v ∈ b) → a ≤ b :=
  fun h v m => h v m

lemma mono (h : a ≤ b) (m : v ∈ a) : v ∈ b := h m

instance : One (Step C s) :=
  ⟨⟨range C.idArrow, by rintro _ _ ⟨_, rfl⟩ ⟨_, rfl⟩ e; exact congrArg C.idArrow e⟩⟩

lemma point (x : ClosedTerm X True s) : C.idArrow x ∈ (1 : Step C s) := ⟨x, rfl⟩

instance : Mul (Step C s) where
  mul a b :=
    { strokes := {z | ∃ v ∈ a, ∃ w ∈ b, v.src = w.tgt ∧ v * w = z}
      deterministic := by
        rintro _ _ ⟨_, m, _, n, d, rfl⟩ ⟨_, p, _, q, e, rfl⟩ h
        cases b.unique n q h
        cases a.unique m p (d.trans e.symm)
        rfl }

lemma mul_mem (hv : v ∈ a) (hw : w ∈ b)
    (e : v.src = w.tgt) : v * w ∈ a * b := ⟨_, hv, _, hw, e, rfl⟩

lemma mul_mono {a' b'} (h : a ≤ a') (k : b ≤ b') : a * b ≤ a' * b' := by
  rintro _ ⟨_, m, _, n, e, rfl⟩
  exact mul_mem (h m) (k n) e

instance : Monoid (Step C s) where
  one_mul a := by
    apply le_antisymm
    · rintro _ ⟨_, ⟨x, rfl⟩, w, h, e, rfl⟩
      change x = w.tgt at e; subst x
      rw [Interpretation.idArrow_mul]
      exact h
    · exact fun w h => ⟨_, point w.tgt, _, h, rfl, Interpretation.idArrow_mul w⟩
  mul_one a := by
    apply le_antisymm
    · rintro _ ⟨v, h, _, ⟨x, rfl⟩, e, rfl⟩
      change v.src = x at e; subst x
      rw [Interpretation.mul_idArrow]
      exact h
    · exact fun v h => ⟨_, h, _, point v.src, rfl, Interpretation.mul_idArrow v⟩

  mul_assoc a b c := by
    apply le_antisymm
    · rintro _ ⟨_, ⟨_, m, _, n, d, rfl⟩, _, p, e, rfl⟩
      rw [mul_assoc]
      exact mul_mem m (mul_mem n p e) d
    · rintro _ ⟨_, m, _, ⟨_, n, _, p, e, rfl⟩, d, rfl⟩
      rw [← mul_assoc]
      exact mul_mem (mul_mem m n d) p e

instance : SMul ℂ (Step C s) where
  smul k a :=
    ⟨(k • ·) '' a.strokes, by
      rintro _ _ ⟨_, m, rfl⟩ ⟨_, n, rfl⟩ h
      exact congrArg (k • ·) (a.unique m n h)⟩

lemma smul_mem (k : ℂ) (m : v ∈ a) : k • v ∈ k • a := ⟨_, m, rfl⟩

lemma smul_mono (k : ℂ) (h : a ≤ b) : k • a ≤ k • b := image_mono h

instance : MulAction ℂ (Step C s) where
  one_smul a := by
    apply ext
    change (fun v => (1 : ℂ) • v) '' a.strokes = _
    simp only [Arrow.one_action, image_id']
  mul_smul k l a := by
    apply ext
    change (fun v => (k*l) • v) '' a.strokes =
      (k • ·) '' ((l • ·) '' a.strokes)
    simp only [Arrow.action_mul, image_image]

lemma smul_left (k : ℂ) (a b : Step C s) : (k • a) * b = k • (a * b) := by
  apply le_antisymm
  · rintro _ ⟨_, ⟨_, m, rfl⟩, _, n, e, rfl⟩
    rw [Arrow.smul_left]
    exact smul_mem _ (mul_mem m n e)
  · rintro _ ⟨_, ⟨_, m, _, n, e, rfl⟩, rfl⟩
    dsimp only
    rw [← Arrow.smul_left]
    exact mul_mem (smul_mem _ m) n e

lemma smul_right (k : ℂ) (a b : Step C s) : a * (k • b) = k • (a * b) := by
  apply le_antisymm
  · rintro _ ⟨_, m, _, ⟨_, n, rfl⟩, e, rfl⟩
    rw [Arrow.smul_right]
    exact smul_mem _ (mul_mem m n e)
  · rintro _ ⟨_, ⟨_, m, _, n, e, rfl⟩, rfl⟩
    dsimp only
    rw [← Arrow.smul_right]
    exact mul_mem m (smul_mem _ n) e

end Step

/-- `a * b = k • (b * a)`, `k` typically a sign. -/
def CommutesUpTo (a b : Step C s) (k : ℂ) : Prop := a * b = k • (b * a)

namespace CommutesUpTo
variable {a b c : Step C s} {k l : ℂ}

lemma eq (h : CommutesUpTo a b k) : a * b = k • (b * a) := h

lemma symm (h : CommutesUpTo a b k) (kk : k * k = 1) : CommutesUpTo b a k := by
  unfold CommutesUpTo
  rw [h.eq, smul_smul, kk, one_smul]

lemma comm (h : CommutesUpTo a b 1) : a * b = b * a := h.eq.trans (one_smul ..)

lemma mul_left (h : CommutesUpTo a c k) (g : CommutesUpTo b c l) : CommutesUpTo (a*b) c (k*l) := by
  unfold CommutesUpTo
  rw [mul_assoc, g.eq, Step.smul_right, ← mul_assoc, h.eq, Step.smul_left,
      smul_smul, mul_assoc, mul_comm l]

lemma assoc (h : CommutesUpTo a b k) (c : Step C s) : a * (b * c) = k • (b * (a * c)) := by
  rw [← mul_assoc, h.eq, Step.smul_left, mul_assoc]

lemma commute_assoc (h : CommutesUpTo a b 1) (c : Step C s) :
    a * (b * c) = b * (a * c) := (h.assoc c).trans (one_smul ..)

end CommutesUpTo

structure LocalStep (C : Interpretation X) (d : Portless s) where
  support : SupportPair M.inside.X
  lo : ClosedTerm X True (vac M)
  hi : ClosedTerm X True (vac M)
  low : fullSupport lo ≤ support
  high : fullSupport hi ≤ support
  eval (x : ClosedTerm X True s) : Separated (fullSupport x) support → Arrow C s
  src (x sep) : markedWire (eval x sep).src = markedWire x + markedWire lo
  tgt (x sep) : markedWire (eval x sep).tgt = markedWire x + markedWire hi

namespace LocalStep

variable {d : Portless s} (A B : LocalStep C d)

def step : Step C s where
  strokes := {v | ∃ x h, A.eval x h = v}
  deterministic := by
    rintro _ _ ⟨x, h, rfl⟩ ⟨y, k, rfl⟩ e
    have eq := congrArg markedWire e
    rw [A.src, A.src] at eq
    cases cancel d eq (h.mono le_rfl A.low) (k.mono le_rfl A.low)
    rfl

lemma mem (x h) : A.eval x h ∈ A.step := ⟨_, _, rfl⟩

lemma src_eq (x h) : (A.eval x h).src = adjoin d x A.lo (h.mono le_rfl A.low) :=
  markedWire_ext (A.src x h)

lemma tgt_eq (x h) : (A.eval x h).tgt = adjoin d x A.hi (h.mono le_rfl A.high) :=
  markedWire_ext (A.tgt x h)

lemma src_separated (x h) {V}
    (k : Separated (fullSupport x) V) (sep : Separated A.support V) :
    Separated (fullSupport (A.eval x h).src) V := by
  rw [A.src_eq, fullSupport_adjoin]
  exact k.sup_left (sep.mono A.low le_rfl)

lemma tgt_separated (x h) {V}
    (k : Separated (fullSupport x) V) (sep : Separated A.support V) :
    Separated (fullSupport (A.eval x h).tgt) V := by
  rw [A.tgt_eq, fullSupport_adjoin]
  exact k.sup_left (sep.mono A.high le_rfl)

variable (sep : Separated A.support B.support)

def after (x : ClosedTerm X True s) (h : Separated (fullSupport x) A.support)
    (k : Separated (fullSupport x) B.support) :
    Arrow C s :=
  A.eval (B.eval x k).tgt (B.tgt_separated x k h sep.symm) *
    B.eval (A.eval x h).src (A.src_separated x h k sep)

lemma after_mem (x h k) : A.after B sep x h k ∈ A.step * B.step := by
  refine Step.mul_mem (A.mem _ _) (B.mem _ _) (markedWire_ext ?_)
  rw [A.src, B.tgt, B.tgt, A.src]
  exact add_right_comm ..

lemma after_exists {v : Arrow C s} (hv : v ∈ A.step * B.step) :
    ∃ x h k, A.after B sep x h k = v := by
  obtain ⟨_, ⟨a, f, rfl⟩, _, ⟨b, g, rfl⟩, e, rfl⟩ := hv
  have eq := congrArg markedWire e
  rw [A.src, B.tgt] at eq
  obtain ⟨x, h, k, l, r⟩ := residue d eq f g sep A.low B.high
  have ta : a = (B.eval x k).tgt := markedWire_ext (l.trans (B.tgt x k).symm)
  have sb : b = (A.eval x h).src := markedWire_ext (r.trans (A.src x h).symm)
  subst a b
  exact ⟨x, h, k, rfl⟩

lemma commutesUpTo {z : ℂ}
    (square : ∀ x h k, A.after B sep x h k = z • B.after A sep.symm x k h) :
    CommutesUpTo A.step B.step z := by
  unfold CommutesUpTo
  apply le_antisymm
  · intro v hv
    obtain ⟨x, h, k, rfl⟩ := A.after_exists B sep hv
    rw [square]
    exact Step.smul_mem z (B.after_mem ..)
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨x, k, h, rfl⟩ := B.after_exists A sep.symm hv
    dsimp only
    rw [← square]
    exact A.after_mem ..

end LocalStep

namespace Window

variable (A : Window N M) (W : FunctorialAction C) (d : Portless s)

def localLocalStep (f : Arrow C (vac N)) : LocalStep C d where
  support := A.support
  lo := A.up f.src
  hi := A.up f.tgt
  low := A.fullSupport_up _
  high := A.fullSupport_up _
  eval x sep := W.applyContext (A.port d x sep) f
  src _ _ := A.markedWire_load ..
  tgt _ _ := A.markedWire_load ..

/-- Local step. Run an arrow in a vacuum window. -/
def step (f : Arrow C (vac N)) : Step C s :=
  (A.localLocalStep W d f).step

lemma mem_step (f : Arrow C (vac N)) (x : ClosedTerm X True s)
    (sep : Separated (fullSupport x) A.support) :
    W.applyContext (A.port d x sep) f ∈ A.step W d f :=
  (A.localLocalStep W d f).mem x sep

lemma mem_iff (f : Arrow C (vac N)) (v) :
    v ∈ A.step W d f ↔ ∃ x h, W.applyContext (A.port d x h) f = v :=
  Iff.rfl

lemma step_mul_le (f h : Arrow C (vac N)) (e : f.src = h.tgt) :
    A.step W d (f * h) ≤ A.step W d f * A.step W d h := by
  apply Step.le
  intro v hv
  obtain ⟨a, k, rfl⟩ := (A.mem_iff ..).mp hv
  rw [W.applyContext_mul _ _ _ e]
  exact Step.mul_mem (A.mem_step ..) (A.mem_step ..)
    (congrArg (A.port d a k).fill e)

lemma step_mul (f h : Arrow C (vac N)) (e : f.src = h.tgt) :
    A.step W d (f * h) = A.step W d f * A.step W d h := by
  have le := A.step_mul_le W d f h e
  refine le_antisymm le ?_
  intro v hv
  have hv' := hv
  obtain ⟨_, _, _, n, _, rfl⟩ := hv'

  obtain ⟨a, k, rfl⟩ := (A.mem_iff ..).mp n
  have he := A.mem_step W d (f * h) a k
  rw [Step.unique _ hv (Step.mono le he) rfl]
  exact he

lemma step_smul (k : ℂ) (f : Arrow C (vac N)) :
    A.step W d (k • f) = k • A.step W d f := by
  apply le_antisymm
  · intro v hv
    obtain ⟨a, s, rfl⟩ := (A.mem_iff ..).mp hv
    rw [ContextAction.applyContext_smul]
    exact Step.smul_mem _ (A.mem_step ..)
  · rintro _ ⟨v, h, rfl⟩
    obtain ⟨a, s, rfl⟩ := (A.mem_iff ..).mp h
    exact (A.mem_iff ..).mpr ⟨a, s, ContextAction.applyContext_smul ..⟩

section
variable (B : Window R N)
    (x : ClosedTerm X True s) (h : Separated (fullSupport x) A.support)
    (y : ClosedTerm X True (vac N)) (k : Separated (fullSupport y) B.support)
include k

lemma inner_separated :
    Separated (fullSupport ((A.port d x h).fill y)) (A.pre B).support := by
  rw [A.fullSupport_load]
  refine (h.mono le_rfl (A.pre_le B)).sup_left ?_
  rw [push_support]
  exact (A.separated_push k).mono (A.fullSupport_push _) le_rfl

lemma pre_port (d' : Portless (vac N)) :
    (A.port d x h).pre (B.port d' y k) =
      (A.pre B).port d _ (A.inner_separated d B x h y k) := by
  apply term_ext
  · rw [markedWire_pre, markedWire_port, markedWire_port, markedWire_port, port_e, markedWire_load,
        markedWire_up]
  funext i
  cases i; rw [Context.pre_e]; rfl

end

lemma pre_step {d' : Portless (vac N)} (B : Window R N)
    {f : Arrow C (vac R)} {v : Arrow C (vac N)}
    (m : v ∈ B.step W d' f) :
    A.step W d v ≤ (A.pre B).step W d f := by
  obtain ⟨y, k, rfl⟩ := (B.mem_iff ..).mp m
  intro w hw
  obtain ⟨x, h, rfl⟩ := (A.mem_iff ..).mp hw
  rw [← W.applyContext_pre, A.pre_port]
  exact mem_step ..

lemma empty_separated (X : Labels) (g : Prop) :
    Separated (fullSupport (empty X g M)) A.support := by
  rw [fullSupport_empty]
  exact Separated.bot.symm

lemma port_empty (d : Portless (vac M)) :
    A.port d (empty X True M) (A.empty_separated ..) = A.hole X True := by
  refine term_ext ?_ rfl
  rw [markedWire_port, markedWire_empty, markedWire_hole]

lemma hole_mem (d : Portless (vac M)) (f : Arrow C (vac N)) :
    W.applyContext (A.hole X True) f ∈ A.step W d f := by
  rw [← A.port_empty d]
  exact mem_step ..

end Window

lemma markedWire_pair {L : Bool → Manifold.Collars.CollaredPiece 2}
    {t : ∀ i, Skein.WeightedTangle.Site (L i)}
    (x : Term X g t s) (y : ∀ i, ClosedTerm X g (t i)) :
    markedWire (x.plug y) =
      markedWire x + ((markedWire (y false)).push (x.placements false) + (markedWire (y true)).push
          (x.placements true)) := by
  rw [markedWire_plug, finsum_eq_sum_of_fintype, Fintype.sum_bool]
  rw [add_comm _ ((markedWire (y false)).push _)]

namespace Window

lemma load_separated (A : Window N M) (d : Portless s)
    (x : ClosedTerm X True s) (h : Separated (fullSupport x) A.support)
    {V : SupportPair M.inside.X} (k : Separated (fullSupport x) V) (s : Separated A.support V)
    (y : ClosedTerm X True (vac N)) :
    Separated (fullSupport ((A.port d x h).fill y)) V := by
  rw [A.fullSupport_load]
  exact k.sup_left (s.mono (A.fullSupport_up y) le_rfl)

namespace Two

abbrev slotImages (N R : Manifold.Collars.CollaredPiece 2) : Bool → Manifold.Collars.CollaredPiece 2
  | false => N
  | true => R

variable (A : Window N M) (B : Window R M) (sep : Separated A.support B.support)

def disjointWindows : DisjointWindows (Two.slotImages N R) M where
  box
    | false => A
    | true => B
  apart := by
    rintro (_|_) (_|_) h
    · exact (h rfl).elim
    · exact sep.high
    · exact sep.high.symm
    · exact (h rfl).elim

variable (d : Portless s)
    (x : ClosedTerm X True s) (h : Separated (fullSupport x) A.support)
      (k : Separated (fullSupport x) B.support)

def both : Term X True (vacuumSites (Two.slotImages N R)) s :=
  adjoin d x ((Two.disjointWindows A B sep).term X True)
    ((h.sup k).mono le_rfl ((Two.disjointWindows A B sep).fullSupport_le (by
      rintro (_|_)
      · exact le_sup_left
      · exact le_sup_right) _ _))

lemma markedWire_both : markedWire (Two.both A B sep d x h k) = markedWire x := by
  rw [Two.both, markedWire_adjoin, DisjointWindows.markedWire_term, add_zero]

variable (y : ∀ i, ClosedTerm X True (vacuumSites (Two.slotImages N R) i))

lemma drill_left :
    (Two.both A B sep d x h k).partialSubstitution y false =
      A.port d _ (B.load_separated d x k h sep.symm (y true)) := by
  symm
  refine (Two.both A B sep d x h k).test_partialSubstitution y false _ rfl (markedWire_ext ?_)
  rw [markedWire_pair, markedWire_load, markedWire_load, markedWire_both, markedWire_up,
      markedWire_up,
    add_assoc, add_comm ((markedWire (y true)).push B.e)]
  rfl

lemma drill_right :
    (Two.both A B sep d x h k).partialSubstitution y true =
      B.port d _ (A.load_separated d x h k sep (y false)) := by
  symm
  refine (Two.both A B sep d x h k).test_partialSubstitution y true _ rfl (markedWire_ext ?_)
  rw [markedWire_pair, markedWire_load, markedWire_load, markedWire_both, markedWire_up,
      markedWire_up, add_assoc]
  rfl

abbrev pair (a : ClosedTerm X g (vac N)) (b : ClosedTerm X g (vac R)) :
    ∀ i, ClosedTerm X g (vacuumSites (Two.slotImages N R) i)
  | false => a
  | true => b

end Two

lemma commutesUpTo (A : Window N M) (B : Window R M) (W : FunctorialAction C) (d : Portless s)
    (sep : Separated A.support B.support) {p q}
    {f : Arrow C (vac N)} {v : Arrow C (vac R)}
    (gf : f.grade p) (gv : v.grade q) :
    CommutesUpTo (A.step W d f) (B.step W d v) (koszulSign p q) := by
  apply (A.localLocalStep W d f).commutesUpTo (B.localLocalStep W d v) sep
  intro x h k
  have e := W.swap (Two.both A B sep d x h k)
    (Two.pair f.src v.src) (Two.pair f.tgt v.tgt) (by decide : false ≠ true)
    (by rintro (_|_) i j; exact (i rfl).elim; exact (j rfl).elim)
    f v rfl rfl rfl rfl gf gv
  rw [Two.drill_left, Two.drill_right, Two.drill_right, Two.drill_left] at e
  exact e

end Window

end Sweep

end

end OAI.Geometry.ExoticSphere
