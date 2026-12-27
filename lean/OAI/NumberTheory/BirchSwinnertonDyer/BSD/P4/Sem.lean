module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WZone
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.LampAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Slot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Reads

/-!
# Operations in sensors

The semantics below is on whole diagrams of sheaves (Leg twists
included), via `Sat`. A `Ready` atom has a family of operators, coherent
under restriction, valid on any quotient slot imposing its key cuts.
More precisely, one may vary the pin duration in this test. A word
operation `f` is admitted on a slot if the slot imposes every key cut
in `f`, with syntax pin durations; heard if the same holds allowing
the pin durations to vary (still all atoms must be ready). Evaluation
is guaranteed on any slot hearing `f` (in particular one admitting it).
There are **no regularity requirements** on these slots.

These definitions are local. For example, readiness of an edge gate is
testable on the slot for that one edge; the `Display` requirement there
and on pieces says it has the specified matrix in (cleared) étale coordinates.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open P2 SharedCat

variable {R : Realization} [R.World] {p : Nat.Primes} {I : Type} [Finite I] [LinearOrder I]
variable {x y z : Wrd I}

namespace Sense

variable (S : Sense R p I)

def Listens (ps : List (Cut (STw p I))) (k : WKey I) : Prop :=
  ∃ s, S.Restr ((k.withPin s).scuts p) ps

/-- Output coordinates on any slot. -/
def raysOut (x : Wrd I) (ps : List (Cut (STw p I))) (i : x.ι) :
    Sat (S.slot x ps) (S.slot 1 ps) (S.lamp x).d.val :=
  ((S.lamp x).out i).qslot ps

/-- Has specified matrix in ordinary coordinates, paying full fee. -/
def Display {ps : List (Cut (STw p I))} {d : STw p I}
    (f : Sat (S.slot x ps) (S.slot y ps) d)
    (M : Matrix y.ι x.ι (ZMod (p.val ^ S.n))) : Prop :=
  f.ReadsMod (STw.fog p I) (S.raysOut x ps) (S.raysOut y ps) M

/-- A slot on which étale-coordinate tests can detect equality. -/
def Bright (ps : List (Cut (STw p I))) : Prop :=
  ∀ x c, STw.Fog c → QSlot.Reg (S.slot x ps) c

end Sense

namespace WAtom

structure IsEval (a : WAtom x y) (S : Sense R p I)
    (F : (ps : List (Cut (STw p I))) →
      Sat (S.slot x ps) (S.slot y ps) (STw.ofTT p a.cost)) : Prop where
  descend {ps qs} (h : S.Restr ps qs) (hl : S.Listens ps a.key) :
    (F ps).descend (h x) (h y) = F qs
  display {r g} (h : a.Steady p S.n r g) :
    S.Display (F (r.scuts p)) (a.testMat p S.n (a.key.label g))

structure Ready (a : WAtom x y) (S : Sense R p I) : Prop where
  wfAt : a.WFAt p
  realizes : ∃ F, a.IsEval S F

def eval (a : WAtom x y) (S : Sense R p I) (ps : List (Cut (STw p I))) :
    Sat (S.slot x ps) (S.slot y ps) (STw.ofTT p a.cost) :=
  Classical.epsilon (a.IsEval S) ps

lemma Ready.isEval {a : WAtom x y} {S : Sense R p I} (h : a.Ready S) :
    a.IsEval S (a.eval S) :=
  Classical.epsilon_spec h.realizes

end WAtom

namespace WOp

def Ready (f : WOp x y) (S : Sense R p I) : Prop :=
  f.All (fun a => a.Ready S)

structure Admits (f : WOp x y) (S : Sense R p I) (ps : List (Cut (STw p I))) : Prop where
  ready : f.Ready S
  restr : S.Restr (f.scuts p) ps

structure Heard (f : WOp x y) (S : Sense R p I) (ps : List (Cut (STw p I))) : Prop where
  ready : f.Ready S
  listens : ∀ k ∈ f.keys, S.Listens ps k

def eval (f : WOp x y) (S : Sense R p I) (ps : List (Cut (STw p I))) :
    Sat (S.slot x ps) (S.slot y ps) (STw.ofTT p f.cost) :=
  WOp.rec (motive := fun x y f => Sat (S.slot x ps) (S.slot y ps) (STw.ofTT p f.cost))
    (fun a => a.eval S ps)
    (fun _ => (Sat.id _).relax (by simp))
    (fun _ _ F G => (F.comp G).relax (by simp)) f

variable (S : Sense R p I) (ps : List (Cut (STw p I)))

lemma eval_atom (a : WAtom x y) :
    (atom a).eval S ps = a.eval S ps := rfl

lemma eval_id :
    (id x).eval S ps = (Sat.id _).relax (by simp) := rfl

lemma eval_comp (f : WOp x y) (g : WOp y z) :
    (f.comp g).eval S ps = ((f.eval S ps).comp (g.eval S ps)).relax (by simp) := rfl

end WOp

namespace Sense

variable {S : Sense R p I} {ps qs : List (Cut (STw p I))} {k : WKey I}

lemma Listens.res (hl : S.Listens ps k) (h : S.Restr ps qs) : S.Listens qs k :=
  hl.imp fun _ hk => hk.trans h

lemma Restr.listens (h : S.Restr (k.scuts p) ps) : S.Listens ps k := by
  obtain ⟨s,hs⟩ := k.exists_withPin
  exact ⟨s, by rwa [hs]⟩

lemma Listens.rev (h : S.Listens ps k) : S.Listens ps k.rev :=
  h.imp fun _ hk => by rw [← WKey.rev_withPin, WKey.scuts_rev]; exact hk

@[simp] lemma listens_rev : S.Listens ps k.rev ↔ S.Listens ps k :=
  ⟨fun h => by simpa using h.rev, Listens.rev⟩

@[simp] lemma listens_withPin (s : Cut ℝ) :
    S.Listens ps (k.withPin s) ↔ S.Listens ps k := by simp [Listens]

@[simp] lemma listens_glob : S.Listens ps .glob := by simp [Listens]

lemma listens_edge {i j : I} {e : Cut Seam} :
    S.Listens ps (.edge i j e) ↔ S.Killed ps (LegTwist.edgeCut i j e) := by
  simp [Listens]

lemma listens_pin {i : I} {v : Place ℚ} {s : Cut ℝ} :
    S.Listens ps (.pin i v s) ↔
      ∃ t, S.Killed ps (STw.ordPin p i (WKey.duration v t)) := by
  simp [Listens]

variable (S)

lemma restr_zone {r r' : WZone I} (h : r ≤ r') : S.Restr (r'.scuts p) (r.scuts p) :=
  S.restr_of_le (WZone.scuts_mono _ h)

lemma listens_zone {r : WZone I} (h : r.Fits k) : S.Listens (r.scuts p) k :=
  h.imp fun _ hr => by simpa using S.restr_zone hr

lemma restr_withPin {s t : Cut ℝ} (h : s ≤ t) :
    S.Restr ((k.withPin t).scuts p) ((k.withPin s).scuts p) :=
  S.restr_of_le (k.scuts_withPin_mono _ h)

lemma restr_scuts_iff {f : WOp x y} :
    S.Restr (f.scuts p) ps ↔ ∀ k ∈ f.keys, S.Restr (k.scuts p) ps := by
  simp only [S.restr_iff, WOp.scuts, List.mem_flatMap]
  exact ⟨fun h k hk c hc => h c ⟨k,hk,hc⟩,
    fun h c hc => let ⟨k,hk,hc⟩ := hc; h k hk c hc⟩

end Sense

namespace WOp

variable (f : WOp x y) (g : WOp y z) (a : WAtom x y)
variable (S : Sense R p I) (ps : List (Cut (STw p I)))

@[simp] lemma ready_atom : (atom a).Ready S ↔ a.Ready S := Iff.rfl
@[simp] lemma ready_id : (id x).Ready S := trivial
@[simp] lemma ready_comp : (f.comp g).Ready S ↔ f.Ready S ∧ g.Ready S := Iff.rfl

lemma admits_iff : f.Admits S ps ↔ f.Ready S ∧ S.Restr (f.scuts p) ps :=
  ⟨fun h => ⟨h.ready,h.restr⟩,fun h => ⟨h.1,h.2⟩⟩

lemma heard_iff : f.Heard S ps ↔ f.Ready S ∧ ∀ k ∈ f.keys, S.Listens ps k :=
  ⟨fun h => ⟨h.ready,h.listens⟩,fun h => ⟨h.1,h.2⟩⟩

@[simp] lemma admits_atom :
    (atom a).Admits S ps ↔ a.Ready S ∧ S.Restr (a.key.scuts p) ps := by
  rw [admits_iff, ready_atom, scuts_atom]

@[simp] lemma admits_id : (id x).Admits S ps := by simp [admits_iff]

@[simp] lemma admits_comp :
    (f.comp g).Admits S ps ↔ f.Admits S ps ∧ g.Admits S ps := by
  simp only [admits_iff, ready_comp, scuts_comp, Sense.restr_append]
  exact and_and_and_comm

@[simp] lemma admits_scuts : f.Admits S (f.scuts p) ↔ f.Ready S := by simp [admits_iff]

@[simp] lemma heard_atom :
    (atom a).Heard S ps ↔ a.Ready S ∧ S.Listens ps a.key := by
  simp [heard_iff]

@[simp] lemma heard_id : (id x).Heard S ps := by simp [heard_iff]

@[simp] lemma heard_comp :
    (f.comp g).Heard S ps ↔ f.Heard S ps ∧ g.Heard S ps := by
  simp only [heard_iff, ready_comp, keys_comp, List.mem_append, or_imp, forall_and]
  exact and_and_and_comm

variable {f g S ps} {qs : List (Cut (STw p I))}

lemma Ready.comp (hf : f.Ready S) (hg : g.Ready S) : (f.comp g).Ready S :=
  (ready_comp ..).mpr ⟨hf,hg⟩

lemma Ready.wfAt (hf : f.Ready S) : f.WFAt p :=
  All.imp hf fun _ ha => ha.wfAt

lemma Ready.wf (hf : f.Ready S) : f.WF :=
  hf.wfAt.wf

lemma Ready.admits (hf : f.Ready S) : f.Admits S (f.scuts p) :=
  (admits_scuts ..).mpr hf

lemma Admits.heard (hf : f.Admits S ps) : f.Heard S ps :=
  ⟨hf.ready, fun k hk => (S.restr_scuts_iff.mp hf.restr k hk).listens⟩

lemma Admits.comp (hf : f.Admits S ps) (hg : g.Admits S ps) : (f.comp g).Admits S ps :=
  (admits_comp ..).mpr ⟨hf,hg⟩

lemma Heard.comp (hf : f.Heard S ps) (hg : g.Heard S ps) : (f.comp g).Heard S ps :=
  (heard_comp ..).mpr ⟨hf,hg⟩

lemma Admits.res (hf : f.Admits S ps) (h : S.Restr ps qs) : f.Admits S qs :=
  ⟨hf.ready,hf.restr.trans h⟩

lemma Heard.res (hf : f.Heard S ps) (h : S.Restr ps qs) : f.Heard S qs :=
  ⟨hf.ready, fun k hk => (hf.listens k hk).res h⟩

lemma Ready.heard_zone {r : WZone I} (hf : f.Ready S) (h : ∀ k ∈ f.keys, r.Fits k) :
    f.Heard S (r.scuts p) :=
  ⟨hf,fun k hk => S.listens_zone (h k hk)⟩

lemma Single.admits {k : WKey I} (hs : f.Single k) (hf : f.Ready S) :
    f.Admits S (k.scuts p) :=
  ⟨hf,S.restr (hs.scuts p)⟩

lemma Single.heard {k : WKey I} (hs : f.Single k) (hf : f.Ready S) (h : S.Listens ps k) :
    f.Heard S ps := by
  refine ⟨hf,fun k' hk => ?_⟩
  rcases hs k' hk with rfl|rfl|rfl
  · simp
  · exact h
  · exact h.rev

lemma Single.admits_glob (hs : f.Single .glob) (hf : f.Ready S) :
    f.Admits S ps :=
  (hs.admits hf).res (S.restr_nil _)

lemma Heard.descend (hf : f.Heard S ps) (h : S.Restr ps qs) :
    (f.eval S ps).descend (h x) (h y) = f.eval S qs := by
  induction f with
  | atom a =>
    obtain ⟨ha,hl⟩ := (heard_atom ..).mp hf
    exact ha.isEval.descend h hl
  | id => rw [eval_id, eval_id, Sat.descend_relax, Sat.descend_id]
  | @comp u v w f g ih jh =>
    obtain ⟨hf,hg⟩ := (heard_comp ..).mp hf
    rw [eval_comp, eval_comp, Sat.descend_relax, Sat.descend_comp _ _ _ (h v), ih hf, jh hg]

lemma Admits.descend (hf : f.Admits S ps) (h : S.Restr ps qs) :
    (f.eval S ps).descend (h x) (h y) = f.eval S qs :=
  hf.heard.descend h

open _root_.CategoryTheory CategoryTheory

@[reassoc]
lemma Heard.res_eval (hf : f.Heard S ps) (h : S.Restr ps qs) (u v) (w) :
    (S.res x h).app u ≫ (f.eval S qs).app u v w =
      (f.eval S ps).app u v w ≫ (S.res y h).app v :=
  (Sat.descend_eq_iff ..).mp (hf.descend h) ..

@[reassoc]
lemma Admits.res_eval (hf : f.Admits S ps) (h : S.Restr ps qs) (u v) (w) :
    (S.res x h).app u ≫ (f.eval S qs).app u v w =
      (f.eval S ps).app u v w ≫ (S.res y h).app v :=
  hf.heard.res_eval ..

/-- Evaluation as arrow on the full sheaf. -/
abbrev evalX (f : WOp x y) (S : Sense R p I) :
    Sat (S.X x) (S.X y) (STw.ofTT p f.cost) :=
  f.eval S []

lemma Heard.qslot_eval (hf : f.Heard S []) :
    (f.evalX S).qslot ps = f.eval S ps := by
  ext1 u v w
  rw [← cancel_epi ((S.π x ps).app u), Sat.π_qslot]
  have hh := hf.res_eval (S.restr_nil ps) u v w
  rw [S.res_nil, S.res_nil] at hh
  exact hh.symm

lemma Admits.qslot_eval (hf : f.Admits S []) :
    (f.evalX S).qslot ps = f.eval S ps :=
  hf.heard.qslot_eval

end WOp
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
