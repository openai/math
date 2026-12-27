module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.PtZone
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Stack.StackRel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Land
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Vote.Seat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TranslationSteps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SquarePt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PtPMat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WExtend
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatOps

/-!
# Sensor naturality for cell bridges

We need external tensor comparisons and support enlargements, on regular slots
without width hypotheses. Here we show compatibility with operations, and
do so generally for `Heard` word operations.

The single-zone result from `PtZone` is not by itself enough: e.g., we can
have arch markers at multiple axes and need operations active on each.
We use regularity for **all words**, and then pass one atom at a time.
The active zone is read using whichever pin is longer (since `Heard`
doesn't use a specific length).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Core
open _root_.CategoryTheory CategoryTheory P2 P3 Log SharedCat

variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I J K : Type} [Finite I] [LinearOrder I]
    [Finite J] [LinearOrder J] [Finite K] [LinearOrder K]
variable {S : Sense R p I}
variable {B : AxBlock (Refinement.Axis 0) J} {C : AxBlock (Refinement.Axis 0) K}
variable {ps : List (Cut (STw p I))} {qs : List (Cut (STw p J))}
    {ls : List (Cut (STw p K))}

section
variable {x y z : Wrd I} {T : Sense R p J}

private lemma pt_relax_eq {d e : STw p I}
    (f : Sat (S.slot x ps) (S.slot y ps) d) (v : Pt (S.slot x ps))
    (h : d ≤ e) (he : d = e) :
    (f.relax h).pt v = f.pt v := by subst e; rfl

private lemma pt_id (v : Pt (S.slot x ps)) :
    ((WOp.id x).eval S ps).pt v = v := by
  rw [WOp.eval_id, pt_relax_eq, Sat.pt_id]
  simp

private lemma pt_comp (f : WOp x y) (g : WOp y z) (v : Pt (S.slot x ps)) :
    ((f.comp g).eval S ps).pt v = (g.eval S ps).pt ((f.eval S ps).pt v) := by
  rw [WOp.eval_comp, pt_relax_eq, Sat.pt_comp]
  simp

private lemma commonZone (e : I ↪ J) {k : WKey I}
    (hk : k.WFAt p) (hs : S.Listens ps k) (ht : T.Listens qs (k.reaxis e)) :
    ∃ r : WZone I, r.WFAt p ∧ r.Fits k ∧
      S.Restr (r.scuts p) ps ∧ T.Restr ((r.reaxis e).scuts p) qs := by
  obtain ⟨s,hs⟩ := hs
  obtain ⟨t,ht⟩ := ht
  refine ⟨(k.withPin (max s t)).zone, ?_, ⟨_, le_rfl⟩, ?_, ?_⟩
  · exact (WKey.wfAt_zone ..).mpr (hk.withPin _)
  · rw [WKey.scuts_zone]
    exact (S.restr_withPin (le_max_left ..)).trans hs
  · rw [WKey.reaxis_zone, WKey.reaxis_withPin, WKey.scuts_zone]
    exact (T.restr_withPin (le_max_right ..)).trans ht

/-- Pass a zone-compatible point map through operations. -/
private lemma pass (e : I ↪ J) (τ : TMap (STw p I) (STw p J))
    (A : Wrd I → Wrd J)
    (op : ∀ {x y}, WOp x y → WOp (A x) (A y))
    (push : ∀ {x}, Pt (S.slot x ps) → Pt (T.slot (A x) qs))
    (degree : ∀ {x} (v : Pt (S.slot x ps)), (push v).deg = τ v.deg)
    (lin : τ.lin = LegTwist.extendHom e)
    (identity : ∀ x, op (.id x) = .id _)
    (comp : ∀ {x y z} (f : WOp x y) (g : WOp y z), op (f.comp g) = (op f).comp (op g))
    (keys : ∀ {x y} (f : WOp x y), (op f).keys = f.keys.map (WKey.reaxis e))
    (cost : ∀ {x y} (f : WOp x y), (op f).cost = f.cost.extend e)
    (zone : ∀ {x y} (f : WOp x y) (r : WZone I), r.WFAt p →
      S.Restr (r.scuts p) ps → T.Restr ((r.reaxis e).scuts p) qs →
      f.Ready S → (op f).Ready T →
      (∀ k ∈ f.keys, r.Fits k) → (∀ k ∈ (op f).keys, (r.reaxis e).Fits k) →
      LegTwist.extendHom e (STw.ofTT p f.cost) ≤ STw.ofTT p (op f).cost →
      ∀ v, push ((f.eval S ps).pt v) ≤ ((op f).eval T qs).pt (push v))
    (f : WOp x y) (hf : f.Heard S ps) (hg : (op f).Heard T qs)
    (v : Pt (S.slot x ps)) :
    push ((f.eval S ps).pt v) = ((op f).eval T qs).pt (push v) := by
  induction f with
  | id => rw [identity, pt_id, pt_id]
  | comp f g ih jh =>
    rw [comp] at hg ⊢
    rw [WOp.heard_comp] at hf hg
    rw [pt_comp, pt_comp, jh hf.2 hg.2, ih hf.1 hg.1]
  | atom a =>
    have hrdy : a.Ready S := hf.ready
    obtain ⟨r,hr,hk,hs,ht⟩ := commonZone e hrdy.wfAt.key
      (hf.listens _ (List.mem_singleton.mpr rfl))
      (hg.listens _ (by rw [keys]; exact List.mem_singleton.mpr rfl))
    apply Pt.eq_of_le
    · refine zone _ r hr hs ht hf.ready hg.ready ?_ ?_ ?_ _
      · exact List.forall_mem_singleton.mpr hk
      · rw [keys]; exact List.forall_mem_singleton.mpr (hk.reaxis _)
      · rw [cost, STw.ofTT_extend]; exact le_rfl
    · rw [degree, Sat.deg_pt, Sat.deg_pt, degree, τ.add,
        lin, cost, STw.ofTT_extend]
      rfl

end

/-- Slots for growing the support. Regularity and comparisons throughout. -/
structure JointGrow (S : Sense R p I) (e : I ↪ J) (h : S.B.Sub e B)
    (ps : List (Cut (STw p I))) (qs : List (Cut (STw p J))) : Prop where
  src (x) : QSlot.Regular (S.X x) ps
  tgt (y) : QSlot.Regular ((S.withB B).X y) qs
  desc (x) : (S.grow e h x).Descends ps qs

namespace JointGrow
variable {e : I ↪ J} {h : S.B.Sub e B} (d : JointGrow S e h ps qs)
    {x x' : Wrd I} {f : WOp x x'}

abbrev lift (x : Wrd I) :=
  (S.grow e h x).qslot (d.desc x)

theorem pt (hf : f.Heard S ps) (hg : (f.reaxis e).Heard (S.withB B) qs)
    (v : Pt (S.slot x ps)) :
    (d.lift x').pt ((f.eval S ps).pt v) =
      ((f.reaxis e).eval (S.withB B) qs).pt ((d.lift x).pt v) := by
  refine pass e (LegTwist.inflateTMap S.ref e) (fun x => x.reaxis e) (fun f => f.reaxis e)
    (fun {x} => (d.lift x).pt)
    (fun _ => rfl) rfl (fun _ => rfl) (fun _ _ => rfl)
    (fun f => f.keys_reaxis _) (fun f => f.cost_reaxis e)
    ?_ f hf hg v
  intro x y g r hr hs ht a b k l c u
  exact S.pt_eval_grow_le e h (d.src x) (d.desc x) (d.desc y) hr hs ht a b k l
    (fun _ _ => g.testMat_reaxis ..) le_rfl le_rfl c u

theorem rel (hf : f.Heard S ps) (hg : (f.reaxis e).Heard (S.withB B) qs) :
    (d.lift x).Rel (d.lift x') (f.eval S ps) ((f.reaxis e).eval (S.withB B) qs) :=
  Txn.rel_pt (LegTwist.inflateTMap_rays _ _ _)
    (((S.withB B).isPMat _).qslot (d.tgt _)).toIsWeak
    ((S.isPMat _).qslot (d.src _)).spannedHigh
    ((S.isPMat _).qslot (d.src _)).spannedHigh
    (fun v => (d.pt hf hg v).ge)
end JointGrow

/-- Slots for stacking. -/
structure JointStack (S : Sense R p I) (i : I ↪ K) (j : J ↪ K)
    (h : S.B.Sub i C) (k : B.Sub j C) (hd : Disjoint S.B.s B.s)
    (ps : List (Cut (STw p I))) (qs : List (Cut (STw p J))) (ls : List (Cut (STw p K))) :
    Prop where
  left (x) : QSlot.Regular (S.X x) ps
  right (y) : QSlot.Regular ((S.withB B).X y) qs
  both (z) : QSlot.Regular ((S.withB C).X z) ls
  desc (x y) : (S.stack i j h k hd x y).Descends ps qs ls

namespace JointStack
variable {i : I ↪ K} {j : J ↪ K} {h : S.B.Sub i C} {k : B.Sub j C}
    {hd : Disjoint S.B.s B.s}
    (d : JointStack S i j h k hd ps qs ls)
    {x x' : Wrd I} {f : WOp x x'} {y y' : Wrd J} {g : WOp y y'}

abbrev lift (x : Wrd I) (y : Wrd J) :=
  (S.stack i j h k hd x y).qslot (d.desc x y)

variable (v : Pt (S.slot x ps)) (w : Pt ((S.withB B).slot y qs))

private lemma pt_left (hf : f.Heard S ps)
    (hl : ((f.reaxis i).right (y.reaxis j)).Heard (S.withB C) ls) :
    (d.lift x' y).pt ((f.eval S ps).pt v) w =
      (((f.reaxis i).right (y.reaxis j)).eval (S.withB C) ls).pt ((d.lift x y).pt v w) := by
  refine pass i ((LegTwist.joinMap S.ref i j).right w.deg)
    (fun x => x.reaxis i * y.reaxis j)
    (fun f => (f.reaxis i).right (y.reaxis j))
    (fun {x} v => (d.lift x y).pt v w)
    (fun _ => rfl) rfl (fun _ => rfl) (fun _ _ => rfl)
    (fun _ => by rw [WOp.keys_right, WOp.keys_reaxis])
    (fun _ => by rw [WOp.cost_right, WOp.cost_reaxis])
    ?_ f hf hl v
  intro x x' g r hr hs ht a b l m c u
  exact S.pt_eval_stack_left_le i j h k hd
    (d.left x) (d.right y) (d.desc x y) (d.desc x' y)
    hr hs ht a b l m (fun _ _ => by rw [WOp.testMat_right, WOp.testMat_reaxis])
    le_rfl le_rfl c u w

private lemma pt_right (hg : g.Heard (S.withB B) qs)
    (hl : ((g.reaxis j).left (x.reaxis i)).Heard (S.withB C) ls) :
    (d.lift x y').pt v ((g.eval (S.withB B) qs).pt w) =
      (((g.reaxis j).left (x.reaxis i)).eval (S.withB C) ls).pt ((d.lift x y).pt v w) := by
  refine pass j ((LegTwist.joinMap S.ref i j).left v.deg)
    (fun y => x.reaxis i * y.reaxis j)
    (fun g => (g.reaxis j).left (x.reaxis i))
    (fun {y} => (d.lift x y).pt v)
    (fun _ => rfl) rfl (fun _ => rfl) (fun _ _ => rfl)
    (fun _ => by rw [WOp.keys_left, WOp.keys_reaxis])
    (fun _ => by rw [WOp.cost_left, WOp.cost_reaxis])
    ?_ g hg hl w
  intro y y' g r hr hs ht a b l m c u
  exact S.pt_eval_stack_right_le i j h k hd
    (d.right y) (d.left x) (d.desc x y) (d.desc x y')
    hr hs ht a b l m (fun _ _ => by rw [WOp.testMat_left, WOp.testMat_reaxis])
    le_rfl le_rfl c u v

variable (hf : f.Heard S ps) (hg : g.Heard (S.withB B) qs)
    (hl : ((f.reaxis i).tensor (g.reaxis j)).Heard (S.withB C) ls)
include hf hg hl

theorem pt :
    (d.lift x' y').pt ((f.eval S ps).pt v) ((g.eval (S.withB B) qs).pt w) =
      (((f.reaxis i).tensor (g.reaxis j)).eval (S.withB C) ls).pt ((d.lift x y).pt v w) := by
  unfold WOp.tensor at hl ⊢
  rw [WOp.heard_comp] at hl
  rw [pt_comp, d.pt_right _ _ hg hl.2, d.pt_left _ _ hf hl.1]

theorem rel :
    (d.lift x y).Rel (d.lift x' y')
      (f.eval S ps) (g.eval (S.withB B) qs)
      (((f.reaxis i).tensor (g.reaxis j)).eval (S.withB C) ls) :=
  Stack.rel_pt (LegTwist.joinMap_left_rays _ _ _ _) (LegTwist.joinMap_right_rays _ _ _ _)
    (((S.withB C).isPMat _).qslot (d.both _)).toIsWeak
    ((S.isPMat _).qslot (d.left _)).spannedHigh
    (((S.withB B).isPMat _).qslot (d.right _)).spannedHigh
    ((S.isPMat _).qslot (d.left _)).spannedHigh
    (((S.withB B).isPMat _).qslot (d.right _)).spannedHigh
    (fun v w => (d.pt v w hf hg hl).ge)
end JointStack

/-! ## Squares at matching twists -/

open QSlot
variable {ps' : List (Cut (STw p I))} {qs' : List (Cut (STw p J))}
    {ls' : List (Cut (STw p K))}
variable {x x' : STw p I} {y y' : STw p J} {z z' : STw p K}

namespace JointGrow
variable {e : I ↪ J} {h : S.B.Sub e B} (d : JointGrow S e h ps qs)
    {u u' : Wrd I} {f : WOp u u'}
    (m : LegTwist.inflateTMap S.ref e x = y)
    (m' : LegTwist.inflateTMap S.ref e x' = y')

def iso (u : Wrd I) :
    (Obj.change (S.enlarge h.subset)).obj (seat (S.X u) x ps) ≅
      seat ((S.withB B).X (u.reaxis e)) y qs :=
  (d.lift u).land _ _ m

theorem vote (hf : S.Vote ps x x' f)
    (hg : (S.withB B).Vote qs y y' (f.reaxis e)) :
    (d.iso m u).hom ≫ hg.arrow =
      (Obj.change (S.enlarge h.subset)).map hf.arrow ≫ (d.iso m' u').hom :=
  ((d.rel hf.heard hg.heard).land m m' hf.cost hg.cost).symm

theorem step (d' : JointGrow S e h ps' qs') (u : Wrd I)
    (a : Step (S.X u) x ps x' ps')
    (b : Step ((S.withB B).X (u.reaxis e)) y qs y' qs') :
    (d.iso m u).hom ≫ b.arrow =
      (Obj.change (S.enlarge h.subset)).map a.arrow ≫ (d'.iso m' u).hom := by
  subst y y'
  exact (Txn.step_comm (LegTwist.inflateTMap_rays _ _ _)
    (S.isPMat u).conc_high ((S.withB B).isPMat _).toIsWeak (d.src u)
    ((S.grow e h u).natRel_π (d.desc u))
    ((S.grow e h u).natRel_π (d'.desc u)) a b).symm
end JointGrow

namespace JointStack
variable {i : I ↪ K} {j : J ↪ K} {h : S.B.Sub i C} {k : B.Sub j C}
    {hd : Disjoint S.B.s B.s} (d : JointStack S i j h k hd ps qs ls)
    {u u' : Wrd I} {v v' : Wrd J} {f : WOp u u'} {g : WOp v v'}
    (m : LegTwist.joinMap S.ref i j x y = z)
    (m' : LegTwist.joinMap S.ref i j x' y' = z')

def iso (u : Wrd I) (v : Wrd J) :
    (S.tensor h k hd).day.obj (seat (S.X u) x ps) (seat ((S.withB B).X v) y qs) ≅
      seat ((S.withB C).X (u.reaxis i * v.reaxis j)) z ls :=
  (d.lift u v).land _ _ _ m

theorem vote (hf : S.Vote ps x x' f)
    (hg : (S.withB B).Vote qs y y' g)
    (hl : (S.withB C).Vote ls z z' ((f.reaxis i).tensor (g.reaxis j))) :
    (d.iso m u v).hom ≫ hl.arrow =
      (S.tensor h k hd).day.map hf.arrow hg.arrow ≫ (d.iso m' u' v').hom := by
  subst z z'
  exact ((d.rel hf.heard hg.heard hl.heard).comm _ _ _ _ hf.cost hg.cost).symm

theorem step (d' : JointStack S i j h k hd ps' qs' ls') (u : Wrd I) (v : Wrd J)
    (a : Step (S.X u) x ps x' ps')
    (b : Step ((S.withB B).X v) y qs y' qs')
    (c : Step ((S.withB C).X (u.reaxis i * v.reaxis j)) z ls z' ls') :
    (d.iso m u v).hom ≫ c.arrow =
      (S.tensor h k hd).day.map a.arrow b.arrow ≫ (d'.iso m' u v).hom := by
  subst z z'
  exact (Stack.step_comm (LegTwist.joinMap_left_rays _ _ _ _)
    (LegTwist.joinMap_right_rays _ _ _ _)
    (Stack.slotEpi_day _ (S.isPMat u) ((S.withB B).isPMat v))
    ((S.withB C).isPMat _).toIsWeak
    (d.left u) (d.right v)
    ((S.stack i j h k hd u v).natRel_π (d.desc u v))
    ((S.stack i j h k hd u v).natRel_π (d'.desc u v)) a b c).symm
end JointStack

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Core
