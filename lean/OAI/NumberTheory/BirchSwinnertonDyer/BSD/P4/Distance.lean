module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station.Bundle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RouteOps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pledge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Model.Ops
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalClosure
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp.MacroAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station.Derived
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp.MacroGlobal


@[expose] public noncomputable section

/-! ## Zero-fee single-gate ledger. -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4

open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Log

variable {α I : Type}
variable {R : Realization} [R.World] {b : Budget α} {B : α → AxBlock ℝ I}
variable {T : Type} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
variable [Finite I] [LinearOrder I] {D : Dial b I T}


open Filter

/-- Shelf on a slot. -/
abbrev cabin (R : Realization) [R.World] (B : α → AxBlock ℝ I)
    (D : Dial b I T) (ps : List (Cut T)) (x : α → Wrd I) :=
  Scan.shelf D (fun s : Sonde R b B => s.sense.slot (x s.i) (s.cuts D ps))

namespace Station

variable {S : Station R B D}
variable {ps : List (Cut T)} {k : Gate b I}
variable {x y z u : α → Wrd I}
variable {f g : ∀ i, WOp (x i) (y i)} {j : ∀ i, WOp (y i) (z i)}
  {r : ∀ i, WOp (y i) (x i)}

namespace Pledge

variable (p : S.Pledge ps 0 f)

/-- Sensed section operation at equal twists. -/
abbrev play (t : T) : cabin R B D ps x t ⟶ cabin R B D ps y t :=
  p.arrow.app t t (add_zero t).le

lemma ap (hf : S.Has ps 0 f) (t : T) :
    (p.src.rig t).ap (p.tgt.rig t) ((Γmap (S.eval0 ps f)).app t) = p.play t :=
  hf.ap_app ..

lemma high_play (h : ∀ᶠ t in D.rays.high, (p.src.rig t).Lift (p.tgt.rig t) (p.play t)) :
    S.Has ps 0 f := by
  apply p.high
  filter_upwards [h] with t ht
  exact p.post (add_zero _).ge (add_zero _).le ht

lemma high_post (hj : S.Has ps 0 j) (mono : IsSplitMono (S.eval0 ps j))
    (h : ∀ᶠ t in D.rays.high, (p.src.rig t).Lift (hj.tgt.rig t) (p.play t ≫ hj.pledge.play t)) :
    S.Has ps 0 f := by
  apply p.high_play
  filter_upwards [h] with t ht
  have : IsSplitMono ((Γmap (S.eval0 ps j)).app t) :=
    inferInstanceAs (IsSplitMono (((evaluation T _).obj t ⋙ sections I _).map (S.eval0 ps j)))
  apply ((p.tgt.rig t).lsm_ap (hj.tgt.rig t) ((Γmap (S.eval0 ps j)).app t)).lift_of_comp
  rw [hj.pledge.ap hj]
  exact ht

end Pledge

/-- Candidate for lifting a zero-fee operation at a single gate. -/
structure Ledger (S : Station R B D) (k : Gate b I)
    {x y : α → Wrd I} (f : ∀ i, WOp (x i) (y i)) : Prop where
  wf : k.WF
  src : S.Valid x
  tgt : S.Valid y
  fair (i) : (f i).Fair (k.key i)

lemma Works.ledger (hf : S.Works k 0 f) : S.Ledger k f where
  wf := hf.wf
  src := hf.src
  tgt := hf.tgt
  fair i := ⟨hf.single i, hf.avail i, by simpa only [map_zero] using hf.cost i⟩

variable [S.Standard]

namespace Ledger

variable (p : S.Ledger k f)

include p

lemma pledge : S.Pledge (k.cuts D) 0 f :=
  ⟨S.gate p.wf p.src, S.gate p.wf p.tgt,
    fun i => by simpa only [map_zero] using (p.fair i).cost,
    fun s => (p.fair _).single.admits_gate s D (p.fair _).avail⟩

lemma right (hu : S.Valid u) : S.Ledger k (fun i => (f i).right (u i)) :=
  ⟨p.wf, S.valid_mul p.src hu, S.valid_mul p.tgt hu, fun i => (p.fair i).right _⟩

omit [S.Standard] in
lemma comp (q : S.Ledger k j) : S.Ledger k (fun i => (f i).comp (j i)) :=
  ⟨p.wf,p.src,q.tgt,fun i => (p.fair i).comp (q.fair i)⟩

lemma works (h : ∀ w, S.Valid w → S.Has (k.cuts D) 0 (fun i => (f i).right (w i))) :
    S.Works k 0 f :=
  .mk' p.wf p.src p.tgt (fun i => (p.fair i).single) (fun i => (p.fair i).avail) h

lemma replace (hg : S.Works k 0 g)
    (he : ∀ i p l, (f i).mat p l = (g i).mat p l) :
    S.Works k 0 f :=
  hg.replace (fun i => (p.fair i).single) (fun i => (p.fair i).avail)
    p.pledge.cost (fun _ _ _ _ => (he ..).symm)

lemma comp_play (q : S.Ledger k j) (t) :
    (p.comp q).pledge.play t = p.pledge.play t ≫ q.pledge.play t :=
  funext fun s => (p.fair _).app_comp s.sense _ (q.fair _) _

lemma play_eq (q : S.Ledger k g)
    (he : ∀ i p l, (k.key i).Labels l → (f i).mat p l = (g i).mat p l)
    (t) : p.pledge.play t = q.pledge.play t := by
  funext s
  change (p.fair _).app s.sense (s.cuts D _) (s.tw D t) = (q.fair _).app s.sense _ _
  rw [Sonde.cuts_gate]
  exact (p.fair _).app_eq _ _ (p.wf.key_wfAt ..) (he _ _) _

omit p in
lemma play_id (hk : k.WF) (hx : S.Valid x) (t) :
    (S.id hk hx).ledger.pledge.play t = 𝟙 _ := by
  rw [← Pledge.ap _ (S.id hk hx).has, (S.gate hk hx).eval0_id]
  rw [Γmap, CategoryTheory.Functor.map_id, NatTrans.id_app]
  exact Rig.ap_id _

lemma play_inv (q : S.Ledger k r)
    (he : ∀ i p l, (k.key i).Labels l → (r i).mat p l * (f i).mat p l = 1) (t) :
    p.pledge.play t ≫ q.pledge.play t = 𝟙 _ := by
  rw [← p.comp_play q, ← play_id p.wf p.src]
  exact (p.comp q).play_eq (S.id p.wf p.src).ledger (by simpa) _

lemma mono_play (q : S.Ledger k r)
    (he : ∀ i p l, (k.key i).Labels l → (r i).mat p l * (f i).mat p l = 1)
    (t) (s : Sonde R b B) : Mono (p.pledge.play t s) :=
  SplitMono.mono ⟨q.pledge.play t s, congrFun (p.play_inv q he t) s⟩

lemma has_inv (hr : S.Works k 0 r)
    (he : ∀ i p l, (k.key i).Labels l → (r i).mat p l * (f i).mat p l = 1)
    (hi : IsIso (S.eval0 (k.cuts D) r)) :
    S.Has (k.cuts D) 0 f := by
  apply p.pledge.high_post hr.has (by infer_instance)
  refine Eventually.of_forall fun t => ?_
  rw [p.play_inv hr.ledger he]
  exact Rig.lift_id _

lemma works_inv (hr : S.Works k 0 r)
    (he : ∀ i p l, (k.key i).Labels l → (r i).mat p l * (f i).mat p l = 1)
    (hi : ∀ w, S.Valid w →
      IsIso (S.eval0 (k.cuts D) (fun i => (r i).right (w i)))) :
    S.Works k 0 f :=
  p.works fun w hw => (p.right hw).has_inv (hr.right hw)
    (fun i p l hl => by rw [WOp.mat_right, WOp.mat_right, ← Matrix.mul_kronecker_mul,
      he _ _ _ hl, one_mul, Matrix.one_kronecker_one]) (hi w hw)

end Ledger
end Station
end BSD.P4


/-! ## Long-range cutoff changes and Betti operations.

The long-range portion of `Station.Ports` besides cutoff changes
is Betti on archimedean pins. We reduce this to an inversion
problem: invert cutoff on an arch pin, when the ratio of duration
to both cutoffs is polynomial.
-/
namespace BSD.P4
open P2 SharedCat Log BSD.Bound Rail Route

variable {I α : Type}
variable {R : Realization} [R.World] {b : Budget α} {B : α → AxBlock ℝ I}

namespace ModelPlan.Valid

variable {M : ModelPlan} {a : Letter} {j : I} {c d : α → ℝ}
    (h : M.Valid b B (fun i => .ins a j (c i)))
include h

lemma light_ins : b.Light := by
  rcases isEmpty_or_nonempty α with _|⟨⟨i⟩⟩
  · exact b.light_finite
  · exact h.weight.resolve_right fun k => absurd (k i) (by simp)

lemma lin_ins : Lin b.u c := h.ctrl.radius.of_le' (fun _ => le_rfl)

lemma change_ins (hd : Lin b.u d) : M.Valid b B (fun i => .ins a j (d i)) :=
  ⟨h.allows, .ins _ _ hd, fun i => by simpa using h.accepts i, .inl h.light_ins⟩

omit h in
lemma change_focus {L : Type} {x : WW L} (hx : M.Valid b B (fun i => x.focus j (c i)))
    (hd : Lin b.u d) : M.Valid b B (fun i => x.focus j (d i)) :=
  ⟨hx.allows, .focus _ _ hd, fun i => by simpa using hx.accepts i, by simpa using hx.weight⟩

end ModelPlan.Valid

namespace Letter

private def walk (x y t : ℝ) := max (x - t) (min y (x + t))

private lemma walk_first (x y) : walk x y 0 = x := by simp [walk]

private lemma walk_last (x y t) (h : |x - y| ≤ t) : walk x y t = y := by
  rw [abs_le] at h
  rw [walk, min_eq_left (by linarith), max_eq_right (by linarith)]

private lemma walk_bound (x y t : ℝ) (ht : 0 ≤ t) :
    |walk x y t| ≤ |x| + |y| := by
  rw [walk, abs_le]
  constructor
  · refine le_max_of_le_right (le_min ?_ ?_) <;> linarith [neg_le_abs x, neg_le_abs y,
      abs_nonneg x, abs_nonneg y]
  · refine max_le ?_ (min_le_of_left_le ?_) <;> linarith [le_abs_self x, le_abs_self y,
      abs_nonneg x, abs_nonneg y]

private lemma walk_step (x y t : ℝ) : |walk x y t - walk x y (t+1)| ≤ 1 := by
  rw [walk,walk,abs_le]
  grind

private lemma walk_before {a : Letter} {x y t u : ℝ}
    (h : a.Before x y) (ht : 0 ≤ t) (hu : t ≤ u) :
    a.Before (walk x y t) (walk x y u) := by
  unfold Before walk at *
  grind

lemma walkway {a : Letter} (hb : b.Light) {c d}
    (hc : Lin b.u c) (hd : Lin b.u d) (h : ∀ i, a.Before (c i) (d i)) :
    ∃ n : α → ℕ, ∃ f : Node n → ℝ, Poly b.v (fun i => n i) ∧ Lin (nb b n).u f ∧
      (fun i => f (head n i)) = c ∧ (fun i => f (tail n i)) = d ∧
      (∀ q, a.Before (c q.1) (f q)) ∧
      (∀ e, a.Before (f (prev e)) (f (post e))) ∧
      (∀ e, |f (prev e) - f (post e)| ≤ 1) := by
  let n i := ⌈|c i - d i|⌉₊
  refine ⟨n, fun q => walk (c q.1) (d q.1) q.2.val, hb.poly_iff.mpr ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (((hc.sub hd).abs.add (.const _ 1)).of_le' ?_).poly
    intro i
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact (Nat.ceil_lt_add_one (abs_nonneg _)).le
  · exact ((hc.abs.add hd.abs).comp Sigma.fst).of_le'
      (fun q => walk_bound _ _ _ (Nat.cast_nonneg _))
  · funext i
    simpa using walk_first (c i) (d i)
  · exact funext fun i => walk_last _ _ _ (Nat.le_ceil _)
  · intro q
    simpa only [walk_first] using walk_before (h q.1) le_rfl (Nat.cast_nonneg q.2.val)
  · intro e
    exact walk_before (h _) (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.le_succ _))
  · intro e
    dsimp only
    rw [Nat.cast_add, Nat.cast_one]
    exact walk_step ..

end Letter

/-- Pole weights for a joint word, with sign specified by `a` (Letter used only as
a direction: its primary doesn't matter). -/
def WW.Headed (u : WW Unit) (a : Letter) (n : ℕ) : Prop :=
  if a.neg then u.coeff.DRWeights (-(n : ℤ)) 0 else u.coeff.DRWeights 0 n

/-- Like ballast, with given height (even zero). -/
def Letter.ballastN (a : Letter) (n : ℕ) : WW Unit :=
  (WW.atom a.complement ()).repeated n

theorem Letter.headed (a : Letter) : (WW.atom a ()).Headed a a.height := by
  rcases a with ⟨A,_|_⟩
  · exact A.height_spec
  · exact A.height_spec.dual

lemma WW.Headed.compensate {u : WW Unit} {a : Letter} {n : ℕ} (h : u.Headed a n) :
    (u * a.ballastN n).Headed a.complement n := by
  rcases a with ⟨A,_|_⟩
  · change u.coeff.DRWeights 0 n at h
    have := h.tensor ((WW.atom (.minus .tate) ()).repeated_weights n Coeff.DRWeights.tate.dual)
    simpa only [mul_neg_one, zero_add, add_neg_cancel] using! this
  · change u.coeff.DRWeights (-(n : ℤ)) 0 at h
    have := h.tensor ((WW.atom (.plus .tate) ()).repeated_weights n Coeff.DRWeights.tate)
    simpa only [mul_one, neg_add_cancel, zero_add] using! this

namespace WOp
variable {a : Letter} (j : I) {c d : ℝ}

/-- Grouped word cutoff change (in particular compensated change
when applied to a word with ballast). -/
def crosscut (u : WW Unit) (j : I) (c d : ℝ) : WOp (u.focus j c) (u.focus j d) :=
  (WAtom.coeff _ _ 1).op

lemma mat_crosscut (u : WW Unit) (p : Nat.Primes) (g : I → GQ) :
    (crosscut u j c d).mat p g = 1 := Matrix.castInt_one ..

lemma fair_crosscut {u : WW Unit} {n : ℕ} (hu : u.Headed a n) (h : a.Before c d) :
    (crosscut u j c d).Fair .glob := by
  refine ⟨by simp [crosscut, Single], focus_avail u j ?_, by simp [crosscut]⟩
  rcases a with ⟨A,_|_⟩
  · exact .inl ⟨_,h,hu⟩
  · exact .inr ⟨_,h,hu⟩

lemma fair_cutoff (h : a.Before c d) : (cutoff a j c d).Fair .glob :=
  ⟨by simp [Single], cutoff_avail _ h, by simp⟩

lemma fair_reverse (h : a.Before c d) : (reverse a j c d).Fair .glob :=
  ⟨by simp [Single], reverse_avail _ h, by simp⟩

end WOp

namespace Model

open Wrd

variable [Finite I] [LinearOrder I] (M : Model R)
variable {a : Letter} (j : I) {c d : α → ℝ}

variable {u : WW Unit} {m : ℕ}

/-- Joint cutoff change, with the given pole bounds; this handles the
compensated reverse as well (use `hu.compensate`). -/
theorem slide_cutoff (light : b.Light) (lc : Lin b.u c) (ld : Lin b.u d)
    (hu : u.Headed a m)
    (h : ∀ i, a.Before (c i) (d i))
    (hc : M.Valid b B (fun i => u.focus j (c i))) :
    (M.station b B).Works .glob 0 (fun i => .crosscut u j (c i) (d i)) := by
  obtain ⟨n,f,hn,lin,start,rfl,hf,step,bd⟩ := Letter.walkway light lc ld h
  have hv := (hc.comp Sigma.fst).change_focus lin
  refine works_path (x := fun i => u.focus j (c i)) (f := fun q => .crosscut u j _ _)
    hn hv (fun q => WOp.fair_crosscut j hu (hf q)) ?_
    ((M.shortWorks _ _).refocus u j (lin.comp prev) (lin.comp post)
      ⟨1,bd⟩ (hv.comp prev) (hv.comp post)
      (fun i => (WOp.fair_crosscut j hu (step i)).avail)) ?_
  · refine (M.shortWorks _ _).refocus u j lc (lin.comp (head n))
      ⟨0,?_⟩ hc (hv.comp (head n)) (fun i => (WOp.fair_crosscut j hu (hf _)).avail)
    rw [← start]
    simp
  intro e p l
  change _ = (WOp.crosscut u j (f (prev e)) (f (post e))).mat p l * _
  rw [WOp.mat_crosscut, WOp.mat_crosscut, WOp.mat_crosscut]
  exact (Matrix.one_mul _).symm

/-- Arbitrary cutoff change. -/
lemma distance (h : ∀ i, a.Before (c i) (d i))
    (hc : M.Valid b B (fun i => .ins a j (c i)))
    (hd : M.Valid b B (fun i => .ins a j (d i))) :
    (M.station b B).Works .glob 0 (fun i => .cutoff a j (c i) (d i)) :=
  M.slide_cutoff j hc.light_ins hc.lin_ins hd.lin_ins a.headed h hc

/-- Arbitrary compensated reverse change. -/
lemma distance_reverse (h : ∀ i, a.Before (c i) (d i))
    (hc : M.Valid b B (fun i => ins a j (c i) * a.ballast.focus j (c i)))
    (hd : M.Valid b B (fun i => ins a j (d i) * a.ballast.focus j (d i))) :
    (M.station b B).Works .glob 0 (fun i => .reverse a j (c i) (d i)) :=
  M.slide_cutoff j hc.of_mul_left.light_ins hd.of_mul_left.lin_ins hc.of_mul_left.lin_ins
    a.headed.compensate (by simpa) hd

end Model

namespace WOp

variable (a : Letter) (j : I) (c d : ℝ) (t : Cut ℝ)

abbrev exitBetti := (WAtom.bettiOut (.ins a j c) j t).op
abbrev enterBetti := (WAtom.bettiIn (.ins a j c) j t).op

/-- Arch switch (c to d). -/
def turn := (exitBetti a j c t).comp (enterBetti a j d t)

@[simp] lemma mat_turn (p : Nat.Primes) (l : I → GQ) : (turn a j c d t).mat p l = 1 := by
  simp [turn, exitBetti, enterBetti, ← map_mul (a.coeff.act p)]

lemma fair_exitBetti : (exitBetti a j c t).Fair (.pin j (.infinite ratInf) t) :=
  ⟨by simp [Single,exitBetti], bettiOut_avail (by simp) _, by simp [exitBetti]⟩
lemma fair_enterBetti : (enterBetti a j c t).Fair (.pin j (.infinite ratInf) t) :=
  ⟨by simp [Single,enterBetti], bettiIn_avail (by simp) _, by simp [enterBetti]⟩
lemma fair_turn : (turn a j c d t).Fair (.pin j (.infinite ratInf) t) :=
  (fair_exitBetti ..).comp (fair_enterBetti ..)

end WOp

namespace Model
open _root_.CategoryTheory CategoryTheory

variable [Finite I] [LinearOrder I] (M : Model R)
variable {a : Letter} (j : I) (s : Cut (Ctrl b.u ℝ)) {c d : α → ℝ}
variable (h : ∀ i, a.Before (c i) (d i))
    (hc : M.Valid b B (fun i => .ins a j (c i)))
    (hd : M.Valid b B (fun i => .ins a j (d i)))

include hc

lemma outLedger :
    (M.station b B).Ledger (.arch j s)
      (fun i => .exitBetti a j (c i) (s.atIndex i)) :=
  ⟨Gate.wf_arch .., hc, ModelPlan.Valid.base _ hc.allows _, fun _ => WOp.fair_exitBetti ..⟩

lemma inLedger :
    (M.station b B).Ledger (.arch j s)
      (fun i => .enterBetti a j (c i) (s.atIndex i)) :=
  ⟨Gate.wf_arch .., ModelPlan.Valid.base _ hc.allows _, hc, fun _ => WOp.fair_enterBetti ..⟩

include hd

lemma turnLedger :
    (M.station b B).Ledger (.arch j s)
      (fun i => .turn a j (c i) (d i) (s.atIndex i)) :=
  ⟨Gate.wf_arch .., hc, hd, fun _ => WOp.fair_turn ..⟩


include h

lemma cw :
    (M.station b B).Works (.arch j s) 0
      (fun i => .cutoff a j (c i) (d i)) :=
  (M.distance j h hc hd).of_glob (Gate.wf_arch ..)

lemma turn_cw :
    (M.station b B).Works (.arch j s) 0
      (fun i => .turn a j (c i) (d i) (s.atIndex i)) :=
  (M.turnLedger j s hc hd).replace (M.cw j s h hc hd) (by simp)

/-- Invertible with right context. -/
abbrev CWFull (M : Model R) (B : α → AxBlock ℝ I) (a : Letter)
    (j : I) (s : Cut (Ctrl b.u ℝ)) (c d : α → ℝ) :=
  ∀ w : α → Wrd I, M.Valid b B w →
    IsIso ((M.station b B).eval0 ((Gate.arch j s).cuts (.ord b I))
      (fun i => (WOp.cutoff a j (c i) (d i)).right (w i)))

lemma turn_ccw (hi : M.CWFull B a j s c d) :
    (M.station b B).Works (.arch j s) 0
      (fun i => .turn a j (d i) (c i) (s.atIndex i)) :=
  (M.turnLedger j s hd hc).works_inv (M.cw j s h hc hd) (by simp) hi


lemma cw_mono (w : α → Wrd I) (hw : M.Valid b B w)
    (t : OTb b I) (p : Sonde R b B) :
    Mono (((M.cw j s h hc hd).has_right hw).pledge.play t p) :=
  ((M.cw j s h hc hd).ledger.right hw).mono_play
    ((M.turnLedger j s hd hc).right hw) (by simp) t p

lemma cw_short (hsc : Slate c s.val) (hsd : Slate d s.val) :
    M.CWFull B a j s c d := by
  have turn : (M.station b B).Works (.arch j s) 0
      (fun i => .turn a j (d i) (c i) (s.atIndex i)) :=
    ((M.shortWorks _ _).bettiOut a j hd s hsd).comp0
      ((M.shortWorks _ _).bettiIn a j hc s hsc)
  intro w hw
  exact ((M.cw j s h hc hd).right hw).isIso (turn.right hw) (by simp) (by simp)


omit h hc hd

private lemma stretch {u c : α → ℝ} (hc : Lin u c) (s : Ctrl u ℝ) :
    ∃ d, Lin u d ∧ c ≤ d ∧ Slate d s := by
  let D i := ell (s i)
  refine ⟨_, hc.max (show Lin u D from s.expLin), fun i => le_max_left .., 1, fun i => ?_⟩
  rw [one_mul]
  refine (le_abs_self _).trans <| (le_add_of_nonneg_left zero_le_one).trans ?_
  rw [← exp_ell]
  exact Real.exp_le_exp.mpr (le_max_right ..)

private lemma duration {u : α → ℝ} (s : Ctrl u ℝ) (le : c ≤ d)
    (h : Poly u (fun i => s i / Real.exp (c i))) :
    Poly u (fun i => s i / Real.exp (d i)) :=
  h.of_le fun i => by
    simp only [abs_div, Real.abs_exp]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (Real.exp_pos _)
      (Real.exp_le_exp.mpr (le i))

lemma ports_of_cwFull (full : ∀ (a : Letter) (j : I) (s : Cut (Ctrl b.u ℝ)) (c d : α → ℝ),
    (∀ i, a.Before (c i) (d i)) →
    M.Valid b B (fun i => .ins a j (c i)) →
    M.Valid b B (fun i => .ins a j (d i)) →
    Poly b.u (fun i => s.val i / Real.exp (c i)) →
    Poly b.u (fun i => s.val i / Real.exp (d i)) →
    M.CWFull B a j s c d) :
    (M.station b B).Ports where
  cutoff _ _ _ _ := M.distance _
  reverse _ _ _ _ := M.distance_reverse _
  bettiOut a j c s hc hp := by
    change M.Valid _ _ _ at hc
    obtain ⟨d,ld,le,sl⟩ := stretch hc.lin_ins s.val
    have hd := hc.change_ins ld
    have turn : (M.station b B).Works (.arch j s) 0
        (fun i => .turn a j (c i) (d i) (s.atIndex i)) := by
      by_cases h : a.neg = true
      · have e : ∀ i, a.Before (d i) (c i) := by simpa [Letter.Before, h] using! le
        exact M.turn_ccw j s e hd hc (full a j s _ _ e hd hc (duration _ le (hp h)) (hp h))
      · exact M.turn_cw j s (by simpa [Letter.Before, h] using! le) hc hd
    exact (M.outLedger j s hc).replace
      (turn.comp0 ((M.shortWorks _ _).bettiOut a j hd s sl)) (by simp [WOp.exitBetti])
  bettiIn a j c s hc hp := by
    change M.Valid _ _ _ at hc
    obtain ⟨d,ld,le,sl⟩ := stretch hc.lin_ins s.val
    have hd := hc.change_ins ld
    have turn : (M.station b B).Works (.arch j s) 0
        (fun i => .turn a j (d i) (c i) (s.atIndex i)) := by
      by_cases h : a.neg = true
      · exact M.turn_cw j s (by simpa [Letter.Before, h] using! le) hd hc
      · have e : ∀ i, a.Before (c i) (d i) := by simpa [Letter.Before, h] using! le
        have pc := hp (by simpa using h)
        exact M.turn_ccw j s e hc hd (full a j s _ _ e hc hd pc (duration _ le pc))
    exact (M.inLedger j s hc).replace
      (((M.shortWorks _ _).bettiIn a j hd s sl).comp0 turn) (by simp [WOp.enterBetti])

end Model
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
