module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Quiet.Basic
public import Mathlib.GroupTheory.FreeGroup.Reduce
import OAI.Analysis.AsymptoticField.Hyperfinite.Hyper.List
import OAI.Analysis.AsymptoticField.SmoothRepresentative.Lift
import OAI.Analysis.AsymptoticField.DescendJet

/-!
# Generating pulses and the prefix deck

Part of the quiet-ball lemma (Paper III RX.u). See `Source`,
`Deck` and `Source.deck`. The delicate point here: we have
near-internal generating pulses and will need near-internal actions
for all words up to some infinite length. To justify a saturation
argument we show that "projecting to a legal action" can be checked
with closed conditions on representatives.
-/

open OAI.Analysis.AsymptoticField AnalyticDisc
open Hyperfinite SmoothRepresentative
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Quiet
open Set Metric Filter IsUltrametricDist
open Analysis.AsymptoticField Asymptotic.Wind
open scoped FastCol Topology Matrix Matrix.Norms.Elementwise

section
/-! ## The alphabet -/

variable [Scale]

/-- Indexing set granting both sorts of generator: original pulse
and synthesized rotation. -/
abbrev Glyph := Bool × ℕ × Token

/-- Letter; negative sign (`false`) for moving backwards. -/
abbrev Letter := Glyph × Bool

instance : Inhabited Token := ⟨Token.id⟩

abbrev Symbol := Hyper Letter

def guest (i : Hyper ℕ) : Symbol := ⌜((true, ↧i, Token.id), true)⌝
def turn (t : Tag) : Symbol := ⌜((false, 0, ↧t), true)⌝

def opposite (a : Letter) : Letter := (a.1, !a.2)
def rev (a : Symbol) : Symbol := ⌜opposite (↧a)⌝

/-- Generating pulses. -/
structure Source (b : Room) where
  play : Symbol → Play
  early : ℝ
  pos : 0 < b.T
  margin : b.T < early
  family : Quiet.Grouped play
  sound (a) : Quiet.Sound b.W b.ε early (play a)
  strong (a) : Strong b ((play a).f 1) ((play a).b 1)
  reverse (a) : (play (rev a)).f 1 = (play a).b 1
  rotate (t) : EqOn ((play (turn t)).f 1) t.pose b.safe

end

section
/-!
## Closure of legality for prefix maps

To play a deep recursion, we will need prefix maps of recursive
depth, not just pulses themselves. First verify that legal prefixes
can be tested by **closed** conditions on representatives.

A legal map has globally unit-rate displacement and determinant
one, and preserves the clamped radius. The displacement admits
smooth representatives with subpower derivatives. We test any
(possibly nonsmooth) representative via existence of such witnesses.
-/

variable [Scale]

variable {b : Room} {f g : AsymptoticVector3 → AsymptoticVector3}

/-- One-sided test. -/
structure Legal (b : Room) (f : AsymptoticVector3 → AsymptoticVector3) : Prop extends Vol U f where
  niAll : NearlyInternal f
  compact : Supported (4 * b.R) f
  rim (x : AsymptoticVector3) : b.rim (f x) = b.rim x

lemma Strong.legal (h : Strong b f g) : Legal b f :=
  ⟨h.toVol, h.niF, h.compact, h.rim⟩

lemma Legal.strong (h : Legal b f) (hb : Legal b g)
    (l : Function.LeftInverse g f) (r : Function.RightInverse g f) :
    Strong b f g :=
  ⟨⟨h.toVol, l, r, h.niAll, hb.niAll, hb.toFine⟩, h.compact, h.rim⟩

private lemma Legal.out (h : Legal b f) {x} (hx : 1 < ‖x‖) : f x = x :=
  h.compact (b.of_not_unit hx)

private lemma Legal.jac (h : Legal b f) (x) : (jacobianWithin univ f x).det = 1 := by
  rcases le_or_gt ‖x‖ 1 with hx | hx
  · exact h.det hx
  have he : f =ᶠ[𝓝 x] id := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with _ hy
    exact h.out hy
  rw [jacobianWithin_congr he, jacobianWithin_id, Matrix.det_one]

private lemma Legal.displ (h : Legal b f) :
    Regular (f - id) ∧ ∀ x, JetBound U (f - id) x 1 := by
  have d : DiscMap 𝓡 univ U (f - id) 1 := by
    intro x _ v hv
    rcases le_or_gt ‖x‖ 1 with hx | hx
    · exact (h.toFine.sub (.id spotUnit)).line hx hv
    refine (((BDisc.const 0).weaken (by simp)).congr fun t ht => ?_)
    have hout : 1 < ‖x + t • v‖ := by
      by_contra! he
      exact hx.not_ge (spotUnit.near he (by
        rw [norm_sub_rev, add_sub_cancel_left, norm_smul]
        exact (mul_le_of_le_one_right (norm_nonneg _) hv).trans_lt ht))
    exact (sub_eq_zero.mpr (h.out hout)).symm
  have z : DiscRegion 𝓡 (univ : Set AsymptoticVector3) U := ⟨spotUnit.region.nhds, by intros; trivial⟩
  have n := h.niAll.sub .id
  exact ⟨d.regOn z n, fun _ => d.cjet z n trivial⟩

abbrev Scene := Fin 3 → ℝ
abbrev Mask := Scene → Scene

/-- The mask descends to the map, on **all** moderates. -/
def Reads (F : Hyper Mask) (f : AsymptoticVector3 → AsymptoticVector3) :=
  ∀ G : RepresentativeSequence Mask, Hyper.mk G = F → RepOn G f univ

lemma reads_of {F : Hyper Mask} {G} (e : Hyper.mk G = F)
    (hr : RepOn G f univ) : Reads F f := fun _ he _ _ _ hx =>
  (hr trivial hx).congr
    ((Hyper.mk_eq.mp (e.trans he.symm)).mono fun _ h => congrFun h _)

lemma Reads.ident : Reads (Hyper.std id) id :=
  reads_of (G := fun _ => id) rfl (fun _ _ _ hx => hx)

lemma Reads.comp {F G} (hf : Reads F f) (hg : Reads G g) :
    Reads ⌜(↧F) ∘ (↧G)⌝ (f ∘ g) :=
  reads_of (G := fun i => F.seq i ∘ G.seq i) (by transfer i; rfl)
    (fun _ _ _ hx => hf _ F.mk_seq trivial (hg _ G.mk_seq trivial hx))

lemma Reads.unique {F} (hf : Reads F f) (hg : Reads F g) : f = g :=
  funext fun x =>
    (hf _ F.mk_seq trivial (represents_reprSeq x)).eq (hg _ F.mk_seq trivial (represents_reprSeq x))

/-- Two masks reading the same legal map. -/
def Paired (b : Room) (F G : Hyper Mask) := ∃ f, Legal b f ∧ Reads F f ∧ Reads G f

/-- This vanishes if going from x to y doesn't change the rim or
violate support. The formulation as an equation will help for closedness. -/
private def gap (b : Room) (p : AsymptoticVector3 × AsymptoticVector3) :=
  (max 0 (clen p.1 - 4 * b.R) • (p.2 - p.1), b.rim p.2 - b.rim p.1)

private lemma gap_ni : NearlyInternal (gap b) := by
  have hr : NearlyInternal b.rim :=
    (NearlyInternalOn.const _).min ((NearlyInternalOn.const _).max (ni_clen.sub (.const _)))
  exact (((NearlyInternalOn.const _).max (NearlyInternalOn.id.fst.clen.sub (.const _))).smul
    (NearlyInternalOn.id.snd.sub NearlyInternalOn.id.fst)).prod
      ((hr.after NearlyInternalOn.id.snd).sub (hr.after NearlyInternalOn.id.fst))

private lemma Legal.seal (h : Legal b f) (x) : gap b (x, f x) = 0 := by
  refine Prod.ext ?_ (sub_eq_zero.mpr (h.rim x))
  change max 0 (clen x - _) • (f x - x) = 0
  rcases le_or_gt (clen x) (4 * b.R) with hx | hx
  · rw [max_eq_left (sub_nonpos.mpr hx), zero_smul]
  · rw [h.compact hx, sub_self, smul_zero]

private lemma of_disp {u : AsymptoticVector3 → AsymptoticVector3} (hu : Regular u)
    (hj : ∀ x, JetBound U u x 1)
    (hd : ∀ x, (jacobianWithin univ (u + id) x).det = 1)
    (hs : ∀ x, gap b (x, u x + x) = 0) :
    Legal b (u + id) where
  spot := spotUnit
  reg := (hu.add .id).mono (subset_univ _)
  niAll := (hu.add .id).ni
  jet _ hx := ((hj _).add ((Fine.id spotUnit).jet hx)).mono (max_le le_rfl le_rfl)
  det _ _ := hd _
  compact := fun x hx => sub_eq_zero.mp ((smul_eq_zero.mp
    (congrArg Prod.fst (hs x))).resolve_left
      ((sub_pos.mpr hx).trans_le (le_max_right ..)).ne')
  rim x := sub_eq_zero.mp (congrArg Prod.snd (hs x))

private abbrev Test := (Scene × Scene) → Scene × ℝ

private def check (g : Mask) (x : Scene) : ℝ :=
  Matrix.det (Matrix.of fun j k => (fderiv ℝ (fun x => g x + x) x (Pi.single k 1)) j)

private lemma check_represents {u : AsymptoticVector3 → AsymptoticVector3}
    {g : RepresentativeSequence Mask} (hu : SMRep g u)
    {X : RepresentativeSequence Scene} {x : AsymptoticVector3} (hx : Represents X x) :
    Represents (fun i => check (g i) (X i)) (jacobianWithin univ (u + id) x).det := by
  apply Represents.det
  intro j k
  have he : Represents (fun _ => Pi.single k (1 : ℝ)) (asymptoticUnitVec k) := by
    intro i
    simp only [asymptoticUnitVec, Pi.single_apply]
    split
    · exact Represents.one
    · exact Represents.zero
  rw [jacobianWithin_apply]
  exact ((hu.add .id).cd uniqueDiffOn_univ he).repOn trivial hx j

/-- Ticket: a closed verifier for a pairing. With p representing the gap
test above, we ask for a single smooth witness (for displacement),
nearly accounting for both given candidates, and test jet bounds
and volume-preservation on the witness itself. -/
private def Ticket (p : RepresentativeSequence Test) (F G : RepresentativeSequence Mask) : Prop :=
  ∃ g : RepresentativeSequence Mask, (Ev i, ContDiff ℝ (↑(⊤ : ℕ∞)) (g i)) ∧
    ∀ X : RepresentativeSequence Scene, PolyGrowth X →
      (∀ k, (fun i => iteratedFDeriv ℝ k (g i) (X i)) ≼ scalePower 0) ∧
      Rapid (fun i => F i (X i) - (g i (X i) + X i)) ∧
      Rapid (fun i => G i (X i) - F i (X i)) ∧
      Rapid (fun i => check (g i) (X i) - 1) ∧
      Rapid (fun i => p i (X i, F i (X i)) - 0)

private lemma tight {u : AsymptoticVector3 → AsymptoticVector3}
    {g : RepresentativeSequence Mask} (hu : SMRep g u)
    {X : RepresentativeSequence Scene} {x : AsymptoticVector3} (hx : Represents X x) :
    JetBound U u x 1 ↔ ∀ k, (fun i => iteratedFDeriv ℝ k (g i) (X i)) ≼ scalePower 0 := by
  simpa only [Real.exp_zero, zero_mul, sub_zero] using
    SMRepOn.cjet_iff_growth hu (r := 0) (a := 0) isOpen_univ trivial hx

private lemma of_paired {p} (hp : RepOn p (gap b) univ) {F G}
    (h : Paired b (Hyper.mk F) (Hyper.mk G)) : Ticket p F G := by
  obtain ⟨f, h, hf, hf'⟩ := h
  obtain ⟨g, hg, s⟩ := RegOn.exists_sMRep h.displ.1
  refine ⟨g, holds_of_all s, fun X hX => ?_⟩
  have hx := represents_realiz (X := AsymptoticVector3) hX
  have j := check_represents hg hx
  rw [sub_add_cancel] at j
  have k := hf _ rfl trivial hx
  exact ⟨(tight hg hx).mp (h.displ.2 _),
    (k.eq_iff ((hg.repOn trivial hx).add hx)).mp (sub_add_cancel ..).symm,
    ((hf' _ rfl trivial hx).eq_iff k).mp rfl,
    (j.eq_iff Represents.one).mp (h.jac _),
    ((hp trivial (hx.prod k)).eq_iff Represents.zero).mp (h.seal _)⟩

private lemma to_paired {p} (hp : RepOn p (gap b) univ) {F G}
    (h : Ticket p F G) : Paired b (Hyper.mk F) (Hyper.mk G) := by
  obtain ⟨g, hs, h⟩ := h
  have t : TameOn g (univ : Set AsymptoticVector3) := fun X _ _ hx =>
    ⟨fun _ => hs.mono fun _ hi => (hi.of_le (by exact_mod_cast le_top)).contDiffAt,
      fun k => ((h X hx.poly).1 k).polyGrowth⟩
  obtain ⟨u, hu⟩ := t.exists_sMRepOn AsymptoticVector3
  have r : RepOn F (u + id) univ := fun X _ _ hx =>
    ((hu.repOn trivial hx).add hx).congr_rapid (h X hx.poly).2.1
  have s : RepOn G (u + id) univ := fun X _ _ hx =>
    (r trivial hx).congr_rapid (h X hx.poly).2.2.1
  refine ⟨_, of_disp hu.regOn ?_ ?_ ?_, reads_of rfl r, reads_of rfl s⟩
  · exact fun x => (tight hu (represents_reprSeq x)).mpr (h _ (represents_reprSeq x).poly).1
  · exact fun x => ((check_represents hu (represents_reprSeq x)).eq_iff Represents.one).mpr
      (h _ (represents_reprSeq x).poly).2.2.2.1
  · intro x
    have hx := represents_reprSeq x
    exact ((hp trivial (hx.prod (r trivial hx))).eq_iff Represents.zero).mpr
      (h _ hx.poly).2.2.2.2

/-- Pairing is closed. -/
private lemma closed_paired {A : Type} (F G : RepresentativeSequence (A → Mask)) :
    NClosed (fun x => Paired b (Hyper.mk (fun i => F i (x i)))
      (Hyper.mk (fun i => G i (x i)))) := by
  obtain ⟨p, hp⟩ := gap_ni (b := b)
  have h : NClosed (fun x => Ticket p (fun i => F i (x i)) (fun i => G i (x i))) := by
    unfold Ticket
    ns_closed
  exact h.congr fun _ => ⟨to_paired hp, of_paired hp⟩

end

section
/-!
## Prefix actions

Fix the generating pulses, in both signs: endpoint map of negative
equals inverse of positive. Regard as a partial (right) action of
the free group. We need to evaluate and play words **beyond standard
length**, while keeping these endpoint identities.

Use fixed representatives of endpoint maps. Compose them according
to reduced words; these candidates may have no smoothness or invertibility.
For standard-length words they descend to legal maps, with composition.
These tests are closed, so by saturation the partial action extends to
some larger ball in hyper free group. No explicit growth bound needed.

Later: a played word can be very long. It's the prefix **reduced
length** that must fit in this ball.
-/

variable [Scale]

open scoped Hyper Classical

abbrev Mid := FreeGroup Glyph
abbrev Stop := Hyper Mid

def step (a : Letter) : Mid := .mk [a]
def tick (a : Symbol) : Stop := ⌜step (↧a)⌝
def rank (p : Stop) := ⌜(↧p).norm⌝

section

omit [Scale]

lemma rank_tick (a) : rank (tick a) = 1 := by
  transfer i
  rw [step, FreeGroup.norm, FreeGroup.toWord_mk, FreeGroup.reduce_singleton]
  rfl

lemma rank_one : rank 1 = 0 := by transfer i; exact FreeGroup.norm_one

lemma rank_inv (p : Stop) : rank p⁻¹ = rank p := by transfer i; exact FreeGroup.norm_inv_eq

lemma step_opposite (a) : step (opposite a) = (step a)⁻¹ := by rfl

end

/-- A partial action by hyper words. -/
structure Deck (b : Room) extends Source b where
  roof : Hyper ℕ
  high (n : ℕ) : Hyper.std n ≤ roof
  act : Stop → AsymptoticVector3 → AsymptoticVector3
  ni : NearlyInternalOn (Function.uncurry act) ({p | rank p ≤ roof} ×ˢ univ)
  legal ⦃p⦄ : rank p ≤ roof → Legal b (act p)
  nil : act 1 = id
  gen (a) : act (tick a) = (play a).f 1
  mul ⦃p q⦄ : rank p ≤ roof → rank q ≤ roof → rank (p * q) ≤ roof →
    act (p * q) = act q ∘ act p

variable {b : Room}

lemma Deck.prefix_map (d : Deck b) {p} (hp : rank p ≤ d.roof) :
    Strong b (d.act p) (d.act p⁻¹) := by
  have hi := (rank_inv p).trans_le hp
  have h₀ := rank_one.trans_le (d.high 0)
  refine (d.legal hp).strong (d.legal hi) ?_ ?_
  · have e := d.mul hp hi (by simpa)
    rw [mul_inv_cancel, d.nil] at e
    exact congrFun e.symm
  · have e := d.mul hi hp (by simpa)
    rw [inv_mul_cancel, d.nil] at e
    exact congrFun e.symm

private def follow (f : Letter → Mask) (l : List Letter) : Mask :=
  l.foldr (fun a g => g ∘ f a) id

omit [Scale] in
private lemma follow_append (f) (l m : List Letter) :
    follow f (l ++ m) = follow f m ∘ follow f l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change follow f (l ++ m) ∘ _ = _
    rw [ih]; rfl

omit [Scale] in
private lemma reduce_cons (a : Letter) (l : List Letter) :
    FreeGroup.reduce (a :: l) = a :: FreeGroup.reduce l ∨
    FreeGroup.reduce l = opposite a :: FreeGroup.reduce (a :: l) := by
  rw [FreeGroup.reduce.cons]
  cases FreeGroup.reduce l with
  | nil => exact Or.inl rfl
  | cons c t =>
    change (if _ then _ else _) = _ ∨ _ = _ :: (if _ then _ else _)
    split
    next h =>
      have e : opposite a = c := Prod.ext h.1 (by simp [opposite, h.2])
      exact Or.inr (by rw [e])
    exact Or.inl rfl

private abbrev Letters := Hyper (List Letter)
private def red (l : Letters) := ⌜FreeGroup.reduce (↧l)⌝
private def path (p : Stop) := ⌜(↧p).toWord⌝
private def trace (F : Hyper (Letter → Mask)) (l : Letters) := ⌜follow (↧F) (↧l)⌝

omit [Scale] in
private lemma finite_induction {A : Type} (P : Hyper (List A) → Prop) (nil : P Hyper.nil)
    (cons : ∀ a l, (∀ m : Hyper (List A), m.length ≤ l.length → P m) → P (Hyper.cons a l))
    (n : ℕ) (l : Hyper (List A)) (hl : l.length ≤ Hyper.std n) : P l := by
  induction n generalizing l with
  | zero =>
    have h : l = Hyper.nil := by transfer i [hl]; simpa using hl
    exact h.symm ▸ nil
  | succ n ih =>
    have : l = Hyper.nil ∨ ∃ a t, l = Hyper.cons a t := by
      transfer i
      cases l.seq i with
      | nil => left; rfl
      | cons => right; exact ⟨_, _, rfl⟩
    obtain rfl | ⟨a, t, rfl⟩ := this
    · exact nil
    rw [Hyper.length_cons] at hl
    exact cons a t fun m hm => ih m (hm.trans (by transfer i [hl]; omega))

variable (s : Source b) {F : Hyper (Letter → Mask)}
  (gen : ∀ a, Reads (F.app a) ((s.play a).f 1))
include gen

private lemma reads_cons {l : Letters} {f} (h : Reads (trace F l) f) (a : Symbol) :
    Reads (trace F (Hyper.cons a l)) (f ∘ (s.play a).f 1) := by
  rw [show trace F (Hyper.cons a l) =
    ⌜(↧(trace F l)) ∘ (↧(F.app a))⌝ by transfer i; rfl]
  exact h.comp (gen a)

/-- At finite lengths, tracing gives a legal action and reduction
doesn't affect it. -/
private lemma decode : ∀ (n : ℕ) (l : Letters), l.length ≤ Hyper.std n →
    ∃ f g, Strong b f g ∧ Reads (trace F l) f ∧ Reads (trace F (red l)) f := by
  apply finite_induction
  · rw [show red Hyper.nil = Hyper.nil by transfer i; simp,
      show trace F Hyper.nil = Hyper.std id by transfer i; rfl]
    exact ⟨_, _, Strong.id, Reads.ident, Reads.ident⟩
  · intro a t ih
    obtain ⟨f, g, w, e, j⟩ := ih t le_rfl
    refine ⟨_, _, (s.strong a).post w, reads_cons s gen e a, ?_⟩
    let r := red (Hyper.cons a t)
    change Reads (trace F r) _
    have : r = Hyper.cons a (red t) ∨ red t = Hyper.cons (rev a) r := by
      transfer i
      exact reduce_cons ..
    rcases this with k | k
    · rw [k]
      exact reads_cons s gen j a
    -- Cancellation case. r shorter, so reads an action. Precede that
    -- by the inverse letter: we must get f, as seen in the reduced tail.
    have hrt : (red t).length ≤ t.length := by
      transfer i; exact FreeGroup.Red.length_le FreeGroup.reduce.red
    rw [k, Hyper.length_cons] at hrt
    obtain ⟨p, _, _, v, _⟩ := ih r ((lt_add_one _).le.trans hrt)
    rw [k] at j
    rw [j.unique (reads_cons s gen v _), s.reverse, Function.comp_assoc, (s.strong a).left.id]
    exact v

-- Overspill to twice our reduced-length budget (so we
-- can concatenate any two reduced words of allowed length).
private lemma spill :
    ∃ d : Hyper ℕ, d.Big ∧ ∀ l : Letters, l.length ≤ d + d →
      Paired b (trace F l) (trace F (red l)) := by
  let P (d : RepresentativeSequence ℕ) := ∀ l : RepresentativeSequence (List Letter),
    (Ev i, (l i).length ≤ d i + d i) →
      Paired b (trace F (Hyper.mk l)) (trace F (red (Hyper.mk l)))
  have c : NClosed P := by
    refine NClosed.forall_seq (NOpen.imp ?_ ?_)
    · ns_closed
    apply (closed_paired (b := b) (A := ℕ × List Letter)
      (fun i x => follow (F.seq i) x.2)
      (fun i x => follow (F.seq i) (FreeGroup.reduce x.2))).congr
    intro x
    apply iff_of_eq
    congr 1 <;> transfer i <;> rfl
  have std (n) : P (fun _ => n) := by
    intro l hl
    obtain ⟨_, _, w, e, j⟩ := decode s gen (n + n) (Hyper.mk l) (by transfer i [hl]; exact hl)
    exact ⟨_, w.legal, e, j⟩
  obtain ⟨d, high, h⟩ := overspill c std
  refine ⟨Hyper.mk d, high, fun l hl => ?_⟩
  rw [← l.mk_seq]
  exact h l.seq (by transfer i [hl]; exact hl)

private lemma extend : ∃ c : Deck b, c.toSource = s := by
  obtain ⟨d, high, pairs⟩ := spill s gen
  have read (p : Stop) (hp : rank p ≤ d) :
      ∃ f, Legal b f ∧ Reads (trace F (path p)) f := by
    obtain ⟨f, hf, r, -⟩ := pairs (path p) (by
      transfer i [hp]
      exact hp.trans (Nat.le_add_right ..))
    exact ⟨f, hf, r⟩
  choose! f legal reads using read
  refine ⟨{
    s with
    roof := d
    high := high
    act := f
    ni := ?_
    legal := legal
    nil := ?_
    gen := ?_
    mul := ?_
  }, rfl⟩
  · refine ⟨fun i p => follow (F.seq i) p.1.toWord p.2, fun X _ hp h => ?_⟩
    exact reads _ hp.1 (fun i => follow (F.seq i) (X i).1.toWord)
      (by rw [← h.1]; transfer i; rfl) trivial h.2
  · apply (reads _ (rank_one.trans_le (high 0))).unique
    rw [show trace F (path 1) = Hyper.std id by transfer i; rw [FreeGroup.toWord_one]; rfl]
    exact Reads.ident
  · intro a
    apply (reads _ ((rank_tick a).trans_le (high 1))).unique
    rw [show trace F (path (tick a)) = F.app a by
      transfer i
      rw [step, FreeGroup.toWord_mk, FreeGroup.reduce_singleton]; rfl]
    exact gen a
  · intro p q hp hq h
    let l := path p ++ path q
    -- Trace both reduced and unreduced concatenation: paired maps.
    obtain ⟨g, -, a, r⟩ := pairs l (by
      transfer i [hp, hq]
      rw [List.length_append]
      exact add_le_add hp hq)
    rw [show red l = path (p * q) by transfer i; exact (FreeGroup.toWord_mul ..).symm] at r
    rw [show trace F l = ⌜(↧(trace F (path q))) ∘ (↧(trace F (path p)))⌝ by
      transfer i; exact follow_append ..] at a
    exact ((reads _ h).unique r).trans (a.unique ((reads q hq).comp (reads p hp)))

omit gen

/-- Install a partial action for a source. -/
lemma Source.deck : ∃ c : Deck b, c.toSource = s := by
  obtain ⟨rep, hr⟩ := s.family.fEnd
  refine extend s (F := Hyper.mk (fun i a x => rep i (a, x))) fun a =>
    reads_of (G := fun i x => rep i (a.seq i, x)) (by transfer i; rfl) (fun X x _ hx =>
      hr (show (a, x) ∈ _ from ⟨trivial, trivial⟩)
        (show Represents (fun i => (a.seq i, X i)) _ from ⟨a.mk_seq, hx⟩))

end

end PressureFeedback.Quiet

end

end OAI.MathematicalPhysics.NavierStokes
