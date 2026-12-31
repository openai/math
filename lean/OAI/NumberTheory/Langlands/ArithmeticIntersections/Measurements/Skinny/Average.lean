module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Split
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Horiz.Lamps
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Skin.Net.Echo
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Skin.Net.Linked
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Skin.Web.Matching

/-!
# Averages for the skinny venues

Adapted from `../Entropy/Literal/Average`:
at fixed prime, check a broad representative has net property.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Skinny

open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
open scoped Ac

open Entropy Entropy.Literal Entropy.Desk Entropy.Horiz
open PF PF.Charts Arith _root_.MeasureTheory
open scoped PrimeCentral

set_option autoImplicit false

variable {lens : Unit} [Observer lens]

variable [VerticalSystem] {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
  {N : Type} [Nontrivial N] {X : Roster B N}
  {S : Station X}

def venueSkinny (G : Skin.Net S.samples) (M : PF.Market G.samples) [M.Law]
    (a : Apt N) (t : Nonempty (Fin 3 ↪ N)) (F : Set GField) : Venue :=
  ⟨N, t, a, G.samples, M, F⟩

variable {G : Skin.Net S.samples} {M : PF.Market G.samples} [M.Law]
  {a : Apt N} {t : Nonempty (Fin 3 ↪ N)} {F : Set GField}
  {C L : Type} [Finite L] (p : Nat.Primes)

private def Checks (x : Pad (venueSkinny G M a t F) L) :=
  ∃ y, G.Linked x.pack y ∧ Net (X := X) (p := p) (L := L) (y p)

private lemma checks_sup {x y : Pad (venueSkinny G M a t F) L}
    (h : Checks p x) (k : Checks p y) : Checks p (x ⊔ y) := by
  obtain ⟨_, hx, m⟩ := h
  obtain ⟨_, hy, n⟩ := k
  exact ⟨_, hx.mul hy, m.mul n⟩

private lemma Checks.vert {p} {x : Pad (venueSkinny G M a t F) L}
    (h : Checks p x) (v : ℝ) : Checks p (x.vert v) := by
  obtain ⟨_, hx, m⟩ := h
  exact ⟨_, hx.vert v, m.vert v⟩

variable (e : G.Echo)
include e

private lemma checks_record (b : Book N) (c : Code L) :
    Checks p (record (V := venueSkinny G M a t F) b c) :=
  ⟨_, e.score b c.read 0, (regular_score S b c.read 0).net⟩

set_option backward.isDefEq.respectTransparency.types false in
private lemma checks_bot : Checks p (⊥ : Pad (venueSkinny G M a t F) L) := by
  simpa using checks_record (M := M) (a := a) (t := t) (F := F)
    p e 0 (⊥ : Code L)

variable [B.Regular] [B.R.Grouping] [B.R.GroupingEval]
  [SaveAPI] [TestNet]

private lemma checks_raw (r : Ordinary.Tent (venueSkinny G M a t F) L) (z) :
    Checks p (r.raw z) := by
  let f v := z⁺ * r.band.tent r.pole v
  have hd : IsDepth f := .of_continuous (by unfold f; fun_prop)
  let g s i := Reading.arith (r.P.emb S.samples s i) 1 r.value
  have hv s i : (g s i).Valid := Reading.valid_branch ..
  refine ⟨fun s i => (((S.samples.loc s i).test r.ap 0 (g s i) f).pull r.anchor).val,
    fun s i => (e.test s i _ _ (hv s i) hd).pull r.anchor, ?_⟩
  refine net_of_local fun i => ?_
  refine ⟨_, (TestNet.test S r.ap 0 (hv p i) hd).pull r.anchor, ?_⟩
  filter_upwards [palette_constant S p r.P i] with j hj
  simp only [g, hj]
  rfl

private lemma checks_board (q : Quiver (venueSkinny G M a t F) C L) (σ) :
    Checks p (q.board σ) := by
  induction q using Multiset.induction with
  | empty => exact checks_bot p e
  | cons r _ ih =>
    rw [Quiver.board_cons, Rod.board]
    refine checks_sup p (checks_sup p (checks_record p e _ _) ?_) ih
    induction r.flags with
    | nil => exact checks_bot p e
    | cons s _ ih =>
      rw [← Multiset.cons_coe, Multiset.map_cons, Multiset.sup_cons]
      exact checks_sup p ((checks_raw p e _ _).vert _) ih

theorem board_lsc (q : Quiver (venueSkinny G M a t F) C L) (σ) :
    LowerSemicontinuous (fun i : X.world p => ((q.board σ).pack p i).price) := by
  obtain ⟨y, h, n⟩ := checks_board p e q σ
  rw [show (fun i : X.world p => ((q.board σ).pack p i).price) =
    fun i => (y p i).price from funext fun i => (h p i).price]
  exact n.lsc

theorem average [Nonempty L] {q : Quiver (venueSkinny G M a t F) C L}
    (h : q.Separates) (σ) :
    (q.board σ).Nice ∧
    Integrable ((q.board σ).heat p) (X.world p).law ∧
    (q.board σ).avg p = ∫ i, (q.board σ).heat p i ∂(X.world p).law := by
  have n := h.nice σ
  have m : Measurable (α := X.world p) ((q.board σ).heat p) :=
    (board_lsc p e q σ).measurable.ereal_toReal
  refine ⟨n, ?_, X.extendsLaw p _ (n.bounded p) m.aemeasurable⟩
  obtain ⟨c, _, b⟩ := (n.bounded p).exists_pos_norm_le
  exact (integrable_const (μ := (X.world p).law) c).mono' m.aestronglyMeasurable (.of_forall b)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Skinny
