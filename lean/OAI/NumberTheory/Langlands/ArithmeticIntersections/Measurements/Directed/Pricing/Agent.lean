module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Player
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Block

/-!
# Ordinary agents
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Filter Real
open scoped Ac Topology

variable {I : Type} {L K S : Label I}

/-- Ordinary gate controlled by ticket information and slack. -/
structure Gate (S L : Label I) extends Flow I where
  m (i : I) : S i → L i → toFlow.Mat i

namespace Gate

def Reads (g : Gate S L) (p : Info L) : Prop :=
  ∀ i s, ∀ ⦃l l'⦄, (p i).r l l' → g.m i s l = g.m i s l'

abbrev Valid (t : Timer I) (g : Gate S L) :=
  g.toFlow.Valid t

abbrev offer (C : Ac.{0}) [Tensor C] [QLinear C] {H : Type} (g : Gate S L) (x : H × ℝ) :
    Offer C H (S ×ₗ L) where
  src := g.src.rack x.1
  tgt := g.tgt.rack x.1
  rate := g.rate
  bill := x.2*g.rate
  run i l := g.map C i (g.m i l.1 l.2)

variable {g : Gate S L} {p : Info L}

theorem Valid.legal {C : Ac.{0}} [Tensor C] [QLinear C] {H : Type}
    {t} (h : g.Valid t) (k : Kit C) (x : H × ℝ) : (g.offer C x).Legal t k :=
  Offer.legal_free ⟨h.src,h.tgt,h.rate⟩ (.of_forall fun _ _ => k.free_mat ..)

abbrev pull (g : Gate S L) (f : K.Arr L) : Gate S K :=
  ⟨g.toFlow, fun i s k => g.m i s (f i k)⟩

theorem Reads.pull (h : g.Reads p) (f : K.Arr L) :
    (g.pull f).Reads (p.pull f) :=
  fun i s _ _ e => h i s e

theorem descend {X Y Z : Type} [Nonempty Z] (a : X → Y) (v : X → Z)
    (h : ∀ x x', a x = a x' → v x = v x') :
    ∃ u : Y → Z, ∀ x, u (a x) = v x := by
  classical
  exact ⟨Function.extend a v (fun _ => Classical.ofNonempty),
    fun x => Function.FactorsThrough.extend_apply (fun {_ _} => h _ _) _ x⟩

theorem of_reads_pull (f : K.Arr L) {g : Gate S K} (h : g.Reads (p.pull f)) :
    ∃ g' : Gate S L, g'.Reads p ∧ g = g'.pull f := by
  choose z hz using fun i s => descend (p.read i ∘ f i) (g.m i s)
    (fun _ _ e => h i s (p.read_eq.mp e))
  refine ⟨⟨g.toFlow, fun i s l => z i s (p.read i l)⟩,
    fun i s _ _ e => congrArg (z i s) (p.read_eq.mpr e),?_⟩
  exact (congrArg (Gate.mk g.toFlow) (funext fun i => funext fun s => funext (hz i s))).symm

end Gate

variable {C : Ac.{0}} [Tensor C] [QLinear C] {H : Type} [Zero H]
variable {w : World I C H} {x : H × ℝ} {p : Info L}

/-- Ordinary agent. -/
def agent (w : World I C H) (x : H × ℝ) (p : Info L) : Player w L where
  permits {S} u := ∃ g : Gate S L, g.Valid w.t ∧ g.Reads p ∧ u = Gate.offer C g x
  legal := by
    rintro _ _ ⟨_,h,_,rfl⟩
    exact h.legal w.k x
  adapt := by
    rintro _ _ _ ⟨g,h,k,rfl⟩ f
    exact ⟨⟨g.toFlow, fun i s => g.m i (f i s)⟩,h,fun i s => k i (f i s),rfl⟩

theorem agent_permits {g : Gate S L} (h : g.Valid w.t) (r : g.Reads p) :
    (agent w x p).permits (g.offer C x) :=
  ⟨_,h,r,rfl⟩

variable (w x p)

theorem agent_pull (f : K.Arr L) :
    (agent w x p).pull f = agent w x (p.pull f) := by
  refine Player.ext fun _ _ => ⟨?_,?_⟩
  · rintro ⟨_,⟨g,h,k,rfl⟩,rfl⟩
    exact ⟨g.pull f,h,k.pull f,rfl⟩
  · rintro ⟨g,h,k,rfl⟩
    obtain ⟨_,r,rfl⟩ := Gate.of_reads_pull f k
    exact ⟨_,⟨_,h,r,rfl⟩,rfl⟩

theorem agent_mono {p q : Info L} (h : q ≤ p) :
    (agent w x p).Sim (agent w x q) := by
  apply Player.Sim.incl
  rintro _ _ ⟨_,a,b,rfl⟩
  exact ⟨_,a,fun i s _ _ e => b i s (h i e),rfl⟩

theorem agent_one : (1 : Player w L).Sim (agent w x p) := by
  classical
  intro S u hu
  cases hu
  let g : Gate S L := ⟨.one,fun _ _ _ => 1⟩
  refine ⟨_,agent_permits (g := g) (Flow.valid_one _) (fun _ _ _ _ _ => rfl),?_⟩
  refine ⟨(mul_zero x.2).symm,.wireUnit w x.1,.wireUnit w x.1,.of_forall fun _ _ => ?_⟩
  change aid _ ≫ₐ _ = _ ≫ₐ Box.one.mat C .one 1
  rw [Box.mat_id, Mor.aid_seq, Mor.seq_aid]

/-- Merging. The reverse price inequality will require separation. -/
theorem agent_mul (q : Info L) :
    ((agent w x p)*(agent w x q)).Sim (agent w x (p ⊓ q)) := by
  rintro S _ ⟨_,_,⟨g,a,b,rfl⟩,⟨h,c,d,rfl⟩,rfl⟩
  let u : Gate S L := ⟨g.toFlow.prod h.toFlow, fun i s l => (g.m i s l).kronecker (h.m i s l)⟩
  have r : u.Reads (p ⊓ q) :=
    fun i s _ _ e => congrArg₂ Matrix.kronecker (b i s e.1) (d i s e.2)
  refine ⟨_,agent_permits (a.prod c) r,(mul_add x.2 _ _).symm,
    .fuse w a.src c.src x.1,.fuse w a.tgt c.tgt x.1,.of_forall fun i l => ?_⟩
  exact (Mor.seq_aid _).trans (((Mor.aid_seq _).trans
    (Box.mat_kronecker C _ _ _ _ (g.m i _ _) (h.m i _ _))).symm)

/-! ## Poker and hits -/

/-- Always include a blind ordinary player (at the root). -/
def poker (w : World I C H) (L : Label I) : Player w L :=
  agent w (0,0) ⊤

theorem poker_pull (f : K.Arr L) : (poker w L).pull f = poker w K :=
  agent_pull w (0,0) ⊤ f

theorem poker_one (L : Label I) : (1 : Player w L).Sim (poker w L) :=
  agent_one w (0,0) ⊤

theorem poker_mul (L : Label I) : (poker w L * poker w L).Sim (poker w L) := by
  unfold poker
  simpa only [inf_idem] using agent_mul w (0,0) (⊤ : Info L) ⊤

namespace Player

variable {w} {P Q R : Player w L} {ε δ z u : ℝ}

/-- Hitting an open target. -/
def Hit (P : Player w L) (ε z : ℝ) :=
  (P*poker w L).Click ε z

theorem Hit.mono (h : P.Hit ε z) (s : ε ≤ δ) (b : u ≤ z) : P.Hit δ u := Click.mono h s b
theorem Hit.pos (h : P.Hit ε z) : 0 < ε := Click.pos h
theorem Hit.higher (h : P.Hit ε z) : ∃ u > z, P.Hit ε u := Click.higher h

theorem Sim.withPoker (P : Player w L) : P.Sim (P*poker w L) :=
  (pad P).trans ((poker_one w L).left P)

theorem Click.hit (h : P.Click ε z) : P.Hit ε z :=
  (Sim.withPoker P).click h

theorem Sim.hit (h : P.Sim Q) (g : P.Hit ε z) : Q.Hit ε z := (h.right _).click g

theorem Hit.unpad (h : (P*poker w L).Hit ε z) : P.Hit ε z :=
  ((Sim.assoc ..).trans ((poker_mul ..).left _)).click h

/-- The cut of attainable prices (closed from below). -/
def Attain (P : Player w L) (z : ℝ) :=
  ∀ ⦃ε u⦄, 0 < ε → u < z → P.Hit ε u

theorem Attain.mono (h : P.Attain z) (e : u ≤ z) : P.Attain u :=
  fun _ _ he hu => h he (hu.trans_le e)

theorem attain_of_lower (h : ∀ u, u < z → P.Attain u) : P.Attain z :=
  fun _ _ he hu =>
    let ⟨_,hv,hvz⟩ := exists_between hu
    h _ hvz he hv

theorem Sim.attain (h : P.Sim Q) (a : P.Attain z) : Q.Attain z :=
  fun _ _ he hu => h.hit (a he hu)

theorem Attain.unpad (h : (P*poker w L).Attain z) : P.Attain z :=
  fun _ _ he hu => (h he hu).unpad

/-! ## Contextual preorder -/

/-- Attainability comparison in any context with the given ticket type. -/
def Ahead (P Q : Player w L) :=
  ∀ (R : Player w L) ⦃z⦄, (R*P).Attain z → (R*Q).Attain z

theorem Sim.ahead (h : P.Sim Q) : P.Ahead Q := fun _ _ => (h.left _).attain

namespace Ahead

theorem trans (h : P.Ahead Q) (g : Q.Ahead R) : P.Ahead R :=
  fun S _ a => g S (h S a)

theorem refl (P : Player w L) : P.Ahead P := fun _ _ a => a

theorem left (h : P.Ahead Q) (R : Player w L) : (R*P).Ahead (R*Q) :=
  fun _ _ a => (Sim.assoc ..).attain (h _ ((Sim.rassoc ..).attain a))

theorem right (h : P.Ahead Q) (R : Player w L) : (P*R).Ahead (Q*R) :=
  (Sim.comm ..).ahead.trans ((h.left R).trans (Sim.comm ..).ahead)

theorem mul {T : Player w L} (h : P.Ahead Q) (g : R.Ahead T) :
    (P*R).Ahead (Q*T) :=
  (h.right _).trans (g.left _)

theorem attain (h : P.Ahead Q) (a : P.Attain z) : Q.Attain z :=
  ((Sim.comm ..).trans (Sim.unit _)).attain
    (h 1 (((Sim.pad _).trans (Sim.comm ..)).attain a))

theorem unpad (P : Player w L) : (P*poker w L).Ahead P :=
  fun _ _ a => ((Sim.rassoc ..).attain a).unpad

end Ahead
end Player

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing
