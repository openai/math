module
public import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Corridor.Modify
public import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Corridor.Raw
public import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Corridor.StageFrame
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Side
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.SumH

/-!
# Modification at a stage ribbon

Given a ribbon at a stage with ambient frames carrying filtrations,
modify at the middle frame. Compare relation cuts, using endpoints of
those filtrations to get the required braces.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Moment
open Sheet Energy

variable {B : Blocks} {v : Dims B} {C : Sheet} [C.Length] [C.Complete]

namespace Stage.Valid

variable {s : Stage C v} (h : s.Valid)
include h

theorem zero (X : Form v) (a : s.W.Col) : (s.raw.test X).d a = 0 := by
  change X.dot (s.raw.d a) = _
  rw [h.total, map_zero]

theorem rk_ribbon (a : s.W.Col) : a.total.rk = Nat.card a.I := by
  rw [a.rk_total, h.rank, mul_one]

theorem rawFin (a : s.W.Col) {X} (hX : 0 ≤ X) :
    ((s.raw.lat a).test X).EFin :=
  (h.raw_ei a).test hX

end Stage.Valid

namespace Ribbon
-- Tie stage explicitly in definitions by Frame argument where needed.
variable {s : Stage C v}

def Strict (s : Stage C v) (R : Ribbon C s.W.Col) : Prop :=
  ∀ X, 0 ≤ X → R.Exact (s.raw.test X)

variable {R : Ribbon C s.W.Col} {P H : s.Frame} {p : Bool} {X : Form v}
    (h : Strict s R)

def Bracing (R : Ribbon C s.W.Col) (p : Bool) (P H : s.Frame) (X : Form v) (K δ : ℝ) : Prop :=
  Brace K δ P.gr H.gr (Lace.grade P.f H.f (R.positive p)) (H.D.test X)
    ((s.raw.lat R.Y).test X)

namespace Strict
include h

theorem patch (hs : s.Valid) (hX : 0 ≤ X) :
    R.Patch (s.raw.test X) R.Y R.positive R.negative :=
  (h X hX).patch (hs.law X hX) (hs.zero X)

theorem brace [C.Ab] (hp : P.col = R.P p) (hX : 0 ≤ X)
    {K δ : ℝ} (hδ : 0 < δ) (hK : δ ≤ K) :
    ∃ H : s.Frame, H.col = R.Y ∧ Bracing R p P H X K δ := by
  have hs := P.valid
  have hl := hs.law X hX
  have he := h X hX
  have eb : P.f.base = (R.P p).total := by rw [P.base, hp]
  have bot : Lace.act P.f.base R.Y.total (R.positive p) ⊥ = ⊥ := by
    rw [eb, Lace.act_bot]
    exact he.ker_positive p
  have top : Lace.act P.f.base R.Y.total (R.positive p) P.f.base.full = R.Y.total.full := by
    rw [eb]
    exact (Lace.act_full (he.pos p).host).trans (he.ran_positive p)
  have hr (i) : ((s.raw.test X).D R.Y).Reg
      (Lace.act P.f.base R.Y.total (R.positive p) (P.f.hi i)) := by
    rw [eb]
    exact Lace.reg_act hl R.Y.ok ((h.patch hs hX).regP p) (hp ▸ (P.test_filters X).hi i)
  let := hs.nonempty
  obtain ⟨g, hb, hc, hf, br⟩ := modify P.chain bot top hr (fun _ => hl.le)
    (hs.zero X R.Y) (hs.rawFin R.Y hX) (hs.strike R.Y X hX) hδ hK
  let H : s.Frame := ⟨hs, R.Y, g, hc, hb, hf.valid, hf.lo, hf.hi⟩
  refine ⟨H, rfl, ?_⟩
  rw [Bracing, H.testD]
  exact br

theorem pos (hp : P.col = R.P p) (hh : H.col = R.Y) :
    Lace.Pos P.gr H.gr (P.f.cut (R.a p).im) (Lace.grade P.f H.f (R.positive p)) := by
  have he := h 0 le_rfl
  apply Lace.Pos.grade_cut P.chain H.chain
  · rw [P.base, H.base, hp, hh]
    exact he.pos p
  · rw [P.base, hp]
    exact (R.a p).im_le_full.trans_eq (congrArg Ob.full (he.tight_a p).on.tgt)

theorem neg (hn : P.col = R.N p) (hh : H.col = R.Y) :
    Lace.Neg P.gr H.gr (P.f.cut (R.b p).ker) (Lace.grade P.f H.f (R.negative p)) := by
  have he := h 0 le_rfl
  apply Lace.Neg.grade_cut P.chain H.chain
  · rw [P.base, H.base, hn, hh]
    exact he.neg p
  · rw [P.base, hn]
    exact (R.b p).ker_le_full.trans_eq (congrArg Ob.full (he.tight_b p).on.src)

theorem link {N : s.Frame} {n c} (hh : H.col = R.Y) (hc : P.f.Over N.f (R.c p n) c) :
    Lace.Link H.gr c (Lace.grade P.f H.f (R.positive p))
      (Lace.grade N.f H.f (R.negative n)) := by
  apply Lace.Link.grade_cut _ H.chain.toValid hc
  rw [H.base, hh]
  exact (h 0 le_rfl).link p n

end Strict
end Ribbon

/-- Regular with nonnegative degree (in every PSD test). -/
def Lit (d : Deg C.Cut (Form v)) (x : C.Cut) : Prop :=
  ∀ X, 0 ≤ X → (d.test X).Reg x ∧ 0 ≤ (d.test X).deg x

theorem Stage.Frame.lit {s : Stage C v} (A : s.Frame) {u : C.Cut}
    (hu : Lit (s.raw.D A.col) u) : Lit A.D (A.f.cut u) := by
  intro X hX
  obtain ⟨hr, hd⟩ := hu X hX
  obtain ⟨hr', hd'⟩ := A.gain X hX hr
  exact ⟨hr', hd.trans hd'⟩

namespace Ribbon.Strict
variable {s : Stage C v} {R : Ribbon C s.W.Col} {P H : s.Frame} {p : Bool}
    (h : Strict s R)
include h

theorem litP (hp : P.col = R.P p) (hh : H.col = R.Y) :
    Lit (P.plus H).D (Lace.grade P.f H.f (R.positive p)) := by
  apply (P.plus H).lit
  change Lit (s.raw.D (P.col.plus H.col)) _
  rw [hp, hh]
  intro X hX
  have he := h.patch P.valid hX
  exact ⟨he.regP p, he.degP p⟩

theorem litN (hn : P.col = R.N p) (hh : H.col = R.Y) :
    Lit (P.plus H).D (Lace.grade P.f H.f (R.negative p)) := by
  apply (P.plus H).lit
  change Lit (s.raw.D (P.col.plus H.col)) _
  rw [hn, hh]
  intro X hX
  have he := h.patch P.valid hX
  exact ⟨he.regN p, he.degN p⟩

end Ribbon.Strict
end OAI.NumberTheory.BSD.RADCOM.C11.Moment
