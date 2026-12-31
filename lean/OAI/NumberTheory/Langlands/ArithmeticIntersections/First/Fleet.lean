module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Sieve
public import OAI.NumberTheory.Langlands.RankLimit.Berth
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.FlagPass
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ScorePair.Trim
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimTilt
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrongCuts

/-!
# The rank limit seen from a fleet of crops

We have an arithmetic bridge from the twisted harvested stage ratchets.
There is a surjective rank limit from the *untwisted*
lattices below the sieve cuts to a sublattice in the wide arithmetic.
The degree there is the relaxation of the original degrees.
A rank span, covering all finite-cost cuts, preserves all degrees from
this wide sublattice into the *actual* target of the arithmetic bridge.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First
open Arith


section
variable {L M : Type} [CompleteLattice L] [Ranked L]
    [CompleteLattice M] [Ranked M] (f : RankHom L M)

def grating (D : Degree M) : Degree L where
  toFun x := D (f x)
  bot := by rw [map_bot, D.bot]
  top_ne_bot := by rw [map_top]; exact D.top_ne_bot
  bounded := (let ⟨C,h⟩ := D.bounded; ⟨C,fun _ => h _⟩)
  supermod x y := by dsimp only; rw [map_sup, map_inf]; exact D.supermod ..
  usc := by
    let := Ranked.metricSpace L
    let := Ranked.metricSpace M
    exact D.usc.comp f.continuous

theorem screenSub {s : Set M} (h : IsRankSub s) : IsRankSub (f ⁻¹' s) where
  bot_mem := by rw [Set.mem_preimage, map_bot]; exact h.bot_mem
  top_mem := by rw [Set.mem_preimage, map_top]; exact h.top_mem
  sup_mem x y hx hy := by rw [Set.mem_preimage, map_sup]; exact h.sup_mem hx hy
  inf_mem x y hx hy := by rw [Set.mem_preimage, map_inf]; exact h.inf_mem hx hy
  closed := by
    let := Ranked.metricSpace L
    let := Ranked.metricSpace M
    exact h.closed.preimage f.continuous

end

variable {I : Type} {U : UFrame I} {R S : Arith}
  {A : I → Row R.B}

structure Fleet (p : Passage U (fun _ => R) S)
    (u : ∀ i, (A i).bdl.Cut) where
  c : ∀ i, Sieve (u i)
  Y : S.Bundle
  q : Bridge p (fun i => (c i).out.bdl) Y

namespace Fleet

variable {p : Passage U (fun _ => R) S} {u : ∀ i, (A i).bdl.Cut}
  (F : Fleet p u) [Ambient R]
attribute [local instance] Bridge.cohWide Bridge.cohMid

def sliced :=
  (p.core.wideRankLimit F.q.ui).afterOne (N := (p.s.bundle F.q.mid).Cut)
    (fun i => (F.c i).repeatHom)

variable [U.CI]

abbrev Window := F.sliced.hull.Space

def localDegree : Degree F.Window :=
  grating F.sliced.hull.emb (p.s.bundle F.q.mid).degree

theorem relaxes [ChargeTensorAPI] :
    F.sliced.berth.Relaxes (fun i x => (A i).bdl.d x.val) F.localDegree := by
  refine RankLimit.berth_relaxes (N := (p.s.bundle F.q.mid).Cut) _ _
    (p.core.relaxes F.q.ui) (p.s.bundle F.q.mid).degree.ne_top
    (.of_forall fun i => (F.c i).repeat_degree) (.of_forall fun i x k => ?_)
  simpa only [NNReal.coe_natCast] using! (F.c i).repeat_opt x k

theorem screen : IsRankSub (F.q.fromMid ⁻¹' Set.range F.sliced) :=
  screenSub F.q.fromMid F.sliced.hull

set_option backward.isDefEq.respectTransparency.types false in
def plank : RankSpan F.Window F.Y.Cut where
  Mid := F.screen.Space
  src := F.sliced.hull.desc (F.q.fromMid.comp F.screen.emb) (fun x => x.mem)
  dst := F.q.toEnd.comp F.screen.emb
  src_scale := by simp
  dst_scale := by simp

variable [Full S]

theorem keeping : ScorePair.Keeping F.localDegree F.Y.d F.plank where
  visible x hx := by
    obtain ⟨y,hy⟩ := p.s.lift_visible p.core.same F.q.mid x.val
      (Bundle.d_ne_bot.mp hx).visible
    change F.q.fromMid y = x.val at hy
    have hy' : F.q.fromMid y ∈ Set.range F.sliced := hy.symm ▸ x.mem
    exact ⟨⟨y,hy'⟩, IsRankSub.Space.ext hy⟩
  cost x := (F.q.d_right x.val).trans (p.core.strong.d F.q.mid x.val).symm

def harvest (i) : Crop (A i) := (F.c i).toCrop

theorem recovered [Full R]
    {f : ∀ i, Score (A i).bdl.Cut} {z : Score F.plank.Mid}
    (h : F.sliced.berth.HasScore (fun i => (f i).slice bot_le) (F.plank.src.mapScore z)) :
    Recovered F.harvest F.q f (F.plank.dst.mapScore z) := by
  intro t ht
  erw [Bridge.Cut_span]
  refine ⟨(z.ge t).val, ?_, rfl⟩
  rw [RankHom.gt_mapScore, RankHom.ge_mapScore] at ht
  have he : (F.plank.src.mapScore z).gt t = (F.plank.src.mapScore z).ge t := by
    rw [RankHom.gt_mapScore, RankHom.ge_mapScore, F.plank.dst_injective ht]
  have hb := h.lower t
  rw [he] at hb
  have e := hb.antisymm (h.upper t)
  simp only [Score.ge_slice] at e
  exact (congrArg F.sliced.hull.emb e).trans
    (congrArg (p.core.wideRankLimit F.q.ui) (funext fun i => (F.c i).repeat_cut _))

end Fleet
end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
