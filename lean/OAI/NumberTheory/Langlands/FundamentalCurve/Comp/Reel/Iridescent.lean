module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Warp
public import OAI.NumberTheory.Langlands.Shutter.Glimpse
public import OAI.NumberTheory.Langlands.Shutter.Persist
import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Reel.Ledger

/-! Reading weight coordinates. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Reel

open Shutter Filter _root_.Topology

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C]
  {X : C} {b : BaseGeo X} {σ : Type*}
  (r : Reel b σ) (p : σ)

lemma value {g : Glimpse X} {x y z}
    (bx : g.Value b.band.pre x)
    (vy : g.Value (r.v.pre p) y)
    (hz : g.Value (r.h.pre p) z) :
    g.Value (r.weight p) (x*y+z) := by
  have xp : 0 < x := b.positive.trans_le bx.bounds.1
  have yp : 0 ≤ y := r.v.lo.ge.trans vy.bounds.1
  have e : Tendsto (fun d : ℝ => (x+d)*(y+d)+(z+d)) (𝓝 0) (𝓝 (x*y+z)) := by
    simpa using (show Continuous (fun d => (x+d)*(y+d)+(z+d)) by fun_prop).tendsto 0
  constructor
  · intro t k
    obtain ⟨d,q,l⟩ := ((e.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds k) |>.and
      (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0))).exists
    change 0 < d at l
    refine Glimpse.At.up ?_ (r.head_weight p (add_nonneg yp l.le) q)
    rw [head_lit]
    exact ((vy.high (lt_add_of_pos_right _ l)).inf (hz.high (lt_add_of_pos_right _ l))).inf
      (bx.high (lt_add_of_pos_right _ l))
  · intro t k
    have l : ∀ᶠ d in 𝓝[<] (0 : ℝ), d < 0 := self_mem_nhdsWithin
    have n := neg_neg_of_pos xp
    obtain ⟨d,⟨a,c⟩,q⟩ := ((l.and (eventually_nhdsWithin_of_eventually_nhds
      (lt_mem_nhds n))).and ((e.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds k))).exists
    have m : 0 ≤ x+d := (neg_lt_iff_pos_add'.mp c).le
    refine Glimpse.At.up ?_ (r.tail_dim p m q.le)
    exact ((vy.low (add_lt_of_neg_right _ a)).inf (hz.low (add_lt_of_neg_right _ a))).inf
      (bx.low (add_lt_of_neg_right _ a))

lemma exists_value {g : Glimpse X} (h : ∀ t, g.Reads (r.weight p t)) :
    ∃ t, g.Value (r.weight p) t := by
  apply Glimpse.exists_value (r.weight_mono p) 0 (r.range+1) _ _ h
  · apply le_bot_iff.mp
    exact (compat_of_le bot_le).symm.le_iff.mpr (r.weight_bot le_rfl).le
  · apply top_le_iff.mp
    exact (compat_of_le le_top).symm.le_iff.mpr (r.weight_top (lt_add_of_pos_right _ zero_lt_one)).ge

lemma persists {D : Ac} [Abel D] {Y : D} [Ranked (Sb Y)] [RankCC (Sb Y)]
    {f : RankMono (Sb X) (Sb Y)}
    (hx : ∀ x, (b.band.pre x).Persists f)
    (hy : ∀ y, (r.v.pre p y).Persists f)
    (hz : ∀ z, (r.h.pre p z).Persists f) (t) :
    (r.weight p t).Persists f :=
  (r.test_cohere p t).join_persists
    (fun _ => ((hy _).both (hz _) _).both (hx _) _)

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Reel
