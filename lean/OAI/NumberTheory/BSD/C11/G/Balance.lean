module
public import OAI.NumberTheory.BSD.C11.G.Analysis.Spec
public import OAI.NumberTheory.BSD.C11.G.Deck
import OAI.NumberTheory.BSD.C11.G.PenaltyLimit

/-!
# Assemble moment comparison: the analytic input

A Deck gives a family of modifications with two comparisons,
one for fixed and one for diverging penalties.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.C11.G

open HeckeWeil.AR ShaFiniteness Stage Obj Paints MatrixDegree Plane MeasureTheory Topology

variable {β : Set.Ioc (0 : ℝ) 1} {flip : Bool}
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {s : Ω → Plane}

section iso

variable {L M : Type*} [RankLat L] [RankLat M]

private def carryCell (e : L ≃o M) (c : Cell L) : Cell M where
  yes := e c.yes
  no := e c.no
  inf_eq_bot := by rw [← map_inf, c.inf_eq_bot, map_bot]
  sup_eq_top := by rw [← map_sup, c.sup_eq_top, map_top]

private def carry (e : L ≃o M) (h : ∀ x, len (e x) = len x)
    (z : Label L Ω) : Label M Ω where
  mass := z.mass
  raw s hs := carryCell e (z.raw s hs)
  len_raw hs := by rw [carryCell, h, z.len_raw]
  raw_mono h := ⟨e.monotone (z.raw_mono h).1, e.monotone (z.raw_mono h).2⟩
  raw_univ := by rw [z.raw_univ]; exact Cell.ext (map_top e) (map_bot e)
  raw_compl hs := by rw [z.raw_compl hs]; rfl

private lemma resolved_carry {d : Degree L} {f : Degree M}
    (e : L ≃o M) (h : ∀ x, len (e x) = len x)
    (k : ∀ x, f.extd (e x) = d.extd x)
    {z : Label L Ω} {g : Ω → ℝ} (r : d.Resolved z g) :
    f.Resolved (carry e h z) g := by
  have reg x : f.reg (e x) ↔ d.reg x := by
    rw [← f.extd_ne_bot, ← d.extd_ne_bot, k]
  have deg x (hx : f.reg (e x)) : f.d (e x) = d.d x :=
    WithBot.coe_eq_coe.mp (by rw [← f.extd_eq hx, k, d.extd_eq ((reg x).mp hx)])
  have rg s := (reg _).mpr (r.reg s)
  refine ⟨r.integrable, rg, fun hs => (deg _ (rg _)).trans (r.d hs), fun t => ?_⟩
  refine Eq.trans ?_ (r.call t)
  apply le_antisymm
  · apply f.call_le
    intro y hy
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [h, deg x hy]
    exact d.le_call ((reg _).mp hy) _
  · apply d.call_le
    intro x hx
    have hy := (reg x).mpr hx
    rw [← h, ← deg x hy]
    exact f.le_call hy _

private lemma depicts_carry {D : PlaneDegree β L} {E : PlaneDegree β M}
    (r : Depicts D ν s)
    (e : L ≃o M) (h : ∀ x, len (e x) = len x)
    (k : ∀ (S) (_ : 0 ≤ S) (x), (E.pp S).extd (e x) = (D.pp S).extd x) :
    Depicts E ν s := by
  obtain ⟨z, m, g⟩ := r
  exact ⟨carry e h z, m, fun x => resolved_carry e h (k _ (outer_nonneg x)) (g x)⟩

end iso

open Filter

variable {u : Ultrafilter ℕ} [UFree u]
variable {C : ℕ → Stage} [∀ i, (C i).Full] {B : Stage} [B.Full]
variable {t : Transport C B} [t.Exact] {h : t.Ultra u}
variable {V : ∀ i, (C i).Obj} {W Y : B.Obj}
variable {p : ∀ i, Platform β (V i)} {D : PlaneDegree β W.Cut} {P : Present W Y}
variable {l : t.Link V W} {e : (twoInk β).Euler}

private lemma modifies [LimitAPI] (c : Deck h l p D P flip e)
    (d : Depicts c.accord.target ν s)
    {δ : ℕ → ℝ} (hδ : Tendsto δ u (𝓝 0))
    (r : ∀ i k, Trial flip (p i) (penaltyK k - δ i) (penaltyK k)) :
    Modifies u flip e ν s (fun i => (p i).pre) (fun i k => (r i k).E) where
  safe := c.safe
  tail k := .of_forall fun i _ ht => add_le_add
    ((r i (k i)).receipt.call ht) ((r i (k i)).receipt.put ht)
  mass k := by
    refine ⟨Y.vol + 1, ?_⟩
    refine (c.vol.eventually (ge_mem_nhds (lt_add_one _))).mono fun i hi => ?_
    exact (r i (k i)).vol.le.trans hi
  limit k hb := by
    obtain ⟨fit, X, R, E, lim, g, tail⟩ := c.take_limit (fun i => r i (k i)) hb hδ
    refine ⟨fit, X.Cut, inferInstance, R, E, lim, ?_, ?_⟩
    · intro m hm
      exact ⟨Y.Cut, inferInstance, _, g.comparison
        (tail _ (.of_forall fun i => by rw [hm])), d⟩
    · intro ht
      have tails a : g.Tails a := by
        obtain ⟨m, hm⟩ := exists_nat_gt a
        refine tail _ ((ht.eventually (eventually_ge_atTop m)).mono fun i hi => ?_)
        exact hm.le.trans ((Nat.cast_le.mpr hi).trans (le_add_of_nonneg_right zero_le_one))
      obtain ⟨_, q, hq, v⟩ := g.iso (fun a _ => tails a)
      exact ⟨g.zero, depicts_carry d q hq v⟩

public theorem Deck.balanced [LimitAPI] [MidEnergy]
    (c : Deck h l p D P flip e)
    (d : Depicts c.accord.target ν s)
    (size : Sized flip ν s) :
    Balanced flip β (e (sw β (basis 0)) (sw β (basis 1))) ν s := by
  obtain ⟨n, hn⟩ := UFree.exists_tendsto (U := u)
  have hδ := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  apply MidEnergy.balanced ‹UFree u› size (modifies c d (hδ.comp hn)
    (fun i k => Classical.choice (c.ready i _ _ ?_ ?_)))
  · apply sub_nonneg.mpr
    refine (one_div_le_one_div_of_le one_pos
      (le_add_of_nonneg_left (Nat.cast_nonneg (n i)))).trans ?_
    rw [div_one]
    exact le_add_of_nonneg_left (Nat.cast_nonneg k)
  · exact sub_lt_self _ (by rw [Function.comp_apply]; positivity)

end OAI.NumberTheory.BSD.C11.G
