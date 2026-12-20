module

public import OAI.NumberTheory.BSD.RADCOM.C03.Clear.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.IntervalIntegral
import OAI.NumberTheory.BSD.RADCOM.ClosedInf

/-!
# Grade zero on neutral bundles

Clear cuts, lattice operations, maps.
-/

set_option maxHeartbeats 60000

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet

variable {W : Coh} {A B : W.C.Ob} {X Y : W.G.Cut} {f : W.G.Arr}

namespace Neutral

@[wt] lemma clear_bot (a : W.Neutral A) : W.Clear A ⊥ :=
  ⟨a.bundle.reg_bot, a, a.bundle.deg_bot⟩

@[wt] lemma clear_full (a : W.Neutral A) : W.Clear A (W.η.ob A).full :=
  ⟨a.bundle.reg_full, a, (W.deg_full A).trans a.eq⟩

lemma le_deg_inf (a : W.Neutral A) (h : W.Reg A X) (k : W.Reg A Y) :
    W.deg A X + W.deg A Y ≤ W.deg A (X ⊓ Y) :=
  (W.supermod h k).trans (add_le_of_nonpos_right (a.le (h.sup k)))

lemma le_deg_sup (a : W.Neutral A) (h : W.Reg A X) (k : W.Reg A Y) :
    W.deg A X + W.deg A Y ≤ W.deg A (X ⊔ Y) :=
  (W.supermod h k).trans (add_le_of_nonpos_left (a.le (h.inf k)))

lemma le_deg_map (a : W.Neutral A) (h : W.Reg A X) (i : W.Integral A B f) :
    W.deg A X ≤ W.deg B (f.map X) := by
  have H := W.map_supermod (W.lift_on A B f) h i.right.reg_bot
  rw [i.right.deg_bot, add_zero, bot_sup_eq, i.eta_lift] at H
  exact H.trans (add_le_of_nonpos_left (a.le (h.inf (i.reg_comap i.right.reg_bot))))

lemma le_deg_comap (a : W.Neutral A) (b : W.Neutral B) (h : W.Reg B Y)
    (i : W.Integral A B f) :
    W.deg B Y ≤ W.deg A (f.comap Y) := by
  have H := W.map_supermod (W.lift_on A B f) a.bundle.reg_full h
  rw [a.clear_full.eq, zero_add, i.eta_lift, inf_eq_right.mpr (i.reg_comap h).le] at H
  exact H.trans (add_le_of_nonpos_right (b.le (h.sup (i.reg_map a.bundle.reg_full))))

end Neutral

lemma isClosed_clear (W : Coh) [W.Metric] (A : W.C.Ob) : IsClosed {X | W.Clear A X} := by
  by_cases a : W.Neutral A
  · refine Eq.mp (congrArg IsClosed ?_) ((Metric.closed a.bundle).preimage
      (continuous_id.prodMk (continuous_const (y := (0 : ℝ)))))
    ext X
    change (W.Reg A X ∧ 0 ≤ W.deg A X) ↔ W.Clear A X
    exact ⟨fun ⟨h, k⟩ => h.clear_of_nonneg a k, fun h => ⟨h.reg, h.eq.ge⟩⟩
  · exact (show {X | W.Clear A X} = ∅ from
      Set.eq_empty_iff_forall_notMem.mpr (fun _ h => a (Clear.neutral h))) ▸ isClosed_empty

namespace Clear

@[wt] lemma inf (h : W.Clear A X) (k : W.Clear A Y) : W.Clear A (X ⊓ Y) :=
  (h.reg.inf k.reg).clear_of_nonneg h.neutral <| by
    simpa only [h.eq, k.eq, zero_add] using h.neutral.le_deg_inf h.reg k.reg

@[wt] lemma sup (h : W.Clear A X) (k : W.Clear A Y) : W.Clear A (X ⊔ Y) :=
  (h.reg.sup k.reg).clear_of_nonneg h.neutral <| by
    simpa only [h.eq, k.eq, zero_add] using h.neutral.le_deg_sup h.reg k.reg

lemma map (h : W.Clear A X) (i : W.Integral A B f) (b : W.Neutral B) :
    W.Clear B (f.map X) :=
  (i.reg_map h.reg).clear_of_nonneg b (h.eq.ge.trans (h.neutral.le_deg_map h.reg i))

lemma comap (h : W.Clear B Y) (i : W.Integral A B f) (a : W.Neutral A) :
    W.Clear A (f.comap Y) :=
  (i.reg_comap h.reg).clear_of_nonneg a (h.eq.ge.trans (a.le_deg_comap h.neutral h.reg i))

variable [W.Metric] {ι : Sort*} [Nonempty ι] {u : ι → W.G.Cut}

lemma iInf (h : ∀ i, W.Clear A (u i)) : W.Clear A (⨅ i, u i) :=
  closed_ciInf (W.isClosed_clear A) (fun _ _ => Clear.inf) (OrderBot.bddBelow _) h

lemma iSup (h : ∀ i, W.Clear A (u i)) : W.Clear A (⨆ i, u i) :=
  closed_ciSup (W.isClosed_clear A) (fun _ _ => Clear.sup)
    ⟨_, Set.forall_mem_range.mpr (fun i => (h i).le)⟩ h

end Clear

lemma Integral.clear_ker (i : W.Integral A B f) (a : W.Neutral A) (b : W.Neutral B) :
    W.Clear A f.ker :=
  b.clear_bot.comap i a

lemma Integral.clear_im (i : W.Integral A B f) (a : W.Neutral A) (b : W.Neutral B) :
    W.Clear B f.im := by
  rw [← Arr.map_full i.on.src]
  exact a.clear_full.map i b

lemma Clear.sat_sup (h : W.Clear A X) (k : W.Clear A Y) :
    W.sat A (X ⊔ Y) = W.sat A X ⊔ W.sat A Y := by
  apply W.sat_eq_of_le (sup_le h.reg.sat_le k.reg.sat_le) (h.reg.eta_sup_sat k.reg)
  have v := W.charge.val (W.sat A X) (W.sat A Y)
  rw [← h.reg.sat_inf k.reg, W.charge_sat, W.charge_sat, W.charge_sat,
      (h.inf k).eq, h.eq, k.eq, zero_add, zero_add] at v
  rw [(h.sup k).eq, v]

lemma Clear.sat_map (h : W.Clear A X) {g : W.C.Arr} (hg : g :ₒ A ⟶ B) (b : W.Neutral B) :
    W.sat B ((W.η.arr g).map X) = g.map (W.sat A X) := by
  apply W.sat_eq_of_le (by wt) (h.reg.eta_map_sat hg.src)
  have i := W.integral_eta h.bundle b.bundle hg
  have k := i.clear_ker h.neutral b
  rw [(h.map i b).eq, W.charge.map_eq_gap (hg.src.symm ▸ h.reg.sat_le),
      Charge.gap, ← b.bundle.sat_ker hg, ← h.reg.sat_inf k.reg,
      W.charge_sat, W.charge_sat, h.eq, (h.inf k).eq, sub_self]

lemma Neutral.saturated_im (a : W.Neutral A) (b : W.Neutral B)
    {g : W.C.Arr} (hg : g :ₒ A ⟶ B) : W.Saturated B g.im := by
  have i := W.integral_eta a.bundle b.bundle hg
  have h := (a.clear_full.map i b).reg.saturated
  rwa [a.clear_full.sat_map hg b, W.sat_full, Arr.map_full hg.src] at h

end OAI.NumberTheory.BSD.RADCOM.Coh
