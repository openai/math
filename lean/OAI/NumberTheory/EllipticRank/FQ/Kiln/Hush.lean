module
public import OAI.NumberTheory.EllipticRank.FQ.Kiln.Red

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi
open HX.Knobs

variable {z : Input} {a b : z.sig.Wire}

open Classical HX

namespace Batch
variable (x : Batch a) (p : z.P) {r : z.Voices a}

def cloak (h : x.Clear r) (t : z.Cmd r) (ht : z.Valid t) : Plan a :=
  (x.pan p h.1).both (x.smelt h.sings t ht)

@[legal] theorem legal_cloak : Legal (@cloak z) := by unfold cloak; legal

@[simp] theorem cloak_local (h : x.Clear r) {t : z.Cmd r} (ht : z.Valid t) (i : z.loc) :
    (localAt i).zone (x.cloak p h t ht) =
      if Inside p i then x.molten Oracle.master i h.sings t ht else ⊥ := by
  rw [cloak,Lab.zone_both,pan_local]
  split_ifs
  · exact inf_eq_right.mpr (x.molten_sub _ _ h ht)
  · exact bot_inf_eq _

/-- Batch mute in integrated hot. Laws by checking locally. -/
def hush (h : x.Clear r) (t : z.Cmd r) (ht : z.Valid t) : (H z).Zone a :=
  (ambient z).zone (x.cloak p h t ht)

@[legal] theorem legal_hush : Legal (@hush z) := by unfold hush; legal

variable (h : x.Clear r) {t : z.Cmd r}

theorem hush_le (ht : z.Valid t) :
    x.hush p h t ht ≤ red p (x.zone h.1) := by
  rw [hush,cloak,Lab.zone_both,red_eq]; exact inf_le_left

theorem hush_zero :
    x.hush p h 0 Input.valid_zero = red p (x.zone h.1) := by
  rw [red_eq]
  apply ambient_eq; intro i
  rw [cloak_local,pan_local,molten_empty _ _ _ h _ (by standardize; rfl)]

theorem hush_add {u : z.Cmd r} (ht : z.Valid t) (hu : z.Valid u) :
    x.hush p h (t+u) (ht.add hu) = x.hush p h t ht ⊓ x.hush p h u hu := by
  unfold hush
  rw [← Lab.zone_both]
  apply ambient_eq; intro i
  by_cases e : Inside p i
  · simpa [e] using! x.molten_add Oracle.master i h.sings ht hu
  · simp [e]

theorem hush_stereo {s : z.Voices b} {y : Batch b}
    (k : y.Clear s) {u : z.Cmd s} (ht : z.Valid t) (hu : z.Valid u) :
    (x.pair y).hush p (h.pair k) _ (ht.stereo hu) =
      (x.hush p h t ht).prod (y.hush p k u hu) := by
  unfold hush
  rw [← Lab.zone_pair]
  apply ambient_eq; intro i
  rw [Lab.zone_pair,cloak_local,cloak_local,cloak_local]
  split_ifs
  · exact x.molten_stereo _ _ h k ht hu
  · symm; apply Zone.dim_eq_zero.mp; simp

theorem hush_wait (ht : z.Valid t) (d : Tick z.G) :
    x.hush p h _ (ht.waitCmd d.nonneg) =
      (red p (x.zone h.1)).rollPre (z.G.res d.val) (x.hush p h t ht) := by
  unfold hush
  rw [red_eq,← Lab.zone_pre]
  apply ambient_eq; intro i
  rw [Lab.zone_pre,pan_local,cloak_local,cloak_local]
  split_ifs
  · exact x.molten_wait _ _ h ht d
  · symm; apply bot_unique; intro _ _ m; exact (Zone.mem_rollPre.mp m).1

theorem hush_tap (f : z.sig.Arr a b) :
    x.hush p h _ (Input.valid_tap f) = (red p (x.zone h.1)).ker f := by
  rw [red_eq,← Lab.zone_ker]
  apply ambient_eq; intro i
  rw [Lab.zone_ker,pan_local,cloak_local]
  split_ifs
  · exact x.molten_exact _ _ h _ f (by standardize; rfl)
  · rw [Zone.ker_bot]

/-- Any subzone splits along masks. Check equality locally
(phrased with `W ⊓ red ...` on right since hypothesis needn't localize). -/
theorem hush_split (mask : IPred z.loc) (W : (H z).Zone a)
    (hw : W ≤ red p (x.zone h.1)) :
    (W ⊓ x.hush p h _ (Input.valid_blind mask)) ⊔
      (W ⊓ x.hush p h _ (Input.valid_blind (z.flip mask))) = W := by
  refine Eq.trans ?_ (inf_eq_left.mpr hw)
  obtain ⟨E,rfl⟩ := (ambient z).rep W
  unfold hush
  rw [red_eq,← Lab.zone_both,← Lab.zone_both,← Lab.zone_either,← Lab.zone_both]
  apply ambient_eq; intro i
  have e : i ∈ z.flip mask ↔ ¬ i ∈ mask := by standardize; rfl
  simp only [Lab.zone_either,Lab.zone_both,cloak_local,pan_local,x.molten_blind _ _ h,e]
  split_ifs <;> simp
