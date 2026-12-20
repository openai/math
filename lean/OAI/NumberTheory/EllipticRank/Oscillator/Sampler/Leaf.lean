module
public import OAI.NumberTheory.EllipticRank.Oscillator.Sampler.Pen
public import OAI.NumberTheory.RankCircuits.Ramp.Relates

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

variable {E : EC.Env} {A : Arena topS} {V : A.Obj}
variable {B C : Obj.{0}}

open HChannel
variable {K L : PipeKey E} {s : Draw E B} {r : ℝˢ}

theorem Models.best (x : WideArrow s) (k : Broad K) (h : Models s K r) :
    ∃ t : Draw E (out K), WideArrow t ∧ hSame s t ∧
      0 ≤ r ∧ drawTV t (pen leftPen K) ≤ r + fee K := by
  have e : ∃ t : Draw E (out K), hSame s t ∧
      ∀ a, Models s K a → 0 ≤ a ∧ drawTV t (pen leftPen K) ≤ a + fee K := by
    have b := leftPen_uniform
    standardize with h b
    exact h.best b
  let t : Draw E (out K) := ★(Classical.choose e)
  have a : hSame s t ∧
      ∀ a, Models s K a → 0 ≤ a ∧ drawTV t (pen leftPen K) ≤ a + fee K :=
    ★(Classical.choose_spec e)
  exact ⟨t,by brief,a.1,a.2 _ h⟩

theorem default_pen (k : Tuneful K) : Named (pen leftPen K) := by brief [k.name]

namespace Console

variable (c : Console E V)

/-- Channel point from full sampler with default pen (first coin). -/
def leaf (K : PipeKey E) := c.sample (pen leftPen K)

variable [Oven V]

@[legal] theorem legal_leaf : Legal c.leaf := by unfold leaf; legal

theorem model_cost (x : WideArrow s) (k : Tuneful K) (h : Models s K r) :
    ((c.sample s).d (c.leaf K)).val^2 ≤ₐ[sampleS.v] feeAt (info (out K)) r := by
  have b := k.name; have m := k.gentle
  obtain ⟨t,y,e,p,v⟩ := h.best x (by brief)
  have q := c.sample_tv y (by brief) v
  have n := output K
  rw [c.sample_same e,leaf]
  have f := fee_add (I:=info (out K)) (by trop) p (fee_nonneg _) m.fee
  trop

theorem model_near (x : WideArrow s) (k : Tuneful K) (h : Models s K r)
    (p : sampleS.Tiny r) :
    (c.sample s).Near sampleS (c.leaf K) := by
  have e := c.model_cost x k h
  unfold feeAt at e
  rtrop [k.gentle]

theorem tv (k : Tuneful K) (l : Tuneful L) (p : Pairs K L r) :
    ((c.leaf K).d (c.leaf L)).val^2 ≤ₐ[sampleS.v] feeAt (info (out K)) r := by
  have h : Models (pen leftPen L) K (r+fee L) := by
    have u := leftPen_uniform
    standardize with p u; exact p.models u
  have e := c.model_cost ((default_pen l).mono normal_wide) k h
  rw [Arena.Pt.d_comm,leaf]
  trop [fee_add (I:=info (out K)) (by trop [k.gentle]) p.nonneg (fee_nonneg _) l.gentle.fee]

theorem leaf_near {g : Scale} (k : Tuneful K) (l : Tuneful L)
    (m : g.Mod (info (out K))) (u : g.Mod U)
    (b : g ≤ sampleS) (h : Relates g K L) :
    (c.leaf K).Near g (c.leaf L) := by
  obtain ⟨z,t,r⟩ := h
  have p : Pairs K L z := by
    standardize with r
    exact ⟨_,(unif _).avg_le (Classical.choose_spec r)⟩
  have e := c.tv k l p
  unfold feeAt at e
  rtrop

theorem leaf_le (k : Tuneful K) :
    ((c.leaf K).d c.center).val^2 ≤ₐ[sampleS.v] W * info (out K) := by
  unfold leaf
  have h : W * hH (pen leftPen K) ≤ W * info (out K) := by
    apply mul_le_mul_of_nonneg_left _ (by trop)
    standardize; exact H_le_log_card _
  rtrop [k.gentle,c.sample_radius ((default_pen k).mono normal_wide)]
