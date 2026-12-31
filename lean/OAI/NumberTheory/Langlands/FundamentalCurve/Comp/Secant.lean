module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Frozen
public import OAI.Combinatorics.Langlands.GapSup

/-!
# Mixed difference estimate on an age interval
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open Shutter ArithmeticIntersections.Toric
namespace Mate

open Combinatorics.Langlands

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C] {X : C}
  {b : BaseGeo X} (m : Mate b)

open Filter _root_.Topology
open scoped RankMetric

/-- Base mass increment in an age and frequency rectangle. -/
def _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Comp.BaseGeo.mass (b : BaseGeo X) (i a : Strip) :=
  rk (b.box i a.hi) - rk (b.box i a.lo)

omit [LengthComplete C] in
lemma _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Comp.BaseGeo.mass_nn (b : BaseGeo X) (i a : Strip) : 0 ≤ b.mass i a :=
  sub_nonneg.mpr (rk_mono (b.box_mono le_rfl a.ok))

def increment (i a : Strip) (t) :=
  rk (m.freeze i a.hi t) - rk (m.freeze i a.lo t)

def scaled (i a : Strip) :=
  b.mass i a / m.v.w / m.h.w / i.lo

variable {i a : Strip} {z w d t t₀ : ℝ}

lemma scaled_nn (hi : i ≤ b.freq) (a) : 0 ≤ m.scaled i a :=
  div_nonneg (div_nonneg (div_nonneg (b.mass_nn ..) m.v.pos.le) m.h.pos.le)
    (b.positive.le.trans hi.1)

lemma gap_diff {L : Type*} [Lattice L] [Ranked L] {x y : L} (k : y ≤ x) :
    gap x y = rk x - rk y := by rw [gap,inf_of_le_right k]

private lemma tile_gap {V} {P}
    (lo : m.tile i a.lo P d w ≤ V) (bot : m.tile i a.hi P d z ≤ V)
    (d' : d ∈ Set.Icc 0 m.v.w) (z' : 0 ≤ z) (le : z ≤ w) (w' : w ≤ m.h.w) :
    gap (m.tile i a.hi P d w) V ≤ d*(w-z)*(b.mass i a / m.v.w / m.h.w) := by
  refine (gap_anti_right (sup_le lo bot) _).trans ?_
  rw [gap_diff (sup_le (m.rect_mono le_rfl a.ok le_rfl le_rfl)
    (m.rect_mono le_rfl le_rfl le_rfl le)),
    eq_sub_of_add_eq (rk_sup_add_rk_inf _ _)]
  have eq : m.tile i a.lo P d w ⊓ m.tile i a.hi P d z = m.tile i a.lo P d z := by
    refine (le_inf (inf_le_left.trans inf_le_left)
      (le_inf (inf_le_right.trans (inf_le_right.trans inf_le_left))
        (inf_le_left.trans (inf_le_right.trans inf_le_right)))).antisymm ?_
    exact le_inf (m.rect_mono le_rfl le_rfl le_rfl le) (m.rect_mono le_rfl a.ok le_rfl le_rfl)
  rw [eq]
  simp only [tile,m.rect_rank _ _ _ _ d' ⟨z'.trans le,w'⟩,
    m.rect_rank _ _ _ _ d' ⟨z',le.trans w'⟩,BaseGeo.mass]
  exact le_of_eq (by ring)


private lemma test_increment (le : t₀ ≤ t) {k : ℝ}
    (test : ∀ e < t, gap (m.freeze i a.hi e)
      (m.freeze i a.hi t₀ ⊔ m.freeze i a.lo t) ≤ k) :
    m.increment i a t ≤ m.increment i a t₀ + k := by
  let F := fun e : Set.Iio t => m.freeze i a.hi e
  have eq : (⨆ e, F e) = m.freeze i a.hi t := by
    refine (iSup_le (fun e => m.freeze_mono le_rfl (le_of_lt e.property))).antisymm ?_
    refine m.freeze_le fun _ hu P _ _ lt => ?_
    obtain ⟨e,l,g⟩ := exists_between lt
    exact le_iSup_of_le (f:=F) ⟨_,g⟩ (m.freeze_tile hu P l)
  have tend := tendsto_atTop_iSup (f:=F) (fun _ _ h => m.freeze_mono le_rfl h)
  rw [eq] at tend
  let G := m.freeze i a.lo t
  let V := m.freeze i a.hi t₀ ⊔ G
  have ev : gap (m.freeze i a.hi t) V ≤ k :=
    le_of_tendsto ((continuous_gap.tendsto _).comp (tend.prodMk_nhds tendsto_const_nhds))
      (Eventually.of_forall fun e => test e e.property)
  have small : gap V G ≤ m.increment i a t₀ := by
    rw [gap_sup₂_eq]
    exact (gap_anti_right (m.freeze_mono le_rfl le) _).trans
      (gap_diff (m.freeze_mono a.ok le_rfl)).le
  rw [add_comm]
  exact (sub_rk_le_gap ..).trans ((gap_triangle _ V _).trans (add_le_add ev small))

/-- Bound the mixed increment in age cap and diagonal
threshold. Use the thin grid theorem. Modulo the other
corners one tile per station suffices; only need pay for the
age × horizontal-depth rectangle still exposed there. -/
lemma secant (k : m.Sharp) (hi : i ≤ b.freq) (ha : 0 ≤ a.lo)
    (lt : t₀ < t) (hz : 0 ≤ z)
    (low : z = 0 ∨ i.hi*a.hi + z < t₀)
    (lo : i.hi*a.lo + z ≤ t₀) (w' : t - i.hi*a.lo ≤ w) (up : w ≤ m.h.w)
    {x} (gx : 0 < x) (high : m.extent i - 2*z < x) :
    m.increment i a t ≤ m.increment i a t₀ + x*(w-z)*m.scaled i a := by
  have L := b.pos_hi hi
  have l := b.positive.trans_le hi.1
  refine m.test_increment lt.le (fun e he => ?_)
  obtain ⟨y,u,v⟩ := exists_between (max_lt (show z < t-i.hi*a.lo by linarith only [lo,lt])
    (sub_lt_sub_right he (i.hi*a.lo)))
  obtain ⟨zy,ey⟩ := max_lt_iff.mp u
  have yw := v.le.trans w'
  have yz := yw.trans up
  have some := k.thin hi (ha.trans a.ok) ⟨hz,zy.le.trans yz⟩ low gx high

  let D := fun n : ℕ => x/i.lo/n
  have small : ∀ᶠ n in atTop,
      D n < m.v.w ∧
      i.hi*D n < y-(e-i.hi*a.lo) ∧ i.hi*D n < (t-i.hi*a.lo)-y ∧
      (z = 0 ∨ i.hi*D n < t₀-(i.hi*a.hi+z)) := by
    have g : Tendsto D atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
    have mlt := g.const_mul i.hi
    rw [mul_zero] at mlt
    refine (g.eventually (gt_mem_nhds m.v.pos)).and
      ((mlt.eventually (gt_mem_nhds (sub_pos.mpr ey))).and
        ((mlt.eventually (gt_mem_nhds (sub_pos.mpr v))).and ?_))
    exact low.elim (fun h => Eventually.of_forall fun _ => Or.inl h)
      (fun h => (mlt.eventually (gt_mem_nhds (sub_pos.mpr h))).mono fun _ => Or.inr)

  obtain ⟨n,grid,gn,dv,d₁,d₂,d₃⟩ := (some.and ((eventually_gt_atTop 0).and small)).exists
  let T : Fin n ↪ Station := Fin.valEmbedding.trans (Infinite.natEmbedding _)
  let V := m.freeze i a.hi t₀ ⊔ m.freeze i a.lo t
  let K := fun j => m.tile i a.hi (T j).s (D n) y
  have g : m.freeze i a.hi e ≤ Finset.univ.sup K ⊔ V := by
    refine grid T T.injective _ (le_sup_left.trans le_sup_right) _ ?_
    intro j u hu z' h
    change _ < _ + i.hi*D n at h
    rcases le_total u a.lo with le|le
    · exact le_sup_of_le_right (le_sup_of_le_right (m.freeze_tile ⟨hu.1,le⟩ (T j)
        (by change i.hi*(u+D n) + z' < t; linarith only [d₁,d₂,h])))
    exact le_sup_of_le_left (Finset.le_sup_of_le (Finset.mem_univ j)
      (m.rect_mono le_rfl hu.2 le_rfl (by linarith only [h,d₁,mul_le_mul_of_nonneg_left le L.le])))
  have gp : (0:ℝ) < n := by exact_mod_cast gn
  have gd : 0 < D n := div_pos (div_pos gx l) gp
  refine (gap_mono_left g V).trans ?_
  rw [gap_sup₂_eq]
  have single (j) : gap (K j) V ≤ D n*(y-z)*(b.mass i a / m.v.w / m.h.w) := by
    refine m.tile_gap (le_sup_of_le_right (m.freeze_tile ⟨ha,le_rfl⟩ (T j)
      (by linarith only [d₂]))) ?_ ⟨gd.le,dv.le⟩ hz zy.le yz
    rcases d₃ with rfl|d
    · simp [tile,rect,m.h.bot _ le_rfl]
    exact le_sup_of_le_left (m.freeze_tile ⟨ha.trans a.ok,le_rfl⟩ (T j) (by linarith only [d]))
  refine (gap_sup_left ..).trans ((Finset.sum_le_sum (fun j _ => single j)).trans ?_)
  apply le_trans (b:=x*(y-z)*m.scaled i a)
  · apply le_of_eq
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      scaled,D]
    rw [← mul_assoc,← mul_assoc,mul_div_cancel₀ _ gp.ne']
    ring
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by gcongr) gx.le) (m.scaled_nn hi _)

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Mate
