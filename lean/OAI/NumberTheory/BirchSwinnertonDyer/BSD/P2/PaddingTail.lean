module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.NullUpper
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Switch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingCut

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

/-!
# Small tails in controlled families

`Seam.Small` records a null-majorant and switch allowance budget, met in both
masses at once. The tail after cutoff at `tailTime` or later is small in this
sense; `tailTime` grows at most linearly under control (assuming also that the
reciprocal of the positive budget grows at most exponentially). We make the
choice pointwise and flip-invariant to simplify use on twist families.
-/

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Real

namespace Seam

structure Small (p : Seam) (d : ℝ) : Prop where
  nullUpper_mu : p.nullUpper.mu ≤ d
  nullUpper_nu : p.nullUpper.nu ≤ d
  switch_mu (v : Bool) : (p.switchPanel 0 v).total.mu ≤ d
  switch_nu (v : Bool) : (p.switchPanel 0 v).total.nu ≤ d

variable {a : ℝ}

theorem small_bound (F : Level) (ha : 1/2 < a) :
    ∃ k : ℕ, ∃ M > 0, ∀ (p : Seam), p.AtLevel F → p.HasDecay a →
      ∀ d, M * p.decayNorm a k ≤ d → p.Small d := by
  obtain ⟨C,hC,b⟩ := Profile.nullHull_mass F ha
  obtain ⟨k,D,hD,c⟩ := switchPanel_mass F
  refine ⟨k,max C D,by positivity, fun p hp hd d h => ?_⟩
  have h₁ : C * p.decayNorm a 0 ≤ d :=
    (mul_le_mul (le_max_left ..) (hd.decay.monotone_norm (Nat.zero_le k))
      (p.decayNorm_nonneg ..) (by positivity)).trans h
  have h₂ : D * p.decayNorm (1/4) k ≤ d :=
    (mul_le_mul (le_max_right ..) (hd.norm_mono (by linarith : 1/4 ≤ a) k)
      (p.decayNorm_nonneg ..) (by positivity)).trans h
  obtain ⟨bm,bn⟩ := b p hp _ hd.bound
  have sw := c p hp 0
  simp only [abs_zero, zero_div, sub_zero, add_zero, exp_zero, mul_one] at sw
  exact ⟨bm.trans h₁, bn.trans h₁, fun v => (sw v).1.trans h₂, fun v => (sw v).2.trans h₂⟩

def tailTimes (p : Seam) (d : ℝ) : Set ℝ :=
  {L | 0 ≤ L ∧ ∀ T ≥ L, (p - p.cut T).Small d}

lemma exists_tail_time {I : Type} {u : I → ℝ} {p : I → Seam} {d : I → ℝ}
    (hp : Controlled u p) (hd : ∀ i, 0 < d i) (hd' : ExpLin u (fun i => (d i)⁻¹)) :
    ∃ L, Lin u L ∧ ∀ i, L i ∈ (p i).tailTimes (d i) := by
  obtain ⟨⟨F,hF⟩,a,ha,hp⟩ := hp
  obtain ⟨b, hb, h⟩ := exists_between ha
  obtain ⟨k,M,hM,c⟩ := small_bound F hb
  have he : ExpLin u (fun i => (d i / M)⁻¹) := by
    refine ((ExpLin.const u M).mul hd').congr ?_
    intro i
    rw [inv_div, div_eq_mul_inv]
  obtain ⟨L,hL,q⟩ := hp.exists_small_tail h k (fun i => div_pos (hd i) hM) he
  refine ⟨_, (Lin.const u 0).max hL, fun i => ⟨le_max_left .., fun T ht => ?_⟩⟩
  exact c _ ((hF i).sub (cut_atLevel (hF i) T))
    (((hp.decay i).mono h.le).sub ((p i).cut_decay T _)) _
    ((le_div_iff₀' hM).mp (q i T ((le_max_right ..).trans ht)))

variable (p : Seam) (d : ℝ)

/-- A time after which the tails of both orientations are small. -/
def tailTime : ℝ :=
  max (sInf (p.tailTimes d)) (sInf (p.transpose.tailTimes d)) + 1

@[simp] lemma tailTime_transpose : p.transpose.tailTime d = p.tailTime d := by
  simp [tailTime, max_comm]

@[simp] lemma tailTime_rev : (rev p).tailTime d = p.tailTime d := tailTime_transpose ..

variable {d}

lemma tailTimes_nonempty (hd : 0 < d) : (p.tailTimes d).Nonempty := by
  obtain ⟨_,_,h⟩ := exists_tail_time (Controlled.const (fun _ : Unit => 0) p)
    (fun _ => hd) (ExpLin.const ..)
  exact ⟨_, h ()⟩

lemma small_tail (hd : 0 < d) {T : ℝ} (h : p.tailTime d ≤ T) :
    (p - p.cut T).Small d := by
  have hi : sInf (p.tailTimes d) < T :=
    ((le_max_left ..).trans_lt (lt_add_one _)).trans_le h
  obtain ⟨_,ht,h'⟩ := exists_lt_of_csInf_lt (p.tailTimes_nonempty hd) hi
  exact ht.2 T h'.le

variable {I : Type} {u : I → ℝ} {p : I → Seam} {d : I → ℝ}

private lemma lin_sInf_tailTimes (hp : Controlled u p) (hd : ∀ i, 0 < d i)
    (hd' : ExpLin u (fun i => (d i)⁻¹)) :
    Lin u (fun i => sInf ((p i).tailTimes (d i))) := by
  obtain ⟨L,hL,h⟩ := exists_tail_time hp hd hd'
  refine hL.of_le' (fun i => ?_)
  have hm : 0 ∈ lowerBounds ((p i).tailTimes (d i)) := fun _ ht => ht.1
  rw [abs_of_nonneg (le_csInf ⟨_,h i⟩ (fun _ ht => hm ht))]
  exact csInf_le ⟨_,hm⟩ (h i)

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Controlled.tailTime (hp : Controlled u p) (hd : ∀ i, 0 < d i)
    (hd' : ExpLin u (fun i => (d i)⁻¹)) :
    Lin u (fun i => (p i).tailTime (d i)) :=
  ((lin_sInf_tailTimes hp hd hd').max (lin_sInf_tailTimes hp.seam_transpose hd hd')).add
    (Lin.const u 1)

end Seam

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
