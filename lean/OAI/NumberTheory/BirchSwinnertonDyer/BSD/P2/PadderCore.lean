module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PadderDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Artin

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2


open P1 Interpolation

namespace PadderCore

variable {a b C : ℝ}

/-- Repackage a positive test signal at a level as a seam. -/
public theorem seam {F : Level} {P : F.G → ℝ → ℝ} {E : Set ℝ}
    (hb : 1/2 < b) (hP : HasDecay b P) (hn : 0 ≤ P)
    (hz : ∀ g x, x ∉ E → P g x = 0) :
    ∃ q : Seam, q.AtLevel F ∧ q.signalDown F = P ∧
      q.signal = P ∘ F.res ∧ 0 ≤ q ∧ (∀ z, q z ≠ 0 → z.t ∈ E) := by
  have hl : Function.FactorsThrough (P ∘ F.res) F.res := fun _ _ => congrArg P
  refine ⟨Seam.ofSignal (P ∘ F.res) ⟨_,hl⟩ ⟨_,hb,hP.reindex _⟩,
    Seam.atLevel_ofSignal hl, ?_,Seam.signal_ofSignal .., ?_, ?_⟩
  · funext g
    change (Seam.ofSignal _ _ _).signal (F.surjective_res g).choose = _
    rw [Seam.signal_ofSignal,Function.comp_apply,(F.surjective_res g).choose_spec]
  · rw [Seam.nonneg_def]
    intro z
    rw [Seam.ofSignal_apply]
    exact mul_nonneg (Real.exp_pos _).le (hn _ _)
  · intro z
    rw [Seam.ofSignal_apply,Function.comp_apply]
    contrapose!
    intro h
    rw [hz _ _ h,mul_zero]

/-- Measure level cost just by the spectral density and inverse central
gap; no need to index all the fields or track analytic conductors. -/
def Fits (F : Level) (n : ℕ) : Prop :=
  LogSparse (maxMult F) (n+1) ∧ ZeroGap (maxMult F) (1/(n+1))

lemma exists_fits (F : Level) : ∃ n, Fits F n := by
  obtain ⟨D,_,hm⟩ := maxMult_sparse F
  obtain ⟨δ,hg⟩ := hm.exists_zeroGap
  obtain ⟨n,hn⟩ := exists_nat_gt (max D (1/δ))
  have ⟨hn,hn'⟩ := max_le_iff.mp (hn.le.trans (le_add_of_nonneg_right zero_le_one))
  refine ⟨n,⟨by positivity,fun u s hs => (hm.count u s hs).trans
    (mul_le_mul_of_nonneg_right hn
      (Real.log_nonneg (by linarith [abs_nonneg u])))⟩,
    ⟨by positivity,fun y hy hy' => le_trans ?_ (hg.le y hy hy')⟩⟩
  rw [div_le_iff₀ hg.pos] at hn'
  rwa [div_le_iff₀ (by positivity),mul_comm]

def FitsSeam (p : Seam) (n : ℕ) : Prop :=
  ∃ F, p.AtLevel F ∧ Fits F n

lemma exists_cost (p : Seam) : ∃ n, FitsSeam p n := by
  obtain ⟨F,hF⟩ := p.level
  obtain ⟨n,hn⟩ := exists_fits F
  exact ⟨n,F,hF,hn⟩

open Classical

/-- Least cost bound realized at some level of this seam. -/
def cost (p : Seam) : ℕ := Nat.find (exists_cost p)

structure Good (a b : ℝ) (k : ℕ) (M : ℕ → ℝ) (p : Seam) (T : ℝ) (E : Set ℝ)
    (q : Seam) : Prop where
  nonneg : 0 ≤ q
  packet : q - p ∈ nulls Seam
  support (z) : q z ≠ 0 → z.t ∈ E
  fiber (g g' : GQ) : p.signal g = p.signal g' → q.signal g = q.signal g'
  of_null : p ∈ nulls Seam → q = 0
  decay : q.HasDecay b
  bound (j : ℕ) : (q.U ⟨-T,1⟩).decayNorm b j ≤
    M j * Real.exp (a * |T|) * p.decayNorm a (j+k)

variable (ha : 0 < a) (ha' : a ≤ 1/2) (hb : 1/2 < b) (hc : 1 ≤ C)
include ha ha' hb hc

lemma fixed (n : ℕ) :
    ∃ k M, (∀ j, 0 < M j) ∧ ∀ (p : Seam) (T : ℝ) (E : Set ℝ), Room E T C →
      FitsSeam p n → ∃ q, Good a b k M p T E q := by
  obtain ⟨k,H,M,_,hM,h⟩ := padding.{0} ha (ha'.trans hb.le)
    (zero_lt_one.trans_le hc) (show (0:ℝ) < n+1 by positivity)
  let M' (j) := M j * Real.exp (H / (1/(n+1)))
  have hM' (j) : 0 < M' j := mul_pos (hM j) (Real.exp_pos _)
  refine ⟨k,M',hM',?_⟩
  rintro p T E hE ⟨F,hF,hm,hg⟩
  by_cases hp : p ∈ nulls Seam
  · refine ⟨0,le_rfl,(nulls Seam).sub_mem (nulls Seam).zero_mem hp, ?_,?_,
      fun _ => rfl, .zero, fun j => ?_⟩
    · simp
    · simp
    · simpa using mul_nonneg (mul_nonneg (hM' j).le (Real.exp_pos (a*|T|)).le)
        (p.decayNorm_nonneg a (j+k))
  have hp' := (p.smooth.hasDecay ha').decay
  have hdown : HasDecay a (p.signalDown F) :=
    hp'.reindex (fun g : F.G => (F.surjective_res g).choose)
  obtain ⟨P,hP,hfiber,hbound⟩ := h (maxMult_neg F) hm hg hE hdown
  obtain ⟨q,hqF,hqd,hq,hn,hs⟩ := seam hb hP.decay hP.nonneg hP.zero
  refine ⟨q,hn,?_,hs,fun g g' he => ?_, (hp · |>.elim), ?_, fun j => ?_⟩
  · rw [Seam.mem_nulls,Seam.toProfile_sub,hqF.isNull_sub_iff_packetEq hF,hqd]
    exact (hP.jets.artinMatch (ha.trans_le (ha'.trans hb.le)) hP.decay ha hdown).packetEq
  · rw [hq]
    apply hfiber
    funext t
    rw [hF.signalDown_res,hF.signalDown_res]
    exact congrFun he t
  · rw [Profile.HasDecay,hq]
    exact hP.decay.reindex F.res
  · rw [Seam.toProfile_U,Profile.decayNorm,Profile.signal_U,hq]
    simp only [inv_one, mul_one]
    exact le_trans ((hP.decay.shift (-T)).norm_reindex F.res j)
      ((hbound j).trans (mul_le_mul_of_nonneg_left
        (hp'.norm_reindex (fun g : F.G => (F.surjective_res g).choose) _)
        (mul_nonneg (hM' j).le (Real.exp_pos _).le)))

end PadderCore

open PadderCore

public theorem nonempty_padder_core {a b C : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 2)
    (hb : 1 / 2 < b) (hc : 1 ≤ C) : Nonempty (Padder a b C) := by
  classical
  choose k M hM h using fixed ha ha' hb hc
  choose q hq using fun (p : Seam) T E hE =>
    h (cost p) p T E hE (Nat.find_spec (exists_cost p))
  refine ⟨⟨q,fun p T E hE => (hq p T E hE).nonneg,
    fun p T E hE => (hq p T E hE).packet,
    fun p T E hE => (hq p T E hE).support,
    fun p T E hE => (hq p T E hE).fiber _ _,
    fun p T E hE => (hq p T E hE).of_null,
    fun p T E hE => (hq p T E hE).decay,
    fun F => ?_⟩⟩
  obtain ⟨n,hn⟩ := exists_fits F
  let s := Finset.Iic n
  refine ⟨s.sup k, fun j => ?_⟩
  refine ⟨∑ i ∈ s, M i j,
    Finset.sum_pos (fun i _ => hM i j) ⟨n,Finset.mem_Iic.mpr le_rfl⟩, ?_⟩
  intro p hp T E hE
  have hcost : cost p ∈ s :=
    Finset.mem_Iic.mpr (Nat.find_min' (exists_cost p) ⟨F,hp,hn⟩)
  refine ((hq p T E hE).bound j).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hM (cost p) j).le (Real.exp_pos _).le)
    |>.trans (mul_le_mul_of_nonneg_right ?_ (p.decayNorm_nonneg _ _))
  · exact (p.smooth.hasDecay ha').decay.monotone_norm
      (Nat.add_le_add_left (Finset.le_sup (f:=k) hcost) j)
  · exact mul_le_mul_of_nonneg_right (Finset.single_le_sum
      (f := fun i => M i j) (fun i _ => (hM i j).le) hcost) (Real.exp_pos _).le

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
