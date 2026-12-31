module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.R.Base.Token
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.R.Base.Parcel

/-!
# Low rank mesh on a single digit
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.R

open Studio DC Function

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {p : ℕ} [Fact p.Prime]

namespace Base

variable (B : Base K p)

variable (a : Angle) {e f : Seam K} {n m : ℕ} {s t : ℝ} {d d' : Paint K}


open Filter Topology

private lemma rate (p : ℕ) [Fact p.Prime] (A D : ℝ) :
    Tendsto (fun L => (A + D * ticks L) / (p:ℝ)^L) atTop (𝓝 0) := by
  have hp := (Fact.out : p.Prime).one_lt
  have h := tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hp : (1:ℝ) < p)
  simpa only [add_div, mul_div_assoc,mul_zero,add_zero] using
    (tendsto_const_nhds (x:=A) |>.div_atTop h).add ((ticks_div hp).const_mul D)

private lemma offer {c : TiltO p} (hc : Root c) (i : ℤ) (E : GField) :
    ∃ D : ℝ, ∀ L : ℕ, 0 < L →
      ∃ F ≥ E, Offered c i L F ∧
        F.toll ⟨p,Fact.out⟩ ≤ ticks L + 2 * (L:ℝ) + D := by
  obtain ⟨C,_,h⟩ := tower (base p) hc E
  refine ⟨(-i).toNat + C, fun L hl => ?_⟩
  have hp := (Fact.out : p.Prime)
  have hd : ¬ p ∣ p^L - 1 := by
    intro eq
    have h : p ∣ p^L - (p^L - 1) := Nat.dvd_sub (dvd_pow_self p hl.ne') eq
    rw [Nat.sub_sub_self (Nat.one_le_pow _ _ hp.pos)] at h
    exact hp.not_dvd_one h
  obtain ⟨F,hF,cy,toll,hz⟩ := h (step i L) _ hd
  exact ⟨F,hF,⟨cy,hz⟩,by simpa [step,add_assoc] using toll⟩

variable {B}

private lemma fee_ineq {b T u : ℝ} (hb : 0 ≤ b)
    {F : GField} (toll : F.toll ⟨p,Fact.out⟩ ≤ T)
    {r : ℕ} (m : ((r:ℝ)⁻¹*b+b) * (T + r*2) ≤ u) :
    meshFee F b r ⟨p,Fact.out⟩ ≤ u * Real.log p := by
  erw [meshFee, mul_assoc,mul_comm u]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ m) Ray.logFact.out.le
  gcongr
  exact min_le_left ..

theorem filmed (ma : B.Matched) (lin : B.Linear) {P : B.Firing} (eff : Effective P) :
    Filmed P := by
  intro a e l h b he hb I J i al c c' tag tun d hd t ht N long o
  obtain ⟨D,hD,len⟩ := lin a he.fray (P.hot hd)
  obtain ⟨C,hC,small⟩ := eff a l h b hb I J i al
  obtain ⟨E,through⟩ := tun.through
  obtain ⟨A,off⟩ := offer tun.root i E
  have hp : (0:ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  obtain ⟨g,r,hg,hr,margin⟩ := long.margins (Fact.out : p.Prime).one_lt I.slow_pos
  have lim : Tendsto (fun L =>
      ENNReal.ofReal (C/(p:ℝ)^L * (D*(t+g*ticks L+g*ticks L)))) atTop (𝓝 0) := by
    have lim := rate p (C*(D*t)) (C*(D*(2*g)))
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal (lim.congr (fun L => ?_))
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (Eventually.of_forall (fun _ => bot_le)) ?_
  filter_upwards [margin A t, eventually_ge_atTop 2,
    (rate p (C*(1+t)) (C*g)).eventually (gt_mem_nhds zero_lt_one)]
    with L ⟨m,sep⟩ hL win
  obtain ⟨F,hF,fund,toll⟩ := off L (by omega)
  have hu := mul_nonneg (hb.trans hg).le (Nat.cast_nonneg (α:=ℝ) (ticks L))
  have win : C*(1+(t+g*ticks L)) < (p:ℝ)^L := by
    rw [← add_assoc,mul_add,← mul_assoc]
    exact (div_lt_one (pow_pos hp _)).mp win
  have fee := B.mesh_fee a he F hr hu (fee_ineq hb.le toll m)
  rw [ENNReal.ofReal_mul (by positivity)]
  refine (fee.charge he (P.hot hd) ht _ _ (fun σ => ?_)).trans
    (mul_le_mul' le_rfl (len _ (add_nonneg (add_nonneg ht hu) hu)))
  have hue := e.monoHue_piece F σ
  refine B.token a ma (he.piece F σ) (add_nonneg ht hu) hue
    (small hL (he.piece F σ) hd (add_nonneg ht hu) win fund) ?_ sep.le _
  intro z hz i j v hc
  refine through F hF z ?_ i j v ((hue z hz).trans hc)
  intro h
  exact hz (by simp [Seam.piece, Seam.tint_apply,h])

end Base
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.R
