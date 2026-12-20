module

public import OAI.NumberTheory.BSD.RADCOM.C10.First.Test
public import OAI.NumberTheory.BSD.RADCOM.C10.PP.Basic
import OAI.NumberTheory.BSD.RADCOM.C10.First.Leak
import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Lift
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Legal
import OAI.NumberTheory.BSD.RADCOM.HMat.Basic

/-!
# Matching lower bound for kernels

For a kernel term of a constant-rank term, the rotor loss inequality and the pin leakage
bound together give matching control on the slope: it equals the
negative total cost (with rank measured as a drop, this is the
total cost).
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Wing
open Filter Topology Set

variable {s : Kit} {D : Type} [Fintype D]

namespace Params
variable (p : Params D)

public lemma z_pos : 0 < p.z := div_pos p.δ_pos (by linarith [p.le_R])

public lemma z_lt : p.z < p.δ := div_lt_self p.δ_pos (by linarith [p.le_R])

public lemma bound_ge : 1 ≤ p.bound s := one_le_pow₀ (by linarith [p.le_R])

end Params

namespace Frame
variable (f : Frame D) {Y : s.N.Ob}

def site (t : ℝ) : HMat f.I :=
  f.X + t • f.B.cov

variable [s.Law]

lemma leak_at {p : Params D} (r : Rotor s f p.z)
    (V : Term s f.P Y) {P R : Pins f.I} (t : PinSplit P R f.P) (α : R.J ↪ ℕ)
    {g : s.N.Arr} (hg : g.src = s.plate R (pinTint α))
    (hr : Leak.rate s R (f.site p.z) ≤ 2 * Leak.rate s R (f.site p.δ))
    (hv : V.rk (f.site p.δ) = V.rk (f.site p.z)) (U : Term s r.plane.P (Y * r.W)) :
    U.rk (r.cov 0 (p.δ - p.z)) / r.W.rk ≤
      (V.ker t α g).rk (f.site p.δ) +
        2 * (Term.rdist (r.cov 0 0) U (r.lift (V.ker t α g)) / r.W.rk) := by
  have hle : r.plane.X ≤ r.cov 0 (p.δ - p.z) := by
    simp only [Rotor.cov, atZ, Ext.pad, HMat.zero_pull, add_zero]
    exact le_add_of_nonneg_right (smul_nonneg (sub_nonneg.mpr p.z_lt.le) (QMat.cov_nonneg _))
  have eq : (r.cov 0 (p.δ - p.z)).select r.ext.pe.anc = f.site p.δ := by
    rw [Rotor.cov, atZ, Ext.pad, HMat.zero_pull, add_zero, HMat.add_select, r.ext.X_eq,
      HMat.smul_select, HMat.select, ← QMat.cov_mul, r.ext.B_eq, site, sub_smul]
    abel
  rw [show r.cov 0 0 = r.plane.X by simp [Rotor.cov, atZ, Ext.pad], ← eq, div_le_iff₀ r.pos,
    add_mul, mul_assoc, div_mul_cancel₀ _ r.pos.ne']

  exact Leak.bound t α hg V r.ext.free U r.plane.legal hle
    (by rw [eq,r.ext.X_eq]; exact hr) (by rw [eq,r.ext.X_eq]; exact hv)

variable [s.RotorLaw]

lemma drop_test (V : Term s f.P Y) {P R : Pins f.I} (t : PinSplit P R f.P) (α : R.J ↪ ℕ)
    {g : s.N.Arr} (hg : g.src = s.plate R (pinTint α))
    (p : Params D) (hr : Leak.rate s R (f.site p.z) ≤ 2 * Leak.rate s R (f.site p.δ))
    (hv : V.rk (f.site p.δ) = V.rk (f.site p.z))
    (K : Term s f.P Y) (hk : K = V.ker t α g)
    (C η : ℝ) (hc : K.rk f.X - K.rk (f.site p.z) ≤ p.z * C) (he : p.ε = p.δ * η) :
    f.drop K p.δ ≤
      (1 + p.c) * (p.bound s * f.total K - (p.bound s - 1) * f.cost f.X p.t K) +
      3 * η * Y.rk + 2 * (C / p.R) := by
  obtain ⟨T,hT,r,h⟩ := f.exists_good p K
  have h₀ := f.leak_at r V t α hg hr hv (r.turn K)
  rw [← hk] at h₀
  have h₁ := h.close K
  rw [show Term.rdist _ K K = 0 by simp [Term.rdist], zero_add, atZ, add_zero, add_zero] at h₁

  have h₂ := h.loss (.refl _) K
  dsimp only at h₂
  rw [Sheet.Fat.refl_W, s.rk_one, one_mul, Ext.pad, HMat.zero_pull, add_zero,
    show f.stay.lift (.refl _) K = K by simp [Ext.lift, stay, Term.fat_refl, Term.lift_refl],
    show Term.rdist f.X K K = 0 by simp [Term.rdist], mul_zero, add_zero] at h₂
  have h₃ := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (f.cost_le K (p.t_nonneg.trans hT.le))
      (zero_le_one.trans (p.bound_ge (s := s))))
    (mul_nonneg p.δ_pos.le (add_nonneg zero_le_one p.c_pos.le))
  rw [drop, div_le_iff₀ p.δ_pos]
  rw [he] at h₁ h₂
  unfold site Params.z at *
  linear_combination h₀ + 2*h₁ + h₂ + h₃ + 2*hc

lemma pick_test (K : Term s f.P Y) (C : ℝ) {b : ℝ} (hb : f.total K < b) :
    ∃ r ≥ (3:ℝ), ∃ c ∈ Ioc (0:ℝ) 1, ∃ u ≥ (0:ℝ),
      let L := r ^ (s.a * Fintype.card D)
      (1+c) * (L * f.total K - (L-1) * f.cost f.X u K) + 3*c*Y.rk + 2*(C/r) < b := by
  have h : Tendsto (fun r : ℝ => (1+r⁻¹) * f.total K + 3*r⁻¹*Y.rk + 2*(C/r))
      atTop (𝓝 (f.total K)) := by
    have hi : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    simpa using (((hi.const_add 1).mul_const (f.total K)).add ((hi.const_mul 3).mul_const Y.rk)).add
      ((tendsto_const_nhds.div_atTop tendsto_id (a := C)).const_mul 2)
  obtain ⟨r,hr,hr'⟩ := ((eventually_ge_atTop 3).and (h.eventually (gt_mem_nhds hb))).exists
  refine ⟨r,hr,r⁻¹,⟨inv_pos.mpr (by linarith), inv_le_one_of_one_le₀ (by linarith)⟩, ?_⟩
  let L := r ^ (s.a * Fintype.card D)
  have h' := ((((f.cost_limit K).const_mul (L-1)).const_sub (L * f.total K)).const_mul (1+r⁻¹) |>.add_const
    (3*r⁻¹*Y.rk)).add_const (2*(C/r))

  rw [show L * f.total K - (L-1) * f.total K = f.total K by ring] at h'
  exact ((eventually_ge_atTop 0).and (h'.eventually (gt_mem_nhds hr'))).exists

/-- At a kernel, the drop tends to total cost. -/
public lemma limit_drop (V : Term s f.P Y) {P R : Pins f.I}
    (t : PinSplit P R f.P) (α : R.J ↪ ℕ)
    {g : s.N.Arr} (hg : g.src = s.plate R (pinTint α))
    (hv : ∀ᶠ δ in 𝓝[>] (0 : ℝ), V.rk (f.X + δ • f.B.cov) = V.rk f.X) :
    Tendsto (f.drop (V.ker t α g)) (𝓝[>] 0) (𝓝 (f.total (V.ker t α g))) := by
  let K := V.ker t α g
  refine tendsto_order.2 ⟨fun _ => f.le_drop _,fun b hb => ?_⟩
  obtain ⟨C,_,hC⟩ := rk_secant_bound K (K := {f.X}) isCompact_singleton
    (by simpa using f.legal) f.B.cov_nonneg
  obtain ⟨r,hr,c,hc,u,hu,bound⟩ := f.pick_test K C hb
  have h₀ : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hz : Tendsto (fun δ => δ / r) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using h₀.div_const r,
      mem_of_superset self_mem_nhdsWithin fun _ hd => div_pos hd (by linarith : 0 < r)⟩
  have hs : Tendsto f.site (𝓝[>] 0) (𝓝 f.X) := by
    unfold site
    simpa using (h₀.smul_const f.B.cov).const_add f.X

  have hj := (Leak.continuous_rate s R f.legal.pos).tendsto.comp hs
  have hrate := (hj.comp hz).eventually_lt (hj.const_mul 2)
    (by linarith [Leak.rate_pos s R f.legal.pos])
  filter_upwards [small D hc.1 u, Ioc_mem_nhdsGT zero_lt_one, hv, hz.eventually hv, hrate]
    with δ hd hδ hv₁ hv₂ hle
  let p : Params D := ⟨δ,u,c,r,δ*c,hδ.1,hu,hc.1,hc.2,hr,mul_pos hδ.1 hc.1,hd⟩
  have hk := hC f.X rfl p.z ⟨p.z_pos.le,p.z_lt.le.trans hδ.2⟩
  exact lt_of_le_of_lt (f.drop_test V t α hg p hle.le (hv₁.trans hv₂.symm)
    K rfl C c ((le_abs_self _).trans hk) rfl) bound

end Frame
end OAI.NumberTheory.BSD.RADCOM.C10.Wing
