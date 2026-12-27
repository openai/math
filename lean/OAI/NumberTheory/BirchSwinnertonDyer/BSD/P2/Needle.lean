module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Edges.Opp.Stage.Tame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Edges.Opp.Carrier
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ThinPulse
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Edges.Opp.Stage.Finite

/-!
# Thin seams
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology
open BSD.SharedCat

namespace BSD.P2

theorem FreqBox.pulse_phase (B : FreqBox) (F : Level) (g : F.G) :
    (B.pulse F g).Phase F :=
  ⟨B.pulse_nonneg F g, (B.lsc_pulse F g).compact, B.atLevel_pulse F g, B.bv_pulse F g⟩

namespace Edges.Opp

/-- The combined slot profile. -/
def combine (z : TimeAxis) (f g : Profile) : Profile := f + z.R • g.left z⁻¹

@[simp] theorem mu_combine (z : TimeAxis) (f g : Profile) :
    (combine z f g).mu = f.mu + z.R * g.mu := by simp [combine]

@[simp] theorem nu_combine (z : TimeAxis) (f g : Profile) :
    (combine z f g).nu = f.nu + g.nu := by simp [combine, z.R_pos.ne']

@[simp] theorem combine_zero (z : TimeAxis) (f : Profile) :
    combine z f 0 = f := by simp [combine]

@[simp] theorem combine_one (f g : Profile) : combine 1 f g = f + g := by simp [combine]

theorem phase_combine {F : Level} (z : TimeAxis) {f g : Profile}
    (hf : f.Phase F) (hg : g.Phase F) : (combine z f g).Phase F :=
  hf.add ((hg.left _).smul z.R_pos.le)

namespace Stage
variable {O : H.Arith}

/-- A seam sequence. -/
structure Needle (_S : Stage O) (z : TimeAxis) where
  B : ℕ → FreqBox
  thin : ThinBox z.t B

namespace Needle
variable {S : Stage O} {z : TimeAxis} (N : S.Needle z)

def subseq {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) : S.Needle z :=
  ⟨_, N.thin.subseq hk⟩

def pulse (n : ℕ) : Profile := (N.B n).pulse S.F (S.F.res z.g)

theorem phase (n : ℕ) : (N.pulse n).Phase S.F := (N.B n).pulse_phase ..

/-- Normalizer. -/
def m : Scale := .atom (fun n => (N.pulse n).mu) fun n => (N.B n).mu_pulse_pos ..

@[simp] theorem mass (n : ℕ) : (N.pulse n).mu = N.m n := rfl

/-- The seam cut. -/
def D (a b : ℝ) (n : ℕ) : Cut (S.T a ⧓ S.T b) := S.tri a b (N.pulse n)

theorem free [S.Laws] (a b : ℝ) (n : ℕ) : Free (N.D a b n) :=
  S.free_tri a b (N.phase n).nonneg

theorem small : Tendsto N.m atTop (𝓝 0) := N.thin.tendsto_mu_pulse ..

theorem nu_small : Tendsto (fun n => (N.pulse n).nu) atTop (𝓝 0) :=
  N.thin.tendsto_nu_pulse ..

theorem nu_div : Tendsto (fun n => (N.pulse n).nu / N.m n) atTop (𝓝 z.R) :=
  N.thin.tendsto_nu_div_mu_pulse ..

end Needle

class Short (S : Stage O) : Prop where
  bound : ∃ C : ℝ, 0 < C ∧ ∀ (B : FreqBox) (g : S.F.G), B.h = 1 →
    ∀ᶠ w in atTop, S.Bill (B.pulse S.F g) w
      (C * Real.exp B.y - (B.pulse S.F g).mu * (B.pulse S.F g).nu)

variable (S : Stage O) [S.Laws] [S.Short]

theorem upper_pulse :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : FreqBox) (g : S.F.G),
      S.Upper (B.pulse S.F g)
        (C * Real.exp B.y * B.h ^ 2 - (B.pulse S.F g).mu * (B.pulse S.F g).nu) := by
  classical
  obtain ⟨C,hC,h⟩ := Short.bound (S := S)
  refine ⟨C,hC,fun B g => ?_⟩
  let A : FreqBox := ⟨B.x,B.y,1,B.xy,B.len_le,one_pos⟩
  have p := A.pulse_phase S.F g
  have u := (S.upper_of_large p (h _ _ rfl)).scale p B.pos.le
  have e : B.pulse S.F g = B.h • A.pulse S.F g := by
    ext
    simp only [Profile.smul_apply,FreqBox.pulse_apply,A]
    split <;> simp
  rw [e,Profile.mu_smul,Profile.nu_smul,show B.y = A.y from rfl]
  exact u.mono (by apply le_of_eq; ring)

open MeasureTheory

omit [S.Short] in
theorem upper_congr {p q : Profile} {C : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : p =ᵐ[volume] q) : S.Upper p C ↔ S.Upper q C := by
  simp only [Upper, ξ, S.tri_congr _ _ hp hq h, mu_congr h, nu_congr h]

instance tame : S.Tame := by
  classical
  obtain ⟨C,hC,h⟩ := S.upper_pulse
  refine S.tame_of_short (fun a b => ⟨C * Real.exp b, by positivity, ?_⟩)
  intro g x y hxy _ hy hl
  let B : FreqBox := ⟨x,y,1,hxy,hl,one_pos⟩
  let c : TimeCell := ⟨S.F,g,x,y,hxy⟩
  have hae : B.pulse S.F g =ᵐ[volume] c.profile := by
    filter_upwards [_root_.Filter.eventuallyEqSet_iff.mp c.interior_ae_eq] with z hz
    rw [c.interior_set] at hz
    rw [B.pulse_apply, c.profile_apply, Set.indicator]
    exact if_congr hz rfl rfl
  apply (S.upper_congr (B.pulse_nonneg S.F g) c.profile_nonneg hae).mp
  apply (h B g).mono
  apply (sub_le_self _ (mul_nonneg (B.mu_pulse_pos ..).le (B.nu_pulse_pos ..).le)).trans
  simpa [B] using mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hy) hC.le

theorem E_pulse :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : FreqBox) (g : S.F.G),
      S.E (B.pulse S.F g) ≤ C * Real.exp B.y * B.h ^ 2 := by
  obtain ⟨C,hC,h⟩ := S.upper_pulse
  exact ⟨C,hC,fun B g => by simpa using S.E_le (h B g)⟩

namespace Needle

variable {S} {z : TimeAxis} (N : S.Needle z)

theorem E_small :
    Tendsto (fun n => S.E (N.pulse n) / N.m n) atTop (𝓝 0) := by
  obtain ⟨C,-,h⟩ := S.E_pulse
  have lim := ((N.thin.tendsto_y.rexp.const_mul C).mul N.thin.tendsto_h_sq_div_μ).mul_const
    (S.F.degree : ℝ)
  rw [mul_zero, zero_mul] at lim
  refine squeeze_zero (fun n => div_nonneg (S.E_nonneg (N.phase n)) (N.m.pos n).le) ?_ lim
  intro n
  apply (div_le_div_of_nonneg_right (h (N.B n) _) (N.m.pos n).le).trans
  rw [← N.mass, pulse, FreqBox.mu_pulse]
  exact le_of_eq (by rw [div_div_eq_mul_div]; ring)

variable {a b : ℝ}

theorem D_vary {x y : ℕ → ℝ} (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b))
    (h : ∀ᶠ n in atTop, z.R * N.m n ≤ x n ∧ N.m n ≤ y n) :
    Tendsto (fun n => size (N.D (x n) (y n) n) / N.m n) atTop (𝓝 (a + z.R*b)) := by
  have lim : Tendsto (fun n => S.ξ (x n) (y n) (N.pulse n) / N.m n) atTop (𝓝 0) := by
    have lo := N.nu_small.neg.sub (((N.nu_div.sub_const z.R).max
      (tendsto_const_nhds (x := 0))).mul (hy.sub N.small))
    rw [neg_zero,sub_self,max_self,zero_mul,sub_self] at lo
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo N.E_small ?_ ?_
    · filter_upwards [h] with n hn
      rcases le_total (N.pulse n).nu (x n) with j|j
      · refine (sub_le_self _ (mul_nonneg (le_max_right ..) (sub_nonneg.mpr hn.2))).trans ?_
        rw [le_div_iff₀' (N.m.pos n), mul_neg]
        exact S.ξ_lower (N.phase n) j hn.2
      · refine (sub_le_sub_left (mul_le_mul_of_nonneg_right
          (le_max_left ..) (sub_nonneg.mpr hn.2)) _).trans ?_
        rw [ξ,S.tri_top_of_nu _ (N.phase n) j,cod_top,N.mass]
        rw [le_div_iff₀' (N.m.pos n),mul_sub,← mul_assoc,mul_sub (N.m n),
          mul_div_cancel₀ _ (N.m.pos n).ne']
        linear_combination mul_le_mul_of_nonneg_right hn.1 (sub_nonneg.mpr hn.2)
    · filter_upwards [h] with n hn
      rw [div_le_div_iff_of_pos_right (N.m.pos n)]
      let s := (N.pulse n).nu
      exact (S.ξ_mono_left (N.phase n) hn.2 (le_max_left _ s)).trans
        ((S.ξ_upper (N.phase n) (le_max_right ..) hn.2).trans
        (sub_le_self _ (mul_nonneg (N.phase n).mu_nonneg (N.phase n).nu_nonneg)))
  have add := (hx.add (N.nu_div.mul hy)).add lim
  rw [add_zero] at add
  refine add.congr' ?_
  filter_upwards [h] with n hn
  rw [S.ξ_size _ ((mul_nonneg z.R_pos.le (N.m.pos n).le).trans hn.1)
    ((N.m.pos n).le.trans hn.2),N.mass,sub_div,sub_div,mul_div_cancel_right₀ _ (N.m.pos n).ne']
  unfold D
  ring

omit [S.Laws] [S.Short] in
lemma qm : Tendsto (fun n => z.R*N.m n) atTop (𝓝 0) := by simpa using N.small.const_mul z.R

theorem D_lim (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun n => size (N.D a b n) / N.m n) atTop (𝓝 (a + z.R*b)) :=
  N.D_vary tendsto_const_nhds tendsto_const_nhds
    ((N.qm.eventually (ge_mem_nhds ha)).and (N.small.eventually (ge_mem_nhds hb)))

/-- The normalized seam. -/
def frame (a b : ℝ) : Frame N.m (S.T a ⧓ S.T b) where
  d := N.D a b
  free := N.free a b
  small := by
    by_cases h : 0 < a ∧ 0 < b
    · exact ⟨_, (N.D_lim h.1 h.2).mono_left ultra_le⟩
    have k : dim (S.T a ⧓ S.T b) = 0 := by simpa [mul_eq_zero] using not_and_or.mp h
    refine ⟨0,tendsto_const_nhds.congr fun n => ?_⟩
    have z := le_antisymm ((size_le (N.D a b n)).trans k.le) (size_nonneg _)
    beta_reduce
    rw [z,zero_div]

lemma goes (ha : 0 < a) (hb : 0 < b) :
    N.m.Goes (fun n => size ((N.frame a b).d n)) (a+z.R*b) :=
  (N.D_lim ha hb).mono_left ultra_le

end Needle
end Stage
end Edges.Opp
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
