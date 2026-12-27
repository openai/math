module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Glide.Step

/-!
# Compact steps

For very short displacements inside a disk with shared continuation,
the step (with target multiplicity twice source) is exponentially
close to identity.

We apply a scalar Taylor tail estimate in a fixed disk displaced from
the origin by d. Read low-mode errors at the origin via Cauchy on a
circle of radius comparable to the displacement.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Glide
open Laurent Filter _root_.Topology Topology Matrix Common.TruncPath

variable {R : ℝ} {d : ℂ}

private structure Near (R : ℝ) (d : ℂ) : Prop where
  pos : 0 < R
  small : R ≤ 1/2
  nz : 0 < ‖d‖
  close : ‖d‖ ≤ R^2/16

private lemma Near.lt (hd : Near R d) : 2*‖d‖ < R := by
  nlinarith [hd.pos,hd.small,hd.close]

private lemma tail {f : ℂ → ℂ} {M} (hf : Breath (2*R) M f) (hM : 0 ≤ M)
    (hd : Near R d) (m : ℕ) :
    Breath (‖d‖/2) ((2*‖d‖/R)^m * ((1+m)*M))
      (fun z => play (parse m (fun w => f (d+w))) (-d+z) - f z) := by
  have hd' := hd.nz
  have hl := hd.lt
  have hr := hd.pos
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · exact ((analytic_play ..).comp (analyticAt_const.add analyticAt_id)).sub
      (hf.analytic z (by linarith))
  have hg := hf.shift (show ‖d‖ + R ≤ _ by linarith)
  have hs := starts_holo (hg.analytic 0 (by simpa using hr.le))
  have ne : -d+z ≠ 0 := by
    intro e
    have : z = d := by linear_combination e
    subst z
    linarith
  have hw : ‖-d+z‖ ≤ 2*‖d‖ :=
    (norm_add_le ..).trans (by rw [norm_neg]; linarith)
  rw [norm_sub_rev]
  have ht := norm_tail (@exponent_injective m) hs exponent_hits hr
    (fun _ _ => hg.analytic _) (fun _ h => hg.bound _ h.le) _ ne (hw.trans hl.le)
  rw [add_neg_cancel_left, zpow_natCast,Fintype.card_fin] at ht
  exact ht.trans (by gcongr)

variable {q : ℕ}

private lemma return_cost {f : ℂ → ℂ} {M} (hf : Breath (2*R) M f) (hM : 0 ≤ M)
    (hd : Near R d) (i : Fin q) :
    ‖(lane q (2*q) (-d) *ᵥ parse (2*q) (fun w => f (d+w))) i - parse q f i‖ ≤
      (1+2*q)*M*(1/2)^q := by
  have hr := hd.pos
  have hn := hd.nz
  rw [lane_mulVec,parse,parse,← map_sub]
  refine ((tail hf hM hd (2*q)).cauchy (by positivity) i.val).trans ?_
  have hu : 1 ≤ (‖d‖/2)⁻¹ := (one_le_inv₀ (by positivity)).mpr
    (by linarith [hd.lt,hd.small])
  have hp : (2*‖d‖/R)^2 * (‖d‖/2)⁻¹ ≤ 1/2 := by
    field_simp
    linarith [hd.close]
  push_cast
  rw [mul_comm _ ((1+2*q)*M),mul_assoc,pow_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  apply le_trans _ (pow_le_pow_left₀ (by positivity) hp q)
  rw [mul_pow]
  gcongr
  exact i.isLt.le

variable {B : Latch} {t : Tip B.U} {S : Stock B t}
  {x y : Univ t.base} {f : ℂ → Univ t.base} {C : ℝ}

private structure Canopy (S : Stock B t) (x y : Univ t.base) (f : ℂ → Univ t.base)
    (R C : ℝ) : Prop where
  near : Near R (spanY x y)
  nn : 0 ≤ C
  shade : ∀ c ∈ S.dyes, Breath (2*R) C (fun z => S.eval (f z) c)
  left : f =ᶠ[𝓝 0] road x
  right : (fun z => f (spanY x y + z)) =ᶠ[𝓝 0] road y

private lemma canopy (S : Stock B t) (h : Nibble x y) : ∃ f R C, Canopy S x y f R C := by
  obtain ⟨ne,R,⟨hr,hs⟩,hd,f,hf,hy⟩ := h
  have hn : Near R (spanY x y) := ⟨hr,hs,norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm ne)),hd⟩
  obtain ⟨C,hC,hh⟩ := ((eventually_ge_atTop 0).and
    (S.breath_pad hf (by linarith : 2*R < _) S.dyes_finite)).exists
  exact ⟨_,_,_,hn,hC,hh,hf.on_road (by positivity),hf.road_shift (by linarith [hn.lt]) hy⟩

private lemma Canopy.jet (h : Canopy S x y f R C) {c} (hc : c ∈ S.dyes) (j : ℕ) :
    ‖S.jet x c j‖ ≤ C * (2*R)⁻¹ ^ j := by
  have he := h.left.symm.fun_comp (fun v => S.eval v c)
  simp only [Function.comp_def] at he
  rw [← S.coeff_road, coeff_congr _ (he.filter_mono nhdsWithin_le_nhds)]
  exact (h.shade _ hc).cauchy (by linarith [h.near.pos]) _

variable {Z : Type} [Fintype Z] [DecidableEq Z]
    {π : S.G →* Equiv.Perm Z} {P : S.Paint π}

private lemma Canopy.play_bound (h : Canopy S x y f R C) (P : S.Paint π)
    (hc : P.Clean S.dyes)
    (j : Fin q × Z) (a) {z} (hz : ‖z‖ ≤ 2*R) :
    ‖play (part a (glaze P.H q x *ᵥ Pi.single j 1)) z‖ ≤ q*C := by
  have hr := h.near.pos
  have hu : 1 ≤ (2*R)⁻¹ := (one_le_inv₀ (by positivity)).mpr (by linarith [h.near.small])
  have hn := h.nn
  rw [play_apply,mulVec_single_one]
  refine (norm_sum_le ..).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ C ?_).trans (by simp)
  intro i _
  rw [part,col_apply,norm_mul,norm_pow,glaze_apply]
  split
  · refine (mul_le_mul_of_nonneg_left (h.jet (hc.H_mem ..) _) (by positivity)).trans ?_
    calc
      _ ≤ (2*R)^i.val * (C * (2*R)⁻¹ ^ i.val) := by gcongr; exact Nat.sub_le ..
      _ = C := by rw [inv_pow,mul_left_comm,mul_inv_cancel₀ (by positivity),mul_one]
  simp [hn]

private def day (P : S.Paint π) (x) (f : ℂ → Univ t.base) (v : Chorus Z q) (a) (z : ℂ) :=
  ∑ b, S.eval (f z) (P.F a b) * play (part b (glaze P.H q x *ᵥ v)) z

private lemma Canopy.day_breath (h : Canopy S x y f R C)
    (hc : P.Clean S.dyes) (j : Fin q × Z) (a) :
    Breath (2*R) ((Fintype.card S.G * C^2) * q)
      (day P x f (Pi.single j 1) a) := by
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · exact Finset.analyticAt_fun_sum _ fun _ _ =>
      ((h.shade _ (hc.F_mem ..)).analytic _ hz).mul (analytic_play ..)
  rw [day]
  apply (norm_sum_le ..).trans
  refine (sum_kin (ρ:=π) a (fun _ => norm_nonneg _) ?_).trans ?_
  · intro b hb
    rw [(tintF hc).zero _ _ hb,map_zero,zero_mul,norm_zero]
  refine (Finset.sum_le_card_nsmul _ _ (C * (q*C)) ?_).trans ?_
  · intro g _
    rw [norm_mul]
    exact mul_le_mul ((h.shade _ (hc.F_mem ..)).bound _ hz)
      (h.play_bound P hc j _ hz) (norm_nonneg _) h.nn
  rw [Finset.card_univ,nsmul_eq_mul]
  exact le_of_eq (by ring)

private lemma Canopy.bound (h : Canopy S x y f R C)
    (hc : P.Clean S.dyes) (i j : Fin q × Z) :
    ‖(step P (2*q) q x y - 1) i j‖ ≤
      (1+2*q)*((Fintype.card S.G*C^2)*q)*(1/2)^q := by
  let v : Chorus Z q := Pi.single j 1
  have hl : day P x f v i.2 =ᶠ[𝓝 0] glint P x x v i.2 := by
    filter_upwards [h.left] with z hz
    simp [day,glint,hz,spanY]
  have hr : (fun z => day P x f v i.2 (spanY x y+z)) =ᶠ[𝓝 0] glint P x y v i.2 := by
    filter_upwards [h.right] with z hz
    rw [day,hz,glint]
  have hb := return_cost (h.day_breath hc j i.2) (by positivity) h.near i.1
  rw [parse_congr _ hl,parse_congr _ hr,parse_glint_self,parse_glint,
    show -spanY x y = spanY y x by simp [spanY],
    ← inflate_mulVec,mulVec_mulVec,← step] at hb
  change ‖(step P (2*q) q x y - 1).col j i‖ ≤ _
  rw [← mulVec_single_one,sub_mulVec,one_mulVec]
  exact hb

theorem compact (S : Stock B t) (h : Nibble x y) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ {Z : Type} [Fintype Z] [DecidableEq Z] {π : S.G →* Equiv.Perm Z}
    {P : S.Paint π}, P.Clean S.dyes → ∀ (q : ℕ) (i j : Fin q × Z),
      ‖(step P (2*q) q x y - 1) i j‖ ≤ (1+2*q)*(K*q)*(1/2)^q := by
  obtain ⟨f,R,C,hc⟩ := canopy S h
  exact ⟨_, by positivity, fun hp _ => hc.bound hp⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Glide
