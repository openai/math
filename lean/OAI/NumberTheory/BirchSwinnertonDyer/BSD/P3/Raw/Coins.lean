module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Costs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Latitude.Latitude
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Uniform
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Estimates
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rx.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ProfileBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PriceGuard
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spoke.SpokeOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ShiftFee


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw

open P2 Rx P4 Stars Stable Real

variable {F : Level} {v : Place ℚ} {w : Spoke}

namespace Tint

open Classical

def strip (w : Spoke) (s : Set F.G) : Spoke :=
  fun g => if F.res g ∈ s then w g else 0

lemma valid (h : w.Valid) (s : Set F.G) : (strip w s).Valid := by
  obtain ⟨E,h⟩ := h
  refine ⟨E ⊔ F,fun g g' e => ?_⟩
  have z : F.res g = F.res g' := by
    simpa using congrArg (Level.restr (le_sup_right : F ≤ E ⊔ F)) e
  rw [strip, strip, z, h.mono le_sup_left e]

lemma guard (h : w.Valid) (s : Set F.G) :
    ∃ b, Guards (ofSeam (strip w s).profile) (ofSeam (strip w sᶜ).profile)
      (Pole.uniform b) := by
  obtain ⟨E,l,r⟩ := ((ofSeam (strip w s).profile).eventually_atLevel.and
    (ofSeam (strip w sᶜ).profile).eventually_atLevel).exists
  refine ⟨_,(finiteCosts_gap one_pos (Spoke.profile_nonneg _)
    (Spoke.profile_nonneg _) (Spoke.compact _) (Spoke.compact _) ?_).guards_uniform l r⟩
  intro x y hx hy e
  rw [(valid h s).apply, e, strip] at hx
  rw [(valid h sᶜ).apply, strip] at hy
  by_cases p : F.res y.g ∈ s
  · simp [p] at hy
  · simp [p] at hx

lemma fits {u : Spoke} {s : Set F.G} (h : w.Valid) (hu : u.Valid)
    (le : u ≤ w) (hz : ∀ g, F.res g ∉ s → u g = 0) :
    ofSeam u.profile ≤ ofSeam (strip w s).profile := by
  rw [ofSeam_le_ofSeam,hu.profile_le (valid h _)]
  intro g
  rw [strip]
  split
  · exact le g
  · exact (hz _ ‹_›).le

public lemma some (F : Level) (v : Place ℚ) (h : w.Valid) :
    ∃ q, Tint F v w q := by
  choose b hb using fun c : F.G => guard h {c}
  obtain ⟨q,hq⟩ := (Set.finite_range fun c => b c v).bddAbove
  exact ⟨q, fun c _ _ hu hz lu lz eu ez =>
    ⟨b c,hq (Set.mem_range_self _), (hb c).weaken (fits h hu lu eu) (fits h hz lz (by simpa))⟩⟩

lemma take {u : Spoke} {x : ℝ} (le : u ≤ w.shift x) :
    u.shift (-x) ≤ w := by
  intro g t
  simpa using le g (t - -x)

lemma put {u : Spoke} (hu : u.Valid) (x : ℝ) :
    (u.shift (-x)).profile.right ⟨x,1⟩ = u.profile := by
  rw [← Spoke.profile_shift (hu.shift _)]
  congr 1
  funext g
  simp

lemma shift {q : ℝ} (h : Tint F v w q) {w' : Spoke} {x : ℝ} (le : w' ≤ w.shift x) :
    Tint F v w' (exp x * q) := by
  intro c u z hu hz lu lz eu ez
  obtain ⟨b,hb,g⟩ := h c _ _ (hu.shift _) (hz.shift _)
    (take (lu.trans le)) (take (lz.trans le))
    (fun a e => by simp [eu a e]) (fun a e => by simp [ez a e])
  refine ⟨exp x • b, mul_le_mul_of_nonneg_left hb (exp_pos _).le, ?_⟩
  rw [Pole.uniform_smul, ← put hu x, ← put hz x]
  exact Latitude.seam_seam x g

end Tint

namespace Payout

variable {k l : ℝ}

lemma mono {k' l' : ℝ} (h : Payout F v k l w) (a : k ≤ k') (b : l' ≤ l) :
    Payout F v k' l' w := by
  intro valid
  obtain ⟨q,d,t,h,i,j,o⟩ := h valid
  refine ⟨q,d,t,h,i,j,o.imp ?_ ?_⟩ <;> exact fun ⟨e,f,g⟩ => ⟨e.trans a,b.trans f,g⟩

lemma shift (h : Payout F v k l w) (valid : w.Valid) {w' : Spoke} {x : ℝ} (le : w' ≤ w.shift x) :
    Payout F v k (exp x * l) w' := by
  intro valid'
  have p : w'.profile ≤ w.profile.right ⟨x,1⟩ := by
    rw [← Spoke.profile_shift valid, valid'.profile_le (valid.shift x)]
    exact le
  obtain ⟨q,d,t,h,i,j,o⟩ := h valid
  refine ⟨_, d, exp x * t, h.shift le, i, mul_nonneg (exp_pos _).le j, ?_⟩
  rcases o with ⟨e,f,g⟩|⟨e,f,g⟩
  · refine .inl ⟨e, ?_, ?_⟩
    · rw [← mul_sub]; exact mul_le_mul_of_nonneg_left f (exp_pos _).le
    rw [← smul_smul]
    refine (Latitude.reverse x g).weaken ?_ le_rfl
    rwa [ofSeam_le_ofSeam, Profile.transpose_le_transpose]
  · refine .inr ⟨e, ?_, ?_⟩
    · rw [← mul_neg, ← mul_sub]; exact mul_le_mul_of_nonneg_left f (exp_pos _).le
    rw [← smul_smul]
    exact (Latitude.seam_pin x g).weaken ((ofSeam_le_ofSeam ..).mpr p) le_rfl

lemma earned {q : ℝ} (tint : Tint F v w q) (k : ℝ) :
    Payout F v k (min (exp w.lo * k) (exp w.hi * k) - (w.overhead v + q)) w := by
  intro _
  rcases le_total 0 k with p|p
  · let t := exp w.lo * k - w.overhead v
    rcases le_total 0 t with r|r
    · refine ⟨_,_,_,tint, w.revPrice_nonneg v r, r, .inl
        ⟨?_, ?_, w.guards_revPrice v r⟩⟩
      · exact (mul_le_mul_iff_right₀ (exp_pos _)).mp ((w.revPrice_le v t).trans (by simp [t]))
      · rw [← sub_sub]
        exact sub_le_sub_right (sub_le_sub_right (min_le_left ..) _) _
    refine ⟨_,0,0,tint,le_rfl,le_rfl,.inl ⟨p, ?_, by simp⟩⟩
    rw [← sub_sub]
    exact sub_le_sub_right ((sub_le_sub_right (min_le_left ..) _).trans r) _
  · have r : 0 ≤ -k := neg_nonneg.mpr p
    refine ⟨_,_,_,tint, r, w.price_nonneg v r, .inr ⟨by simp, ?_, w.guards_price v r⟩⟩
    have e := w.price_le v (-k)
    rw [mul_neg] at e
    rw [← sub_sub]
    exact sub_le_sub_right ((sub_le_sub_right (min_le_right ..) _).trans (by linarith only [e])) _

lemma cost (F : Level) (v : Place ℚ) (w : Spoke) :
    ∃ C : ℝ, ∀ s t : ℝ, (∀ g x, 0 < w g x → x ∈ Set.Icc s t) →
      ∀ k, Payout F v k (min (exp s * k) (exp t * k) - C) w := by
  by_cases valid : w.Valid
  swap; · exact ⟨0,fun _ _ _ _ z => (valid z).elim⟩
  obtain ⟨q,tint⟩ := Tint.some F v valid
  by_cases e : w = 0
  · subst w
    refine ⟨q,fun s t _ k _ => ?_⟩
    rcases le_total 0 k with p|p
    · exact ⟨q,0,_,tint,le_rfl,mul_nonneg (exp_pos s).le p,.inl
        ⟨p,sub_le_sub_right (min_le_left ..) _,by simp⟩⟩
    · refine ⟨q,-k,0,tint,neg_nonneg.mpr p,le_rfl,.inr ⟨by simp, ?_,by simp⟩⟩
      rw [neg_zero]
      exact sub_le_sub_right (min_le_of_left_le
        (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le p)) _
  refine ⟨_,fun s t sup k => (earned tint k).mono le_rfl (sub_le_sub_right ?_ _)⟩
  have b := Spoke.times_nonempty.mpr e
  have lo : s ≤ w.lo := le_csInf b (by rintro x ⟨g,p⟩; exact (sup g x p).1)
  have hi : w.hi ≤ t := csSup_le b (by rintro x ⟨g,p⟩; exact (sup g x p).2)
  rcases le_total 0 k with p|p
  · rw [min_eq_left (mul_le_mul_of_nonneg_right (exp_le_exp.mpr valid.lo_le_hi) p)]
    exact min_le_of_left_le (mul_le_mul_of_nonneg_right (exp_le_exp.mpr lo) p)
  · rw [min_eq_right (mul_le_mul_of_nonpos_right (exp_le_exp.mpr valid.lo_le_hi) p)]
    exact min_le_of_right_le (mul_le_mul_of_nonpos_right (exp_le_exp.mpr hi) p)

lemma plateau (U B : ℝ) :
    ∃ z : Spoke, z.Valid ∧ (∀ g t, 0 < z g t → t ∈ Set.Icc (-U-1) (U+1)) ∧
      ∀ (w : Spoke) (x : ℝ), (∀ g, Fits x U B (w g)) → w ≤ z.shift x := by
  obtain ⟨z,height,band⟩ := Window.exists_dominant (-U) U one_pos B
  refine ⟨_,Spoke.Valid.const z, fun _ t p => Set.Ioo_subset_Icc_self (band t p), ?_⟩
  intro w x h g t
  rcases ((w g).nonneg t).eq_or_lt with e|p
  · exact e.symm.trans_le (z.nonneg _)
  exact ((h g).height t).trans (height _ (abs_le.mp ((h g).time _ p)))

public theorem coins (F : Level) (v : Place ℚ) :
    ∃ β : Budget G, β.cross = Payout F v := by
  refine ⟨⟨Payout F v, mono, cost F v, ?_⟩,rfl⟩
  intro U B
  obtain ⟨z,valid,band,height⟩ := plateau U B
  obtain ⟨C,h⟩ := cost F v z
  refine ⟨C,fun x w f k => ?_⟩
  rw [exp_add,exp_add x, mul_assoc,mul_assoc,
    ←mul_min_of_nonneg _ _ (exp_pos _).le, ←mul_sub]
  exact (h _ _ band k).shift valid (height w x f)

end Payout
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
