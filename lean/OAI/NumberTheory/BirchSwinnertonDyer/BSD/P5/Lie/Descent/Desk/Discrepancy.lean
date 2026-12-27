module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent.Desk

/-!

# Discrepancy zero by shear

On pairs exact at p, vanishing discrepancy at infinity: from
near-full entropy with bounded discrepancy.

The proof subtracts scaled copies of a fixed window to the big ball. A nonzero
discrepancy can detect each step's new scale with positive cost. Thus entropy would
increase by at least a fixed amount at each step, impossible.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent.Desk
open _root_.CategoryTheory CategoryTheory Probe RAb P3.Vol P2 SharedCat Real
open scoped ENNReal

variable {r : Realization} {p : Nat.Primes} {a i : Type} [Fintype a] [Fintype i]
  (f : Desk r p a i)

def window (s t : ℝ) :=
  (ball r i s).preimage (snd _ _) ⊓ f.perfect ⊓ f.close t

lemma window_mono {s t u v : ℝ} (hs : s ≤ u) (ht : t ≤ v) :
    window f s t ≤ window f u v :=
  inf_le_inf (inf_le_inf (Part.preimage_mono _ (ball_mono hs)) le_rfl) (f.close_mono ht)

lemma window_scale (C : ℝ) (n : ℕ) :
    (window f C C).image (n • 𝟙 _) ≤ window f (n*C) (n*C) := by
  rw [Part.image_le_iff_le_preimage]
  rintro U x ⟨⟨xb,xp⟩,xt⟩
  refine ⟨⟨ball_nsmul n xb,(f.perfect_group.subgroup _).nsmul_mem xp n⟩,?_⟩
  rw [close,Part.preimage_apply,nsmul_apply,id_apply,PreAb.Hom.app_nsmul]
  exact scale_ball (B r i) n xt

lemma window_sub {s D t u : ℝ} (hs : 0 ≤ s) (hD : 0 ≤ D) (ht : 0 ≤ t)
    (le : s+t ≤ u) :
    window f s s - window f (D+t) t ≤ window f (D+u) u := by
  refine le_trans ?_ (window_mono f (show s+(D+t) ≤ D+u by linarith) le)
  rw [Part.sub_le_iff]
  rintro U x y ⟨⟨xb,xp⟩,xt⟩ ⟨⟨yb,yp⟩,yt⟩
  refine ⟨⟨ball_sub hs (add_nonneg hD ht) xb yb,f.perfect_group.sub xp yp⟩,?_⟩
  rw [close,Part.preimage_apply,PreAb.Hom.app_sub]
  exact (B r i).gauge.sub_mem hs ht xt yt

lemma window_beat {s t ε C : ℝ} {n : ℕ} (hn : 0 < n) (ht : t ≤ n*ε) :
    h (window f C C) (f.close ε) ≤
      h (window f (n*C) (n*C)) (window f s t) := by
  refine le_trans ?_ (h_mono_left (window_scale f C n) _)
  rw [h_image]
  refine h_anti_right _ ?_
  intro U x hx
  have xt : (B r i).ball t (n • f.diff x) := by
    rw [← PreAb.Hom.app_nsmul]
    exact hx.2
  exact (scale_ball_iff (B r i) hn).mp ((B r i).gauge.ball_mono ht xt)

def stage (D C : ℝ) (M k : ℕ) := window f (D+M^k*(2*C)) (M^k*(2*C))

lemma run {M : ℕ} (hM : 2 ≤ M) {D C ε : ℝ} (hD : 0 ≤ D) (hC : 1 ≤ C)
    (fit : 2*C ≤ M*ε) (k : ℕ) :
    k * h (window f C C) (f.close ε) + h (window f D 1) 0 ≤
      h (stage f D C M k) 0 := by
  have cp : 0 ≤ C := by linarith
  have mp : 0 < M := by omega
  induction k with
  | zero =>
    rw [Nat.cast_zero,zero_mul,zero_add,stage,pow_zero,one_mul]
    exact h_mono_left (window_mono f (by linarith) (by linarith)) _
  | succ k ih =>
    have beat : (M:ℝ)^k*(2*C) ≤ (M^(k+1):ℕ)*ε := by
      rw [Nat.cast_pow,pow_succ,mul_assoc]
      exact mul_le_mul_of_nonneg_left fit (by positivity)
    rw [Nat.cast_succ,add_comm _ (1:ℝ≥0∞),add_mul,one_mul,add_assoc]
    refine (add_le_add (window_beat f (by positivity) beat) ih).trans
      ((h_add_le_sub ..).trans (h_mono_left ?_ _))
    refine window_sub f (by positivity) hD (by positivity) ?_
    rw [Nat.cast_pow,pow_succ]
    linarith [mul_le_mul_of_nonneg_left (show (2:ℝ) ≤ M by exact_mod_cast hM)
      (show 0 ≤ (M:ℝ)^k*C by positivity)]

variable (det : f.Detect)
  (g : Near (fun t => f.target (exp t)) (Fintype.card i))
include det g

lemma window_shrink
    {C ε : ℝ} (hC : 1 ≤ C) (he : 0 < ε) :
    window f C C ≤ f.close ε := by
  obtain ⟨M,hM⟩ := exists_nat_gt (max (2*C/ε) 1)
  obtain ⟨fit,m⟩ := max_lt_iff.mp hM
  have mp : 2 ≤ M := by exact_mod_cast m
  have ny : Near (fun t => (window f (exp t) 1).image (snd _ _)) (Fintype.card i) :=
    det.near g (fun _ _ _ h => h.1.2) (fun _ _ _ h => Part.mem_image _ ⟨⟨h.1.1.2,h.1.2⟩,h.2⟩)
  refine h_eq_zero.mp (ny.tight m (show 1 ≤ 1+2*C by linarith) ?_)
  intro k
  rw [exp_nat_mul, exp_log (by positivity), mul_add, mul_one, ← det.image (T := window f _ _) (fun _ _ h => h.1.2)]
  refine (run f mp (by positivity) hC ((div_lt_iff₀ he).mp fit).le k).trans ?_
  exact det.le (fun _ _ h => h.1.2) (fun _ _ h => h.1.1)

theorem discrepancy_zero {U} (x : Docket r a i U) (hx : f.perfect x) :
    f.diff x = 0 := by
  apply (B r i).gauge.eq_zero
  intro ε he
  refine ((B r i).ball ε).of_loc
    ((((loc_box x.2).and ((B r i).gauge.loc (ar r i x.2))).and ((B r i).gauge.loc (f.diff x))).mono ?_)
  rintro V b ⟨⟨⟨n,hn,hy⟩,⟨s,_,hs⟩⟩,⟨t,_,ht⟩⟩
  rw [PreAb.Hom.natural] at hs ht ⊢
  rw [← scale_ball_iff (B r i) hn, ← PreAb.Hom.app_nsmul]
  let C := max 1 (max (n*s) (n*t))
  have sc : n*s ≤ C := le_max_of_le_right (le_max_left ..)
  have tc : n*t ≤ C := le_max_of_le_right (le_max_right ..)
  apply window_shrink f det g (show 1 ≤ C from le_max_left ..) (show 0 < n*ε by positivity)
  refine ⟨⟨?_,(f.perfect_group.subgroup _).nsmul_mem (f.perfect.res b hx) n⟩,?_⟩
  · rw [Part.preimage_apply, PreAb.Hom.app_nsmul, ball_iff, PreAb.Hom.app_nsmul]
    exact ⟨hy,(B r i).gauge.ball_mono sc (scale_ball _ n hs)⟩
  · rw [close,Part.preimage_apply, PreAb.Hom.app_nsmul]
    exact (B r i).gauge.ball_mono tc (scale_ball _ n ht)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent.Desk
