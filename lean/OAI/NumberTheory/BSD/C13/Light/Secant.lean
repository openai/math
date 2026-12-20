module

public import OAI.NumberTheory.BSD.C13.Light.Scalar
import OAI.NumberTheory.BSD.C13.Frame.Positive
import OAI.NumberTheory.BSD.AG.Widths.Add
import OAI.NumberTheory.BSD.AG.FMat.Order

/-!
# No mixed response of rank

An increasing function on valid widths is blind to everything except the marker
block if its (nonnegative) increments are dominated by those of a convex function
which is flat in the unrestricted block. Along mixed shifts we use secants.
-/

public section

namespace OAI.NumberTheory.BSD
open C13 Filter
open scoped ComplexOrder

variable {J : Scope} {x p : Width} {f g : Width → ℝ}

theorem WideConvex.nsmul (gc : WideConvex J g) (hx : GoodWidthIn J x)
    (hp : EStep J p) (n : ℕ) :
    n * (g (x + p) - g x) ≤ g (x + n • p) - g x := by
  simpa using convex_ray (fun n => g (x + n • p)) (fun i => by
    simp only [add_nsmul, one_smul, ← add_assoc]
    exact gc (hx.add (hp.good.nsmul _)) hp) n

theorem WideMono.psd (gm : WideMono J g) (hJ : Uniform J .E) {y : Width}
    (hx : GoodWidthIn J x) (hy : GoodWidthIn J y) (hle : x ≤ y) :
    g x ≤ g y := by
  let S : Split J := ⟨J, fun _ hi => hi, hJ⟩
  have h : g x ≤ g (x+(y-x)) := by
    apply S.induct_nonneg (p := fun z => g x ≤ g (x+z)) (hy.sub hx) (sub_nonneg.mpr hle) FMat.PD.proj
    · rw [add_zero]
    · intro a ha _ p hp _ _ ih
      rw [← add_assoc]
      exact ih.trans (gm (hx.add ha) hp)
  simpa using h

namespace Split

variable (S : Split J)

private def flat (S : Split J) (g : Width → ℝ) : Prop :=
  ∀ ⦃x p⦄, GoodWidthIn J x → EStep S.u p → g (x + p) = g x

private lemma dominated_flat (gf : flat S g) (fm : WideMono J f) (df : WideMono J (g - f)) :
    flat S f := by
  intro x p hx hp
  apply le_antisymm _ (fm hx (hp.mono S.u_sub))
  exact (sub_le_sub_iff_left (g x)).mp
    ((df hx (hp.mono S.u_sub) : g x - f x ≤ g (x + p) - f (x + p)).trans
      (sub_le_sub_right (gf hx hp).le _))

private lemma mixed_le (gc : WideConvex J g) (ff : flat S f)
    (fm : WideMono J f) (df : WideMono J (g - f))
    (hx : GoodWidthIn J x) (hp : EStep J p) :
    f (x + S.mu p) ≤ f x := by
  refine secular_le (c := g (x + S.mm p) - g x) fun n hn => ?_
  let q : ℚ := n
  have hq : 0 < q := by positivity
  let m := q⁻¹ • S.mm p
  have hm : EStep J m := ((hp.mm S).mono S.m_sub).smul (by positivity)
  have h : f (x + S.mu p) ≤ f (x + m) := by
    have k := fm (hx.add (hp.good.mu S)) ((hp.scale S (-q)).smul (r := q⁻¹) (by positivity))
    have e : x + S.mu p + q⁻¹ • S.scale (-q) p = x + m + q • S.uu p := by
      rw [scale_def, neg_sq, neg_smul, smul_add, smul_add, smul_neg, sq, mul_smul,
        inv_smul_smul₀ hq.ne', inv_smul_smul₀ hq.ne']
      unfold m
      abel
    rwa [e, ff (hx.add hm.good) ((hp.uu S).smul hq.le)] at k
  have h' : f (x + S.mu p) - f x ≤ g (x + m) - g x :=
    (sub_le_sub_right h _).trans (by
      linarith only [show g x - f x ≤ g (x + m) - f (x + m) from df hx hm])
  have e : n • m = S.mm p := by
    rw [← Nat.cast_smul_eq_nsmul ℚ]
    exact smul_inv_smul₀ hq.ne' _
  apply (mul_le_mul_of_nonneg_left h' (by positivity)).trans
  exact e ▸ gc.nsmul hx hm n

private lemma step_same (gc : WideConvex J g) (ff : flat S f)
    (fm : WideMono J f) (df : WideMono J (g - f))
    (hx : GoodWidthIn J x) (hp : EStep J p) :
    f (x + (p - S.mm p)) = f x := by
  rw [show p - S.mm p = S.mu p + S.uu p by rw [mu_def, sub_add_cancel], ← add_assoc]
  have hz := hx.add (hp.good.mu S)
  rw [ff hz (hp.uu S)]
  refine le_antisymm (mixed_le S gc ff fm df hx hp) ?_
  simpa using mixed_le S gc ff fm df hz (hp.scale S (-1))

private lemma blind_of_flat (gc : WideConvex J g) (gf : flat S g)
    (fm : WideMono J f) (df : WideMono J (g - f)) : S.Blind f := by
  have ff := dominated_flat S gf fm df
  intro x y hx hy e
  have H (p : Width) (hp : GoodWidthIn J p) :
      ∀ z, GoodWidthIn J z → f (z + (p - S.mm p)) = f z := by
    apply S.induction hp
    · simp
    · intro p hp z hz
      exact step_same S gc ff fm df hz hp
    · intro p q hp _ ih jh z hz
      rw [map_add, add_sub_add_comm, ← add_assoc, jh _ (hz.add (hp.sub (hp.mm' S))), ih _ hz]
    · intro p hp ih z hz
      rw [map_neg, neg_sub_neg, ← neg_sub p, ← sub_eq_add_neg]
      simpa using (ih _ (hz.sub (hp.sub (hp.mm' S)))).symm
  simpa [map_sub, e] using (H _ (hy.sub hx) x hx).symm

theorem blind_of_mono (gc : WideConvex J g) (gb : S.Blind g)
    (fm : WideMono J f) (df : WideMono J (g - f)) : S.Blind f :=
  blind_of_flat S gc (fun _ _ hx hp => gb (hx.add (hp.mono S.u_sub).good) hx
    (by rw [map_add, S.mm_of_u hp.good.2, add_zero])) fm df

theorem blind_of_affine
    (gn : ∀ ⦃x⦄, GoodWidthIn J x → 0 ≤ g x)
    (gc : WideConvex J g)
    (gm : WideMono J g)
    (ga : ∀ ⦃x p⦄, S.pos x → EStep J p → 2 * g (x+p) = g x + g (x+p+p)) :
    S.Blind g := by
  have hpflat {x p} (hx : S.pos x) (hp : EStep S.u p) : g (x+p) = g x := by
    have hp' := hp.mono S.u_sub
    apply le_antisymm _ (gm hx.good hp')
    let y (n : ℕ) := x + p - n • p
    have hy (n) := (hx.add_step hp').sub_u (hp.good.nsmul n)
    refine secular_le (c := g (x+p)) fun n _ => ?_
    have h := convex_ray (fun n => -g (y n)) (fun i => by
      have e (j) : y (j+1) + p = y j := by simp [y, add_nsmul, sub_add_eq_sub_sub]
      have k := ga (hy (i+1+1)) hp'
      rw [e, e] at k
      linarith only [k]) n
    rw [show y 0 = x+p by simp [y], show y 1 = x by simp [y], neg_sub_neg] at h
    linarith only [h, gn (hy n).good]
  apply blind_of_flat S gc _ gm
  · intro _ _ _ _; simp
  intro x p hx hp
  have hp' := hp.mono S.u_sub
  apply le_antisymm _ (gm hx hp')
  obtain ⟨y, hy, le⟩ : ∃ y, S.pos y ∧ x ≤ y := by
    obtain ⟨n, hp, h⟩ := ((S.above_proj GoodWidthIn.zero).and hx.upper_sandwich).exists
    exact ⟨_, hp, sub_nonneg.mp h.nonneg⟩
  refine secular_le (c := g y - g x) fun n _ => ?_
  have e : EStep S.u (n • p) := Nat.cast_smul_eq_nsmul ℚ n p ▸ hp.smul (Nat.cast_nonneg n)
  apply (gc.nsmul hx hp' n).trans
  rw [← hpflat hy e]
  apply sub_le_sub_right
  exact gm.psd S.uniform (hx.add (e.mono S.u_sub).good)
    (hy.good.add (e.mono S.u_sub).good) (add_le_add_left le _)

end Split
end OAI.NumberTheory.BSD
