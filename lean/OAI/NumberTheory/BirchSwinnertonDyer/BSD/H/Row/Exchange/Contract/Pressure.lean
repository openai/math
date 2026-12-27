module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Exchange.Contract.PremiumRules

/-!
# Amplifying triangular tests with shortened price control
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Exchange

open Flat Filter Mat Real
open scoped Topology ENNReal Classical

variable {J K : Type} [Field K] {A B C D : Shape J} {m : Hub J K}

open MeasureTheory Plane Item

variable {e : Axis} {d p : ℝ} {r : Probe m e d A} {s : Probe m e d B}

namespace Contract

variable {X : Contract r} {Y : Contract s}
variable {u a b : ℝ}

/-- Cost ceiling at shortened separation u. -/
def Ceiling (X : Contract r) (u a : ℝ) : Prop :=
  ∃ (r' : Probe m e u A) (Y : Contract r'),
    r'.toTester.Climb r.toTester ∧ Y.num.val = X.num.val ∧
    Y.base.val = X.base.val ∧ Y.num.worth ≤ a

theorem Ceiling.ten (hx : X.Ceiling u a) (hy : Y.Ceiling u b) :
    (X.ten Y).Ceiling u (a*b) := by
  obtain ⟨_,P,h,k,l,i⟩ := hx
  obtain ⟨_,Q,h',k',l',i'⟩ := hy
  refine ⟨_,P.ten Q,h.ten h',congrArg₂ Plane.ten k k',congrArg₂ Plane.ten l l',?_⟩
  exact (worth_ten _ _).trans_le
    (mul_le_mul i i' Q.num.nonneg (P.num.nonneg.trans i))

theorem Ceiling.par (hx : X.Ceiling u a) : X.par.Ceiling u 1 := by
  obtain ⟨_,P,h,_,l,_⟩ := hx
  exact ⟨_,P.par,h,l,l,P.unit.le⟩

theorem Ceiling.bound (hx : X.Ceiling u a) (hp : 1 < p) (he : d/u = p) (x) :
    premium X.fee x ≤ a * exp (p*x) / p := by
  obtain ⟨r',X',h,num,base,ha⟩ := hx
  let q := X.base ⊔ resize (exp x) X.num
  let q' := X'.base ⊔ resize (exp (p*x)) X'.num
  have pd : u*p = d := by rw [← he]; field_simp [r'.hd.ne']
  have k : q'.val = q.val := by
    simp only [q,q',Item.sup,resize_pos _ (exp_pos _),num,base,log_exp,← mul_assoc,pd]
  have g : q.worth ^ p ≤ q'.worth := by
    rw [worth,worth, ← he,ENNReal.toReal_rpow, ← k]
    exact ENNReal.toReal_mono q'.fin (Probe.climb h q'.val)
  have g' := X'.base.submod (resize (exp (p*x)) X'.num) bot_le bot_le
  rw [worth_bot, add_zero, X'.unit, worth_resize _ (exp_pos _).le] at g'
  have v := one_add_mul_self_le_rpow_one_add
    (show -1 ≤ q.worth - 1 by linarith [q.nonneg]) hp.le
  rw [add_sub_cancel] at v
  rw [premium_rule, le_div_iff₀ (by linarith)]
  linarith [v.trans (g.trans g'),mul_le_mul_of_nonneg_left ha (exp_pos (p*x)).le]

theorem liquid (h : ∀ p : ℝ, 1 < p → ∃ a, X.Ceiling (d/p) a) : X.Liquid := by
  apply X.profile.funded
  intro p hp
  obtain ⟨a,ha⟩ := h p hp
  exact ⟨a/p, fun x => (ha.bound hp (by field_simp [r.hd.ne']) x).trans_eq (by ring)⟩

private structure Bundle (m : Hub J K) (e : Axis) (d : ℝ) where
  shape : Shape J
  probe : Probe m e d shape
  x : Contract probe

private def prefixPower (X : Contract r) : ℕ → Bundle m e d
  | 0 => ⟨_,_,X.par⟩
  | n+1 => ⟨_,_, X.ten (prefixPower X n).x⟩

private def suffixPower (Y : Contract s) : ℕ → Bundle m e d
  | 0 => ⟨_,_,Y.par⟩
  | n+1 => ⟨_,_, (suffixPower Y n).x.ten Y⟩

private theorem pre_liquid (hX : X.Liquid) (k) : (prefixPower X k).x.Liquid := by
  induction k with
  | zero => rw [prefixPower]; exact liquid_flat rfl
  | succ k ih => rw [prefixPower]; exact hX.ten ih

private theorem post_liquid (hX : X.Liquid) (k) : (suffixPower X k).x.Liquid := by
  induction k with
  | zero => rw [suffixPower]; exact liquid_flat rfl
  | succ k ih => rw [suffixPower]; exact ih.ten hX

private theorem envelope (hp : 1 < p) (he : d/u = p) (ha : 0 < a)
    (hX : X.Liquid) (h : X.Ceiling u a) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ j : ℕ, (suffixPower X j).x.credit p ≤ (L*j+8) * a^j := by
  obtain ⟨L,l,k⟩ := linear_envelope hp ha X.credit (fun _ => X.nonneg)
  refine ⟨L,l, fun j =>
    k j _ (suffixPower X j).x.profile (post_liquid hX j) (fun q hq => ?_) ?_⟩
  · change (suffixPower X j).x.credit q ≤ _
    induction j with
    | zero =>
      rw [pow_zero,suffixPower]
      exact (flat hq rfl).2.le
    | succ j ih =>
      rw [pow_succ,suffixPower]
      exact (submul hq (post_liquid hX j hq) (hX hq)).2.trans
        (mul_le_mul_of_nonneg_right ih (X.nonneg hq))
  · have hy : (suffixPower X j).x.Ceiling u (a^j) := by
      induction j with
      | zero => rw [pow_zero,suffixPower]; exact h.par
      | succ j ih => rw [pow_succ,suffixPower]; exact ih.ten h
    exact hy.bound hp he

private theorem rotate {t : Probe m e d C}
    (X : Contract r) (Y : Contract s) (Z : Contract t) :
    (X.ten (Y.ten Z)).credit p = (Y.ten (Z.ten X)).credit p := by
  rw [swap,assoc]

private theorem prefix_lower (hp : 1 < p) {U V : Contract r} {T : Contract r.double}
    (hU : U.Liquid) (hV : V.Liquid) (hT : T.Liquid)
    (h : Item.Tri T.num U.num V.num) (b : Item.Tri T.base U.base V.base)
    (k : ℕ) (hY : Y.Liquid) :
    ((U.num.worth^p + V.num.worth^p)/2)^k * Y.num.worth^p ≤
      ((prefixPower T k).x.ten Y).credit p := by
  induction k generalizing B with
  | zero =>
    rw [prefixPower,ten_flat _ _ rfl,pow_zero,one_mul]
    exact lower hp (hY hp)
  | succ k ih =>
    rw [prefixPower]
    change _ ≤ ((T.ten (prefixPower T k).x).ten Y).credit _
    rw [assoc]
    have z := triangle_ten hp h b (hT hp) (hU hp) (hV hp)
      ((Liquid.ten (pre_liquid hT k) hY) hp)
    rw [rotate U,rotate V] at z
    have w := (add_le_add (ih (hY.ten hU)) (ih (hY.ten hV))).trans z
    rw [← div_le_iff₀' (by norm_num : (0:ℝ)<2)] at w
    apply le_trans _ w
    have g (W : Contract r) : (Y.ten W).num.worth^p = Y.num.worth^p * W.num.worth^p := by
      simp [ten,worth_ten,mul_rpow Y.num.nonneg W.num.nonneg]
    rw [g,g,pow_succ]
    exact le_of_eq (by ring)

private theorem split (hp : 1 < p) {T W G : Contract r}
    (hW : W.Liquid) (hG : G.Liquid)
    (split : T.num ≤ W.num ⊔ G.num) (e : W.base = G.base) (e' : W.base = T.base)
    (hY : Y.Liquid) :
    (T.ten Y).credit p ≤ (W.ten Y).credit p + G.credit p * Y.credit p := by
  obtain ⟨i,k⟩ := submul hp (hG hp) (hY hp)
  apply le_trans _ (add_le_add le_rfl k)
  refine (subadd hp (hW.ten hY hp) i (congrArg (fun x => x.ten Y.base) e)
    (congrArg (fun x => x.ten Y.base) e') ?_).2
  simpa [ten] using Item.ten_le split (le_refl Y.num)

/-- A triangular contract (diagonal contracts U,V) splits in two:
the portion W controlled after shortening, and the error G.
Then the two diagonal lower bounds together (normalized here as an
average, not a sum) are bounded by the shortened W ceiling plus
the G moment. -/
theorem pressure (hp : 1 < p) (he : d/u = p)
    {U V : Contract r} {T W G : Contract r.double}
    (hU : U.Liquid) (hV : V.Liquid)
    (hW : W.Liquid) (hG : G.Liquid)
    (dec : T.num ≤ W.num ⊔ G.num) (e : W.base = G.base) (e' : W.base = T.base)
    (h : Item.Tri T.num U.num V.num) (b : Item.Tri T.base U.base V.base)
    (ha : 0 < a) (ceil : W.Ceiling u a) :
    (U.num.worth^p + V.num.worth^p)/2 ≤ a + G.credit p := by
  have hT : T.Liquid := hW.merge hG e e' dec
  obtain ⟨L,l,seed⟩ := envelope hp he ha hW ceil
  refine amplify ha (G.nonneg hp) l
    (fun k j => ((prefixPower T k).x.ten (suffixPower W j).x).credit p)
    (fun k => ?_) (fun j => ?_) (fun k j => ?_)
  · have lo := prefix_lower hp hU hV hT h b k (post_liquid hW 0)
    have q : (suffixPower W 0).x.num.worth = 1 := by rw [suffixPower]; exact W.unit
    rwa [q, one_rpow, mul_one] at lo
  · rw [prefixPower,ten_flat _ _ rfl]
    exact seed j
  · have z := split hp hW hG dec e e'
      (Liquid.ten (pre_liquid hT k) (post_liquid hW j))
    rw [← assoc T, rotate W] at z
    rw [prefixPower,suffixPower]
    exact z

end Contract
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Exchange
