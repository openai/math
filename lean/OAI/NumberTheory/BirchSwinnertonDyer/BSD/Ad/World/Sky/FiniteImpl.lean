module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky.Restriction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky.Joint
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.decay.Decay
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Flags
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.FlagGrade

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

/-!
# Transport estimates in finite bands
-/

open Labels EquivLike CAT

namespace World.Sky

variable {S : World} {I : Span} {α β : Type} [Finite α] [Finite β]
  {l u K h : ℝ}

section

private lemma card_add {A x y z : ℝ} (ha : 0 ≤ A) (hz : z^2 = x^2 + y^2)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hx' : x ≤ A * √(Nat.card α)) (hy' : y ≤ A * √(Nat.card β)) :
    z ≤ A * √(Nat.card (α ⊕ β)) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [hz]
  refine (add_le_add (pow_le_pow_left₀ hx hx' 2) (pow_le_pow_left₀ hy hy' 2)).trans ?_
  rw [mul_pow,mul_pow,mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity),Nat.card_sum,Nat.cast_add,mul_add]

lemma coolCost_pairBand_impl : ∀ (b : α ⊕ β → Band)
    (x : S.Sky (Labels (b ∘ Sum.inl))) (y : S.Sky (Labels (b ∘ Sum.inr)))
    (t : ℝ) (j : ℤ) m,
    (pairBand b x y).coolCost t j m ^ 2 =
      x.coolCost t j (m ∘ Sum.inl)^2 + y.coolCost t j (m ∘ Sum.inr)^2 := by
  intro b x y t j m
  unfold coolCost pairBand
  rw [← disp_prod, ten_beacon]
  congr 1
  exact beacon_disp_wire _ _ _ (toEquiv maskBundle) _ _ (stride_bundle b j m)

lemma coolCost_relabel_impl : ∀ (e : β ≃ α) (b : α → Band)
    (x : S.Sky (Labels (b ∘ e))) (t : ℝ) (j : ℤ) m,
    (x.perm (toEquiv (relabel e b))).coolCost t j m = x.coolCost t j (m ∘ e) := by
  intro e b x t j m
  unfold coolCost
  exact beacon_disp_wire _ _ _ (toEquiv (maskPerm e)) _ _ (stride_relabel e b j m)

lemma Cool.pairBand_impl : ∀ (b : α ⊕ β → Band)
    {x : S.Sky (Labels (b ∘ Sum.inl))} {y : S.Sky (Labels (b ∘ Sum.inr))} {t : ℝ},
    x.Cool t K h → y.Cool t K h → (pairBand b x y).Cool t K h := by
  intro b x y t hx hy j m
  exact card_add (decay.nonneg ..) (coolCost_pairBand_impl ..)
    (disp_nonneg ..) (disp_nonneg ..) (hx ..) (hy ..)

lemma Cool.relabel_impl : ∀ (e : β ≃ α) (b : α → Band)
    {x : S.Sky (Labels (b ∘ e))} {t : ℝ},
    x.Cool t K h → (x.perm (toEquiv (Labels.relabel e b))).Cool t K h := by
  intro e b x t hx j m
  rw [coolCost_relabel_impl, ← Nat.card_congr e]
  apply hx

lemma warmCost_pairBand_impl : ∀ (b : α ⊕ β → Band)
    (x : S.Sky (Labels (b ∘ Sum.inl))) (y : S.Sky (Labels (b ∘ Sum.inr)))
    (t : ℝ) (j : ℤ) m,
    (pairBand b x y).warmCost t j m ^ 2 =
      x.warmCost t j (m ∘ Sum.inl)^2 + y.warmCost t j (m ∘ Sum.inr)^2 := by
  intro b x y t j m
  unfold warmCost pairBand
  rw [← disp_prod, ten_beacon]
  congr 1
  exact disp_beacon_wire _ _ _ _ maskBundle _ (toggle_bundle b j m)

lemma warmCost_relabel_impl : ∀ (e : β ≃ α) (b : α → Band)
    (x : S.Sky (Labels (b ∘ e))) (t : ℝ) (j : ℤ) m,
    (x.perm (toEquiv (relabel e b))).warmCost t j m = x.warmCost t j (m ∘ e) := by
  intro e b x t j m
  unfold warmCost
  exact disp_beacon_wire _ _ _ _ (maskPerm e) _ (toggle_relabel e b j m)

lemma Warm.pairBand_impl : ∀ (b : α ⊕ β → Band)
    {x : S.Sky (Labels (b ∘ Sum.inl))} {y : S.Sky (Labels (b ∘ Sum.inr))} {t : ℝ},
    x.Warm t K h → y.Warm t K h → (pairBand b x y).Warm t K h := by
  intro b x y t hx hy j m
  exact card_add (decay.nonneg ..) (warmCost_pairBand_impl ..)
    (disp_nonneg ..) (disp_nonneg ..) (hx ..) (hy ..)

lemma Warm.relabel_impl : ∀ (e : β ≃ α) (b : α → Band)
    {x : S.Sky (Labels (b ∘ e))} {t : ℝ},
    x.Warm t K h → (x.perm (toEquiv (Labels.relabel e b))).Warm t K h := by
  intro e b x t hx j m
  rw [warmCost_relabel_impl, ← Nat.card_congr e]
  apply hx

private lemma dist_test (I : Span) :
    dist (S.beacon (α → ZMod 2) I.hi) (S.beacon _ I.lo) ≤ √(Nat.card α) := by
  rw [dist_beacon, abs_of_nonneg (sub_nonneg.mpr I.le)]
  refine (mul_le_of_le_one_left (by positivity) I.small).trans ?_
  apply Real.sqrt_le_sqrt
  rw [Info.bits, Nat.card_fun, Nat.card_zmod, Nat.cast_pow, Real.log_pow]
  norm_num
  exact mul_le_of_le_one_right (by positivity)
    (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])

lemma coolCost_bound_impl : ∀ {b : α → Band} {x : S.Sky (Labels b)}, x.BoundedBy I →
    ∀ (j : ℤ) m, x.coolCost I.lo j m ≤ 2 * √(Nat.card α) := by
  intro b x hx j m
  unfold coolCost
  refine (disp_le _ _ _ (S.beacon _ I.hi) x).trans ?_
  rw [dist_ten_right, dist_comm, ((lower_beacon le_rfl).push hx.upper _).disp, zero_add]
  gcongr
  exact dist_test I

lemma warmCost_bound_impl : ∀ {b : α → Band} {x : S.Sky (Labels b)}, x.BoundedBy I →
    ∀ (j : ℤ) m, x.warmCost I.hi j m ≤ 2 * √(Nat.card α) := by
  intro b x hx j m
  unfold warmCost
  refine (disp_le _ _ _ x (S.beacon _ I.lo)).trans ?_
  rw [dist_ten_left, (hx.lower.push (upper_beacon le_rfl) _).disp, zero_add]
  gcongr
  exact dist_test I

end

/-! ## Restricting -/

section

variable {b c : α → Band} {x : S.Sky (Labels b)}

lemma disp_translate_restrict_impl : c ≤ b → x.Capped →
    ∀ {X : Type} [Finite X] [AddCommGroup X]
      (t : ℝ) (f : X → α → ℝ), (∀ a, f a ∈ dyPi (lo c)) →
    (S.beacon X t).disp (fun a => encode c (f a)) (x.restrict c) ≤
      (S.beacon X t).disp (fun a => encode b (f a)) x := by
  rintro hc ⟨_,_,hx⟩ X _ _ t f hf
  obtain ⟨a,d,e,g,k⟩ := split_inner hc
  have hm := (caps_beacon (le_refl t) le_rfl).disp_proj (hx.tail g.flag) k.flag
    (fun v => encode e (f v))
  have he : ∀ v, k.flag.proj (encode e (f v)) = encode c (f v) :=
    fun v => funext fun i => Band.extract_encode (k.left i) _
  rw [g.flag_e,k.flag_e,funext he] at hm
  rw [restrict_eq g k]
  refine hm.trans (disp_tail x g.flag.e _ _ _ ?_)
  intro u v
  have hu : encode b (f u) = g.flag.incl (encode e (f u)) := by
    rw [g.flag_incl]
    apply encode_congr
    rw [g.top]
    exact Labels.high _ (k.bottom.symm ▸ hf u)
  rw [hu,sub_eq_add_neg,← map_neg,g.flag.step,sub_eq_add_neg,g.flag.fst]

lemma coolCost_restrict_impl : c ≤ b → x.Capped → ∀ (t : ℝ) (j : ℤ) m,
    (x.restrict c).coolCost t j m ≤ x.coolCost t j (trim c j m) := by
  intro hc hx t j m
  have h := disp_translate_restrict_impl hc hx t (fun v => decode c (stride c j m v))
    (fun _ => Labels.low _ _)
  have h' : ∀ v, encode b (decode c (stride c j m v)) = stride b j (trim c j m) v :=
    fun _ => stride_extract ..
  simp_rw [h',encode_decode] at h
  exact h

lemma warmCost_restrict_impl : c ≤ b → ∀ (x : S.Sky (Labels b)) (t : ℝ) (j : ℤ) m,
    (x.restrict c).warmCost t j m ≤ x.warmCost t j (trim c j m) := by
  intro hc x t j m
  obtain ⟨a,d,e,g,k⟩ := split_inner hc
  rw [restrict_eq g k,warmCost,warmCost]
  have he : (fun v => toggle c j m (k.equiv (g.equiv v).2).1) = toggle b j (trim c j m) := by
    funext v
    change toggle c j m (extract c e (extract e b v)) = _
    rw [extract_comp k.left,toggle_extract]
  rw [← he]
  exact (head_disp ..).trans (tail_disp ..)

lemma Cool.restrict_impl : x.Cool l K h → c ≤ b → x.Capped →
    (x.restrict c).Cool l K h := by
  intro hy hc hx j m
  exact (coolCost_restrict_impl hc hx ..).trans (hy ..)

lemma Warm.restrict_impl : x.Warm u K h → c ≤ b → (x.restrict c).Warm u K h := by
  intro hy hc j m
  exact (warmCost_restrict_impl hc ..).trans (hy ..)

end

/-! ## Cutting wires -/

variable {b : α ⊕ β → Band}

section
variable (x : S.Sky (Labels b)) (t : ℝ) (j : ℤ)

private def getLeft (α β : Type) : (α ⊕ β → ZMod 2) →+ (α → ZMod 2) where
  toFun f := f ∘ Sum.inl
  map_zero' := rfl
  map_add' _ _ := rfl

private def putLeft (α β : Type) : (α → ZMod 2) →+ (α ⊕ β → ZMod 2) where
  toFun f := Sum.elim f 0
  map_zero' := by funext i; cases i <;> rfl
  map_add' _ _ := by funext i; cases i <;> simp

lemma coolCost_fstBand (m : α → ZMod 2) :
    x.fstBand.coolCost t j m ≤ x.coolCost t j (Sum.elim m 0) := by
  rw [coolCost,coolCost,beacon_disp_retract (getLeft α β) (putLeft α β) (fun _ => rfl)]
  apply disp_head
  intro u v
  apply Prod.ext
  · funext; rfl
  · funext i
    change _ - (b (.inr i)).stride j (0 * u (.inr i)) = _
    rw [zero_mul,Band.stride_zero,sub_zero]
    rfl

lemma warmCost_fstBand (m : α → ZMod 2) :
    x.fstBand.warmCost t j m ≤ x.warmCost t j (Sum.elim m 0) := by
  have h : toggle b j (Sum.elim m 0) = fun u =>
      putLeft α β (toggle _ j m (((toEquiv (bundle b)).symm u).1)) := by
    funext u i
    cases i
    · rfl
    · exact zero_mul _
  rw [warmCost,warmCost,disp_beacon_retract (getLeft α β) (putLeft α β) (fun _ => rfl), h]
  exact head_disp ..

private def getRight (α β : Type) : (α ⊕ β → ZMod 2) →+ (β → ZMod 2) where
  toFun f := f ∘ Sum.inr
  map_zero' := rfl
  map_add' _ _ := rfl

private def putRight (α β : Type) : (β → ZMod 2) →+ (α ⊕ β → ZMod 2) where
  toFun f := Sum.elim 0 f
  map_zero' := by funext i; cases i <;> rfl
  map_add' _ _ := by funext i; cases i <;> simp

lemma coolCost_sndBand (m : β → ZMod 2) :
    x.sndBand.coolCost t j m ≤ x.coolCost t j (Sum.elim 0 m) := by
  rw [coolCost,coolCost,beacon_disp_retract (getRight α β) (putRight α β) (fun _ => rfl)]
  apply disp_tail
  intro u v
  apply Prod.ext
  swap
  · funext; rfl
  · funext i
    change _ - (b (.inl i)).stride j (0 * u (.inl i)) = _
    rw [zero_mul,Band.stride_zero,sub_zero]
    rfl

lemma warmCost_sndBand (m : β → ZMod 2) :
    x.sndBand.warmCost t j m ≤ x.warmCost t j (Sum.elim 0 m) := by
  have h : toggle b j (Sum.elim 0 m) = fun u =>
      putRight α β (toggle _ j m (((toEquiv (bundle b)).symm u).2)) := by
    funext u i
    cases i
    swap
    · rfl
    · exact zero_mul _
  rw [warmCost,warmCost,disp_beacon_retract (getRight α β) (putRight α β) (fun _ => rfl), h]
  exact tail_disp ..

end

lemma cool_of_abs {b : α → Band} {x : S.Sky (Labels b)}
    (hx : ∀ j m, x.coolCost l j m ≤ decay K (h - j)) :
    x.Cool l K h := by
  intro j m
  cases isEmpty_or_nonempty α
  · unfold coolCost
    rw [show stride b j m = fun _ => 0 from Subsingleton.elim _ _, disp_zero]
    exact mul_nonneg (decay.nonneg ..) (Real.sqrt_nonneg _)
  · refine (hx j m).trans (le_mul_of_one_le_right (decay.nonneg ..) (Real.one_le_sqrt.mpr ?_))
    exact_mod_cast Nat.card_pos (α:=α)

lemma warm_of_abs {b : α → Band} {x : S.Sky (Labels b)}
    (hx : ∀ j m, x.warmCost u j m ≤ decay K (j - h)) :
    x.Warm u K h := by
  intro j m
  cases isEmpty_or_nonempty α
  · unfold warmCost
    rw [show toggle b j m = fun _ => 0 from Subsingleton.elim _ _, disp_zero]
    exact mul_nonneg (decay.nonneg ..) (Real.sqrt_nonneg _)
  · refine (hx j m).trans (le_mul_of_one_le_right (decay.nonneg ..) (Real.one_le_sqrt.mpr ?_))
    exact_mod_cast Nat.card_pos (α:=α)

lemma gradeBand_rate_impl : ∀ (α β : Type) [Finite α] [Finite β] (K : ℝ),
    ∃ K', ∀ {S : World} {b : α ⊕ β → Band} {x : S.Sky (Labels b)} {t h : ℝ},
      (x.Cool t K h → x.fstBand.Cool t K' h ∧ x.sndBand.Cool t K' h) ∧
      (x.Warm t K h → x.fstBand.Warm t K' h ∧ x.sndBand.Warm t K' h) := by
  intro α β _ _ K
  refine ⟨decay.scale (√(Nat.card (α ⊕ β))) K, ?_⟩
  intro S b x t h
  have H (d : ℝ) : decay K d * √(Nat.card (α ⊕ β)) ≤
      decay (decay.scale (√(Nat.card (α ⊕ β))) K) d := by
    rw [mul_comm]; exact decay.mul_le ..
  constructor <;> intro hx
  · exact ⟨cool_of_abs fun _ _ => (coolCost_fstBand ..).trans ((hx ..).trans (H _)),
      cool_of_abs fun _ _ => (coolCost_sndBand ..).trans ((hx ..).trans (H _))⟩
  · exact ⟨warm_of_abs fun _ _ => (warmCost_fstBand ..).trans ((hx ..).trans (H _)),
      warm_of_abs fun _ _ => (warmCost_sndBand ..).trans ((hx ..).trans (H _))⟩

end World.Sky
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
