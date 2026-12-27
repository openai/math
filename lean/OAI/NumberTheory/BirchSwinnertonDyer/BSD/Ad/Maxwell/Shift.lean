module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Maxwell.Entropy

/-!
# Cold shift stability

The finite reading's hot statistic barely changes under a tiny shift,
in the sense of conditional entropy. Part of Maxwell. To reconstruct the
shifted statistic, flag only the copies on which it changes, then
send the coarse jumps and the shifted seed bits on those copies.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

namespace Maxwell

open Info Real Finset

variable {A α I : Type*} {N R : ℕ}

/-- Seed label window. -/
abbrev SeedBand (α : Type*) (R : ℕ) : α → Band := fun _ ↦ Band.bottom R
abbrev Narrow (α : Type*) (R : ℕ) := Labels (SeedBand α R)

/-- Digits seen by the seed. -/
def fine (R : ℕ) (x : Wide α N) : Narrow α R := Labels.extract _ _ x

/-- Extended statistic on one copy. -/
def stat (f : Narrow α R → A) (x : Wide α N) := (f (fine R x),coarse x)

/-- Extended statistic on many copies. -/
def stats (f : Narrow α R → A) (x : Wide (I × α) N) (i : I) :=
  stat f ((Labels.pack _).symm x i)

lemma stats_coarse (f : Narrow α R → A) :
    Determines (stats f : Wide (I × α) N → _) coarse :=
  fun _ _ h ↦ funext fun p ↦ congrFun (congrArg Prod.snd (congrFun h p.1)) p.2

lemma stats_base (f : Narrow α R → A) {P : Type*} :
    Determines (Prod.map (stats f) id : Wide (I × α) N × P → _) base :=
  fun _ _ h ↦ Prod.ext (stats_coarse f (congrArg Prod.fst h)) (by have e := congrArg Prod.snd h; exact e)

variable [Fintype α]

lemma bits_narrow (α : Type*) [Fintype α] (R : ℕ) :
    bits (Narrow α R) = Fintype.card α * (R * Real.log 2) := by
  change Real.log (Nat.card (α → ZMod (2 ^ (Band.bottom R).width))) = _
  rw [Nat.card_fun, Band.bottom_width]
  simp [Nat.card_eq_fintype_card,ZMod.card]

/-- Communication cost of the statistic after a change. -/
lemma stat_change {X : Type*} [Finite X] [Nonempty X]
    (f : Narrow α R → A) (u v : X → Wide α N) (jump : X → α → ℤ)
    (hj : Determines (both (coarse ∘ u) jump) (coarse ∘ v))
    {t : ℝ} (ht : 0 < t) :
    given (stat f ∘ v) (stat f ∘ u) ≤
      t + prob (fun x ↦ stat f (v x) ≠ stat f (u x)) *
        (1/t + Fintype.card α * (R + 2)) +
      avg (fun x ↦ ∑ i, |(jump x i : ℝ)|) := by
  let p (x : X) := stat f (v x) ≠ stat f (u x)
  have h : Except p (stat f ∘ u) (stat f ∘ v) :=
    fun _ _ hx hy he ↦ (not_not.mp hx).trans (he.trans (not_not.mp hy).symm)
  apply (h.via (both (fine R ∘ v) jump) ?_).trans
  swap
  · intro x y _ _ e e'
    simp only [Function.comp_apply,both_apply,stat,Prod.mk.injEq] at e e' ⊢
    exact ⟨congrArg f e'.1, hj (Prod.ext e.2 e'.2)⟩
  have hb : binEntropy (prob p) ≤ t + prob p / t :=
    (le_add_of_nonneg_right (prob_nonneg p)).trans
      (binary_le (prob_nonneg p) (prob_le_one p) ht)
  have hr : rare p (fine R ∘ v) ≤ prob p * (Fintype.card α * (R:ℝ)) := by
    apply (rare_bits ..).trans
    rw [bits_narrow]
    have := prob_nonneg p
    gcongr
    exact mul_le_of_le_one_right (by positivity) Info.log_two_le
  have hu : rare p jump ≤ prob p * (Fintype.card α * 2) +
      avg (fun x ↦ ∑ i, |(jump x i : ℝ)|) := by
    apply (rare_ints ..).trans
    rw [← avg_tick_const, ← avg_add]
    apply avg_mono; intro x
    rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_add]
    exact add_le_add le_rfl (mul_le_of_le_one_left (by positivity) (tick_le_one _))
  exact (add_le_add hb ((rare_both ..).trans (add_le_add hr hu))).trans_eq (by unfold p; ring)

section OneCopy

variable {X Y : Type*} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]

def shifted {α : Type*} (u : Y → Wide α N) (s : X → α → ℝ) (p : X × Y) : Wide α N :=
  u p.2 + Labels.encode _ (s p.1)

variable {u : Y → Wide α N} {s : X → α → ℝ}

omit [Nonempty X] [Nonempty Y] in
lemma changed_prob (hu : UniformLaw u)
    (hs : ∀ x, s x ∈ dyPi (fun _ ↦ -N))
    (f : Narrow α R → A) :
    prob (fun p ↦ stat f (shifted u s p) ≠ stat f (u p.2)) ≤
      (2^R+1) * avg (fun x ↦ ∑ i, |s x i|) := by
  rw [prob, avg_prod, ← avg_mul]
  apply avg_mono
  intro x
  let v (y : Y) := shifted u s (x,y)
  have aux (c : Band) (hc : c.hi ≤ N) :
      prob (fun y ↦ Labels.extract (fun _ ↦ c) _ (v y) ≠ Labels.extract (fun _ ↦ c) _ (u y)) ≤
        (∑ i, |s x i|) / 2^c.lo := by
    rw [sum_div]
    let p (i : α) (y : Y) :=
      c.extract _ (v y i) ≠ c.extract _ (u y i)
    refine (prob_mono ?_).trans ((prob_exists_le p).trans (sum_le_sum ?_))
    · intro y h
      by_contra! hn
      exact h (funext fun i ↦ not_not.mp (hn i))
    · intro i _
      refine le_trans ?_ (Band.prob_shift (b := Band.symm N) hc (hs x i))
      rw [← ((UniformLaw.eval _ i).comp hu).prob]
      exact le_rfl
  calc
    _ ≤ prob (fun y ↦ fine R (v y) ≠ fine R (u y) ∨ coarse (v y) ≠ coarse (u y)) := by
      apply prob_mono
      intro y h
      contrapose! h
      exact Prod.ext (congrArg f h.1) h.2
    _ ≤ _ := (prob_or_le ..).trans (add_le_add
      (aux (Band.bottom R) (by simp)) (aux (Band.top N) le_rfl))
    _ = _ := by simp; ring

lemma one_shift (hu : UniformLaw u)
    (hs : ∀ x, s x ∈ dyPi (fun _ ↦ -N))
    (f : Narrow α R → A) {t : ℝ} (ht : 0 < t) :
    given (stat f ∘ shifted u s) (stat f ∘ (u ∘ Prod.snd)) ≤
      t + avg (fun x ↦ ∑ i, |s x i|) *
        ((2^R+1)*(1/t + Fintype.card α * (R + 2)) + 1) := by
  let jump (p : X × Y) (i : α) := (Band.symm N).jump 0 (u p.2 i) (s p.1 i)
  have hj (p) (i) :
      coarse (shifted u s p) i = coarse (u p.2) i + jump p i :=
    Band.shift_extract (b := Band.symm N) (c := Band.top N) le_rfl (hs p.1 i) (u p.2 i)
  apply (stat_change f (u ∘ Prod.snd) (shifted u s) jump _ ht).trans
  swap
  · intro p q e
    simp only [both_apply, Function.comp_apply,Prod.mk.injEq] at e
    funext i
    rw [Function.comp_apply, Function.comp_apply,hj,hj,e.1,e.2]
  have he : avg (fun p ↦ ∑ i, |(jump p i : ℝ)|) = avg (fun x ↦ ∑ i, |s x i|) := by
    rw [avg_prod]
    apply avg_congr; intro x; rw [avg_sum]
    apply sum_congr rfl; intro i _
    calc
      _ = avg (fun a ↦ |((Band.symm N).jump 0 a (s x i) : ℝ)|) :=
        ((UniformLaw.eval _ i).comp hu).avg (fun a ↦ |((Band.symm N).jump 0 a (s x i) : ℝ)|)
      _ = _ := by rw [Band.avg_abs_jump (by simp) (hs x i),zpow_zero,div_one]
  rw [he,mul_add (avg _) _ 1,mul_one,← add_assoc,← mul_assoc, mul_comm (avg _) (_+1)]
  gcongr
  exact changed_prob hu hs f

end OneCopy

variable [Fintype I] {X : Type*} [Finite X] [Nonempty X]
variable {s : X → I × α → ℝ}

lemma many_shift (hs : ∀ x, s x ∈ dyPi (fun _ ↦ -N))
    (f : Narrow α R → A) {t : ℝ} (ht : 0 < t) :
    given (stats f ∘ shifted (id : Wide (I × α) N → _) s) (stats f ∘ Prod.snd) ≤
      Fintype.card I * t + avg (fun x ↦ ∑ i, |s x i|) *
        ((2^R+1)*(1/t + Fintype.card α * (R + 2)) + 1) := by
  let copy (i : I) (y : Wide (I × α) N) := (Labels.pack (window (I × α) N)).symm y i
  have hc (i : I) : UniformLaw (copy i) :=
    (UniformLaw.eval _ i).comp (.relabel (Labels.pack _).symm.toEquiv)
  have hd (i : I) :
      Determines (stats f ∘ Prod.snd) (stat f ∘ ((copy i) ∘ (Prod.snd : X × _ → _))) :=
    fun _ _ h ↦ congrFun h i
  apply (given_pi ..).trans
  have hp (i : I) := one_shift (s := fun x ↦ s x ∘ Prod.mk i)
    (hc i) (fun x a ↦ hs x (i,a)) f ht
  refine le_trans ?_ ((sum_le_sum (fun i (_ : i ∈ univ) ↦ hp i)).trans_eq ?_)
  · exact sum_le_sum fun i _ ↦ (hd i).given_anti _
  · rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← sum_mul]
    simp only [Fintype.sum_prod_type, avg_sum, Function.comp_apply]

private lemma coeff {t n : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (hn : 1 ≤ n) (R : ℕ) :
    ((2^R+1)*(1/t + n * (R + 2)) + 1)*t ≤ 7*n*(2^R)^2 := by
  have hR : (R:ℝ)+2 ≤ 2*2^R := by
    induction R with
    | zero => simp
    | succ R h =>
      rw [Nat.cast_succ,pow_succ]
      linarith only [h, show (0:ℝ) ≤ R by positivity]
  have h : (1:ℝ) ≤ 2^R := one_le_pow₀ (by norm_num)
  have h₁ := one_le_mul_of_one_le_of_one_le hn h
  have h₂ := one_le_mul_of_one_le_of_one_le h₁ h
  rw [add_mul,one_mul,mul_assoc,add_mul (1/t),div_mul_cancel₀ _ ht.ne']
  calc
    _ ≤ (2^R+2^R)*(n*2^R+n*(2*2^R)*1)+(n*2^R)*2^R := by
      have := ht'.trans h₂
      gcongr
    _ = _ := by ring

private lemma low_two {j : ℤ} (hj : j ≤ -2*(R:ℤ)) :
    (2:ℝ)^j * (2^R)^2 ≤ (exp (-(-2*R-j)/8))^2 := by
  have h₀ : 0 ≤ -2*(R:ℤ)-j := sub_nonneg.mpr hj
  have h₁ : 0 ≤ -2*(R:ℝ)-(j:ℝ) := by exact_mod_cast h₀
  have h := neg_pow_le_exp h₀
  rw [show -(-2*(R:ℤ)-j) = j + ((R:ℤ)+(R:ℤ)) by ring, zpow_add₀ (by norm_num),
    zpow_add₀ (by norm_num), zpow_natCast, ← sq] at h
  push_cast at h
  apply h.trans
  rw [sq,← exp_add]
  exact exp_le_exp.mpr (by linarith)

lemma low [Nonempty α] (hs : ∀ x, s x ∈ dyPi (fun _ ↦ -N))
    (f : Narrow α R → A) {j : ℤ} (hj : j ≤ -2*(R:ℤ))
    (hb : ∀ x, size (s x) ≤ (2*2^j)*scale (I × α)) :
    given (stats f ∘ shifted (id : Wide (I × α) N → _) s) (stats f ∘ Prod.snd) ≤
      (16*Fintype.card α * Fintype.card (I × α)) * exp (-(-2*R-j)/8) := by
  let t := exp (-(-2*R-j)/8)
  have ht : 0 < t := exp_pos _
  have ht' : t ≤ 1 := exp_le_one_iff.mpr (by
    have : (j:ℝ) ≤ -2*(R:ℝ) := by exact_mod_cast hj
    linarith)
  refine (many_shift hs f ht).trans ?_
  have hm := avg_le (fun x ↦ sum_abs_le_of_size (hb x))
  let n : ℝ := Fintype.card α
  let D : ℝ := Fintype.card (I × α)
  have hn : 1 ≤ n := by unfold n; exact_mod_cast Fintype.card_pos
  have hd : 0 ≤ D := by unfold D; positivity
  have hI : (Fintype.card I : ℝ) ≤ 2*n*D := by
    refine le_trans (b := D) ?_ (le_mul_of_one_le_left hd (by linarith only [hn]))
    rw [show D = Fintype.card I * n by simp [D,n]]
    exact le_mul_of_one_le_right (by positivity) hn
  apply (mul_le_mul_iff_left₀ ht).mp
  rw [add_mul,mul_assoc (avg _) _ t]
  calc
    _ ≤ 2*n*D*t*t + 2*2^j*D * (7*n*(2^R)^2) := by
      have := coeff ht ht' hn R
      gcongr
    _ = 2*n*D*t*t + 14*n*D*(2^j*(2^R)^2) := by ring
    _ ≤ 2*n*D*t*t + 14*n*D*t^2 := by gcongr; exact low_two hj
    _ = 16*n*D*t*t := by ring

lemma ent_decay {Y : Type*} [Fintype Y] {H d K C : ℝ}
    (hd : 0 ≤ d) (hC : 0 ≤ C) (h : H ≤ C * Fintype.card Y * exp (-d/8))
    (hk : 16 ≤ K) (hk' : 2*√C ≤ K) :
    2*√H ≤ decay K d * scale Y := by
  calc
    _ ≤ 2*√(C * Fintype.card Y * exp (-d/8)) := by gcongr
    _ = (2*√C) * exp (-d/16) * scale Y := by
      rw [sqrt_mul (by positivity),sqrt_mul hC,show exp (-d/8) = (exp (-d/16))^2 by
        rw [sq,← exp_add]; congr 1; ring, sqrt_sq (exp_pos _).le]
      unfold scale
      ring
    _ ≤ _ := by
      rw [decay,max_eq_right hd,max_eq_right (by linarith only [hk]),
        neg_div,neg_div]
      have := scale_nonneg Y
      gcongr

end Maxwell
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
