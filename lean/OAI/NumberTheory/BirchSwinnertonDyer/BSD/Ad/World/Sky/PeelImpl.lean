module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky.ApiFinite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.decay.Decay
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky.Joint
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Relay
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.FlagGrade

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

/-!
# Peeling bands

One layer (a single digit level across all wires): use two test gates
to implement a swap with a fresh register. Grading contraction then
gives an approximation *and* controls the discarded piece (hence its
length discrepancy). Iterate, keeping these two observations. To
compute length of a whole discarded part apply the iteration to that
part, not relying on any associativity of grading.
-/

open Labels PadPerm

namespace World.Sky

variable {S : World}

private lemma wobble_exchange {X Y : Type} [Finite X] [Finite Y]
    [AddCommGroup X] [AddCommGroup Y] (x : S.Sky X) (t : ℝ)
    (send : Y → X) (read : X → Y) :
    (x.ten (S.beacon Y t)).wobble (exchange send read) ≤
      2 * (S.beacon Y t).disp send x + x.disp read (S.beacon Y t) := by
  unfold exchange
  refine (wobble_trans ..).trans ((add_le_add (wobble_trans ..) (wobble_trans ..)).trans ?_)
  rw [wobble_symm,wobble_shearL,← disp_eq,wobble_right,wobble,perm_beacon,dist_self]
  exact le_of_eq (by ring)

variable {I : Span} {α : Type} [Finite α]
    {b c d : α → Band} {x : S.Sky (Labels b)}
    {K h p : ℝ}

lemma len_restrict (g : Split b c d) (x : S.Sky (Labels b)) :
    (x.restrict c).len + (x.restrict d).len = x.len := by
  rw [restrict_head g, restrict_tail g, len_grade]

private def Close (r : ℝ) (x y : S.Sky (Labels b)) : Prop :=
  dist x y ≤ 2 * r * √(Nat.card α) ∧ |x.len-y.len| ≤ 2 * r * Nat.card α

private lemma Close.trans {y z : S.Sky (Labels b)} {r s : ℝ} (hx : Close r x y) (hy : Close s y z) :
    Close (r+s) x z := by
  unfold Close
  rw [mul_add,add_mul,add_mul]
  exact ⟨(dist_triangle ..).trans (add_le_add hx.1 hy.1),
    (abs_sub_le ..).trans (add_le_add hx.2 hy.2)⟩

private lemma Close.left (g : Split b c d) (x : S.Sky (Labels c)) {y z : S.Sky (Labels d)}
    {r : ℝ} (hy : Close r y z) :
    Close r (stack g x y) (stack g x z) := by
  rw [Close,dist_stack_left,len_stack,len_stack,add_sub_add_left_eq_sub]
  exact hy

private lemma Close.right (g : Split b c d) (x : S.Sky (Labels d)) {y z : S.Sky (Labels c)}
    {r : ℝ} (hy : Close r y z) :
    Close r (stack g y x) (stack g z x) := by
  rw [Close,dist_stack_right,len_stack,len_stack,add_sub_add_right_eq_sub]
  exact hy

private lemma close_layer {y : S.Sky (Labels b)} {j : ℤ} (hc : Layer c j)
    (u v : S.Sky (Labels c)) (he : x.len - y.len = u.len - v.len)
    {w r : ℝ} (hs : dist u v ^ 2 + dist x y ^ 2 ≤ w ^ 2)
    (hn : 0 ≤ w) (hw : w ≤ 2 * r * √(Nat.card α)) : Close r x y := by
  have hd : dist u v ≤ w := by nlinarith [sq_nonneg (dist x y)]
  refine ⟨le_trans ?_ hw, ?_⟩
  · nlinarith [sq_nonneg (dist u v)]
  · rw [he]
    refine (u.abs_len_sub v).trans ((mul_le_mul
      (Real.sqrt_le_sqrt hc.log_card_le) (hd.trans hw) dist_nonneg (Real.sqrt_nonneg _)).trans ?_)
    rw [← mul_assoc, mul_comm _ (2*r), mul_assoc, Real.mul_self_sqrt (by positivity)]

private lemma cool_layer (hx : x.Cool I.lo K h) (hb : x.BoundedBy I)
    (g : Split b c d) {j : ℤ} (hc : Layer c j) :
    Close (decay K (h - j)) x (stack g (S.beacon _ I.lo) (x.restrict d)) := by
  rw [restrict_tail g]
  refine close_layer hc _ _ ?_ (swap_head x g.equiv _ _ (g.exchange_left)) dist_nonneg
    ((wobble_exchange ..).trans ?_)
  · rw [len_stack,← len_grade x g.equiv, add_sub_add_right_eq_sub]
  · rw [(hb.lower.push (upper_beacon le_rfl) _).disp,add_zero,
      beacon_disp_retract _ _ hc.take_show, funext (hc.send b), mul_assoc]
    exact mul_le_mul_of_nonneg_left (hx ..) (by norm_num)

private lemma warm_layer (hx : x.Warm I.hi K h) (hb : x.BoundedBy I)
    (g : Split b c d) {j : ℤ} (hd : Layer d j) :
    Close (decay K (j - h)) x (stack g (x.restrict c) (S.beacon _ I.hi)) := by
  rw [restrict_head g]
  refine close_layer hd _ _ ?_ (swap_tail x g.equiv _ _ (g.exchange_right)) dist_nonneg
    ((wobble_exchange ..).trans ?_)
  · rw [len_stack,← len_grade x g.equiv, add_sub_add_left_eq_sub]
  · rw [((lower_beacon le_rfl).push hb.upper _).disp,mul_zero,zero_add,
      disp_beacon_retract _ _ hd.take_show, funext (hd.read b), mul_assoc]
    refine (hx ..).trans (le_mul_of_one_le_left
      (mul_nonneg (decay.nonneg ..) (Real.sqrt_nonneg _)) (by norm_num))

private lemma cool_ind (hx : x.Cool I.lo K h) (hb : x.BoundedBy I) (g : Split b c d) :
    ∃ y, Close (∑ j ∈ positions c, decay K (h - j)) x (stack g (S.beacon _ I.lo) y) := by
  induction c using layer_induction_low generalizing b with
  | base c hc =>
      obtain rfl : b = d := band_ext (g.bottom.trans (hc.trans g.seam)) g.top
      refine ⟨x, ?_⟩
      rw [stack_left_nil,positions_empty.mpr hc]
      simp [Close]
  | step c e a j k hj hje hc ih =>
      obtain ⟨_,f,m⟩ := g.assoc k
      obtain ⟨y,hy⟩ := ih (hx.restrict f.right hb.capped) (caps_restrict f.right hb) m
      have z := (cool_layer hx hb f hj).trans (hy.left f _)
      rw [← stack_assoc g k f m,stack_beacon] at z
      rw [hc,Finset.sum_insert hje]
      exact ⟨y,z⟩

private lemma warm_ind (hx : x.Warm I.hi K h) (hb : x.BoundedBy I) (g : Split b c d) :
    ∃ y, Close (∑ j ∈ positions d, decay K (j - h)) x (stack g y (S.beacon _ I.hi)) := by
  induction d using layer_induction_high generalizing b with
  | base d hd =>
      obtain rfl : b = c := band_ext g.bottom (g.top.trans (g.seam.trans hd).symm)
      refine ⟨x, ?_⟩
      rw [stack_right_nil,positions_empty.mpr hd]
      simp [Close]
  | step d e a j k hj hje hd ih =>
      obtain ⟨_,f,m⟩ := g.assoc' k
      obtain ⟨y,hy⟩ := ih (hx.restrict f.left) (caps_restrict f.left hb) m
      have z := (warm_layer hx hb f hj).trans (hy.right f _)
      rw [stack_assoc f m g k, stack_beacon] at z
      rw [hd,Finset.sum_insert hje]
      exact ⟨y,z⟩

private lemma Close.mono {y : S.Sky (Labels b)} {r s : ℝ} (h : Close r x y) (hrs : r ≤ s) :
    Close s x y :=
  ⟨h.1.trans (by gcongr), h.2.trans (by gcongr)⟩

lemma restrict_stack (g : Split b c d) (x : S.Sky (Labels c)) (y : S.Sky (Labels d)) :
    (stack g x y).restrict c = x ∧ (stack g x y).restrict d = y := by
  rw [restrict_head g, restrict_tail g]
  exact grade_of _ _ (perm_perm_symm ..)

lemma Cool.peel_impl : x.Cool I.lo K h → x.BoundedBy I →
    ∀ (g : Split b c d), 0 ≤ p → (∀ j ∈ positions c, p ≤ h - j) →
    dist x (stack g (S.beacon _ I.lo) (x.restrict d)) ≤
      4 * decay (decay.total K) p * √(Nat.card α) ∧
    |(x.restrict c).len - I.lo * Real.log (Nat.card (Labels c))| ≤
      2 * decay (decay.total K) p * Nat.card α := by
  intro hx hb g hp hj
  have he := decay.sum_left (K:=K) _ _ hp hj
  constructor
  · obtain ⟨y,hy⟩ := cool_ind hx hb g
    have hd := (hy.mono he).1
    have hr := dist_restrict_le g.right (stack g (S.beacon _ I.lo) y) x
    rw [(restrict_stack g ..).2,dist_comm (stack ..)] at hr
    refine (dist_triangle _ (stack g (S.beacon _ I.lo) y) _).trans ?_
    rw [dist_stack_left]
    exact (add_le_add hd (hr.trans hd)).trans (le_of_eq (by ring))
  · obtain ⟨y,hy⟩ :=
      cool_ind (hx.restrict g.left hb.capped) (caps_restrict g.left hb) (split_nil' _)
    have hl := (hy.mono he).2
    rw [stack_right_nil,len_beacon] at hl
    exact hl

lemma Warm.peel_impl : x.Warm I.hi K h → x.BoundedBy I →
    ∀ (g : Split b c d), 0 ≤ p → (∀ j ∈ positions d, p ≤ j - h) →
    dist x (stack g (x.restrict c) (S.beacon _ I.hi)) ≤
      4 * decay (decay.total K) p * √(Nat.card α) ∧
    |(x.restrict d).len - I.hi * Real.log (Nat.card (Labels d))| ≤
      2 * decay (decay.total K) p * Nat.card α := by
  intro hx hb g hp hj
  have he := decay.sum_right (K:=K) _ _ hp hj
  constructor
  · obtain ⟨y,hy⟩ := warm_ind hx hb g
    have hd := (hy.mono he).1
    have hr := dist_restrict_le g.left (stack g y (S.beacon _ I.hi)) x
    rw [(restrict_stack g ..).1,dist_comm (stack ..)] at hr
    refine (dist_triangle _ (stack g y (S.beacon _ I.hi)) _).trans ?_
    rw [dist_stack_right]
    exact (add_le_add hd (hr.trans hd)).trans (le_of_eq (by ring))
  · obtain ⟨y,hy⟩ := warm_ind (hx.restrict g.right) (caps_restrict g.right hb) (split_nil _)
    have hl := (hy.mono he).2
    rw [stack_left_nil,len_beacon] at hl
    exact hl

lemma netLen_cool (I : Span) (g : Split b c d) (x : S.Sky (Labels b)) :
    x.netLen I - (x.restrict d).netLen I =
      (x.restrict c).len - I.lo * Real.log (Nat.card (Labels c)) := by
  rw [netLen,netLen,← len_restrict g x, ← g.cold]
  ring

lemma netLen_warm (I : Span) (g : Split b c d) (x : S.Sky (Labels b)) :
    x.netLen I - (x.restrict c).netLen I =
      (x.restrict d).len - I.hi * Real.log (Nat.card (Labels d)) := by
  rw [netLen,netLen,← len_restrict g x, ← g.hot]
  ring

lemma positions_le {k : ℤ} (hk : hi b ≤ fun _ => k) : ∀ j ∈ positions b, j ≤ k := by
  intro j hj
  obtain ⟨i,h⟩ := mem_positions.mp hj
  have : j+1 ≤ k := h.2.trans (hk i)
  omega

lemma positions_ge {k : ℤ} (hk : (fun _ => k) ≤ lo b) : ∀ j ∈ positions b, k ≤ j := by
  intro j hj
  obtain ⟨i,h⟩ := mem_positions.mp hj
  exact (hk i).trans h.1

lemma peel_window_impl : ∀ {a : ℝ} {n : ℕ}, x.BoundedBy I →
    x.Cool I.lo K (-a) → x.Warm I.hi K a →
    a ≤ n → window α n ≤ c → c ≤ b →
    dist x ((x.restrict c).expand I b) ≤
      8 * decay (decay.total K) (n - a) * √(Nat.card α) ∧
    |x.netLen I - (x.restrict c).netLen I| ≤
      4 * decay (decay.total K) (n - a) * Nat.card α := by
  intro a n hb hx hy ha hc hcb
  obtain ⟨l,u,e,g,k⟩ := split_inner hcb
  obtain ⟨d₁,l₁⟩ := hx.peel_impl hb g (sub_nonneg.mpr ha) (by
    intro j hj
    have hs : j ≤ -n := positions_le
      (g.seam.le.trans (k.bottom.le.trans (le_iff.mp hc).1)) j hj
    have hs' : (j:ℝ) ≤ -n := by exact_mod_cast hs
    linarith)
  obtain ⟨d₂,l₂⟩ := (hy.restrict g.right).peel_impl
    (caps_restrict g.right hb) k (sub_nonneg.mpr ha) (by
      intro j hj
      exact sub_le_sub (by
        have hs : (n:ℤ) ≤ j := positions_ge ((le_iff.mp hc).2.trans k.seam.le) j hj
        exact_mod_cast hs) le_rfl)
  rw [restrict_eq g k, ← restrict_tail g, ← restrict_head k, expand_eq I g k]
  constructor
  · refine (dist_triangle _ (stack g (S.beacon _ I.lo) (x.restrict e)) _).trans ?_
    rw [dist_stack_left]
    exact (add_le_add d₁ d₂).trans (le_of_eq (by ring))
  · refine (abs_sub_le _ ((x.restrict e).netLen I) _).trans ?_
    rw [netLen_cool I g, netLen_warm I k]
    exact (add_le_add l₁ l₂).trans (le_of_eq (by ring))

variable {k : ℤ}

/-! ## Steps -/

open Info

private lemma excess (x : S.Sky (Labels b)) (hk : nil (fun _ => k) ≤ b) :
    x.netLen I - I.stepLen α k =
      ((x.restrict (below b k)).len - I.lo * bits (Labels (below b k))) +
      ((x.restrict (above b k)).len - I.hi * bits (Labels (above b k))) := by
  rw [← netLen_step (S:=S) I k hk, netLen, netLen, stepBand, len_stack, len_beacon, len_beacon,
    ← len_restrict (split_below b k) x]
  ring

lemma below_pos : ∀ j ∈ positions (below b k), (0:ℝ) ≤ k - j := by
  rw [positions_below]
  intro j hj
  exact sub_nonneg.mpr (by exact_mod_cast (Finset.mem_filter.mp hj).2.le)

lemma above_pos : ∀ j ∈ positions (above b k), (0:ℝ) ≤ j - k := by
  rw [positions_above]
  intro j hj
  exact sub_nonneg.mpr (by exact_mod_cast (Finset.mem_filter.mp hj).2)

private lemma decay_zero (M : ℝ) : decay M 0 = max 1 M := by simp [decay]

lemma Cool.len_step_impl : x.Cool I.lo K k → x.BoundedBy I →
    nil (fun _ => k) ≤ b →
    x.netLen I ≤ I.stepLen α k + 2 * max 1 (decay.total K) * Nat.card α := by
  intro hx hb hk
  have g := split_below b k
  have l := (hx.peel_impl hb g le_rfl below_pos).2
  rw [decay_zero] at l
  suffices x.netLen I - I.stepLen α k ≤ _ by exact (sub_le_iff_le_add'.mp this)
  rw [excess x hk]
  exact (add_le_of_nonpos_right
    (sub_nonpos.mpr (caps_restrict g.right hb).upper.len_le)).trans (le_of_abs_le l)

lemma Warm.len_step_impl : x.Warm I.hi K k → x.BoundedBy I →
    nil (fun _ => k) ≤ b →
    I.stepLen α k ≤ x.netLen I + 2 * max 1 (decay.total K) * Nat.card α := by
  intro hx hb hk
  have g := split_below b k
  have l := (hx.peel_impl hb g le_rfl above_pos).2
  rw [decay_zero] at l
  have h := (caps_restrict g.left hb).lower.le_len
  have r := excess (I:=I) x hk
  unfold bits at h r
  linarith [(abs_le.mp l).1]

private lemma sqrt_aux {d a b M n : ℝ} (hd : d^2 ≤ a) (hb : -(2*M*n) ≤ b)
    (hm : 1 ≤ M) (hn : 0 ≤ n) :
    d ≤ 2*M*√n + √(a+b) := by
  have hm' : 0 ≤ 2*M := by linarith
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [add_sq,mul_pow,Real.sq_sqrt hn]
  have he : 2*M*n ≤ (2*M)^2*n := mul_le_mul_of_nonneg_right (by nlinarith) hn
  have hs : a+b ≤ (√(a+b))^2 := by
    rcases le_total 0 (a+b) with h | h
    · rw [Real.sq_sqrt h]
    · exact h.trans (sq_nonneg _)
  linarith [show 0 ≤ 2*(2*M*√n)*√(a+b) by positivity]

lemma Warm.dist_step_impl : x.Warm I.hi K k → x.BoundedBy I →
    nil (fun _ => k) ≤ b →
    dist x (S.stepBand I b k) ≤
      6 * max 1 (decay.total K) * √(Nat.card α) +
        √(x.netLen I - I.stepLen α k) := by
  intro hx hb hk
  have g := split_below b k
  have h := hx.peel_impl hb g le_rfl above_pos
  rw [decay_zero] at h
  have hc := caps_restrict g.left hb
  have hd := hc.dist_cold_sq.trans
    (mul_le_of_le_one_left (sub_nonneg.mpr hc.lower.le_len) I.small)
  rw [excess x hk, stepBand]
  refine (dist_triangle _ (stack g (x.restrict _) (S.beacon _ I.hi)) _).trans ?_
  rw [dist_stack_right]
  exact (add_le_add h.1 (sqrt_aux hd (abs_le.mp h.2).1
    (le_max_left ..) (by positivity))).trans (le_of_eq (by unfold bits; ring))

lemma dist_step_impl : x.BoundedBy I → x.Cool I.lo K k → x.Warm I.hi K k →
    dist x (S.stepBand I b k) ≤
      8 * max 1 (decay.total K) * √(Nat.card α) := by
  intro hb hx hy
  have g := split_below b k
  have d₁ := (dist_restrict_le g.left _ _).trans (hx.peel_impl hb g le_rfl below_pos).1
  have d₂ := (hy.peel_impl hb g le_rfl above_pos).1
  rw [decay_zero] at d₁ d₂
  rw [(restrict_stack g ..).1] at d₁
  rw [stepBand]
  refine (dist_triangle _ (stack g (x.restrict _) (S.beacon _ I.hi)) _).trans ?_
  rw [dist_stack_right]
  exact (add_le_add d₂ d₁).trans (le_of_eq (by ring))

/-! ## One-sided estimates through a comparator -/

variable {l u : ℝ} {y : S.Sky (Labels b)}

lemma cool_low_left_impl : x.Capped → y.Capped →
    x.Cool l K h → (x.low y).Cool l K h := by
  rintro ⟨_,_,hx⟩ ⟨_,_,hy⟩ h j m
  have d := hx.disp_to_low hy (caps_beacon (le_refl l) le_rfl) (stride b j m)
  exact d.trans ((min_le_left ..).trans (h ..))

lemma cool_low_right_impl : x.Capped → y.Capped →
    y.Cool l K h → (x.low y).Cool l K h := by
  rintro ⟨_,_,hx⟩ ⟨_,_,hy⟩ h j m
  have d := hx.disp_to_low hy (caps_beacon (le_refl l) le_rfl) (stride b j m)
  exact d.trans ((min_le_right ..).trans (h ..))

lemma warm_high_left_impl : x.Capped → y.Capped →
    x.Warm u K h → (x.high y).Warm u K h := by
  rintro ⟨_,_,hx⟩ ⟨_,_,hy⟩ h j m
  rw [warmCost,(hx.compare_section hy).2]
  refine (tail_disp ..).trans ?_
  simp_rw [Flag.diff'_e]
  exact (disp_fst ..).le.trans (h ..)

lemma warm_high_right_impl : x.Capped → y.Capped →
    y.Warm u K h → (x.high y).Warm u K h := by
  intro _ _ h j m
  rw [warmCost,high]
  refine (tail_disp ..).trans ?_
  simp_rw [Flag.diff_e]
  exact (disp_snd ..).le.trans (h ..)

end World.Sky
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
