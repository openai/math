module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Info.Rare
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.PadTiny
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Prediction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Frac
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Maxwell.Wire

/-!
# Entropy at the high end

Uniform bounds for conditional entropy of large digits and carries of routed labels.
A high digit can be mispredicted if the routing error is large or the
label is close to a bit boundary. The norm bound controls the first
probability and uniformity of labels controls the second.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

namespace Maxwell

open Info Real

/-- A two-term bound pleasant for summation at a fixed target scale. -/
lemma binary_le {p t : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (ht : 0 < t) :
    binEntropy p + p ≤ t + p/t := by
  have aux (a : ℝ) (ha : 0 ≤ a) {b : ℝ} (hb : 0 < b) :
      negMulLog a ≤ b - a - a * log b := by
    rcases ha.eq_or_lt with h|h
    · simpa [← h] using hb.le
    have hlog := log_le_sub_one_of_pos (div_pos hb h)
    rw [log_div hb.ne' h.ne', le_sub_iff_add_le, le_div_iff₀ h] at hlog
    unfold negMulLog
    linarith only [hlog]
  have h₁ := aux p hp ht
  have h₂ := aux (1-p) (sub_nonneg.mpr hp') zero_lt_one
  have hlog := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (inv_pos.mpr ht)) hp
  rw [log_inv] at hlog
  rw [log_one] at h₂
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub,div_eq_mul_inv]
  linarith only [h₁,h₂,hlog]

lemma half_le_log_two : 1/2 ≤ log 2 := by
  have h := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
  rw [log_inv] at h
  linarith

lemma neg_pow_le_exp {j : ℤ} (hj : 0 ≤ j) : (2:ℝ)^(-j) ≤ exp (-j/2) := by
  rw [← log_le_log_iff (by positivity) (exp_pos _), log_zpow, log_exp, Int.cast_neg]
  have h := mul_le_mul_of_nonneg_left half_le_log_two (by exact_mod_cast hj : (0 : ℝ) ≤ j)
  linarith

variable {X A α : Type*} [Finite X] [Nonempty X] [Fintype α]

/-- One-coordinate conditional entropy of a high digit, given the predictor. -/
lemma digit_entropy {N : ℕ} {j : ℤ} (hj : 0 ≤ j)
    {y : X → (Band.symm N).Label} (hy : UniformLaw y) (z : X → A)
    (a d : X → ℝ) (hz : Determines z a)
    (hy' : ∀ x, (Band.symm N).decode (y x) - a x - d x ∈ dyGrid (j+1)) :
    given (fun x ↦ (Band.symm N).bit j (y x)) z ≤
      (4 + avg (fun x ↦ |d x|)) * exp (-j/8) := by
  have hd := avg_nonneg (fun x ↦ abs_nonneg (d x))
  by_cases hc : Band.single j ≤ Band.symm N
  swap
  · rw [Determines.zero]
    · positivity
    · exact fun x y _ ↦ by simp [Band.bit_absent hc]
  let p (x : X) := (Band.single j).extract (Band.symm N) (y x) ≠ (Band.single j).encode (a x)
  have hp : Except p z (fun x ↦ (Band.symm N).bit j (y x)) := by
    intro x y hx hy e
    simp only [p, not_not] at hx hy
    dsimp only
    rw [Band.bit_extract_single,Band.bit_extract_single,hx,hy,hz e]
  let t := √((2:ℝ)^j)
  have ht : 1 ≤ t := one_le_sqrt.mpr (one_le_zpow₀ (by norm_num) hj)
  have ht' : 0 < t := zero_lt_one.trans_le ht
  have he : t^2 = (2:ℝ)^j := sq_sqrt (by positivity)
  have hp' : prob p ≤ (3 + avg (fun x ↦ |d x|))/t := by
    rw [add_div]
    have h₁ := Band.mispredict hc ht'.le hy hy'
    have h₂ := markov (fun x ↦ abs_nonneg (d x)) ht'
    have h₃ : (2*t + 2^(Band.symm N).lo)/2^(Band.single j).lo ≤ 3/t := by
      rw [Band.single_lo,← he,sq,← div_div]
      have h : (2:ℝ)^(Band.symm N).lo ≤ 1 :=
        zpow_le_one_of_nonpos₀ (by norm_num) (by simp)
      gcongr
      rw [div_le_iff₀ ht']
      linarith only [h,ht]
    refine le_trans ?_ (add_le_add (h₁.trans h₃) h₂)
    refine (prob_mono ?_).trans (prob_or_le ..)
    intro x hx
    rcases le_total |d x| t with h|h
    · exact Or.inl ⟨hx,h⟩
    · exact Or.inr h
  let E := exp (-j/8)
  have hE : 0 < E := exp_pos _
  have hE₂ : t⁻¹ ≤ E^2 := by
    rw [← sq_le_sq₀ (by positivity) (by positivity),inv_pow,he,← zpow_neg]
    apply (neg_pow_le_exp hj).trans_eq
    unfold E
    rw [sq,sq,← exp_add,← exp_add]
    congr 1
    ring
  have hE₃ : prob p/E ≤ (3 + avg (fun x ↦ |d x|))*E := by
    rw [div_le_iff₀ hE,mul_assoc,← sq]
    refine hp'.trans ?_
    rw [div_eq_mul_inv]
    gcongr
  have hpn := prob_nonneg p
  have hb : bits (ZMod 2) ≤ 1 := by
    simpa [bits,Nat.card_eq_fintype_card,ZMod.card] using Info.log_two_le
  calc
    _ ≤ _ := hp.fano
    _ ≤ binEntropy (prob p) + prob p := by gcongr; exact mul_le_of_le_one_right hpn hb
    _ ≤ E + prob p/E := binary_le hpn (prob_le_one p) hE
    _ ≤ _ := by linarith only [hE₃]

abbrev Wide (α : Type*) (N : ℕ) := Labels (window α N)

abbrev val {α : Type*} {N : ℕ} : Wide α N → α → ℝ := Labels.decode (window α N)
abbrev frac {α : Type*} {N : ℕ} : Wide α N → α → ℝ := Labels.frac (window α N)

variable {N : ℕ}

/-- Many-wire toggle control. -/
lemma toggle_entropy {j : ℤ} (hj : 0 ≤ j)
    {y : X → Wide α N} (hy : UniformLaw y) (z : X → A)
    (a d : X → α → ℝ) (hz : Determines z a)
    (hy' : ∀ x, val (y x) - a x - d x ∈ dyPi (fun _ ↦ j+1))
    {B : ℝ} (hd : ∀ x, size (d x) ≤ B * scale α) (m : α → ZMod 2) :
    given (fun x ↦ Labels.toggle _ j m (y x)) z ≤
      ((4+B)*Fintype.card α) * exp (-j/8) := by
  apply (given_pi ..).trans
  have he (i : α) :
      given (fun x ↦ Labels.toggle _ j m (y x) i) z ≤
        (4 + avg (fun x ↦ |d x i|)) * exp (-j/8) := by
    refine le_trans ?_ (digit_entropy hj ((UniformLaw.eval _ i).comp hy) z
      (fun x ↦ a x i) _ (fun _ _ e ↦ congrFun (hz e) i) (fun x ↦ hy' x i))
    exact (Determines.comp _ (m i * ·)).given_le z
  apply (Finset.sum_le_sum (fun i _ ↦ he i)).trans
  rw [← Finset.sum_mul]
  gcongr
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    add_mul, mul_comm _ (4:ℝ), ← avg_sum _ (fun x i ↦ |d x i|)]
  exact add_le_add le_rfl (avg_le fun x ↦ sum_abs_le_of_size (hd x))

lemma size_frac (x : Wide α N) : size (frac x) ≤ scale α :=
  size_le_scale fun i ↦ by
    rw [abs_of_nonneg (Labels.frac_nonneg _ _ _)]
    exact (Labels.frac_lt_one _ _ _).le

lemma size_intFract (a : α → ℝ) : size (Int.fract ∘ a) ≤ scale α :=
  size_le_scale fun i ↦ by
    rw [Function.comp_apply,abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le

/-- A message of bounded size with residue known costs boundedly many bits per wire. -/
lemma residue_entropy (z : X → A) (d : X → α → ℝ)
    (hz : Determines z (fun x ↦ Int.fract ∘ d x))
    {B : ℝ} (hd : ∀ x, size (d x) ≤ B * scale α) :
    given d z ≤ (3+B)*Fintype.card α := by
  let u (x : X) (i : α) := ⌊d x i⌋
  have hu (x : X) : size (fun i ↦ (u x i : ℝ)) ≤ (B+1)*scale α := by
    have e : (fun i ↦ (u x i : ℝ)) = d x - (Int.fract ∘ d x) := by ext; simp [u]
    rw [e,add_mul,one_mul]
    exact (size_sub ..).trans (add_le_add (hd x) (size_intFract _))
  have hm : Determines (both u z) d := by
    intro x y e
    simp only [both_apply,Prod.mk.injEq] at e
    funext i
    have e₁ : ⌊d x i⌋ = ⌊d y i⌋ := congrFun e.1 i
    have e₂ : Int.fract (d x i) = Int.fract (d y i) := congrFun (hz e.2) i
    rw [Int.fract, Int.fract, e₁, sub_left_inj] at e₂
    exact e₂
  calc
    given d z ≤ given u z := given_via _ _ hm
    _ ≤ _ := given_le _ _
    _ ≤ _ := shannon_ints u
    _ ≤ 2*Fintype.card α + (B+1)*Fintype.card α :=
      add_le_add le_rfl (avg_le fun x ↦ sum_abs_le_of_size (hu x))
    _ = _ := by ring

lemma carry_size (y : Wide α N) {d : α → ℝ}
    {B : ℝ} (hd : size d ≤ B * scale α) :
    size (frac y - d) ≤ (1+B) * scale α :=
  (size_sub ..).trans (by rw [add_mul,one_mul]; exact add_le_add (size_frac _) hd)

lemma carry_entropy (y : X → Wide α N) (z : X → A)
    (a d : X → α → ℝ) (hz : Determines z a)
    (hy : ∀ x, val (y x) - a x - d x ∈ dyPi (fun _ ↦ 0))
    {B : ℝ} (hd : ∀ x, size (d x) ≤ B * scale α) :
    given (fun x ↦ frac (y x) - d x) z ≤ (4+B)*Fintype.card α := by
  rw [show 4+B=3+(1+B) by ring]
  refine residue_entropy z _ ?_ fun x ↦ carry_size _ (hd x)
  have e (x : X) : Int.fract ∘ (frac (y x) - d x) = Int.fract ∘ a x := by
    funext i
    apply fract_eq.mpr
    change Int.fract (val (y x) i) - d x i - a x i ∈ dyGrid 0
    have h : val (y x) i - a x i - d x i ∈ dyGrid 0 := hy x i
    have h' := (dyGrid 0).sub_mem h (sub_fract_mem (val (y x) i))
    rwa [sub_sub _ (a x i), sub_sub_sub_cancel_left, add_comm, ← sub_sub] at h'
  intro x x' h
  simp only [e,hz h]

open _root_.Matrix Matrix

/-- Quantitative implementation condition for a grid routing.
Input and output periods may be lowered to allow composition. -/
def Route (f : Equiv.Perm (Wide α N)) (g : Matrix α α ℝ) (l k : ℤ) (ε : ℝ) :=
  ∀ x v, v - val x ∈ dyPi (fun _ ↦ l) →
    ∃ e : α → ℝ, size e ≤ ε * scale α ∧
      val (f x) - g *ᵥ v - e ∈ dyPi (fun _ ↦ k)

namespace Route

variable {f f' : Equiv.Perm (Wide α N)} {g g' : Matrix α α ℝ}
variable {l k : ℤ} {ε ε' : ℝ}

lemma mono (h : Route f g l k ε) {l' k' : ℤ}
    (hl : l ≤ l') (hk : k' ≤ k) (he : ε ≤ ε') : Route f g l' k' ε' := by
  intro x v hv
  obtain ⟨e,he',h⟩ := h x v (fun i ↦ dyGrid_anti hl (hv i))
  exact ⟨e,he'.trans (mul_le_mul_of_nonneg_right he (scale_nonneg _)),
    fun i ↦ dyGrid_anti hk (h i)⟩

lemma of_coord (hg : GridMap g (fun _ ↦ l) (fun _ ↦ k)) (he : 0 ≤ ε)
    (h : ∀ x i, ∃ p ∈ dyGrid k, |val (f x) i - (g *ᵥ val x) i - p| ≤ ε) :
    Route f g l k ε := by
  intro x v hv
  choose p hp he' using h x
  refine ⟨val (f x) - g *ᵥ val x - p, size_le_scale_mul he he', ?_⟩
  rw [show _ - (val (f x) - g *ᵥ val x - p) =
    p - g *ᵥ (v - val x) by rw [mulVec_sub]; abel]
  exact (dyPi _).sub_mem hp (hg.mulVec hv)

variable [DecidableEq α]

lemma id (l : ℤ) : Route (Equiv.refl (Wide α N)) 1 l l 0 :=
  of_coord (.one _) le_rfl fun x i ↦ ⟨0,(dyGrid _).zero_mem,by simp⟩

lemma mul {m : ℤ} (h : Route f g m k ε) (h' : Route f' g' l m ε') :
    Route (f'.trans f) (g*g') l k (ε + op g * ε') := by
  intro x v hv
  obtain ⟨e,he,hv'⟩ := h' x v hv
  rw [sub_sub] at hv'
  have hv'' := (dyPi _).neg_mem hv'
  rw [neg_sub] at hv''
  obtain ⟨u,hu,hw⟩ := h (f' x) _ hv''
  refine ⟨u + g *ᵥ e, ?_, ?_⟩
  · rw [_root_.add_mul,_root_.mul_assoc]
    exact (size_add ..).trans (add_le_add hu ((size_mulVec ..).trans
      (mul_le_mul_of_nonneg_left he (op_nonneg _))))
  · rw [mulVec_add,mulVec_mulVec,← sub_sub,sub_right_comm,sub_sub _ u] at hw
    exact hw

end Route

variable {P : Type*}

/-- Coarse label, i.e. nonnegative positions only. -/
def coarse {α : Type*} (x : Wide α N) : α → (Band.top N).Label :=
  Labels.extract _ _ x

omit [Fintype α] in
lemma val_eq (x : Wide α N) :
    val x = frac x + Labels.decode (fun _ ↦ Band.top N) (coarse x) :=
  funext fun i ↦ Band.symm_decode (x i)

def base {α : Type*} (p : Wide α N × P) := (coarse p.1,p.2)

/-- Routed label: translate by a function of the pool, then route. -/
def send {α : Type*} (f : Equiv.Perm (Wide α N)) (s : P → Wide α N)
    (p : Wide α N × P) : Wide α N :=
  f (p.1 + s p.2)

lemma send_uniform [Finite P] [Nonempty P] (f : Equiv.Perm (Wide α N)) (s : P → Wide α N) :
    UniformLaw (send f s) :=
  UniformLaw.bindRight fun p ↦ .relabel ((Equiv.addRight (s p)).trans f)

namespace Route

variable [DecidableEq α] {f : Equiv.Perm (Wide α N)} {g : Matrix α α ℝ}
variable {k : ℤ} {ε B : ℝ}

lemma send_data (h : Route f g N k ε) (hg : op g ≤ B) (s : P → Wide α N) :
    ∃ a d : Wide α N × P → α → ℝ, Determines base a ∧
      (∀ p, val (send f s p) - a p - d p ∈ dyPi (fun _ ↦ k)) ∧
      (∀ p, size (d p) ≤ (B+ε)*scale α) ∧
      (∀ p, size (d p - g *ᵥ frac p.1) ≤ ε*scale α) := by
  have H (p : Wide α N × P) :
      val p.1 + val (s p.2) - val (p.1 + s p.2) ∈ dyPi (fun _ ↦ (N : ℤ)) :=
    fun i ↦ (Band.symm N).decode_add_grid (p.1 i) (s p.2 i)
  choose e he hp using (fun p ↦ h _ _ (H p))
  let pred (p : (α → (Band.top N).Label) × P) :=
    g *ᵥ (Labels.decode (fun _ ↦ Band.top N) p.1 + val (s p.2))
  refine ⟨fun p ↦ pred (base p), fun p ↦ g *ᵥ frac p.1 + e p, .comp base pred, ?_, ?_, ?_⟩
  · intro p
    specialize hp p
    rw [val_eq p.1,add_assoc,mulVec_add,add_comm (g *ᵥ frac p.1), ← sub_sub,
      sub_sub _ (g *ᵥ frac p.1)] at hp
    exact hp
  · intro p
    rw [_root_.add_mul]
    exact (size_add ..).trans (add_le_add ((size_mulVec ..).trans
      (mul_le_mul hg (size_frac _) (size_nonneg _) ((op_nonneg _).trans hg))) (he p))
  · intro p; simpa using he p

variable [Finite P] [Nonempty P]

lemma high {j : ℤ} (h : Route f g N (j+1) 1) (hj : 0 ≤ j) (hg : op g ≤ 2)
    (s : P → Wide α N) (m : α → ZMod 2) :
    given (fun p ↦ Labels.toggle _ j m (send f s p)) base ≤
      7*Fintype.card α * exp (-j/8) := by
  obtain ⟨a,d,ha,hp,hd,_⟩ := h.send_data hg s
  exact (toggle_entropy hj (send_uniform f s) base a d ha hp hd m).trans_eq (by norm_num)

lemma carry (h : Route f g N 0 ε) (hg : op g ≤ B) (he : ε ≤ 1) (s : P → Wide α N) :
    ∃ r e : Wide α N × P → α → ℝ,
      (∀ p, frac (send f s p) = g *ᵥ frac p.1 + r p + e p) ∧
      (∀ p, size (r p) ≤ (B+2)*scale α) ∧
      (∀ p, size (e p) ≤ ε*scale α) ∧
      given r base ≤ (B+5)*Fintype.card α := by
  obtain ⟨a,d,ha,hp,hd,herr⟩ := h.send_data hg s
  refine ⟨fun p ↦ frac (send f s p) - d p, fun p ↦ d p - g *ᵥ frac p.1,
    fun p ↦ by dsimp only; abel, ?_, herr, ?_⟩
  · exact fun p ↦ (carry_size _ (hd p)).trans
      (mul_le_mul_of_nonneg_right (by linarith only [he]) (scale_nonneg _))
  · exact (carry_entropy _ base a d ha hp hd).trans
      (mul_le_mul_of_nonneg_right (by linarith only [he]) (by positivity))

end Route

open Filter

/-- Asymptotic label fidelity. -/
def Routes (f : ∀ N, Equiv.Perm (Wide α N)) (g : Matrix α α ℝ) :=
  ∀ k : ℤ, ∃ l : ℤ, ∀ ε > 0, ∀ᶠ N in atTop, Route (f N) g l k ε

namespace Routes

variable {f f' : ∀ N, Equiv.Perm (Wide α N)} {g g' : Matrix α α ℝ}

lemma eventual (h : Routes f g) (k : ℤ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N in atTop, Route (f N) g N k ε := by
  obtain ⟨l,hl⟩ := h k
  filter_upwards [hl ε he,eventually_ge_atTop l.toNat] with N hr hN
  exact hr.mono (by omega) le_rfl le_rfl

lemma of_coord (hg : ∀ k, ∃ l, GridMap g (fun _ ↦ l) (fun _ ↦ k))
    (h : ∀ k, ∀ ε > 0, ∀ᶠ N in atTop, ∀ x i,
      ∃ p ∈ dyGrid k, |val (f N x) i - (g *ᵥ val x) i - p| ≤ ε) :
    Routes f g := by
  intro k
  obtain ⟨l,hl⟩ := hg k
  refine ⟨l,fun ε he ↦ ?_⟩
  filter_upwards [h k ε he] with N hN
  exact .of_coord hl he.le hN

lemma mul (h : Routes f g) (h' : Routes f' g') :
    Routes (fun N ↦ (f' N).trans (f N)) (g*g') := by
  classical
  intro k
  obtain ⟨m,hm⟩ := h k
  obtain ⟨l,hl⟩ := h' m
  refine ⟨l,fun ε he ↦ ?_⟩
  have hb : 0 < 1 + op g := add_pos_of_pos_of_nonneg zero_lt_one (op_nonneg g)
  let u := ε/(1+op g)
  have hu : 0 < u := div_pos he hb
  filter_upwards [hm u hu,hl u hu] with N h₁ h₂
  convert h₁.mul h₂ using 1
  rw [← one_add_mul,mul_div_cancel₀ _ hb.ne']

end Routes
end Maxwell
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
