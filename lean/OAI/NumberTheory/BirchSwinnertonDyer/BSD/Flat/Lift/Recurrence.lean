module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift.Complete


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift

open Filter

variable {P K : Type} [Field K]
variable {x y t : Ten P K} {a b r s h : ℝ}

lemma approx_basis (hx : x.NZ) (t : Ten P K) :
    Approx x t (Nat.card t.I) 0 := by
  intro c
  obtain ⟨_, _, _, hc, hf, e⟩ := exact_basis hx (c • t.val)
  rw [← e, ← hc]
  exact Combo.sum_terms hf

/-- Bounded after scaling to integral. -/
def Clear (t : Ten P K) (g : ℝ) : Prop :=
  ∃ c : K, c ≠ 0 ∧ Whole (c • t.val) ∧ Small g (c • t.val)

/-- All digital restrictions have bounded whole output. -/
def Tame (x : Ten P K) (h : ℝ) : Prop :=
  ∀ y, Raw x y → Whole y.val ∧ Small h y.val

lemma Clear.exists [NumberField K] (t : Ten P K) : ∃ g, 1 ≤ g ∧ Clear t g := by
  obtain ⟨c,hc,h⟩ := scalar_whole t.val
  obtain ⟨g,hg,s⟩ := small_some (c • t.val)
  exact ⟨g,hg,c,hc,h,s⟩

lemma Clear.mono (hc : Clear t a) (e : a ≤ b) : Clear t b :=
  let ⟨_,hn,w,s⟩ := hc
  ⟨_,hn,w,s.mono e⟩

lemma Clear.pow (hc : Clear t a) (n : ℕ) : Clear (t^n) (a^n) := by
  obtain ⟨c,hn,w,s⟩ := hc
  refine ⟨c^n,pow_ne_zero _ hn, ?_⟩
  rw [← val_pow_smul]
  exact ⟨Ten.Integral.pow (x := c • t) w n, Small.pow (x := c • t) s n⟩

lemma Approx.mul_raw (ap : Approx y t a r) (hx : Tame x h)
    {B : Box P} {u : B.I → K} (hu : Raw x (B.tensor u)) (c : K) :
    Combo (Term (x*y) (B.prod t.toBox)) a (h*r) (outer u (c • t.val)) := by
  obtain ⟨w,s⟩ := hx _ hu
  exact (ap c).map (outer u) (fun _ _ ↦ funext fun _ ↦ mul_add ..)
    (fun _ g ↦ w.outer g) (fun _ g ↦ s.outer g) (fun _ g ↦ hu.term_id.outer g)

lemma Approx.mul {z : Ten P K} {g : ℝ}
    (p : Approx x z a r) (q : Approx y t b s)
    (hx : Tame x h) (hc : Clear t g)
    (hb : 0 ≤ b) (hs : 0 ≤ h*s) :
    Approx (x*y) (z*t) (a*b) (r*g + a*(h*s)) := by
  obtain ⟨c,hn,w,small⟩ := hc
  intro d
  rw [show d • (z*t).val = outer ((d/c) • z.val) (c • t.val) by
    funext; simp [outer]; field_simp]
  refine Combo.bind (S := Combo (Term (x*y) (z*t).toBox) b (h*s))
    ((p _).outer w small ?_) hb hs (fun _ u ↦ u)
  intro _ hu
  obtain ⟨u,e,hh,rfl⟩ := hu.raw
  rw [show outer (e • u) (c • t.val) = outer u ((e*c) • t.val) by
    funext; simp [outer]; ring]
  exact q.mul_raw hx hh _

namespace Rec

/-- Data and estimates needed for repetition.

* `x`, `t`: block source and target.
* Decompositions t = p+z (z integral), z = a + n (a cheap source approximant).
  The n remainder is tiny, the p part highly divisible.
* `B`: maximum number of repetitions. Calls to the recurrence stay in
  the budget, and in fact decrease the pending repetitions by at least
  `r+1` each time around. `heavy j` says there are many copies.
* Each estimate is charged a cost covering both term count and error.
  For k repetitions each cost unit supplies error η H^k.
* G controls any secondary input (clears it to whole and bounded).
* V is cost budget for expanding few copies (light).
* `roundN`: with many n copies, round the scalar with negligible error,
  so in the expansion n = z − a any word with ≤ r a-copies vanishes.
  Here we name the negative tensor `d`, asking directly for cheapness.
* `roundT`: round the target scalar, so in t = p + z any word with
  heavy p-count vanishes.
-/
structure Scheme (P K : Type) [Field K] where
  x : Ten P K
  b : Box P
  t : b.I → K
  p : b.I → K
  z : b.I → K
  a : b.I → K
  d : b.I → K
  n : b.I → K
  tz : t = p + z
  za : z = a + n
  nd : n = d + z
  B : ℕ
  r : ℕ
  heavy : ℕ → Prop
  Bpos : 0 < B
  η : ℝ
  H : ℝ
  G : ℝ
  V : ℝ
  η0 : 0 < η
  H1 : 1 ≤ H
  G1 : 1 ≤ G
  V1 : 1 ≤ V
  nz : x.NZ
  tame (k : ℕ) : Tame (x^k) (H^k)
  clearZ : Clear (b.tensor z) G
  clearN : Clear (b.tensor n) G
  cheapA (k : ℕ) : k ≤ B → Approx (x^k) ((b.tensor a)^k) (2^B) (η/G^B)
  cheapD (k : ℕ) : k ≤ B → Approx (x^k) ((b.tensor d)^k) (2^B) (η/G^B)
  light (k : ℕ) : ¬heavy k → (Nat.card b.I : ℝ)^k ≤ V
  roundN (k : ℕ) : k ≤ B → heavy k → ∀ s : K, ∃ c : K,
    Small η ((s-c) • ((b.tensor n)^k).val) ∧
    ∀ j l : ℕ, j ≤ r → Whole (c • ((b.tensor d)^j * (b.tensor z)^l).val)
  roundT (k : ℕ) : k ≤ B → ∀ s : K, ∃ c : K,
    Small η ((s-c) • ((b.tensor t)^k).val) ∧
    ∀ j l : ℕ, heavy j → Whole (c • ((b.tensor p)^j * (b.tensor z)^l).val)

namespace Scheme

variable (S : Scheme P K) {k j l : ℕ}

def F := 2*(2:ℝ)^S.B

lemma Ftwo : 2 ≤ S.F :=
  le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num))

lemma F1 : 1 ≤ S.F := (by norm_num : (1:ℝ) ≤ 2).trans S.Ftwo

def noise (k : ℕ) : ℝ := S.η * S.H^k

lemma noise_low (k) : S.η ≤ S.noise k :=
  le_mul_of_one_le_right S.η0.le (one_le_pow₀ S.H1)

lemma noise_pos (k) : 0 < S.noise k := S.η0.trans_le (S.noise_low k)

abbrev pow (u : S.b.I → K) (k : ℕ) := (S.b.tensor u)^k

def Cost (k : ℕ) (y : Ten P K) (c : ℝ) : Prop :=
  Approx (S.x^k) y c (c*S.noise k)

lemma relax (h : S.Cost k y a) (e : a ≤ b) : S.Cost k y b :=
  h.mono e (mul_le_mul_of_nonneg_right e (S.noise_pos _).le)

lemma light_approx (u : S.b.I → K) (e : ¬ S.heavy k) :
    Approx (S.x^k) (S.pow u k) S.V (S.η/S.G^S.B) := by
  have := S.G1
  have := S.η0
  refine (approx_basis (S.nz.pow k) (S.pow u k)).mono ?_ (by positivity)
  rw [pow, card_pow, Nat.cast_pow]
  exact S.light k e

lemma light_cost (u : S.b.I → K) (e : ¬ S.heavy k) :
    S.Cost k (S.pow u k) S.V := by
  refine (approx_basis (S.nz.pow k) (S.pow u k)).mono ?_
    (mul_nonneg (zero_le_one.trans S.V1) (S.noise_pos k).le)
  rw [pow, card_pow, Nat.cast_pow]
  exact S.light k e

lemma mul_cost (ha : 1 ≤ a) (hb : 1 ≤ b) (hl : l ≤ S.B)
    (p : Approx (S.x^j) y a (S.η/S.G^S.B))
    (hc : Clear t (S.G^l)) (q : S.Cost l t b) :
    S.Cost (j+l) (y*t) (2*a*b) := by
  have := S.G1
  have := S.H1
  have := S.noise_pos l
  refine ((p.mul q (S.tame j) (hc.mono (pow_le_pow_right₀ S.G1 hl))
    (by positivity) (by positivity)).src (Ten.Iso.powAdd ..).symm).mono ?_ ?_
  · gcongr; linarith
  · rw [div_mul_cancel₀ _ (by positivity)]
    have h : S.η ≤ a*b*S.noise (j+l) :=
      (S.noise_low _).trans (le_mul_of_one_le_left (S.noise_pos _).le
        (one_le_mul_of_one_le_of_one_le ha hb))
    grw [h]
    apply le_of_eq
    unfold noise
    rw [pow_add]
    ring

lemma mul_cost' (hb : 1 ≤ b) (hl : l ≤ S.B)
    (p : Approx (S.x^j) y (2^S.B) (S.η/S.G^S.B))
    (hc : Clear t (S.G^l)) (q : S.Cost l t b) :
    S.Cost (j+l) (y*t) (S.F*b) :=
  S.mul_cost (one_le_pow₀ (by norm_num)) hb hl p hc q

lemma combo_iso (e : y.Iso t) (c : K)
    (h : Combo (Term x t.toBox) a r (c • t.val)) :
    Combo (Term x y.toBox) a r (c • y.val) := by
  rw [show c • y.val = (c • t.val) ∘ e from funext fun i ↦
    congrArg (c * ·) (e.val_eq i).symm]
  exact h.pull _ e.toEmb.morph

/-- Two summands, classifying the words as either cheap or killed. -/
lemma expand (hk : k ≤ S.B) (ha : 1 ≤ a) {u v w : S.b.I → K} (eq : u = v+w)
    (h : ∀ s : K, ∃ c : K, Small S.η ((s-c) • (S.pow u k).val) ∧
      ∀ j l : ℕ, j+l=k →
        S.Cost (j+l) (S.pow v j * S.pow w l) a ∨
        Whole (c • (S.pow v j * S.pow w l).val)) :
    S.Cost k (S.pow u k) (S.F*a) := by
  intro s
  obtain ⟨c,sm,h⟩ := h s
  let f (i : Bool) := S.b.tensor (cond i v w)
  let M (x : Fin k → Bool) := Ten.pi (fun i ↦ f (x i))
  let vM (x : Fin k → Bool) : (S.pow u k).I → K := (M x).val
  have e : (S.pow u k).val = ∑ x, vM x := by
    funext i
    unfold pow; rw [Ten.pow_val, Finset.sum_apply]
    let g (j : Fin k) (t : Bool) := (f t).val (i j)
    refine Eq.trans ?_ ((Fintype.prod_sum g).trans ?_)
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Fintype.sum_bool]
      exact congrFun eq _
    · exact Finset.sum_congr rfl fun x _ ↦ (finprod_eq_prod_of_fintype _).symm
  have np := S.noise_pos k
  have sum : Combo (Term (S.x^k) (S.pow u k).toBox) (2^S.B*a) (2^S.B*(a*S.noise k))
      (c • (S.pow u k).val) := by
    rw [e, Finset.smul_sum]
    refine Combo.sum_le ?_ (by positivity) (by positivity) fun x ↦ ?_
    · simp [Nat.card_eq_fintype_card]
      exact pow_le_pow_right₀ (by norm_num) hk
    let i := hist x true
    have E : i.val + (k-i.val) = k := by omega
    refine combo_iso (Ten.Iso.histBin f x i rfl) c ?_
    rcases h _ _ E with q | q
    · conv at q => arg 2; rw [E]
      exact q c
    · exact q.torus.combo.mono (by positivity) (by positivity)
  rw [sub_smul] at sm
  refine (sum.of_sub sm.torus).mono ?_ ?_
  · unfold F
    gcongr; linarith [show 0 ≤ (2:ℝ)^S.B by positivity]
  · rw [F, mul_assoc 2, mul_assoc 2, mul_assoc, two_mul]
    refine add_le_add ((S.noise_low k).trans ?_) le_rfl
    rw [← mul_assoc]
    exact le_mul_of_one_le_left np.le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) ha)

lemma boost (ha : 1 ≤ a) : 1 ≤ S.F*a :=
  one_le_mul_of_one_le_of_one_le S.F1 ha

/-- High-remainder step: n^k reduced to z^ℓ with ℓ strictly smaller. -/
lemma stepN (hk : k ≤ S.B) (ha : S.V ≤ a)
    (h : ∀ l, l+S.r < k → S.Cost l (S.pow S.z l) a) :
    S.Cost k (S.pow S.n k) (S.F^2*a) := by
  have a1 := S.V1.trans ha
  by_cases e : S.heavy k
  · rw [sq, mul_assoc]
    refine S.expand hk (S.boost a1) S.nd fun s ↦ ?_
    obtain ⟨c,se,killed⟩ := S.roundN k hk e s
    refine ⟨c,se,fun j l he ↦ ?_⟩
    by_cases hj : j ≤ S.r
    · exact .inr (killed j l hj)
    · exact .inl (S.mul_cost' a1 (by omega)
        (S.cheapD j (by omega)) (S.clearZ.pow _) (h l (by omega)))
  · exact S.relax (S.light_cost _ e)
      (ha.trans (le_mul_of_one_le_left (zero_le_one.trans a1) (one_le_pow₀ S.F1)))

lemma stepZ (hk : k ≤ S.B) (ha : S.V ≤ a)
    (h : ∀ l, l+S.r < k → S.Cost l (S.pow S.z l) a) :
    S.Cost k (S.pow S.z k) (S.F^4*a) := by
  have ha2 : 1 ≤ S.F^2*a :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ S.F1) (S.V1.trans ha)
  rw [show S.F^4*a = S.F*(S.F*(S.F^2*a)) by ring]
  refine S.expand hk (S.boost ha2) S.za fun s ↦ ⟨s, ?_, fun j l he ↦ Or.inl ?_⟩
  · rw [sub_self, zero_smul]
    exact small_zero.mono S.η0.le
  · exact S.mul_cost' ha2 (by omega) (S.cheapA j (by omega)) (S.clearN.pow _)
      (S.stepN (by omega) ha (fun m hm ↦ h m (by omega)))

lemma costZ (hk : k ≤ S.B) {R} (h : k < (S.r+1)*R) :
    S.Cost k (S.pow S.z k) (S.F^(4*R)*S.V) := by
  induction R generalizing k with
  | zero => simp at h
  | succ R ih =>
    rw [mul_add, mul_one, add_comm, pow_add, mul_assoc]
    refine S.stepZ hk (le_mul_of_one_le_left (zero_le_one.trans S.V1) (one_le_pow₀ S.F1)) ?_
    intro l e
    rw [mul_add, mul_one] at h
    exact ih (by omega) (by omega)

lemma costT (hk : k ≤ S.B) {R} (h : S.B < (S.r+1)*R) :
    S.Cost k (S.pow S.t k) (S.F^(4*R+2)*S.V^2) := by
  have ha : 1 ≤ S.F^(4*R)*S.V :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ S.F1) S.V1
  have hv := S.V1
  rw [pow_add, show S.F^(4*R)*S.F^2*S.V^2 = S.F*(S.F*S.V*(S.F^(4*R)*S.V)) by ring]
  refine S.expand hk (one_le_mul_of_one_le_of_one_le (S.boost hv) ha) S.tz fun s ↦ ?_
  obtain ⟨c,se,killed⟩ := S.roundT k hk s
  refine ⟨c,se,fun j l he ↦ ?_⟩
  by_cases e : S.heavy j
  · exact .inr (killed j l e)
  · exact .inl (S.relax
      (S.mul_cost hv ha (by omega) (S.light_approx _ e) (S.clearZ.pow _)
        (S.costZ (by omega) (by omega)))
      (by gcongr; exact S.Ftwo))

end Scheme
end Rec
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift
