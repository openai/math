module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Bill

@[expose] public section
noncomputable section

/-!
A wave: family of requests along which there is room to push out
both endpoints at once. Bill is integrable on such families.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet

open Real MeasureTheory

/-- For δ≥0 a nested pair, with definite room in units of a parameter displacement.
`L` accounts for how narrow the family is. -/
structure Room (I J : Band) (L δ : ℝ) : Prop where
  left : δ ≤ (I.a - J.a) * exp L
  right : δ ≤ (J.b - I.b) * exp L
  left_le : I.a ≤ J.a + δ
  right_le : J.b ≤ I.b + δ

lemma Room.sub {I J L δ} (h : Room I J L δ) (hd : 0 ≤ δ) : I.sub J :=
  ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_left (hd.trans h.left) (exp_pos _)),
   sub_nonneg.mp (nonneg_of_mul_nonneg_left (hd.trans h.right) (exp_pos _))⟩

/-- Parameter in [0,3]; off this interval doesn't matter. -/
structure Wave where
  e : Axis
  a : ℝ
  pos : 0 < a
  L : ℝ
  one : 1 ≤ L
  I : ℝ → Band
  mild (x) : Mild (I x)
  next {x δ} : 0 ≤ x → 0 ≤ δ → x + δ ≤ 3 → Room (I x) (I (x+δ)) L δ

lemma mass_mono {I J : Band} (h : I.sub J) : I.mass ≤ J.mass :=
  sub_le_sub (one_div_le_one_div_of_le J.pos h.1) (one_div_le_one_div_of_le I.pos_b h.2)

lemma len_mono {I J : Band} (h : I.sub J) : I.len ≤ J.len :=
  log_le_log (div_pos I.pos_b I.pos) (div_le_div₀ J.pos_b.le h.2 J.pos h.1)

namespace Wave

variable (w : Wave)

def size (m : ℕ) := m * w.a

def band (m) (x) := stretch (w.size m) (w.I x)

def req (m n : ℕ) (x : ℝ) : Request :=
  ⟨.full w.e, ⟨w.band m x,m⟩,n⟩

variable {m n : ℕ}

lemma size_pos (hm : 0 < m) : 0 < w.size m :=
  mul_pos (Nat.cast_pos.mpr hm) w.pos

lemma band_a (hm : 0 < m) (x) : (w.band m x).a = m*w.a*(w.I x).a :=
  stretch_a (w.size_pos hm) _

lemma band_b (hm : 0 < m) (x) : (w.band m x).b = m*w.a*(w.I x).b :=
  stretch_b (w.size_pos hm) _

lemma two (hm : 0 < m) (x) : (w.band m x).b ≤ 2 * (w.band m x).a :=
  (w.mild x).stretch_two (w.size_pos hm)

lemma share (m n x) : (w.req m n x).sector.share = 1 :=
  Sector.share_full _

lemma len (hm : 0 < m) (n x) :
    (w.req m n x).stamp.len = m * (w.I x).len := by
  simp [req,Stamp.len,band,stretch_len (w.size_pos hm)]

lemma mass (hm : 0 < m) (n x) :
    w.a * (w.req m n x).stamp.mass = (w.I x).mass := by
  change _ * (_ * (w.band _ _).mass) = _
  rw [mul_left_comm, ← mul_assoc,band,stretch_mass (w.size_pos hm)]
  exact mul_div_cancel₀ _ (w.size_pos hm).ne'

lemma regular (hm : 0 < m) (hn : 0 < n) {p : ℕ}
    (hp : p.Prime) (hd : p^m ∣ n) (x) :
    (w.req m n x).Regular :=
  ⟨hn,p,hp,hd,(w.two hm x).trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast hp.two_le) (w.band m x).pos.le)⟩

lemma band_mono (hm : 0 < m) {x y} (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 3) :
    (w.band m x).sub (w.band m y) := by
  have d := sub_nonneg.mpr h
  have z := (w.next hx d (by linarith)).sub d
  rwa [band,band,stretch_sub (w.size_pos hm),← add_sub_cancel x y]

variable (S : Surface)

def floor (x) := (w.I x).mass / S.d

lemma floor_pos (x) : 0 < w.floor S x := div_pos (w.I x).mass_pos S.pos

lemma floor_le (x) : w.floor S x ≤ 4 :=
  (div_le_self (w.I x).mass_pos.le S.one_le_d).trans (w.mild x).mass_le

lemma floor_req (hm : 0 < m) (n x) : S.floor (w.req m n x) w.a = w.floor S x := by
  rw [Surface.floor,← mul_div_assoc,w.mass hm,floor]

lemma ideal (hm : 0 < m) (n x) :
    (w.req m n x).U S.d = S.d * log n - m * (w.I x).len := by
  rw [Request.U,share,one_mul,w.len hm]; rfl

lemma diff {x y δ} (h : Room (w.I x) (w.I y) w.L δ) (hd : 0 ≤ δ) :
    w.floor S x ≤ w.floor S y ∧ w.floor S y ≤ w.floor S x + 24 * δ ∧
    (w.I y).len ≤ (w.I x).len + 8 * δ := by
  obtain ⟨m,l⟩ := (w.mild x).widen (w.mild y) hd h.left_le h.right_le
  refine ⟨div_le_div_of_nonneg_right (mass_mono (h.sub hd)) S.pos.le, ?_, l⟩
  apply (div_le_div_of_nonneg_right m S.pos.le).trans
  rw [add_div]
  exact add_le_add le_rfl (div_le_self (by positivity) S.one_le_d)

/-- Band geometry for raising from multiplicity `s` to `m`, with spool
multiplicity factor r. Overshoot allowed subject to room. -/
lemma spool {x y δ r N : ℝ} (h : Room (w.I x) (w.I y) w.L δ)
    {s : ℕ} (hs : 0 < s) (hm : 0 < m)
    {ε : ℝ} (he : 0 ≤ ε) (hn : 0 < N)
    (room : (ε + 1/N)*3 < δ / exp w.L)
    (low : m ≤ r*s) (high : r*s ≤ (1+ε)*m) :
    r * (w.band s y).a < (1-1/N)*(w.band m x).a ∧
    (1+1/N)*(w.band m x).b < r * (w.band s y).b := by
  have l := room.trans_le ((div_le_iff₀ (exp_pos _)).mpr h.left)
  have b := room.trans_le ((div_le_iff₀ (exp_pos _)).mpr h.right)
  have la (z) := (w.I z).lt.le.trans (w.mild z).upper
  have q := (one_div_pos.mpr hn).le
  have left : (1+ε)*(w.I y).a < (1-1/N)*(w.I x).a := by
    linarith only [l,mul_le_mul_of_nonneg_left (la y) he,
      mul_le_mul_of_nonneg_left (la x) q]
  have right : (1+1/N)*(w.I x).b < (w.I y).b := by
    linarith only [b,mul_le_mul_of_nonneg_left (w.mild x).upper q,he]
  rw [band_a w hs,band_a w hm,band_b w hs,band_b w hm]
  have a := w.pos
  have p := (w.I y).pos
  have q := (w.I y).pos_b
  constructor
  · linear_combination (m*w.a) * left + (w.a*(w.I y).a) * high
  · linear_combination (m*w.a) * right + (w.a*(w.I y).b) * low

/-- Half-space wave bill. -/
def B (m n : ℕ) (s x : ℝ) := S.bill (w.req m n x) w.a s

lemma nonneg {s} (hs : 0 ≤ s) (m) (hn : 0 < n) (x) : 0 ≤ w.B S m n s x :=
  S.bill_nonneg w.pos.le hs hn

lemma upper {s} (hs : 0 ≤ s) (m) (hn : 0 < n) (x) :
    w.B S m n s x ≤ s * (S.d * log n) := by
  apply (S.bill_upper w.pos.le hs hn).trans_eq
  rw [share,one_mul]; rfl

open Surface

lemma integral {s} (hs : 0 ≤ s) (hm : 0 < m) (hn : 0 < n) :
    IntervalIntegrable (w.B S m n s) volume 0 3 := by
  let r := w.req m n
  have h {x y} (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 3) :
      (r x).stamp.Sub (r y).stamp ∧
      (r x).stamp.mass ≤ (r y).stamp.mass ∧
      (r x).stamp.len ≤ (r y).stamp.len :=
    let sub := w.band_mono hm hx h hy
    ⟨⟨sub,le_rfl⟩, mul_le_mul_of_nonneg_left (mass_mono sub) (Nat.cast_nonneg _),
      mul_le_mul_of_nonneg_left (len_mono sub) (Nat.cast_nonneg _)⟩
  have i : MonotoneOn (fun x => w.B S m n s x + base (r x) w.a s) (Set.uIcc 0 3) := by
    rw [Set.uIcc_of_le (by norm_num)]
    intro x hx y hy k
    obtain ⟨a,b,c⟩ := h hx.1 k hy.2
    exact S.baseline w.pos.le hs (r := r y) hn a b c
  have j : MonotoneOn (fun x => base (r x) w.a s) (Set.uIcc 0 3) := by
    rw [Set.uIcc_of_le (by norm_num)]
    intro x hx y hy k
    obtain ⟨-,b,c⟩ := h hx.1 k hy.2
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b w.pos.le)
        (log_nonneg (by exact_mod_cast hn)))
      (mul_le_mul_of_nonneg_left c hs)) (r x).sector.share_nonneg
  simpa only [add_sub_cancel_right] using
    (i.intervalIntegrable (μ := volume)).sub j.intervalIntegrable

end Wave

open intervalIntegral

lemma integral_shift_le {f g : ℝ → ℝ} {l u : ℝ} (hl : 0 ≤ l)
    (hf : IntervalIntegrable f volume 0 l)
    (hg : IntervalIntegrable g volume 0 u) (nn : ∀ x, 0 ≤ g x)
    {δ a E : ℝ} (hd : 0 ≤ δ) (sub : l+δ ≤ u) (ha : 0 ≤ a)
    (h : ∀ x, 0 ≤ x → x ≤ l → f x ≤ a * g (x+δ) + E) :
    (∫ x in (0:ℝ)..l, f x) ≤ a * (∫ x in (0:ℝ)..u, g x) + l * E := by
  have hi : IntervalIntegrable (fun x => g (x+δ)) volume 0 l :=
    (hg.comp_add_right δ).mono_set (by
      rw [Set.uIcc_of_le hl,Set.uIcc_of_le (by linarith)]
      exact Set.Icc_subset_Icc (by linarith) (by linarith))
  apply (integral_mono_on hl hf ((hi.const_mul a).add intervalIntegrable_const)
    (fun x hx => h x hx.1 hx.2)).trans
  rw [integral_add (hi.const_mul a) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,integral_comp_add_right,intervalIntegral.integral_const,sub_zero,smul_eq_mul,zero_add]
  exact add_le_add (mul_le_mul_of_nonneg_left (integral_mono_interval hd
    (by linarith) sub (Filter.Eventually.of_forall nn) hg) ha) le_rfl

/-- Affine waves. -/
lemma Wave.affine (e : Axis) {a L : ℝ} (ha : 0 < a) (hL : 1 ≤ L)
    (l r s : ℝ) (slow : s ≤ 1) (fast : 1 ≤ s * exp L) (gap : l < r)
    (lower : 0.3 ≤ l-3*s) (upper : r+3*s ≤ 3)
    (ratio : r+3*s ≤ 1.95*(l-3*s)) :
    ∃ w : Wave, w.e = e ∧ w.a = a ∧ w.L = L ∧
      ∀ x ∈ Set.Icc 0 3, (w.I x).a = l-x*s ∧ (w.I x).b = r+x*s := by
  have pos : 0 ≤ s := nonneg_of_mul_nonneg_left ((by norm_num : (0:ℝ) ≤ 1).trans fast) (exp_pos _)
  let t (x : ℝ) := min 3 (max 0 x) * s
  have lo x : 0 ≤ t x := by unfold t; positivity
  have hi x : t x ≤ 3*s := mul_le_mul_of_nonneg_right (min_le_left ..) pos
  have eq x (hx : x ∈ Set.Icc 0 3) : t x = x*s := by simp [t,hx.1,hx.2]
  let I x : Band := ⟨l-t x,r+t x,by linarith [hi x],by linarith [lo x]⟩
  refine ⟨⟨e,a,ha,L,hL,I,?_,?_⟩,rfl,rfl,rfl,?_⟩
  · intro x
    constructor <;> dsimp only [I] <;> linarith [hi x]
  · intro x δ hx hd hy
    have tx := eq x ⟨hx,(le_add_of_nonneg_right hd).trans hy⟩
    have ty := eq _ ⟨add_nonneg hx hd,hy⟩
    constructor <;> simp only [I,tx,ty] <;>
      linarith only [mul_le_mul_of_nonneg_left fast hd,mul_le_mul_of_nonneg_left slow hd]
  · intro x hx
    simp [I,eq x hx]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet
