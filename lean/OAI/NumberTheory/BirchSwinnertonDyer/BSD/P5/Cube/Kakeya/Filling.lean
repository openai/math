module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Cube.Kakeya.Binary

/-!
Filling signed gaps by iteration.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Cube.Kakeya

open Set MeasureTheory
open scoped ENNReal

open Fan

def safe (k : ℕ) (D W : ℝ) (l : Line) : Prop :=
  ∀ z ∈ whole.set,
    (k:ℝ)*(32*D*W) ≤ l z ∧ l z ≤ 1 - (k:ℝ)*(32*D*W)

def room (W : ℝ) (I : Window) (l u : Line) : Prop :=
  ∀ z ∈ I.span, l z ≤ u z ∧ u z - l z ≤ W

variable {D W δ : ℝ} {N k : ℕ} {I L M R X J Y : Window} {l u : Line}

lemma room.area_nn (h : room W I l u) : 0 ≤ area I l u :=
  mul_nonneg I.len_nn (sub_nonneg.mpr (h _ I.center_mem).1)

private lemma room.height (h : room W I l u) {z} (hz : z ∈ I.set) :
    u z - l z ≤ 2 * (u I.center - l I.center) := by
  have he : 2 * I.center - z ∈ I.span := by
    constructor <;> unfold Window.center <;> linarith only [hz.1,hz.2]
  have hp (p : Line) : p z + p (2*I.center-z) = 2*p I.center := by
    rw [line_explicit p z, line_explicit p (2*I.center-z), line_explicit p I.center]
    ring
  linarith only [hp u, hp l, (h _ he).1]

private lemma safe_drift {x m : ℝ}
    (hx : ((k+1:ℕ):ℝ)*(32*D*W) ≤ x ∧ x ≤ 1 - ((k+1:ℕ):ℝ)*(32*D*W))
    (hm : x-32*D*W ≤ m ∧ m ≤ x+32*D*W) :
    (k:ℝ)*(32*D*W) ≤ m ∧ m ≤ 1 - (k:ℝ)*(32*D*W) := by
  rw [Nat.cast_add,Nat.cast_one] at hx
  constructor <;> linarith

private lemma safe.mono (hs : safe (k+1) D W l) (hw : 0 ≤ 32*D*W) :
    safe k D W l :=
  fun z hz => safe_drift (hs z hz)
    ⟨sub_le_self _ hw,le_add_of_nonneg_right hw⟩

/-- Shear and scale the binary family, and charge δ times filled area for leaks. -/
private lemma place (hD : 1 ≤ D) (hW : 0 ≤ W) (hδ : 0 < δ)
    (hN : 2^40 * D^2 ≤ δ * N) (s : Thirds I L M R X J Y)
    (hl : 1 ≤ I.len * D)
    (hs : safe (k+1) D W l)
    (g : room W I l u) :
    ∃ (h : ℝ) (p : ℕ → Line),
      (size N:ℝ) * I.len * h = area I l u * σ ∧
      Spray J (size N) p h (δ * (area I l u * σ / 3)) ∧ h ≤ W ∧
      (∀ i, safe k D W (p i) ∧ safe k D W (p i + constant h)) ∧
      (∀ z ∈ M.span, (∀ i, l z ≤ p i z ∧ p i z + h ≤ u z) ∧
        (∀ i j, i < j → j < size N → p i z + h ≤ p j z)) := by
  have d : 0 < D := by linarith
  have pos : 0 < I.len := pos_of_mul_pos_left (one_pos.trans_le hl) d.le
  have N0 : 0 < N := by
    exact_mod_cast pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hN) hδ.le
  have mpos : 0 < M.len := by rw [s.m]; positivity
  let v : Line := M.len⁻¹ • (AffineMap.id ℝ ℝ - constant M.a)
  have ve (z : ℝ) : v z = (z-M.a)/M.len := by simp [v]; ring
  have box (z) (hz : z ∈ whole.set) : |v z| ≤ 3*D := by
    have : 0 < z ∧ z ≤ 1 := hz
    rw [ve,abs_div, abs_of_pos mpos, div_le_iff₀ mpos, s.m, abs_le]
    constructor <;> linarith only [this,M.left,M.order,M.right,hl]
  let H := u I.center - l I.center
  have Hnn : 0 ≤ H := sub_nonneg.mpr (g _ I.center_mem).1
  have HW : H ≤ W := (g _ I.center_mem).2
  let p (i : ℕ) := l + H • (floor N i).comp v
  have pe (i z) : p i z = l z + H * floor N i (v z) := rfl
  let h := H * thickness N
  have hnn : 0 ≤ h := mul_nonneg Hnn (thickness_pos N).le
  have lb : 1 ≤ 3*D := by linarith
  have bounds (z) (hz : z ∈ whole.set) (i) :
      (k:ℝ)*(32*D*W) ≤ p i z ∧ p i z + h ≤ 1 - (k:ℝ)*(32*D*W) := by
    obtain ⟨bl,bh⟩ := width N0 lb (box _ hz) i
    have := hs z hz
    push_cast at this
    rw [pe]
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_left bl Hnn, this.1, d, HW, hW]
    · unfold h
      nlinarith only [mul_le_mul_of_nonneg_left bh Hnn, this.2, d, HW, hW]
  have nk : 0 ≤ (k:ℝ) * (32*D*W) := by positivity
  have fee : H * (5*(3*D)/N) ≤ δ * (area I l u * σ / 3) := by
    rw [show δ * (area I l u * σ / 3) = H * (δ * I.len * σ / 3) by unfold area H; ring]
    apply mul_le_mul_of_nonneg_left _ Hnn
    rw [div_le_iff₀ (by positivity : (0:ℝ) < N), σ]
    linarith only [mul_le_mul_of_nonneg_left hN pos.le, mul_le_mul_of_nonneg_right hl d.le, d]
  have szt : (1:ℝ) ≤ size N := by exact_mod_cast size_pos N
  refine ⟨h,p,?_, ⟨hnn, ?_, ?_, ?_⟩,?_,?_,?_⟩
  · unfold area h H thickness
    have : (0:ℝ) < size N := by linarith
    field
  · intro z hz i _
    constructor <;> linarith only [bounds z hz i,nk]
  · exact le_trans (by positivity) fee
  · intro z hz hout r A hA
    have out : v z ≤ -1/32 ∨ 33/32 ≤ v z := by
      rw [ve]; exact s.outside mpos hout
    have t := leak N0 lb (box _ hz) out (r+A*l z) (A*H) (by positivity)
    apply le_trans _ (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left fee hA))
    rw [←mul_assoc]
    convert t using 1
    congr 1
    refine iUnion₂_congr fun i _ => ?_
    rw [pe]
    unfold h
    congr 1 <;> ring
  · have : thickness N ≤ σ := div_le_self σ_pos.le szt
    exact (mul_le_of_le_one_right Hnn (this.trans (by unfold σ; norm_num))).trans HW
  · intro i
    constructor
    · intro z hz
      constructor <;> linarith only [bounds z hz i,hnn]
    · intro z hz
      change _ ≤ p i z + h ∧ _
      simp
      constructor <;> linarith only [bounds z hz i,hnn]
  · intro z hz
    have hv : v z ∈ Icc (0:ℝ) 1 := by
      rw [ve]
      exact ⟨div_nonneg (sub_nonneg.mpr hz.1) mpos.le,
        (div_le_one mpos).mpr (sub_le_sub_right hz.2 _)⟩
    obtain ⟨cap,ord⟩ := pack N0 hv
    have floor_fit : 2/3*H ≤ u z - l z :=
      s.middle_height (p := u-l) (fun x hx => sub_nonneg.mpr (g x hx).1) hz
    constructor
    · intro i
      rw [pe]
      unfold h
      refine ⟨le_add_of_nonneg_right (mul_nonneg Hnn (cap i).1),?_⟩
      linarith only [mul_le_mul_of_nonneg_left (cap i).2 Hnn,floor_fit,Hnn]
    · intro i j hi hj
      rw [pe,pe]
      unfold h
      linarith only [mul_le_mul_of_nonneg_left (ord i j hi hj) Hnn]

def contraction : ℝ := 1 - σ/4

lemma contraction_pos : 0 < contraction := by unfold contraction σ; norm_num
lemma contraction_lt : contraction < 1 := by unfold contraction σ; norm_num

def cost (N k : ℕ) := (10 * (size N:ℝ))^k
def rate (δ : ℝ) (k : ℕ) := 2*δ + 2*contraction^k

lemma cost_lb (N k : ℕ) : 1 ≤ cost N k :=
  one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by norm_num)
    (by exact_mod_cast size_pos N))

private lemma rolls {m : ℕ} {c : ℝ} {p : ℕ → Line} {h : ℝ}
    (s : Thirds I L M R X J Y)
    (hm : 0 < m) (hc : 1 ≤ c) (hd : 0 < δ) (ag : 0 ≤ area I l u)
    (balance : (m:ℝ)*I.len*h = area I l u*σ)
    (fan : Spray J m p h (δ * (area I l u * σ / 3)))
    (left : Paid c (rate δ k) (area L l u) (gap L l u))
    (right : Paid c (rate δ k) (area R l u) (gap R l u))
    (mid : Paid (m*c+c) (rate δ k) (area M l u - m*M.len*h)
      (gap M l u - bundle M m p h))
    (x : Paid (m*c) (rate δ k) (m*X.len*h) (bundle X m p h))
    (y : Paid (m*c) (rate δ k) (m*Y.len*h) (bundle Y m p h)) :
    Paid (10*m*c) (rate δ (k+1)) (area I l u) (gap I l u) := by
  have child := ((((left.add right).add mid).add x.neg).add y.neg)
  have middle : area M l u = area I l u / 3 := by
    unfold area
    rw [s.m,s.centers.2]
    ring
  have spent : area L l u + area R l u + (area M l u - m*M.len*h) +
      m*X.len*h + m*Y.len*h = area I l u * (1 - 5*σ/16) := by
    rw [s.outer_area,middle,s.m,s.x,s.y]
    linear_combination (-5/16)*balance
  rw [spent] at child
  apply (child.patch.add (.place fan)).transfer
  · rw [← bundle, ← s.collar.bundle_add, ← s.outer.gap_add]
    abel
  · have : (1:ℝ) ≤ m := by exact_mod_cast hm
    nlinarith only [this,hc]
  · rw [s.j]
    linarith only [balance, mul_nonneg ag σ_pos.le]
  · have hg : 0 ≤ area I l u * σ := mul_nonneg ag σ_pos.le
    have h1 := mul_nonneg hg hd.le
    have h2 := mul_nonneg hg (pow_nonneg contraction_pos.le k)
    rw [rate,rate,pow_succ]
    unfold contraction at *
    linarith only [h1,h2]

theorem fill (hd : 0 < δ) (hD : 1 ≤ D)
    (hN : 2^40 * D^2 ≤ δ * N) (hW : 0 ≤ W)
    (hl : (128:ℝ)^k ≤ I.len * D)
    (hs : safe k D W l) (g : room W I l u) :
    Paid (cost N k) (rate δ k) (area I l u) (gap I l u) := by
  induction k generalizing I l u with
  | zero =>
    have hm := sub_nonneg.mpr (g _ I.center_mem).1
    apply (Patch.drop I l u (2*(u I.center - l I.center)) (by positivity)
      (fun z hz => ⟨(g z (I.sub_span hz)).1, g.height hz⟩)).mono
    · simp [cost]
    · exact mul_nonneg (by norm_num) g.area_nn
    · have := mul_nonneg g.area_nn hd.le
      rw [rate,pow_zero]
      unfold area at *
      linarith only [this]
  | succ k ih =>
    obtain ⟨L,M,R,X,J,Y,s⟩ := Thirds.exists_thirds I
    obtain ⟨h,p,balance,fan,hw,conf,pack⟩ := place hD hW hd hN s
      ((one_le_pow₀ (by norm_num)).trans hl) hs g
    have d : 0 ≤ D := by linarith
    have hs' : safe k D W l := hs.mono (by positivity)
    have len (A : Window) (hal : I.len/96 ≤ A.len) : (128:ℝ)^k ≤ A.len * D := by
      rw [pow_succ] at hl
      exact le_trans (by linarith only [hl, pow_nonneg (by norm_num : (0:ℝ) ≤ 128) k])
        (mul_le_mul_of_nonneg_right hal d)
    have collar (A : Window) (hal : I.len/96 ≤ A.len) :
        Paid (size N * cost N k) (rate δ k) (size N*A.len*h) (bundle A (size N) p h) := by
      refine Paid.bundle fun i _ => ih (len _ hal) (conf i).1 (fun z _ => ?_)
      simp
      exact ⟨fan.height,hw⟩
    have csafe (i) : safe k D W (bar l p h i) := by
      cases i with
      | zero => exact hs'
      | succ i => exact (conf i).2
    have bot (i z) (hz : z ∈ M.span) :
        l z ≤ bar l p h i z ∧ bar l p h i z ≤ u z := by
      cases i with
      | zero => exact ⟨le_rfl,(g _ (s.inside.2.1 hz)).1⟩
      | succ i =>
        obtain ⟨lo,hi⟩ := (pack z hz).1 i
        exact ⟨lo.trans (le_add_of_nonneg_right fan.height),hi⟩
    rw [cost,pow_succ',←cost]
    have hm := len M (by linarith only [s.m,I.len_nn])
    refine rolls s (size_pos _) ?_ hd g.area_nn balance fan
      (ih (len L (by linarith only [s.l,I.len_nn])) hs' (fun z hz => g z (s.inside.1 hz)))
      (ih (len R (by linarith only [s.r,I.len_nn])) hs' (fun z hz => g z (s.inside.2.2 hz)))
      ?_ (collar X s.x.ge) (collar Y s.y.ge)
    · exact cost_lb ..
    · refine paid_middle (fun i hi => ih hm (csafe i) ?_) (ih hm (csafe _) ?_)
      · intro z hz
        obtain ⟨lo,up⟩ := (pack z hz).1 i
        constructor
        · cases i with
          | zero => exact lo
          | succ i => exact (pack z hz).2 _ _ (by omega) hi
        · linarith only [(bot i z hz).1,up,fan.height,
            (g z (s.inside.2.1 hz)).2]
      · intro z hz
        obtain ⟨lo,up⟩ := bot (size N) z hz
        exact ⟨up,by linarith only [lo,(g z (s.inside.2.1 hz)).2]⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Cube.Kakeya
