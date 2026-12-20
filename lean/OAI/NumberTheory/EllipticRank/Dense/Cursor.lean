module
public import OAI.NumberTheory.EllipticRank.Dense.Marquee

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX Obj Dense
set_option synthInstance.maxSize 4096

namespace Params
variable (z : Params) {x y : ℝˢ}

/-- Approximate dyadic height x. -/
@[internal] def cursor (x : ℝˢ) : ℕˢ := ★[n := z.n](2 ^ ⌊x*n/Real.log 2⌋₊)

lemma cursor_pos (x) : 0 < z.cursor x := by standardize; positivity

lemma cursor_one : z.cursor 1 = base z.n := by standardize; simp

lemma cursor_error {x} (hx : 0 ≤ x) :
    x - 1/z.n ≤ z.logSize (z.cursor x) ∧ z.logSize (z.cursor x) ≤ x := by
  have n : 0 < (z.n:ℝˢ) := by trop
  standardize with hx n
  push_cast
  have p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.log_pow,le_div_iff₀ n,div_le_iff₀ n,sub_mul,div_mul_cancel₀ _ n.ne']
  refine ⟨?_,(le_div_iff₀ p).mp (Nat.floor_le (by positivity))⟩
  have h : ∀ a : ℝ, a < (⌊a/Real.log 2⌋₊ + 1 : ℝ)*Real.log 2 :=
    fun a => (div_lt_iff₀ p).mp (Nat.lt_floor_add_one _)
  have g : ∀ a : ℝ, a-1 ≤ (⌊a/Real.log 2⌋₊:ℝ)*Real.log 2 := by
    intro a
    linarith [h a,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  exact g _

lemma cursor_size (hx : 0 ≤ x) : z.logSize (z.cursor x) =ₐ[z.sharp.v] x := by
  trop [z.cursor_error hx]

lemma base_pos : 0 < base z.n := by rw [← cursor_one]; exact z.cursor_pos _

lemma base_size : z.logSize (base z.n) =ₐ[z.sharp.v] 1 := by
  rw [← cursor_one]; exact z.cursor_size zero_le_one

lemma base_pow_le (i : ℕˢ) : z.logSize (base z.n ^ i) ≤ i := by
  have a : z.logSize (base z.n) ≤ 1 := by rw [← cursor_one]; exact (z.cursor_error zero_le_one).2
  have e : z.logSize (base z.n ^ i) = i * z.logSize (base z.n) := by
    standardize; rw [Nat.cast_pow,Real.log_pow]; ring
  rw [e]
  exact mul_le_of_le_one_right (by trop) a

/-- Exact multiplicative complement to `cursor x`. -/
lemma heel (hx : 0 ≤ x) (hy : x ≤ 1) :
    ∃ a, a * z.cursor x = base z.n ∧ z.logSize a =ₐ[z.sharp.v] 1-x := by
  obtain ⟨a,e⟩ : ∃ a, a * z.cursor x = base z.n := by
    rw [← z.cursor_one]
    standardize with hy
    obtain ⟨a,e⟩ := pow_dvd_pow (2:ℕ) (Nat.floor_mono
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hy (Nat.cast_nonneg _))
        (Real.log_nonneg (by norm_num : (1:ℝ)≤2))))
    exact ⟨a,(mul_comm ..).trans e.symm⟩
  refine ⟨a,e,?_⟩

  have h : z.logSize a + z.logSize (z.cursor x) = z.logSize (base z.n) := by
    have p := z.base_pos
    rw [← e] at p ⊢
    standardize with p
    have aa := Nat.pos_of_mul_pos_left p; have bb := Nat.pos_of_mul_pos_right p
    rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity),add_div]
  trop [z.base_size,z.cursor_size hx]

lemma pass_nat {x y} (hx : z.Width x) (hy : z.Width y) {i}
    (h : x + z.logSize i ≤ₐ[z.sharp.v] y) : z.Pass x y (z.natMat i) :=
  ⟨hx,hy,z.ok_natMat _,by trop⟩

lemma pass_cursor {x y w} (hx : 0 ≤ x) (hy : z.Width y) (hw : z.Width w)
    (h : x + y ≤ₐ[z.sharp.v] w) : z.Pass y w (z.natMat (z.cursor x)) :=
  z.pass_nat hy hw (by trop [z.cursor_size hx])

lemma logSize_small {a} (ha : z.G.Mod (a:ℕˢ)) : z.logSize a =ₐ[z.sharp.v] 0 := by
  have : 0 ≤ hlog (a:ℝˢ) ∧ hlog (a:ℝˢ) ≤ a := by
    standardize
    cases a with
    | zero => simp
    | succ _ =>
      constructor
      · exact Real.log_nonneg (by simp)
      · exact Real.log_le_self (by positivity)
  trop [z.sharp_ge]

end Params

namespace Plates
variable {plain : Bool} (z : Plates plain)

/-- Default section concatenation. -/
def linkUp (x y w : ℝˢ) : z.V x ×ₕ z.V y ⟶ₕ z.V w :=
  (z.vx x w 1).copair (z.vx y w (z.natMat (z.cursor x)))

@[legal] lemma legal_linkUp : Legal z.linkUp := by unfold linkUp; legal

lemma bij_linkUp [SectionPage z] {x y w} (hx : z.Width x) (hy : z.Width y) (hw : z.Width w)
    (e : x+y =ₐ[z.sharp.v] w) : (z.linkUp x y w).Bijective :=
  z.vx_radix hx hy hw (z.cursor_pos _) e (z.cursor_size hx.1)

end Plates

namespace Marquee
variable {z : Plates true} (m : Marquee z) {s : Obs z.G} {x y : ℝˢ}

variable [SectionPage z]

lemma enter_vx {A} (h : z.Pass x y A) (a : (z.V x).El s) :
    m.enter _ (z.vx x y A a) = m.paddle.act (z.table A) (m.enter _ a) := by
  rw [← El.raw_inj, raw_enter,raw_act,raw_enter,m.table,(z.vx_desc h).choose_spec,El.raw_hom]

lemma enter_nat {i} (h : z.Pass x y (z.natMat i)) (a : (z.V x).El s) :
    m.enter _ (z.vx x y (z.natMat i) a) = m.wheel i (m.enter _ a) := by
  rw [m.enter_vx h,z.table_natMat]; rfl

lemma enter_inc (h : z.Pass x y 1) (a : (z.V x).El s) :
    m.enter _ (z.vx x y 1 a) = m.enter _ a := by
  rw [m.enter_vx h,z.table_one,m.paddle.one]; simp

include m in
/-- Flatness of sections: squared scalar invertible by the radix law. -/
lemma flat (hx : z.Width x) : Flat (z.V x) where
  inj {a} ha := by
    rw [Hom.injective_iff]
    intro b hb
    change a • b = 0 at hb
    obtain ⟨c,cp,ce⟩ : ∃ c : ℕˢ, 0 < c ∧ (c:ℤˢ) = ((a*a:z.G.Integer):ℤˢ) := by
      have p : 0 < ((a*a:z.G.Integer):ℤˢ) := mul_self_pos.mpr
        (fun e => ha (Subtype.ext e))
      standardize with p
      refine ⟨_,?_, Int.toNat_of_nonneg p.le⟩; omega
    have cm : z.G.Mod c := by
      have t := Scale.Integer.mod (a*a)
      rw [← ce] at t
      simpa using t
    have cs := z.logSize_small cm
    have e : z.vx x x (z.natMat c) b = 0 := by
      apply m.enter_inj
      rw [m.enter_nat (z.pass_nat hx hx (by trop)), ← wheel_nat,ce,m.paddle.wheel.small,
        ← smul_el,← Dense.map_smul,mul_smul,hb,smul_zero]
    have j := (z.vx_radix (x := 0) (by trop) hx hx cp (by trop) cs).1
    have h0 : El.pair (X := z.V 0) 0 b = 0 := j (by simp [e])
    simpa using congrArg El.snd h0

instance : Flat m.hub where
  inj {a} ha := by
    rw [Hom.injective_iff]
    intro x hx
    obtain ⟨x,rfl⟩ := m.digits_fill.2 x
    have := m.flat (x:=1) (by trop)

    have x0 : x = 0 := Flat.smul_inj ha (m.digits_inj (by simpa [← smul_el] using hx))
    rw [x0]; simp

end Marquee
end OAI.NumberTheory.RankCircuits.Square
