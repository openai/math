module

public import OAI.ArithmeticGeometry.Langlands.Pack.Height

/-!
# Scaled lattice number boxes

We construct a valid number box in the sense of `../Box.lean`, with
bounded slack, using the integral lattice and determinant separation.
-/

@[expose] public section
noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Pack.NF

open Real Finset
open scoped Pointwise

variable {K E : Type} [NontriviallyNormedField K] [Field E] [NumberField E]
  {f : E →+* K} {C L : ℝ}

def err (E : Type) [Field E] [NumberField E] (C : ℝ) : ℝ :=
  rank E * (4*C+100)

/-- A choice of scale u for the box. -/
structure Frame (f : E →+* K) (C L : ℝ) where
  over : Overhead f C
  u : K
  ne : u ≠ 0
  up : ‖u‖ * (exp C * bump K (exp L)) ≤ 1
  lo : 1 ≤ ‖u‖ * (exp (2*C) * bump K (exp L))

theorem frame (h : Overhead f C) (L : ℝ) : Nonempty (Frame f C L) := by
  have hb := bump_pos K (exp_pos L)
  have hp : 0 < exp C * bump K (exp L) := by positivity
  obtain ⟨u,up,lo⟩ := h.shell (1 / _) (one_div_pos.mpr hp)
  refine ⟨h,u,?_,(le_div_iff₀ hp).mp up,?_⟩
  · intro H
    rw [H, norm_zero, zero_mul] at lo
    exact (one_div_pos.mpr hp).not_ge lo
  · rw [two_mul, exp_add]
    exact ((div_le_iff₀ hp).mp lo).trans_eq (by ring)

def Overhead.frame (h : Overhead f C) (L : ℝ) : Frame f C L := (NF.frame h L).some

namespace Frame

variable (b : Frame f C L)

theorem tiny : bump K (exp L) * ‖b.u‖ ≤ 1 := by
  rw [mul_comm]
  apply le_trans _ b.up
  gcongr
  exact le_mul_of_one_le_left (bump_pos K (exp_pos _)).le
    (one_le_exp (zero_le_one.trans b.over.one))

theorem norm_le (h : 0 ≤ L) : ‖b.u‖ ≤ 1 :=
  le_trans (le_mul_of_one_le_left (norm_nonneg _) (bump_bounds K (one_le_exp h)).1) b.tiny

def lift : E →+ K where
  toFun x := b.u * f x
  map_zero' := by simp
  map_add' := by simp [mul_add]

theorem lift_eq (x : E) : b.lift x = b.u * f x := rfl

theorem lift_mul (x y : E) : b.lift (x*y) = f x * b.lift y := by
  rw [lift_eq, lift_eq, map_mul]; ring

theorem lift_nat_mul (d : ℕ) (x : E) : b.lift (d*x) = d * b.lift x := by
  rw [lift_mul, map_natCast]

theorem lift_nat (d : ℕ) : b.lift d = b.u * d := by rw [lift_eq, map_natCast]

theorem inj : Function.Injective b.lift :=
  fun _ _ h ↦ f.injective (mul_left_cancel₀ b.ne h)

def rows (R : ℝ) : Finset K :=
  (stock E R).map ⟨b.lift,b.inj⟩

theorem mem_rows {R : ℝ} {x : K} :
    x ∈ b.rows R ↔ ∃ y, Fits y R ∧ b.lift y = x := by simp [rows, mem_stock]

theorem rows_card {R : ℝ} (h : 0 ≤ R) :
    exp (rank E * R) ≤ (b.rows R).card ∧
    ((b.rows R).card : ℝ) ≤ exp (rank E * (R+2)) := by
  rw [rows, card_map]
  exact stock_size E h

theorem rows_nat {R : ℝ} {d : ℕ} (hd : (d : ℝ) ≤ exp (R-C)) :
    b.u * d ∈ b.rows R := by
  refine b.mem_rows.mpr ⟨d,?_,b.lift_nat _⟩
  simpa using b.over.unit.nat hd

theorem sep_raw {z : E} {R : ℝ} (hz : Fits z R) (ne : z ≠ 0) (h : L ≤ R) :
    1 ≤ exp (rank E * R + 3*C) * ‖b.lift z‖ := by
  apply b.lo.trans
  calc
    _ ≤ ‖b.u‖ * (exp (2*C) * (exp (rank E * R + C) * ‖f z‖)) := by
      gcongr
      exact (bump_mono K (exp_le_exp.mpr h)).trans (b.over.lower hz ne)
    _ = _ := by
      rw [show _ + 3*C = 2*C + (rank E * R + C) by ring, exp_add (2*C), lift_eq, norm_mul]
      ring

theorem sep_rows {R : ℝ} (h : L ≤ R) :
    Sep (rank E * (R+4*C)) (b.rows R : Set K) := by
  intro x hx y hy ne
  obtain ⟨x,ix,rfl⟩ := b.mem_rows.mp hx
  obtain ⟨y,iy,rfl⟩ := b.mem_rows.mp hy
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _), dist_eq_norm, ← map_sub]
  have nd : x-y ≠ 0 := sub_ne_zero.mpr (ne ∘ congrArg _)
  apply (b.sep_raw (ix.sub iy) nd (by linarith)).trans
  rw [mul_comm ‖_‖]
  gcongr
  nlinarith [b.over.one, rank_one E]

def box : Box K where
  pts := b.rows L
  m := rank E * (L+4*C)
  err := err E C

theorem size : b.box.m = rank E * (L+4*C) := rfl

theorem slack : b.box.err = err E C := rfl

theorem mem_box {x : K} : x ∈ b.box.pts ↔ ∃ y, Fits y L ∧ b.lift y = x :=
  b.mem_rows

theorem box_nat {d : ℕ} (hd : (d : ℝ) ≤ exp (L-C)) : b.u * d ∈ b.box.pts :=
  b.rows_nat hd

theorem nsmul (n : ℕ) :
    n • b.box.carrier ⊆ (b.rows (L+n) : Set K) := by
  induction n with
  | zero =>
    rw [zero_smul, show (0 : Set K) = {0} from rfl, Set.singleton_subset_iff]
    exact b.mem_rows.mpr ⟨0,Fits.zero,map_zero _⟩
  | succ n ih =>
    rw [succ_nsmul, Nat.cast_add, Nat.cast_one, ← add_assoc]
    rintro _ ⟨x,hx,y,hy,rfl⟩
    obtain ⟨x,ix,rfl⟩ := b.mem_rows.mp (ih hx)
    obtain ⟨y,iy,rfl⟩ := b.mem_box.mp hy
    exact b.mem_rows.mpr ⟨_,ix.add (iy.mono (by simp)),map_add ..⟩

theorem valid (h : 0 ≤ L) : b.box.Valid := by
  have hc := b.over.one
  have hr := rank_one E
  constructor
  · rw [size]
    exact mul_pos (by linarith) (by linarith)
  · rw [slack, err]
    exact one_le_mul_of_one_le_of_one_le hr (by linarith)
  · exact b.mem_box.mpr ⟨0,Fits.zero,map_zero _⟩
  · have H (x : K) (hx : x ∈ b.box.carrier) : -x ∈ b.box.carrier := by
      obtain ⟨y,iy,rfl⟩ := b.mem_box.mp hx
      exact b.mem_box.mpr ⟨_,iy.neg,map_neg ..⟩
    ext x
    rw [Set.mem_neg]
    exact ⟨fun hx ↦ by simpa using H _ hx,H _⟩
  · intro x hx
    obtain ⟨x,ix,rfl⟩ := b.mem_box.mp hx
    rw [lift_eq, norm_mul]
    exact (mul_le_mul_of_nonneg_left (b.over.upper ix) (norm_nonneg _)).trans b.up
  · apply le_trans _ (b.rows_card h).1
    rw [size, slack, err, exp_le_exp, ← mul_sub]
    gcongr
    linarith
  · exact b.sep_rows le_rfl
  · refine ⟨_,?_,b.nsmul 64⟩
    apply (b.rows_card (by positivity)).2.trans
    rw [size, slack, err, exp_le_exp, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    norm_num
    linarith

variable [CharZero K]

/-- Rows divided by d remain separated with simple loss. -/
theorem sep_div {R D : ℝ} (h : L ≤ R) {s : Set K} {d : ℕ}
    (dp : 0 < d) (hd : (d : ℝ) ≤ exp D)
    (hs : ∀ x ∈ s, (d : K) * x ∈ b.rows R)
    {prec : ℝ} (hp : rank E * (R+4*C) + D ≤ prec) :
    Sep prec s := by
  intro x hx y hy ne
  have dn : (d : K) ≠ 0 := by exact_mod_cast dp.ne'
  have hsep := b.sep_rows h _ (hs x hx) _ (hs y hy) (ne ∘ mul_left_cancel₀ dn)
  rw [dist_eq_norm, ← mul_sub, norm_mul, ← dist_eq_norm] at hsep
  apply le_of_mul_le_mul_left _ (exp_pos D)
  rw [← exp_add]
  apply le_trans _ (hsep.trans _)
  · rw [exp_le_exp]; linarith
  have hu : ‖(d : K)‖ ≤ d := by simpa using Nat.norm_cast_le (α := K) d
  exact mul_le_mul_of_nonneg_right (hu.trans hd) dist_nonneg

theorem cover_div {R : ℝ} (h : 0 ≤ R) {s : Set K} {d : ℕ}
    (dp : 0 < d) (hs : ∀ x ∈ s, (d : K) * x ∈ b.rows R)
    {prec cap : ℝ} (hc : rank E * (R+2) ≤ cap) :
    Cover prec cap s := by
  classical
  refine ⟨(b.rows R).image (· / d), ?_,fun x hx ↦ ?_⟩
  · exact le_trans (by exact_mod_cast card_image_le) ((b.rows_card h).2.trans (exp_le_exp.mpr hc))

  · have dn : (d : K) ≠ 0 := by exact_mod_cast dp.ne'
    exact ⟨x,mem_image.mpr ⟨_,hs x hx,mul_div_cancel_left₀ x dn⟩, by simp; positivity⟩

omit [CharZero K] in
/-- After clearing, expand into larger rows. -/
theorem expand {A B R D : ℝ} {d : ℕ} {y : E} {x z : K}
    (hx : x ∈ b.rows A) (hz : z ∈ b.rows B)
    (hy : IsIntegral ℤ (d*y)) (hd : (d : ℝ) ≤ exp D)
    (hA : A+D+1 ≤ R) (hB : B+htE y + D + C + 1 ≤ R) :
    (d : K) * (x + f y * z) ∈ b.rows R := by
  obtain ⟨x',ix,rfl⟩ := b.mem_rows.mp hx
  obtain ⟨z',iz,rfl⟩ := b.mem_rows.mp hz
  have m := b.over.mul (Fits.cleared (wide_htE y) hy hd) iz
  have g : Fits (d*x' + (d*y)*z') R :=
    (((ix.nat hd).mono (show A+D ≤ R-1 by linarith)).add (m.mono (by linarith))).mono (by linarith)
  refine b.mem_rows.mpr ⟨_,g,?_⟩
  rw [map_add, lift_nat_mul, lift_mul, map_mul, map_natCast]
  ring

/-- Upper test in the symmetric and asymmetric cases. The parameter
`H` absorbs excess in y*z (zero in the asymmetric case). -/
theorem small {S : Set K} {B H D prec cost : ℝ} {d : ℕ} {y : E}
    (h : 0 ≤ L) (hS : S ⊆ (b.rows B : Set K))
    (dp : 0 < d) (hy : IsIntegral ℤ (d*y)) (hd : (d : ℝ) ≤ exp D)
    (hH : 0 ≤ H) (hB : B+htE y ≤ L+H)
    (hc : rank E * (12+H+D) ≤ cost) :
    b.box.Small prec cost (f y) S := by
  have hD : 0 ≤ D := one_le_exp_iff.mp (le_trans (by exact_mod_cast dp) hd)
  have c := b.over.one
  apply b.cover_div (R := L+10+C+H+D) (by linarith) dp
  · rintro _ ⟨x,hx,_,⟨_,⟨a,ha,z,hz,rfl⟩,rfl⟩,rfl⟩
    have hz' : a-z ∈ b.rows (B+1) := by
      obtain ⟨a,ia,rfl⟩ := b.mem_rows.mp (hS ha)
      obtain ⟨z,iz,rfl⟩ := b.mem_rows.mp (hS hz)
      exact b.mem_rows.mpr ⟨_,ia.sub iz,map_sub ..⟩
    apply b.expand (b.nsmul 8 hx) hz' hy hd <;> norm_num <;> linarith only [hH,hB,c]
  · rw [size]
    apply le_trans _ (add_le_add le_rfl hc)
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem small_box (h : 0 ≤ L) (y : E) {prec cost : ℝ}
    (hc : rank E * (12 + htE y + rank E * htE y) ≤ cost) :
    b.box.Small prec cost (f y) b.box.carrier := by
  obtain ⟨d,dp,hd,hy⟩ := clear y
  exact b.small (B := L) h (fun _ ↦ id) dp hy hd (htE_nonneg y) le_rfl hc

omit [CharZero K] in
theorem short_rows (S : ℝ) :
    shortSet ⌈exp S⌉₊ b.u ⊆ (b.rows (S+C) : Set K) := by
  rintro _ ⟨i,rfl⟩
  exact b.rows_nat (by simpa using (Nat.lt_ceil.mp i.isLt).le)

theorem small_short {S D prec cost : ℝ} {d : ℕ} {y : E}
    (h : 0 ≤ L) (dp : 0 < d) (hy : IsIntegral ℤ (d*y)) (hd : (d : ℝ) ≤ exp D)
    (hS : S+C+htE y ≤ L) (hc : rank E * (12+D) ≤ cost) :
    b.box.Small prec cost (f y) (shortSet ⌈exp S⌉₊ b.u) :=
  b.small h (b.short_rows _) dp hy hd le_rfl (by simpa) (by simpa)

end Frame
end OAI.ArithmeticGeometry.Langlands.Pack.NF
