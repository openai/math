module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Stamp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Cruise

/-!
Derivative bounds for sums of leaf windows.
Binary subdivisions to inverse-polynomial diameter.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket
open Stars Real

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.Real.Bound Window
namespace Yard
variable {I : Type*}

def ink (Y : Yard) : Set Window :=
  {w | ∃ S ⊆ Y.book, ∃ d ∈ Set.Icc (0:ℝ) 1, w = ∑ i ∈ S, i.leaf d}

lemma ink_zero (Y : Yard) : 0 ∈ Y.ink :=
  ⟨∅, Finset.empty_subset _, 0, ⟨le_rfl, zero_le_one⟩, (Finset.sum_empty).symm⟩

private lemma sigma_le (Y : Yard) : Y.σ ≤ 1 :=
  one_div_le_one_div_of_le zero_lt_one
    (one_le_pow₀ (by exact_mod_cast Y.n_pos)) |>.trans (by norm_num)

private lemma radix (Y : Yard) {i : Stamp Y} (hi : i ∈ Y.book)
    (x : ℝ) (hx : 0 < i.inc x) : |x| ≤ Y.T + 3 := by
  have := (Y.mem_book.mp hi).2
  have := i.near (subset_closure hx.ne')
  linarith [abs_sub_abs_le_abs_sub x i.center, sigma_le Y]

lemma ink_bound (Y : Yard) {w : Window} (h : w ∈ Y.ink)
    (x : ℝ) (hx : 0 < w x) : |x| ≤ Y.T + 4 := by
  obtain ⟨S,hS,d,⟨dl,dh⟩,rfl⟩ := h
  rw [sum_apply] at hx
  obtain ⟨i,hi,hx⟩ : ∃ i ∈ S, 0 < i.leaf d x := by
    by_contra! hh; exact hx.not_ge (Finset.sum_nonpos hh)
  rw [Stamp.leaf_apply] at hx
  obtain ⟨a,b⟩ := abs_le.mp (Y.radix (hS hi) _ (pos_of_mul_pos_right hx (exp_pos _).le))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

variable (y : I → Yard)

lemma poly_sigma_inv : Poly (fun j => (y j).n) (fun j => (y j).σ⁻¹) := by
  simp only [σ, one_div, inv_inv]
  exact (Poly.refl _).pow _

lemma poly_cap : Poly (fun j => (y j).n) (fun j => (y j).cap) := by
  simp only [cap, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
  exact ((Poly.const ..).mul (.refl _)).mul ((Poly.refl _).pow _)

private lemma poly_mesh (s : I → ℕ)
    (hs : Poly (fun j => (y j).n) (fun j => s j)) :
    Poly (fun j => (y j).n) (fun j => ((y j).mesh (s j))⁻¹) := by
  simp only [mesh, inv_div]
  exact ((hs.add (.const ..)).pow _).mul (poly_sigma_inv y)

variable {y} {P : Profile}

lemma poly_book (h : ∀ j, (y j).toProfile = P) :
    Poly (fun j => (y j).n) (fun j => (y j).book.card) := by
  have hs : Poly (fun j => (y j).n) (fun j => (y j).slots (y j).cap ((y j).T + 2)) := by
    refine (((Poly.const _ (P.T + 2)).mul (poly_mesh _ _ (poly_cap y))).add
      (.const _ 1)).of_le' fun j => ?_
    rw [abs_of_nonneg (Nat.cast_nonneg _), ← h j]
    exact (Nat.ceil_lt_add_one
      (div_nonneg (by linarith [(y j).T_ge]) ((y j).mesh_pos _).le)).le
  refine (((poly_cap y).add (.const _ 1)).mul (((Poly.const _ 2).mul hs).add
    (.const _ 1))).of_le' fun j => ?_
  rw [abs_of_nonneg (Nat.cast_nonneg _), book]
  exact_mod_cast (y j).card_range _ _

lemma smooth_sub {u : I → ℝ} {f g : I → ℝ → ℝ}
    (h : LocalSmooth u f) (k : LocalSmooth u g) :
    LocalSmooth u (fun j t => f j t - g j t) :=
  (h.add (k.mul (.const (.const _ (-1))))).congr (fun _ _ => by ring)

private lemma smooth_layer (h : ∀ j, (y j).toProfile = P) (l : I → ℕ) :
    LocalSmooth (fun j => ell (y j).n) (fun j => (y j).layer (l j)) := by
  have hf := (Control.const (fun j => ell (y j).n) P.f).regular
  have hs : ExpLin (fun j => ell (y j).n) (fun j => (y j).σ) :=
    (ExpLin.const _ 1).of_le' fun j => by rw [abs_of_pos (y j).σ_pos]; exact sigma_le _
  exact ((hf.mul (.const (ExpLin.ite (fun j => l j = 0)
    (.const _ 1) (.const _ 0)))).add (.const (ExpLin.ite (fun j => l j = 0)
      (.const _ 0) hs))).congr fun j _ => by rw [layer, h j]; split <;> ring

private lemma leaf_control (h : ∀ j, (y j).toProfile = P)
    (i : ∀ j, Stamp (y j)) (hi : ∀ j, i j ∈ (y j).book)
    (d : I → ℝ) (hd : ∀ j, d j ∈ Set.Icc (0:ℝ) 1) :
    Control (fun j => ell (y j).n) (fun j => (i j).leaf (d j)) := by
  have hl : Poly (fun j => (y j).n) (fun j => (i j).lev) :=
    (poly_cap y).of_le' fun j => by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast ((y j).mem_range.mp (hi j)).1
  have hf (k : I → ℤ) :
      LocalSmooth (fun j => ell (y j).n)
        (fun j => (y j).flight (i j).lev (k j)) :=
    (LocalSmooth.transition (((Poly.const _ 2).mul (poly_mesh _ _ hl)).expLin_ell)
      (fun j => (y j).mesh (i j).lev * (3/4 - (k j:ℝ)))).congr fun j t => by
        unfold flight
        congr 1
        have := (y j).mesh_pos (i j).lev
        field_simp; ring
  have hc : Control (fun j => ell (y j).n) (fun j => (i j).inc) :=
    Radius.control ⟨_, Lin.const _ (P.T + 3), fun j x hx => by
      rw [← h j]; exact radix _ (hi j) x hx⟩
      ((smooth_layer h _).mul (smooth_sub (hf fun j => (i j).key) (hf _)))
  exact (hc.mulExp (-1)).shift (((Lin.const _ 1).of_le'
    fun j => by rw [abs_of_nonneg (hd j).1]; exact (hd j).2).neg)

lemma deriv_allowance (w : I → Window)
    (hc : Control (fun j => ell (y j).n) w) (k : ℕ) :
    ∃ g : Growth, ∀ j t, |iteratedDeriv k (w j) t| ≤ g (y j).n := by
  obtain ⟨_,hc,h⟩ := hc.deriv k
  obtain ⟨g,hg⟩ := hc.poly_ell
  simp at hg
  exact ⟨g, fun j t => le_trans (h j t) ((le_abs_self _).trans (hg j))⟩

lemma ink_control (h : ∀ j, (y j).toProfile = P)
    (w : I → Window) (hw : ∀ j, w j ∈ (y j).ink) :
    Control (fun j => ell (y j).n) w := by
  refine ⟨⟨_, Lin.const _ (P.T + 4), fun j t ht => by rw [← h j]; exact ink_bound _ (hw j) t ht⟩,
    fun k => ?_⟩
  choose S hs d hd he using hw
  obtain ⟨g,hg⟩ := deriv_allowance _
    (leaf_control (fun p : (Σ j, ↥(S j)) => h p.1) (fun p => p.2.val)
      (fun p => hs p.1 p.2.property) (fun p => d p.1) (fun p => hd _)) k
  refine ⟨_, ((poly_book h).mul ((Poly.refl _).growth g)).expLin_ell, fun j t => ?_⟩
  rw [show (w j : ℝ → ℝ) = fun x => ∑ i ∈ S j, i.leaf (d j) x from
    funext fun _ => by rw [he j, sum_apply], iteratedDeriv_fun_sum]
  · calc
      _ ≤ ∑ _i ∈ S j, g (y j).n :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => hg ⟨j,i,hi⟩ t)
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast Finset.card_le_card (hs j)) (g.nonneg _)
  · intro i hi
    apply (smooth _).contDiffAt.of_le
    rw [← WithTop.coe_natCast, WithTop.coe_le_coe]
    exact le_top

lemma ink_uniform (P : Profile) (k : ℕ) :
    ∃ g : Growth, ∀ Y : Yard, Y.toProfile = P →
      ∀ w ∈ Y.ink, ∀ t, |iteratedDeriv k w t| ≤ g Y.n := by
  let J := {a : Yard × Window // a.1.toProfile = P ∧ a.2 ∈ a.1.ink}
  obtain ⟨g,hg⟩ := deriv_allowance _ (ink_control (fun j : J => j.property.1)
    (fun j => j.val.2) (fun j => j.property.2)) k
  exact ⟨g, fun Y h w hw t => hg ⟨(Y,w),h,hw⟩ t⟩

variable (Y : Yard)

def printRate (P : Profile) (k : ℕ) : Growth := (ink_uniform P k).choose
def smoothFee (k : ℕ) : ℝ := printRate Y.toProfile k Y.n

def R : ℝ :=
  (100 + 16 * exp (Y.T+2) * (Y.smoothFee 0 + Y.smoothFee 1)) / Y.σ

lemma R_ge : 100 / Y.σ ≤ Y.R := by
  have := Y.σ_pos
  apply div_le_div_of_nonneg_right _ Y.σ_pos.le
  unfold smoothFee
  exact le_add_of_nonneg_right (by positivity)

lemma R_pos : 0 < Y.R :=
  (div_pos (by norm_num : (0:ℝ)<100) Y.σ_pos).trans_le Y.R_ge

lemma poly_R (h : ∀ j, (y j).toProfile = P) :
    Poly (fun j => (y j).n) (fun j => (y j).R) := by
  simp only [R, smoothFee, h]
  exact ((Poly.const ..).add ((Poly.const ..).mul
    (((Poly.refl _).growth _).add ((Poly.refl _).growth _)))).mul (poly_sigma_inv y)

lemma close_ink {w : Window} (hw : w ∈ Y.ink)
    {x x' t t' : ℝ} (hx : x ≤ Y.T+2) (hx' : x' ≤ Y.T+2)
    (hd : |x-x'| ≤ 16/Y.R) (ht : |t-t'| ≤ 16/Y.R) :
    |exp x * w t - exp x' * w t'| ≤ Y.σ := by
  have h0 : |w t| ≤ Y.smoothFee 0 := by
    simpa [smoothFee, printRate] using (ink_uniform _ 0).choose_spec Y rfl w hw t
  have h1 : |w t - w t'| ≤ Y.smoothFee 1 * |t-t'| := by
    apply convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun z _ => w.smooth.differentiable (by simp) z) _ (Set.mem_univ _) (Set.mem_univ _)
    intro z _
    simpa [smoothFee, printRate] using (ink_uniform _ 1).choose_spec Y rfl w hw z
  have h2 : |exp x - exp x'| ≤ exp (Y.T+2) * |x-x'| := by
    apply (convex_Iic (Y.T+2)).norm_image_sub_le_of_norm_deriv_le
      (fun z _ => differentiableAt_exp) _ hx' hx
    intro z hz
    simpa using exp_le_exp.mpr hz
  refine (abs_sub_le _ (exp x' * w t) _).trans ?_
  rw [← sub_mul, ← mul_sub, abs_mul, abs_mul, abs_exp]
  have hsf : 0 ≤ Y.smoothFee 1 := Growth.nonneg _ _
  calc
    _ ≤ exp (Y.T+2) * (16/Y.R) * Y.smoothFee 0
        + exp (Y.T+2) * (Y.smoothFee 1 * (16/Y.R)) := add_le_add
      (mul_le_mul (h2.trans (mul_le_mul_of_nonneg_left hd (exp_pos _).le))
        h0 (abs_nonneg _) (by have := Y.R_pos; positivity))
      (mul_le_mul (exp_le_exp.mpr hx') (h1.trans (mul_le_mul_of_nonneg_left ht hsf))
        (abs_nonneg _) (exp_pos _).le)
    _ = (16 * exp (Y.T+2) * (Y.smoothFee 0 + Y.smoothFee 1)) / Y.R := by ring
    _ ≤ _ := by
      rw [div_le_iff₀ Y.R_pos, R, mul_div_cancel₀ _ Y.σ_pos.ne']
      linarith

end Yard

namespace Yard
variable (Y : Yard)

def zone (w : Window) (a b : ℝ) (hab : a ≤ b) : Window where
  toFun x := w x * (smoothTransition (Y.R*x-a) - smoothTransition (Y.R*x-b))
  nonneg' x := mul_nonneg (w.nonneg _) (sub_nonneg.mpr (smoothTransition.monotone (by linarith)))
  compact' := w.compact.mul_right
  smooth' := w.smooth.mul ((smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)).sub (smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)))

lemma zone_le (w : Window) (a b : ℝ) (hab : a ≤ b) : Y.zone w a b hab ≤ w := fun _ =>
  mul_le_of_le_one_right (w.nonneg _)
    ((sub_le_self _ (smoothTransition.nonneg _)).trans (smoothTransition.le_one _))

lemma zone_add (w : Window) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    Y.zone w a b hab + Y.zone w b c hbc = Y.zone w a c (hab.trans hbc) := by
  ext
  rw [add_apply]
  unfold zone
  dsimp
  ring

lemma zone_bound (w : Window) (a b : ℝ) (hab : a ≤ b) :
    tsupport (Y.zone w a b hab) ⊆ {x | Y.R*x ∈ Set.Icc a (b+1)} := by
  apply closure_minimal _ (isClosed_Icc.preimage (continuous_const.mul continuous_id))
  intro x hx
  have hn := right_ne_zero_of_mul hx
  change Y.R*x ∈ Set.Icc a (b+1)
  constructor <;> by_contra! h <;> apply hn
  · rw [smoothTransition.zero_of_nonpos (by linarith),
      smoothTransition.zero_of_nonpos (by linarith), sub_zero]
  · rw [smoothTransition.one_of_one_le (by linarith),
      smoothTransition.one_of_one_le (by linarith), sub_self]

def pool : Set Window :=
  {w | ∃ u ∈ Y.ink, ∃ a b hab, w = Y.zone u a b hab}

/-- Zone of width in `[2,2 + 2^d]`. -/
def Doll (d : ℕ) (w : Window) : Prop :=
  ∃ u ∈ Y.ink, ∃ a b hab, w = Y.zone u a b hab ∧ 2 ≤ b-a ∧ b-a ≤ 2 + 2^d

variable {Y} {d : ℕ} {w : Window}

lemma Doll.mem (h : Y.Doll d w) : w ∈ Y.pool := by
  obtain ⟨u,h,a,b,g,e,_⟩ := h
  exact ⟨_,h,_,_,_,e⟩

lemma Doll.diam (h : Y.Doll 0 w) {x y : ℝ}
    (hx : x ∈ tsupport w) (hy : y ∈ tsupport w) :
    |x-y| ≤ 4/Y.R := by
  obtain ⟨u,_,a,b,g,rfl,_,hd⟩ := h
  obtain ⟨a₁,b₁⟩ := Y.zone_bound _ _ _ _ hx
  obtain ⟨a₂,b₂⟩ := Y.zone_bound _ _ _ _ hy
  rw [le_div_iff₀ Y.R_pos, ← abs_of_pos Y.R_pos, ← abs_mul, abs_le]
  constructor <;> linarith

lemma Doll.split (h : Y.Doll (d+1) w) :
    ∃ m ∈ Y.pool, ∃ l r : Window, w = m+l+r ∧ Disjoint (tsupport l) (tsupport r) ∧
      Y.Doll d (m+l) ∧ Y.Doll d (m+r) := by
  obtain ⟨u,hu,a,b,g,rfl,h1,h2⟩ := h
  rw [pow_succ] at h2
  have h₁ : a ≤ (a+b)/2-1 := by linarith
  have h₂ : (a+b)/2-1 ≤ (a+b)/2+1 := by linarith
  have h₃ : (a+b)/2+1 ≤ b := by linarith
  refine ⟨Y.zone u _ _ h₂, ⟨_,hu,_,_,_,rfl⟩, Y.zone u _ _ h₁, Y.zone u _ _ h₃, ?_, ?_, ?_, ?_⟩
  · rw [add_comm (Y.zone _ _ _ h₂), zone_add, zone_add]
  · refine Set.disjoint_left.mpr fun x hx hx' => ?_
    linarith [(Y.zone_bound _ _ _ _ hx).2, (Y.zone_bound _ _ _ _ hx').1]
  · rw [add_comm, zone_add]
    exact ⟨_,hu,_,_,_,rfl, by linarith, by linarith⟩
  · rw [zone_add]
    exact ⟨_,hu,_,_,_,rfl, by linarith, by linarith⟩

variable (Y)

lemma depth_exists : ∃ d : ℕ,
    (Y.T+4)*Y.R*4 ≤ (2:ℝ)^d ∧ (2:ℝ)^d ≤ ((Y.T+4)*Y.R*4+1)*2 := by
  have h : 1 ≤ (Y.T+4)*Y.R*4+1 := by
    have : 0 < Y.T := by linarith [Y.T_ge]
    have := Y.R_pos
    exact le_add_of_nonneg_left (by positivity)
  obtain ⟨n,lo,hi⟩ := exists_nat_pow_near h (show 1 < (2:ℝ) by norm_num)
  exact ⟨n+1, by linarith, by rw [pow_succ]; linarith⟩

def Dolls : ℕ := Y.depth_exists.choose

lemma dolls_pow : (Y.T+4)*Y.R*4 ≤ (2:ℝ)^Y.Dolls := Y.depth_exists.choose_spec.1

lemma ink_doll (hw : w ∈ Y.ink) : Y.Doll Y.Dolls w := by
  have h : 0 < (Y.T+4)*Y.R := mul_pos (by linarith [Y.T_ge]) Y.R_pos
  refine ⟨_,hw,-((Y.T+4)*Y.R)-1,(Y.T+4)*Y.R+1, by linarith,
    ?_, by linarith, by linarith [Y.dolls_pow]⟩
  ext x
  unfold zone
  dsimp
  rcases (w.nonneg x).eq_or_lt with h|h
  · rw [← h, zero_mul]
  obtain ⟨a,b⟩ := abs_le.mp (Y.ink_bound hw x h)
  rw [smoothTransition.one_of_one_le
      (by linarith [mul_le_mul_of_nonneg_left a Y.R_pos.le]),
    smoothTransition.zero_of_nonpos
      (by linarith [mul_le_mul_of_nonneg_left b Y.R_pos.le]), sub_zero, mul_one]

lemma ink_pool : Y.ink ⊆ Y.pool := fun _ hw => (Y.ink_doll hw).mem

lemma pool_zero : 0 ∈ Y.pool := Y.ink_pool Y.ink_zero

lemma pool_bound (hw : w ∈ Y.pool)
    (x : ℝ) (hx : 0 < w x) : |x| ≤ Y.T + 4 := by
  obtain ⟨_,hu,_,_,_,rfl⟩ := hw
  exact Y.ink_bound hu x (lt_of_lt_of_le hx (Y.zone_le _ _ _ _ x))

variable {I : Type*} {P : Profile} {y : I → Yard}

lemma pool_control (h : ∀ j, (y j).toProfile = P)
    (w : I → Window) (hw : ∀ j, w j ∈ (y j).pool) :
    Control (fun j => ell (y j).n) w := by
  choose u hu a b hab he using hw
  have sm (r : I → ℝ) : LocalSmooth (fun j => ell (y j).n)
      (fun j x => smoothTransition ((y j).R*x - r j)) :=
    (LocalSmooth.transition (poly_R h).expLin_ell
      (fun j => -r j / (y j).R)).congr fun j t => by
        congr 1
        rw [mul_add, mul_div_cancel₀ _ (y j).R_pos.ne']
        rfl
  exact (ink_control h u hu).times (smooth_sub (sm a) (sm b))
    (fun j t => by rw [he j]; rfl)

lemma pool_uniform (P : Profile) (k : ℕ) :
    ∃ g : Growth, ∀ Y : Yard, Y.toProfile = P →
      ∀ w ∈ Y.pool, ∀ t, |iteratedDeriv k w t| ≤ g Y.n := by
  let J := {a : Yard × Window // a.1.toProfile = P ∧ a.2 ∈ a.1.pool}
  obtain ⟨g,hg⟩ := deriv_allowance _ (pool_control (fun j : J => j.property.1)
    (fun j => j.val.2) (fun j => j.property.2)) k
  exact ⟨g, fun Y h w hw t => hg ⟨(Y,w),h,hw⟩ t⟩

def toll : ℝ := max Y.R (max (Y.book.card:ℝ)
  (max (2 * Y.cap:ℝ) (max (Y.n:ℝ) (2^Y.Dolls))))

lemma toll_R : Y.R ≤ Y.toll := le_max_left _ _
lemma toll_book : (Y.book.card:ℝ) ≤ Y.toll := by unfold toll; simp
lemma toll_n : (Y.n:ℝ) ≤ Y.toll := by unfold toll; simp
lemma toll_pow_dolls : (2:ℝ)^Y.Dolls ≤ Y.toll := by unfold toll; simp
lemma toll_dolls : (Y.Dolls:ℝ) ≤ Y.toll := le_trans
  (by exact_mod_cast (Nat.lt_two_pow_self (n := Y.Dolls)).le) Y.toll_pow_dolls

lemma toll_charge {i : Stamp Y} (hi : i ∈ Y.book) : (i.charge:ℝ) ≤ Y.toll := by
  apply le_trans _ (show (2:ℝ) * Y.cap ≤ Y.toll by unfold toll; simp)
  norm_cast
  have := (Y.mem_range.mp hi).1
  unfold Stamp.charge
  split <;> omega

lemma poly_toll (h : ∀ j, (y j).toProfile = P) :
    Poly (fun j => (y j).n) (fun j => (y j).toll) := by
  refine (poly_R h).max ((poly_book h).max (((Poly.const _ 2).mul (poly_cap y)).max
    ((Poly.refl _).max ?_)))
  refine (((((Poly.const _ (P.T+4)).mul (poly_R h)).mul (.const _ 4)).add
    (.const _ 1)).mul (.const _ 2)).of_le' fun j => ?_
  rw [← h j, abs_of_pos (by positivity)]
  exact (y j).depth_exists.choose_spec.2

lemma toll_uniform (P : Profile) : ∃ g : Growth, ∀ Y : Yard, Y.toProfile = P →
    Y.toll ≤ g Y.n := by
  obtain ⟨g,hg⟩ := poly_toll (fun j : {Y : Yard // Y.toProfile = P} => j.property)
  simp at hg
  exact ⟨g, fun Y h => (le_abs_self _).trans (hg Y h)⟩

end Yard

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket
