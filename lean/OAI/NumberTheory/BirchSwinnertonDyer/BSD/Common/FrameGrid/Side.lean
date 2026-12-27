module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FrameGrid
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

namespace FrameGrid

namespace Side

variable {E I J : Type} [AddCommGroup J] {idx : E → I} {proj : E → J}
  (s : Side idx proj) {x y : E} {i : I}
variable {ι : Type} [Fintype ι]

@[simp] theorem val_coord (h : idx x = i) : (s.coord i x).val = x := by
  rw [coord, _root_.dite_eq_left h]

@[simp] theorem coord_val (u : s.Slice i) : s.coord i u.val = u :=
  Slice.ext (s.val_coord u.eq)

theorem coord_of_ne (h : idx x ≠ i) : s.coord i x = 0 := by rw [coord, _root_.dite_eq_right h]

theorem ext (h : idx x = idx y) (e : ∀ i, s.coord i x = s.coord i y) : x = y := by
  rw [← s.val_coord h, e, s.val_coord rfl]

theorem ext_at (i) (hx : idx x = i) (hy : idx y = i) (e : s.coord i x = s.coord i y) : x = y := by
  rw [← s.val_coord hx, e, s.val_coord hy]

@[simp] theorem coord_zero (i j) : s.coord i (s.zero j) = 0 := by
  by_cases h : j = i
  · subst j; exact s.coord_val 0
  · exact s.coord_of_ne (by rwa [s.idx_zero])

@[simp] theorem coord_add (i) (h : idx x = idx y) :
    s.coord i (s.add x y) = s.coord i x + s.coord i y := by
  by_cases e : idx x = i
  · ext
    rw [s.val_coord ((s.idx_add h).trans e), val_add, s.val_coord e, s.val_coord (h.symm.trans e)]
  · simp [s.coord_of_ne, idx_add, h, show idx y ≠ i by rwa [← h]]

@[simp] theorem coord_neg (i x) : s.coord i (s.neg x) = -s.coord i x := by
  by_cases e : idx x = i
  · ext
    rw [s.val_coord ((s.idx_neg x).trans e), val_neg, s.val_coord e]
  · simp [s.coord_of_ne, idx_neg, e]

theorem idx_mul (n x) : idx (s.mul n x) = idx x := Slice.eq _

theorem idx_sum (i) (x : ι → E) : idx (s.sum i x) = i := Slice.eq _

@[simp] theorem coord_mul (i n x) : s.coord i (s.mul n x) = n • s.coord i x := by
  by_cases e : idx x = i
  · subst i; exact s.coord_val _
  · simp [s.coord_of_ne, idx_mul, e]

theorem coord_sum_at (i) (x : ι → E) : s.coord i (s.sum i x) = ∑ j, s.coord i (x j) := s.coord_val _

@[simp] theorem coord_sum (i) {i'} {x : ι → E} (h : ∀ j, idx (x j) = i') :
    s.coord i (s.sum i' x) = ∑ j, s.coord i (x j) := by
  by_cases e : i' = i
  · subst i; exact s.coord_sum_at _ _
  · simp [s.coord_of_ne, idx_sum, h, e]

@[simp] theorem val_zsmul (n : ℤ) (u : s.Slice i) : (n • u).val = s.mul n u.val := by
  refine s.ext_at i (Slice.eq _) ((s.idx_mul ..).trans u.eq) ?_
  rw [coord_mul, coord_val, coord_val]

@[simp] theorem val_sum (u : ι → s.Slice i) : (∑ j, u j).val = s.sum i (fun j => (u j).val) := by
  simp [sum]

@[simp] theorem val_nsmul (n : ℕ) (u : s.Slice i) : (n • u).val = s.mul n u.val := by
  rw [← val_zsmul, natCast_zsmul]

@[simp] theorem add_zero_of (h : idx x = i) : s.add x (s.zero i) = x := h ▸ s.add_zero x

@[simp] theorem zero_add_of (h : idx x = i) : s.add (s.zero i) x = x := by
  rw [s.comm ((s.idx_zero i).trans h.symm), s.add_zero_of h]

theorem add_self_eq (x) (h : s.add x x = x) : x = s.zero (idx x) := by
  refine s.ext (s.idx_zero _).symm (fun i => ?_)
  have := congrArg (s.coord i) h
  rw [coord_add _ _ rfl] at this
  exact (add_right_cancel (this.trans (zero_add _).symm)).trans (s.coord_zero ..).symm

theorem proj_zero (i) : proj (s.zero i) = 0 := by
  apply add_right_cancel (b := proj (s.zero i))
  rw [← s.proj_add rfl, add_zero_of _ (s.idx_zero i), zero_add]

def projHom (i) : s.Slice i →+ J where
  toFun u := proj u.val
  map_zero' := s.proj_zero i
  map_add' u v := s.proj_add (u.eq.trans v.eq.symm)

@[simp] theorem projHom_apply (u : s.Slice i) : s.projHom i u = proj u.val := rfl

theorem proj_neg (x) : proj (s.neg x) = -proj x :=
  map_neg (s.projHom (idx x)) ⟨x,rfl⟩

theorem proj_mul (n x) : proj (s.mul n x) = n • proj x := by
  simpa only [projHom_apply,val_zsmul] using map_zsmul (s.projHom (idx x)) n ⟨x,rfl⟩

theorem proj_sum {x : ι → E} (h : ∀ j, idx (x j) = i) :
    proj (s.sum i x) = ∑ j, proj (x j) := by
  simpa only [projHom_apply,val_sum] using map_sum (s.projHom i) (fun j => ⟨x j,h j⟩) Finset.univ

@[simp] theorem mul_zero (n i) : s.mul n (s.zero i) = s.zero i := by
  apply s.ext <;> simp [idx_mul]

@[simp] theorem zero_mul (x) : s.mul 0 x = s.zero (idx x) := by
  apply s.ext <;> simp [idx_mul, idx_zero]

@[simp] theorem one_mul (x) : s.mul 1 x = x := by apply s.ext <;> simp [idx_mul]

theorem mul_add (n) (h : idx x = idx y) :
    s.mul n (s.add x y) = s.add (s.mul n x) (s.mul n y) := by
  apply s.ext <;> simp [idx_mul, idx_add, h, zsmul_add]

theorem add_mul (n m x) : s.mul (n+m) x = s.add (s.mul n x) (s.mul m x) := by
  apply s.ext <;> simp [idx_mul, idx_add, add_zsmul]

theorem two_mul (x) : s.mul 2 x = s.add x x := by
  apply s.ext <;> simp [idx_mul, idx_add, two_zsmul]

theorem mul_mul (n m x) : s.mul n (s.mul m x) = s.mul (n*m) x := by
  apply s.ext <;> simp [idx_mul, mul_zsmul]

@[simp] theorem neg_mul (n x) : s.mul (-n) x = s.neg (s.mul n x) := by
  apply s.ext <;> simp [idx_mul, idx_neg]

end Side

variable {R A B : Type} [CommRing R] [AddCommGroup A] [AddCommGroup B]
  (P : FrameGrid R A B) {x y : P.E} {a : A} {b : B} {ι : Type} [Fintype ι]

@[simp] theorem fst_h_zero (b) : P.fst (P.h.zero b) = 0 := P.h.proj_zero b
@[simp] theorem snd_h_zero (b) : P.snd (P.h.zero b) = b := P.h.idx_zero b

@[simp] theorem fst_h_add (e : P.snd x = P.snd y) :
    P.fst (P.h.add x y) = P.fst x + P.fst y := P.h.proj_add e
@[simp] theorem snd_h_add (e : P.snd x = P.snd y) :
    P.snd (P.h.add x y) = P.snd x := P.h.idx_add e

@[simp] theorem fst_h_neg (x) : P.fst (P.h.neg x) = -P.fst x := P.h.proj_neg x
@[simp] theorem snd_h_neg (x) : P.snd (P.h.neg x) = P.snd x := P.h.idx_neg x

@[simp] theorem fst_h_mul (n x) : P.fst (P.h.mul n x) = n • P.fst x := P.h.proj_mul n x
@[simp] theorem snd_h_mul (n x) : P.snd (P.h.mul n x) = P.snd x := P.h.idx_mul n x

@[simp] theorem snd_h_val (u : P.h.Slice b) : P.snd u.val = b := u.eq

@[simp] theorem snd_v_zero (a) : P.snd (P.v.zero a) = 0 := P.v.proj_zero a
@[simp] theorem fst_v_zero (a) : P.fst (P.v.zero a) = a := P.v.idx_zero a

@[simp] theorem snd_v_add (e : P.fst x = P.fst y) :
    P.snd (P.v.add x y) = P.snd x + P.snd y := P.v.proj_add e
@[simp] theorem fst_v_add (e : P.fst x = P.fst y) :
    P.fst (P.v.add x y) = P.fst x := P.v.idx_add e

@[simp] theorem snd_v_neg (x) : P.snd (P.v.neg x) = -P.snd x := P.v.proj_neg x
@[simp] theorem fst_v_neg (x) : P.fst (P.v.neg x) = P.fst x := P.v.idx_neg x

@[simp] theorem snd_v_mul (n x) : P.snd (P.v.mul n x) = n • P.snd x := P.v.proj_mul n x
@[simp] theorem fst_v_mul (n x) : P.fst (P.v.mul n x) = P.fst x := P.v.idx_mul n x

@[simp] theorem fst_v_val (u : P.v.Slice a) : P.fst u.val = a := u.eq

@[simp] theorem fst_h_sum {x : ι → P.E} (e : ∀ i, P.snd (x i) = b) :
    P.fst (P.h.sum b x) = ∑ i, P.fst (x i) := P.h.proj_sum e
@[simp] theorem snd_h_sum (b) (x : ι → P.E) : P.snd (P.h.sum b x) = b := P.h.idx_sum ..

@[simp] theorem fst_smul_eq (r : Rˣ) (x) : P.fst (r • x) = P.fst x := P.fst_smul r x

@[simp] theorem snd_v_sum {x : ι → P.E} (e : ∀ i, P.fst (x i) = a) :
    P.snd (P.v.sum a x) = ∑ i, P.snd (x i) := P.v.proj_sum e
@[simp] theorem fst_v_sum (a) (x : ι → P.E) : P.fst (P.v.sum a x) = a := P.v.idx_sum ..

@[simp] theorem snd_smul_eq (r : Rˣ) (x) : P.snd (r • x) = P.snd x := P.snd_smul r x

@[simp] theorem ratio_smul (h : P.fst x = P.fst y) (h' : P.snd x = P.snd y) :
    P.ratio x y • y = x := by
  rw [ratio, _root_.dite_eq_left ⟨h,h'⟩]; exact (P.torsor h h').exists.choose_spec

theorem eq_ratio (r : Rˣ) (h : r • y = x) : r = P.ratio x y := by
  subst x
  exact (P.torsor (P.fst_smul ..) (P.snd_smul ..)).unique rfl (P.ratio_smul (by simp) (by simp))

@[simp] theorem ratio_smul_self (r : Rˣ) (x) : P.ratio (r • x) x = r := (P.eq_ratio r rfl).symm
@[simp] theorem ratio_self (x) : P.ratio x x = 1 := (P.eq_ratio _ (one_smul ..)).symm

theorem smul_injective (x) : Function.Injective (fun r : Rˣ => r • (x : P.E)) := fun _ _ h => by
  simpa using congrArg (P.ratio · x) h

theorem smul_h_right (r : Rˣ) (e : P.snd x = P.snd y) :
    r • P.h.add x y = P.h.add x (r • y) := by
  rw [P.h.comm e, P.smul_h _ e.symm]; exact P.h.comm (by simp [e])

theorem h_add_smul (r s : Rˣ) (e : P.snd x = P.snd y) :
    P.h.add (r • x) (s • y) = (r * s) • P.h.add x y := by
  rw [mul_smul, P.smul_h_right s e, P.smul_h _ (by simp [e])]

def h_torus (b : B) : Additive Rˣ →+ P.h.Slice b where
  toFun r := ⟨r.toMul • P.h.zero b, by simp⟩
  map_zero' := Side.Slice.ext (one_smul ..)
  map_add' r s := by
    ext
    change (r.toMul * s.toMul) • P.h.zero b = P.h.add _ _
    simp [P.h_add_smul]

@[simp] theorem h_torus_val (b r) : (P.h_torus b r).val = r.toMul • P.h.zero b := rfl

theorem h_coord_smul (r : Rˣ) (e : P.snd x = b) :
    P.h.coord b (r • x) = P.h_torus b (.ofMul r) + P.h.coord b x := by
  ext
  simp [e, ← P.smul_h]

@[simp] theorem h_mul_smul (n) (r : Rˣ) (x) :
    P.h.mul n (r • x) = (r ^ n) • P.h.mul n x := by
  apply P.h.ext_at (P.snd x) (by simp) (by simp)
  simp [P.h_coord_smul,zsmul_add,← map_zsmul]

theorem smul_v_right (r : Rˣ) (e : P.fst x = P.fst y) :
    r • P.v.add x y = P.v.add x (r • y) := by
  rw [P.v.comm e, P.smul_v _ e.symm]; exact P.v.comm (by simp [e])

theorem v_add_smul (r s : Rˣ) (e : P.fst x = P.fst y) :
    P.v.add (r • x) (s • y) = (r * s) • P.v.add x y := by
  rw [mul_smul, P.smul_v_right s e, P.smul_v _ (by simp [e])]

def v_torus (a : A) : Additive Rˣ →+ P.v.Slice a where
  toFun r := ⟨r.toMul • P.v.zero a, by simp⟩
  map_zero' := Side.Slice.ext (one_smul ..)
  map_add' r s := by
    ext
    change (r.toMul * s.toMul) • P.v.zero a = P.v.add _ _
    simp [P.v_add_smul]

@[simp] theorem v_torus_val (a r) : (P.v_torus a r).val = r.toMul • P.v.zero a := rfl

theorem v_coord_smul (r : Rˣ) (e : P.fst x = a) :
    P.v.coord a (r • x) = P.v_torus a (.ofMul r) + P.v.coord a x := by
  ext
  simp [e, ← P.smul_v]

@[simp] theorem v_mul_smul (n) (r : Rˣ) (x) :
    P.v.mul n (r • x) = (r ^ n) • P.v.mul n x := by
  apply P.v.ext_at (P.fst x) (by simp) (by simp)
  simp [P.v_coord_smul,zsmul_add,← map_zsmul]

theorem h_sum_smul (r : ι → Rˣ) {x : ι → P.E} (e : ∀ i, P.snd (x i) = b) :
    P.h.sum b (fun i => r i • x i) = (∏ i, r i) • P.h.sum b x := by
  apply P.h.ext_at b (by simp) (by simp)
  simp [P.h_coord_smul,e,Finset.sum_add_distrib,← map_sum]

theorem v_sum_smul (r : ι → Rˣ) {x : ι → P.E} (e : ∀ i, P.fst (x i) = a) :
    P.v.sum a (fun i => r i • x i) = (∏ i, r i) • P.v.sum a x := by
  apply P.v.ext_at a (by simp) (by simp)
  simp [P.v_coord_smul,e,Finset.sum_add_distrib,← map_sum]

end FrameGrid
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
