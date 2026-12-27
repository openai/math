module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WW.Offset
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Place

/-!
# Nominal coefficient words

In a chamber, we will consider words and operations moving with
placement. The whole context (cutoffs, durations, twists) scales
by the common edge length around the placed baseline. The words
are placement-independent apart from this prescribed scaling.
Operations have placement-independent matrix.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion
open P4 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {I K L J : Type}
variable {t : ℝ}

/-- Full placement if chamber nonempty. -/
def Cab.full (t) [Nonempty (Cab t)] : Cab t :=
  ⟨Place.full,by
    obtain ⟨⟨p,hp⟩⟩ := ‹Nonempty (Cab t)›
    rw [Place.full_cost]
    exact p.cost_nonneg.trans hp⟩

lemma Cab.full_val (t) [Nonempty (Cab t)] : (Cab.full t).val = Place.full := rfl

/-- Stationary geometry. -/
def Still (x : I × Cab t → Wrd K) : Prop :=
  ∃ w : I → Wrd K, ∀ i d, x (i,d) = (w i).shift d.val.logLen

/-- WOp has placement-independent matrices. -/
def FixedMat {x y : I × Cab t → Wrd K} (f : ∀ i, WOp (x i) (y i)) : Prop :=
  ∀ i d e p g, HEq ((f (i,d)).mat p g) ((f (i,e)).mat p g)

variable {x y : I × Cab t → Wrd K}

namespace Still

lemma one : Still (fun _ : I × Cab t => (1 : Wrd K)) := ⟨fun _ => 1,fun _ _ => rfl⟩

lemma base (s : I → Shape) :
    Still (fun p : I × Cab t => (WW.base (s p.1) : Wrd K)) :=
  ⟨fun i => .base (s i), fun _ _ => rfl⟩

lemma ins (a : I → Letter) (k : I → K) (c : I → ℝ) :
    Still (fun p : I × Cab t => Wrd.ins (a p.1) (k p.1) (c p.1 + p.2.val.logLen)) :=
  ⟨fun i => Wrd.ins (a i) (k i) (c i), fun _ _ => rfl⟩

lemma focus (w : I → WW J) (k : I → K) (c : I → ℝ) :
    Still (fun p : I × Cab t => (w p.1).focus (k p.1) (c p.1 + p.2.val.logLen)) :=
  ⟨fun i => (w i).focus (k i) (c i), by
    intro i d
    dsimp only
    rw [WW.shift_eq_map,WW.focus,WW.focus,WW.map_map]
    rfl⟩

lemma shift (w : I → Wrd K) :
    Still (fun p : I × Cab t => (w p.1).shift p.2.val.logLen) :=
  ⟨w,fun _ _ => rfl⟩

lemma pull (h : Still x) (r : J → I) :
    Still (fun p => x (r p.1,p.2)) := by
  obtain ⟨w, hw⟩ := h
  exact ⟨_,fun i => hw (r i)⟩

lemma mul (hx : Still x) (hy : Still y) : Still (fun p => x p * y p) := by
  obtain ⟨w, hw⟩ := hx
  obtain ⟨v, hv⟩ := hy
  exact ⟨fun i => w i * v i, fun i d => by dsimp only; rw [hw,hv,WW.shift_mul]⟩

lemma dual (hx : Still x) : Still (fun p => (x p).dual) := by
  obtain ⟨w, hw⟩ := hx
  exact ⟨fun i => (w i).dual, fun i d => by dsimp only; rw [hw,WW.shift_dual]⟩

lemma reaxis (hx : Still x) (σ : K → L) : Still (fun p => (x p).reaxis σ) := by
  obtain ⟨w, hw⟩ := hx
  exact ⟨fun i => (w i).reaxis σ, fun i d => by dsimp only; rw [hw,WW.shift_reaxis]⟩

lemma shape (hx : Still x) (i d e) : (x (i,d)).ι = (x (i,e)).ι := by
  obtain ⟨w, hw⟩ := hx
  rw [hw,hw]
  rfl

lemma full (hx : Still x) [Nonempty (Cab t)] (i d) :
    x (i,d) = (x (i,Cab.full t)).shift d.val.logLen := by
  obtain ⟨w, hw⟩ := hx
  rw [hw,hw,Cab.full_val,Place.full_logLen,WW.shift_zero]

end Still

namespace FixedMat
open scoped Kronecker

variable {z v : I × Cab t → Wrd K} {f : ∀ i, WOp (x i) (y i)}

lemma pull (hf : FixedMat f) (r : J → I) :
    FixedMat (x := fun p => x (r p.1,p.2)) (y := fun p => y (r p.1,p.2))
      (fun p => f (r p.1,p.2)) :=
  fun i => hf (r i)

lemma reaxis (hf : FixedMat f) (σ : K → L) :
    FixedMat (fun i => (f i).reaxis σ) := by
  intro i d e p g
  simpa only [WOp.mat_reaxis] using hf i d e p (g ∘ σ)

lemma id (hx : Still x) : FixedMat (fun i => WOp.id (x i)) := by
  intro i d e p g
  rw [WOp.mat_id,WOp.mat_id,hx.shape i d e]

private lemma comp_aux (p : Nat.Primes) {a b c d e f : Shape}
    {x : Matrix b a ℤ_[p]} {y : Matrix c b ℤ_[p]}
    {x' : Matrix e d ℤ_[p]} {y' : Matrix f e ℤ_[p]}
    (ha : a = d) (hb : b = e) (hc : c = f)
    (hx : HEq x x') (hy : HEq y y') :
    HEq (y * x) (y' * x') := by
  subst d; subst e; subst f
  rw [eq_of_heq hx,eq_of_heq hy]

lemma comp (hf : FixedMat f) {g : ∀ i, WOp (y i) (z i)} (hg : FixedMat g)
    (hx : Still x) (hy : Still y) (hz : Still z) :
    FixedMat (fun i => (f i).comp (g i)) := by
  intro i d e p k
  exact comp_aux p (hx.shape i d e) (hy.shape i d e) (hz.shape i d e)
    (hf i d e p k) (hg i d e p k)

private lemma tensor_aux (p : Nat.Primes) {a b c k d e f l : Shape}
    {x : Matrix b a ℤ_[p]} {y : Matrix k c ℤ_[p]}
    {x' : Matrix e d ℤ_[p]} {y' : Matrix l f ℤ_[p]}
    (ha : a = d) (hb : b = e) (hc : c = f) (hd : k = l)
    (hx : HEq x x') (hy : HEq y y') :
    HEq (x ⊗ₖ y) (x' ⊗ₖ y') := by
  subst d; subst e; subst f; subst l
  rw [eq_of_heq hx,eq_of_heq hy]

lemma tensor (hf : FixedMat f) {g : ∀ i, WOp (z i) (v i)} (hg : FixedMat g)
    (hx : Still x) (hy : Still y) (hz : Still z) (hv : Still v) :
    FixedMat (fun i => (f i).tensor (g i)) := by
  intro i d e p k
  rw [WOp.mat_tensor,WOp.mat_tensor]
  exact tensor_aux p (hx.shape i d e) (hy.shape i d e) (hz.shape i d e) (hv.shape i d e)
    (hf i d e p k) (hg i d e p k)

end FixedMat

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion
