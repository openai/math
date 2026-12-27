module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.Obj.Lens
import Mathlib.Tactic.WLOG

/-! Anti-diagonal grid recursion. -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Ad.Stitch
public section

variable {X : Type*} (lo hi : X → X → X) (P : ℤ → X)

def weave (i j : ℤ) : X :=
  if _ : i+j < 1 then
    lo (weave i (j+1)) (weave (i+1) j)
  else if _ : i+j > 1 then
    hi (weave (i-1) j) (weave i (j-1))
  else
    P i
termination_by (i+j-1).natAbs
decreasing_by all_goals omega

theorem center {i j} (h : i+j = 1) : weave lo hi P i j = P i := by
  rw [weave, _root_.dite_eq_right (by omega), _root_.dite_eq_right (by omega)]

theorem low {i j} (h : i+j < 1) :
    weave lo hi P i j = lo (weave lo hi P i (j+1)) (weave lo hi P (i+1) j) := by
  rw [weave, _root_.dite_eq_left h]

theorem high {i j} (h : i+j > 1) :
    weave lo hi P i j = hi (weave lo hi P (i-1) j) (weave lo hi P i (j-1)) := by
  rw [weave, _root_.dite_eq_right (by omega), _root_.dite_eq_left h]

variable {lo hi P} {N : ℤ}
local notation "w" => weave lo hi P

theorem all
    {p : ℕ → X → Prop}
    (base : ∀ i, -N ≤ i → i ≤ N+1 → p 0 (P i))
    (step : ∀ {d x y}, p d x → p d y → p (d+1) (lo x y) ∧ p (d+1) (hi x y))
    {i j} (hi₀ : -N ≤ i) (hi₁ : i ≤ N+1) (hj₀ : -N ≤ j) (hj₁ : j ≤ N+1) :
    p ((i+j-1).natAbs) (w i j) := by
  generalize he : (i+j-1).natAbs = d
  induction d generalizing i j with
  | zero =>
    rw [center _ _ _ (by omega)]
    exact base i hi₀ hi₁
  | succ d ih =>
    by_cases h : i+j < 1
    · rw [low _ _ _ h]
      exact (step (ih hi₀ hi₁ (by omega) (by omega) (by omega))
        (ih (by omega) (by omega) hj₀ hj₁ (by omega))).1
    · rw [high _ _ _ (by omega)]
      exact (step (ih (by omega) (by omega) hj₀ hj₁ (by omega))
        (ih hi₀ hi₁ (by omega) (by omega) (by omega))).2

theorem pair
    {p : ℕ → X → X → Prop}
    (base : ∀ i k, -N ≤ i → i ≤ N+1 → -N ≤ k → k ≤ N+1 → p 0 (P i) (P k))
    (left : ∀ {d x y z}, p d x z → p d y z →
      p (d+1) (lo x y) z ∧ p (d+1) (hi x y) z)
    (right : ∀ {d x y z}, p d z x → p d z y →
      p (d+1) z (lo x y) ∧ p (d+1) z (hi x y))
    {i j k l} (hi₀ : -N ≤ i) (hi₁ : i ≤ N+1) (hj₀ : -N ≤ j) (hj₁ : j ≤ N+1)
    (hk₀ : -N ≤ k) (hk₁ : k ≤ N+1) (hl₀ : -N ≤ l) (hl₁ : l ≤ N+1) :
    p ((i+j-1).natAbs + (k+l-1).natAbs) (w i j) (w k l) := by
  apply all (p := fun d x => p ((i+j-1).natAbs + d) (w i j) x)
    _ (fun h g => right h g) hk₀ hk₁ hl₀ hl₁
  exact fun m a b => all (p := fun d x => p d x (P m))
    (fun i h g => base i m h g a b) (fun h g => left h g) hi₀ hi₁ hj₀ hj₁

theorem cell
    {q : ℕ → X → X → X → X → Prop}
    (base : ∀ i, -N ≤ i → i ≤ N →
      q 0 (lo (P i) (P (i+1))) (P i) (P (i+1)) (hi (P i) (P (i+1))))
    (down : ∀ {d a b A B x y z}, a = lo x y → b = lo y z →
      q d a x y A → q d b y z B → q (d+1) (lo a b) a b y)
    (up : ∀ {d a b A B x y z}, A = hi x y → B = hi y z →
      q d a x y A → q d b y z B → q (d+1) y A B (hi A B))
    {i j} (hi₀ : -N ≤ i) (hi₁ : i ≤ N) (hj₀ : -N ≤ j) (hj₁ : j ≤ N) :
    q (i+j).natAbs (w i j) (w i (j+1)) (w (i+1) j) (w (i+1) (j+1)) := by
  generalize he : (i+j).natAbs = d
  induction d generalizing i j with
  | zero =>
    rw [high _ _ _ (i := i+1) (j := j+1) (by omega), Int.add_sub_cancel, Int.add_sub_cancel,
      low _ _ _ (by omega), center _ _ _ (by omega), center _ _ _ (by omega)]
    exact base i hi₀ hi₁
  | succ d ih =>
    by_cases h : i+j < 0
    · rw [low _ _ _ (by omega)]
      exact down (low _ _ _ (by omega)) (low _ _ _ (by omega))
        (ih hi₀ hi₁ (by omega) (by omega) (by omega))
        (ih (by omega) (by omega) hj₀ hj₁ (by omega))
    · rw [high _ _ _ (i := i+1) (j := j+1) (by omega), Int.add_sub_cancel, Int.add_sub_cancel]
      have h₁ := ih (i := i-1) (by omega) (by omega) hj₀ hj₁ (by omega)
      have h₂ := ih (j := j-1) hi₀ hi₁ (by omega) (by omega) (by omega)
      rw [Int.sub_add_cancel] at h₁ h₂
      refine up ?_ ?_ h₁ h₂
      all_goals rw [high _ _ _ (by omega), Int.add_sub_cancel]

theorem reach
    {r : ℤ → ℤ → ℤ → ℤ → Prop}
    (refl : ∀ i j, -N ≤ i → i ≤ N → -N ≤ j → j ≤ N → r i j i j)
    (trans : ∀ {i j k l a b}, r i j k l → r k l a b → r i j a b)
    (step : ∀ i j, -N ≤ i → i ≤ N → -N ≤ j → j ≤ N →
      r i j (i+1) j ∧ r i j i (j+1))
    {i j k l} (hi : -N ≤ i) (hik : i ≤ k) (hk : k ≤ N)
    (hj : -N ≤ j) (hjl : j ≤ l) (hl : l ≤ N) :
    r i j k l := by
  induction l, hjl using Int.leInduction with
  | base =>
    induction k, hik using Int.leInduction with
    | base => exact refl _ _ hi hk hj hl
    | succ k hik ih =>
      exact trans (ih (by omega)) (step _ _ (hi.trans hik) (by omega) hj hl).1
  | succ l hjl ih =>
    exact trans (ih (by omega)) (step _ _ (hi.trans hik) hk (hj.trans hjl) (by omega)).2

variable [Lattice X]

structure Diamond (a b c d : X) : Prop where
  inf : b ⊓ c = a
  sup : b ⊔ c = d

namespace Diamond

variable {a b c d e f : X}

lemma ab (h : Diamond a b c d) : a ≤ b := h.inf ▸ inf_le_left

lemma bd (h : Diamond a b c d) : b ≤ d := h.sup ▸ le_sup_left

lemma flip (h : Diamond a b c d) : Diamond a c b d :=
  ⟨(inf_comm ..).trans h.inf, (sup_comm ..).trans h.sup⟩

lemma flat (h : a ≤ d) : Diamond a a d d := ⟨inf_eq_left.mpr h,sup_eq_right.mpr h⟩

lemma paste (h : Diamond a b c d) (k : Diamond c d e f) : Diamond a b e f :=
  ⟨by rw [← h.inf, ← k.inf, ← inf_assoc, inf_eq_left.mpr h.bd],
   by rw [← k.sup, ← h.sup, sup_assoc, sup_eq_right.mpr k.flip.ab]⟩

end Diamond

structure Tiles (N : ℤ) (W : ℤ → ℤ → X) : Prop where
  tile : ∀ i j, -N ≤ i → i ≤ N → -N ≤ j → j ≤ N →
    Diamond (W i j) (W i (j+1)) (W (i+1) j) (W (i+1) (j+1))

namespace Tiles

variable {W : ℤ → ℤ → X}

theorem mono (h : Tiles N W)
    {i j k l} (hi : -N ≤ i) (hik : i ≤ k) (hk : k ≤ N)
    (hj : -N ≤ j) (hjl : j ≤ l) (hl : l ≤ N) : W i j ≤ W k l :=
  reach (r := fun i j k l => W i j ≤ W k l) (fun _ _ _ _ _ _ => le_rfl)
    (fun g g' => g.trans g')
    (fun i j a b c d => ⟨(h.tile i j a b c d).flip.ab,(h.tile i j a b c d).ab⟩)
    hi hik hk hj hjl hl

theorem rectangle (h : Tiles N W)
    {i j k l} (hi : -N ≤ i) (hik : i ≤ k) (hk : k ≤ N)
    (hj : -N ≤ j) (hjl : j ≤ l) (hl : l ≤ N) :
    Diamond (W i j) (W i l) (W k j) (W k l) := by
  induction k, hik using Int.leInduction with
  | base => exact (Diamond.flat (h.mono hi le_rfl hk hj hjl hl)).flip
  | succ k hik ih =>
    apply (ih (by omega)).paste
    apply Diamond.flip
    clear ih
    induction l, hjl using Int.leInduction with
    | base =>
      exact (Diamond.flat (h.tile k j (hi.trans hik) (by omega) hj hl).flip.ab).flip
    | succ l hjl ih =>
      exact (ih (by omega)).paste
        (h.tile k l (hi.trans hik) (by omega) (hj.trans hjl) (by omega)).flip

theorem lattice (h : Tiles N W)
    {i j k l} (hi₀ : -N ≤ i) (hi₁ : i ≤ N) (hj₀ : -N ≤ j) (hj₁ : j ≤ N)
    (hk₀ : -N ≤ k) (hk₁ : k ≤ N) (hl₀ : -N ≤ l) (hl₁ : l ≤ N) :
    Diamond (W (min i k) (min j l)) (W i j) (W k l) (W (max i k) (max j l)) := by
  wlog hik : i ≤ k generalizing i j k l
  · rw [min_comm i,min_comm j,max_comm i,max_comm j]
    exact (this hk₀ hk₁ hl₀ hl₁ hi₀ hi₁ hj₀ hj₁ (by omega)).flip
  rw [min_eq_left hik, max_eq_right hik]
  rcases le_total j l with h'|h'
  · rw [min_eq_left h', max_eq_right h']
    exact Diamond.flat (h.mono hi₀ hik hk₁ hj₀ h' hl₁)
  · rw [min_eq_right h', max_eq_left h']
    exact h.rectangle hi₀ hik hk₁ hl₀ h' hj₁

end Tiles
end
end BSD.Ad.Stitch

/-! Sweep on edges ⇒ whole-grid deficiency bound.
Every horizontal (resp. vertical) unit edge pays the same deficiency,
using diamond-opposite transport in tandem with the anti-diagonal sweep.
Thus on a unit square both edge payments sum to the same fixed amount,
namely the diagonal deficiency of the central square.
For the PO application via the macro lattice. -/

namespace BSD.Ad.Stitch
public section

variable {ι : Type*} {u : Ultrafilter ι}
variable {X Z : Type*} [Lattice X]

@[expose] noncomputable def shortfall (f t : Z → X) (L : X → Dim u) (x y : Z) : Dim u :=
  L (f y) - L (f x ⊔ t y)

structure Shrinks (f t : Z → X) (L : X → Dim u) : Prop where
  strict : StrictMono L
  valve (x y) : L (x ⊔ y) + L (x ⊓ y) = L x + L y
  small (x) : t x ≤ f x
  scale (x y) : L (t x ⊔ t y) - L (t y) = L (f x ⊔ f y) - L (f y)

namespace Shrinks

variable {f t : Z → X} {L : X → Dim u} (h : Shrinks f t L)
variable {x y z : Z}
local notation "δ" => shortfall f t L

include h

lemma map_le (l : f x ≤ f y) : t x ≤ t y := by
  apply sup_eq_right.mp
  by_contra ne
  have := h.scale x y
  rw [sup_eq_right.mpr l] at this
  dlinarith [this,h.strict (lt_of_le_of_ne le_sup_right (Ne.symm ne))]

lemma map_diff (l : f x ≤ f y) : L (t y) - L (t x) = L (f y) - L (f x) :=
  by simpa only [sup_eq_left.mpr (h.map_le l), sup_eq_left.mpr l] using h.scale y x

lemma map_sup (l : f x ⊔ f y = f z) : t x ⊔ t y = t z := by
  have hx : f x ≤ f z := l ▸ le_sup_left
  have hy : f y ≤ f z := l ▸ le_sup_right
  by_contra ne
  have := h.scale x y
  rw [l] at this
  dlinarith [this, h.map_diff hy,
    h.strict ((sup_le (h.map_le hx) (h.map_le hy)).lt_of_ne ne)]

lemma self (x : Z) : δ x x = 0 := by
  rw [shortfall, sup_eq_left.mpr (h.small x), sub_self]

lemma subadd (a : f x ≤ f y) (b : f y ≤ f z) :
    δ x z ≤ δ x y + δ y z := by
  have p := h.valve (f x ⊔ t z) (f y)
  have m : f x ⊔ t y ≤ (f x ⊔ t z) ⊓ f y :=
    le_inf (sup_le_sup_left (h.map_le b) _) (sup_le a (h.small y))
  have s : f x ⊔ t z ⊔ f y = f y ⊔ t z := by
    rw [sup_right_comm, sup_eq_right.mpr a]
  rw [s] at p
  unfold shortfall
  dlinarith [p, h.strict.monotone m]

variable {a : Z}

omit h in
private lemma meet {p q : X}
    (d : Diamond (f a) (f x) (f y) (f z))
    (pl : f a ≤ p) (ph : p ≤ f x) (ql : f a ≤ q) (qh : q ≤ f y) :
    p ⊓ q = f a :=
  le_antisymm ((inf_le_inf ph qh).trans (le_of_eq d.inf)) (le_inf pl ql)

lemma opp (d : Diamond (f a) (f x) (f y) (f z)) :
    δ a x = δ y z := by
  have p := h.valve (f x) (f y)
  rw [d.inf, d.sup] at p
  have q := h.valve (f a ⊔ t x) (f y)
  have s : f a ⊔ t x ⊔ f y = f y ⊔ t z := by
    rw [sup_right_comm, sup_eq_right.mpr d.flip.ab, ← h.map_sup d.sup,
      ← sup_assoc, sup_eq_left.mpr ((h.small y).trans le_sup_left)]
  rw [meet d le_sup_left (sup_le d.ab (h.small x)) d.flip.ab le_rfl, s] at q
  unfold shortfall
  dlinarith [p,q]

lemma paste (d : Diamond (f a) (f x) (f y) (f z)) :
    δ a z = δ a x + δ a y := by
  have p := h.valve (f x) (f y)
  rw [d.inf, d.sup] at p
  have q := h.valve (f a ⊔ t x) (f a ⊔ t y)
  have s : f a ⊔ t x ⊔ (f a ⊔ t y) = f a ⊔ t z := by
    rw [← sup_assoc, sup_eq_left.mpr le_sup_left, sup_assoc, h.map_sup d.sup]
  rw [meet d le_sup_left (sup_le d.ab (h.small x))
    le_sup_left (sup_le d.flip.ab (h.small y)), s] at q
  unfold shortfall
  dlinarith [p,q]

private lemma block {b c d e g j k m : Z}
    (p : Diamond (f a) (f d) (f b) (f e))
    (q : Diamond (f b) (f e) (f c) (f g))
    (r : Diamond (f d) (f j) (f e) (f k))
    (s : Diamond (f e) (f k) (f g) (f m))
    (hor : δ d e = δ b c)
    (ver : δ d j = δ b e) :
    δ a e = δ e m := by
  rw [h.paste p, h.paste s, h.opp p, h.opp p.flip, hor, ← ver, h.opp r, h.opp q.flip]

theorem corners {N : ℤ} (n : 1 ≤ N) (W : ℤ → ℤ → Z)
    (D : Tiles N (fun i j => f (W i j)))
    (shift : ∀ i j k l, -N ≤ i → i < N → -N ≤ j → j < N →
      -N ≤ k → k < N → -N ≤ l → l < N →
      δ (W i (j+1)) (W k (l+1)) = δ (W (i+1) j) (W (k+1) l)) :
    δ (W (-N) (-N)) (W N N) ≤ (2*N) • δ (W 0 0) (W 1 1) := by
  let diag (i : ℤ) := δ (W i i) (W (i+1) (i+1))
  have eq (i : ℤ) (lo : -N ≤ i) (hi : i < N) : diag (-N) = diag i := by
    induction i, lo using Int.leInduction with
    | base => rfl
    | succ i lo ih =>
      rw [ih (by omega)]
      have f₁ := le_of_lt (show i < N by omega)
      have f₂ : -N ≤ i+1 := by omega
      apply h.block
        (D.tile i i lo f₁ lo f₁)
        (D.tile (i+1) i f₂ hi.le lo f₁)
        (D.tile i (i+1) lo f₁ f₂ hi.le)
        (D.tile (i+1) (i+1) f₂ hi.le f₂ hi.le)
      · apply shift <;> omega
      · apply shift <;> omega
  have cen := eq 0 (by omega) (by omega)
  have bound (i : ℤ) (lo : -N ≤ i) (hi : i ≤ N) :
      δ (W (-N) (-N)) (W i i) ≤ (N+i) • diag 0 := by
    induction i, lo using Int.leInduction with
    | base => rw [h.self, add_neg_cancel, zero_smul]
    | succ i lo ih =>
      have l : i < N := by omega
      apply le_trans (h.subadd
        (D.mono le_rfl lo l.le le_rfl lo l.le)
        (D.mono lo (by omega) hi lo (by omega) hi))
      rw [← add_assoc, add_smul, one_smul]
      exact add_le_add (ih l.le) (le_of_eq (((eq i lo l).symm).trans cen))
  rw [two_mul]
  exact bound N (by omega) le_rfl

end Shrinks
end
end BSD.Ad.Stitch

/-! Resolved square calculus (Ad G.7–8).

A `Facet` is an exact unit square retained through a given lens,
including the edge squared distances. No purity needed.
The propagation argument uses only *old* sides and
a transverse cost lower bound; the lens at which this is measured
becomes the retaining lens for the new facet.
-/

public section
noncomputable section

namespace BSD.Ad.Macro.Obj

open Stitch

variable {ι : Type} {e : Macro ι} {X Y Z : ι → Type}
variable [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)]
variable [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)]
variable [∀ i, AddCommGroup (Z i)] [∀ i, Finite (Z i)]

/-- Side with prescribed length gap and squared distance. -/
structure Pin (T : ℝ) (x y : e.Obj X) : Prop where
  le : x ≤ y
  len : y.len - x.len = ↑T
  sq : x.d2 y = ↑(T^2)

/-- Square exact in full, retained by the lens. Slots bottom, left, right, top. -/
structure Facet (T : ℝ) (F : e.Obj X → e.Obj Y) (a x y b : e.Obj X) : Prop
    extends Diamond a x y b where
  left : Pin T a x
  right : Pin T a y
  sharp : Sharp F a b

variable {F : e.Obj X → e.Obj Y} {a b x y : e.Obj X} {T : ℝ}

lemma Pin.D (h : Pin T x y) : y.D x = ↑T := by rw [D_of_ge h.le,h.len]

lemma Pin.opp (h : Pin T a x) (d : Diamond a x y b) : Pin T y b := by
  rcases d with ⟨rfl,rfl⟩
  exact ⟨le_sup_right,by dlinarith [h.len,valuation x y], by rw [← d2_opposite,h.sq]⟩

lemma Pin.focus (h : Pin T x y) (hf : Lens F) (hs : Sharp F x y) :
    Pin T (F x) (F y) :=
  ⟨hf.mono h.le,hs.len.trans h.len,(hf.square hs).trans h.sq⟩

namespace Facet
section

variable (h : Facet T F a x y b)
include h

lemma swap : Facet T F a y x b :=
  ⟨h.toDiamond.flip,h.right,h.left,h.sharp⟩

lemma left_top : Pin T x b := h.right.opp h.toDiamond.flip
lemma right_top : Pin T y b := h.left.opp h.toDiamond

lemma change {G : e.Obj X → e.Obj Z} (hs : Sharp G a b) :
    Facet T G a x y b :=
  ⟨h.toDiamond,h.left,h.right,hs⟩

variable (hf : Lens F)
include hf

lemma sharp_left : Sharp F a x :=
  hf.sub h.sharp le_rfl h.left.le h.left_top.le

lemma sharp_right : Sharp F a y :=
  hf.sub h.sharp le_rfl h.right.le h.right_top.le

lemma lo_left : (F a).d2 (F x) = ↑(T^2) :=
  (hf.square (h.sharp_left hf)).trans h.left.sq

lemma lo_right : (F a).d2 (F y) = ↑(T^2) :=
  (hf.square (h.sharp_right hf)).trans h.right.sq

lemma hi_left : (F x).d2 (F b) = ↑(T^2) :=
  (hf.square (hf.sub h.sharp h.left.le h.left_top.le le_rfl)).trans h.left_top.sq

lemma hi_right : (F y).d2 (F b) = ↑(T^2) :=
  (hf.square (hf.sub h.sharp h.right.le h.right_top.le le_rfl)).trans h.right_top.sq

end

private lemma via (hy : x ≤ y.shift T) (ht : 0 ≤ T) :
    (x ⊓ y).d2 x ≤ T • x.D y := by
  rw [D_len_inf]
  exact d2_bound_ord inf_le_left (by rw [inf_shift]; exact le_inf (x.le_shift ht) hy)

private lemma bound (hxy : x ≤ y.shift T) (hyx : y ≤ x.shift T) (ht : 0 ≤ T) :
    x.d2 y ≤ T • (x.D y + y.D x) := by
  rw [d2_via_inf,smul_add]
  exact add_le_add (via hxy ht) (by rw [inf_comm]; exact via hyx ht)

section

variable (hF : Lens F) (ht : 0 < T)
variable (hxy : x ≤ y.shift T) (hyx : y ≤ x.shift T)
variable (cross : (↑(T^2) : Dim e.u) + ↑(T^2) ≤ (F x).d2 (F y))

include hF ht hxy hyx cross

/-- Transverse distance lower bound forces both saturation and length retention. -/
lemma force (dx : x.D y ≤ ↑T) (dy : y.D x ≤ ↑T) :
    Facet T F (x ⊓ y) x y (x ⊔ y) := by
  have dl : (↑T : Dim e.u) + ↑T ≤ (F x).D (F y) + (F y).D (F x) := by
    apply (smul_le_smul_iff_of_pos_left ht).mp
    apply le_trans _ (bound _ _ ht.le)
    · dlinarith [cross]
    · exact (hF.mono hxy).trans_eq (hF.shift ..)
    · exact (hF.mono hyx).trans_eq (hF.shift ..)
  have ex : x.D y = ↑T := by dlinarith [dl,dx,dy,hF.D_le x y,hF.D_le y x]
  have ey : y.D x = ↑T := by dlinarith [dl,dx,dy,hF.D_le x y,hF.D_le y x]

  have up := via hxy ht.le
  have up' := via hyx ht.le
  have lo := cross.trans (hF.d2_le ..)
  rw [ex] at up; rw [ey,inf_comm] at up'
  rw [d2_via_inf] at lo

  refine ⟨⟨rfl,rfl⟩,⟨inf_le_left, (D_len_inf ..).symm.trans ex, ?_⟩,
    ⟨inf_le_right, by rw [inf_comm,← D_len_inf,ey], ?_⟩, ?_⟩
  · dlinarith [up,up',lo]
  · dlinarith [up,up',lo]

  have mm : F (x ⊓ y) ≤ F x ⊓ F y := le_inf (hF.mono inf_le_left) (hF.mono inf_le_right)
  have jj : F y ⊔ F x ≤ F (x ⊔ y) := sup_le (hF.mono le_sup_right) (hF.mono le_sup_left)
  have p := D_len_sup y x
  rw [sup_comm] at p
  rw [D_len_inf,D_len_sup] at dl
  have ord : x ⊓ y ≤ x ⊔ y := inf_le_left.trans le_sup_left
  exact ⟨ord,by dlinarith [len_mono mm,len_mono jj,p,ex,ey,dl,D_len_inf x y,hF.len_le ord]⟩

lemma down (l : Pin T x b) (r : Pin T y b) :
    Facet T F (x ⊓ y) x y b := by
  have d := force hF ht hxy hyx cross
    ((D_mono l.le le_rfl).trans_eq r.D) ((D_mono r.le le_rfl).trans_eq l.D)
  have hb : x ⊔ y = b :=
    eq_of_len (sup_le l.le r.le) (by dlinarith [l.len,d.left_top.len])
  rwa [hb] at d

lemma up (l : Pin T a x) (r : Pin T a y) :
    Facet T F a x y (x ⊔ y) := by
  have d := force hF ht hxy hyx cross
    ((D_mono le_rfl r.le).trans_eq l.D) ((D_mono le_rfl l.le).trans_eq r.D)
  have ha : a = x ⊓ y :=
    eq_of_len (le_inf l.le r.le) (by dlinarith [l.len,d.left.len])
  rwa [ha]

end

end Facet

lemma Sharp.glue (h : Sharp F x a) (h' : Sharp F a y) : Sharp F x y :=
  ⟨h.le.trans h'.le,by dlinarith [h.len,h'.len]⟩

lemma facets_to_grid {N : ℤ} (n : 0 ≤ N) (hF : Lens F)
    {W : ℤ → ℤ → e.Obj X}
    (h : ∀ i j, -N ≤ i → i ≤ N → -N ≤ j → j ≤ N →
      Facet T F (W i j) (W i (j+1)) (W (i+1) j) (W (i+1) (j+1))) :
    Tiles N W ∧
    (∀ i j, -N ≤ i → i ≤ N → -N ≤ j → j ≤ N →
      (W i j).len = (W 0 0).len + ↑(T * (i+j : ℝ))) ∧
    Sharp F (W (-N) (-N)) (W N N) := by
  let lag (i j : ℤ) := (W i j).len - ↑(T * (i+j : ℝ))
  let p (i j k l : ℤ) := lag i j = lag k l ∧ Sharp F (W i j) (W k l)
  have hb : -N ≤ 0 := by omega
  have claim (i j) (a : -N ≤ i) (b : i ≤ N) (c : -N ≤ j) (d : j ≤ N) :
      p (-N) (-N) i j := by
    refine reach (r := p)
      (fun _ _ _ _ _ _ => ⟨rfl,le_rfl,by simp⟩)
      (fun h₁ h₂ => ⟨h₁.1.trans h₂.1,h₁.2.glue h₂.2⟩) ?_
      le_rfl a b le_rfl c d
    intro k l u v r s
    have g := h k l u v r s
    refine ⟨⟨?_,g.sharp_right hF⟩,⟨?_,g.sharp_left hF⟩⟩
    · dsimp [lag]; push_cast; dlinarith [g.right.len]
    · dsimp [lag]; push_cast; dlinarith [g.left.len]

  refine ⟨⟨fun i j a b c d => (h i j a b c d).toDiamond⟩, ?_,
    (claim N N (by omega) le_rfl (by omega) le_rfl).2⟩
  intro i j a b c d
  have eq := (claim i j a b c d).1.symm.trans (claim 0 0 hb n hb n).1
  simpa [lag,sub_eq_iff_eq_add] using eq

end BSD.Ad.Macro.Obj

end
end
end OAI.NumberTheory.BirchSwinnertonDyer
