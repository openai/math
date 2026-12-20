module

public import OAI.NumberTheory.BSD.C02.Rack
public import OAI.NumberTheory.BSD.C02.Fence.Slots
public import OAI.NumberTheory.BSD.C02.Win.Defs
public import OAI.NumberTheory.HeckeWeil.AR.Solar

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.BSD.C02

open HeckeWeil AR G

universe u v

/-- A system of BT spaces indexed by layout and row set. -/
structure RowWeb (I : Type u) {Site : Type} (C : Catalog Site) where
  Pt : Rack C → Row I → Type 1
  [bt : ∀ R A, BT (Pt R A)]
  rate_one (R A) : Axis.rate (Pt R A) = 1

  move {R S A B} : Rack.Iso R S → Row.Iso A B → Pt R A → Pt S B
  ten {R S A B} : Pt R A → Pt S B → Pt (R*S) (A*B)

  move_refl {R A} (x : Pt R A) : move (.refl R) (.refl A) x = x
  move_trans {R S T : Rack C} {A B D : Row I} (e : R.Iso S) (f : S.Iso T)
      (a : A.Iso B) (b : B.Iso D) (x : Pt R A) :
    move (e.trans f) (a.trans b) x = move f b (move e a x)
  move_prod {R S T U : Rack C} {A B D E : Row I} (e : R.Iso T) (f : S.Iso U)
      (a : A.Iso D) (b : B.Iso E) (x : Pt R A) (y : Pt S B) :
    move (e.prod f) (a.prod b) (ten x y) = ten (move e a x) (move f b y)
  move_swap {R S A B} (x : Pt R A) (y : Pt S B) :
    move (.swap R S) (Row.prodComm A B) (ten x y) = ten y x
  move_assoc {R S T A B D} (x : Pt R A) (y : Pt S B) (z : Pt T D) :
    move (.assoc R S T) (Row.prodAssoc A B D) (ten (ten x y) z) = ten x (ten y z)
  move_rightUnit {R A} (x : Pt R A) :
    move (.rightUnit R) (Row.prodUnit A) (ten x 0) = x

  move_zero {R S : Rack C} {A B : Row I} (e : R.Iso S) (a : A.Iso B) :
    move e a 0 = 0
  move_inf {R S : Rack C} {A B : Row I} (e : R.Iso S) (a : A.Iso B) (x y : Pt R A) :
    move e a (x ⊓ y) = move e a x ⊓ move e a y
  move_shift {R S : Rack C} {A B : Row I} (e : R.Iso S) (a : A.Iso B) (x : Pt R A) (s) :
    move e a (shift x s) = shift (move e a x) s
  dist_move {R S : Rack C} {A B : Row I} (e : R.Iso S) (a : A.Iso B) (x y : Pt R A) :
    dist (move e a x) (move e a y) = dist x y

  ten_zero (R S A B) : ten (0 : Pt R A) (0 : Pt S B) = 0
  inf_ten {R S A B} (x x' : Pt R A) (y : Pt S B) :
    ten (x ⊓ x') y = ten x y ⊓ ten x' y
  sup_ten {R S A B} (x x' : Pt R A) (y : Pt S B) :
    ten (x ⊔ x') y = ten x y ⊔ ten x' y
  shift_ten {R S A B} (x : Pt R A) (s) (y : Pt S B) :
    ten (shift x s) y = shift (ten x y) s
  dist_ten_r {R S A B} (x x' : Pt R A) (y : Pt S B) :
    dist (ten x y) (ten x' y) = dist x x'

attribute [instance] RowWeb.bt

variable {I : Type u} {Site : Type} {C : Catalog Site}

instance : CoeFun (RowWeb I C) (fun _ => Rack C → Row I → Type 1) := ⟨RowWeb.Pt⟩

namespace RowWeb
variable (W : RowWeb I C) {R S : Rack C} {A B : Row I}

abbrev o (R A) : W R A := 0

abbrev reindex : A.Iso B → W R A → W R B := W.move (.refl R)

/-- `ten` when the first layout is empty. -/
def ltensor (x : W 1 A) (y : W R B) : W R (A*B) :=
  W.move (.leftUnit R) (.refl _) (W.ten x y)

/-- Add a layout, padding by the origin on that layout. -/
def pad (R : Rack C) (x : W 1 A) : W R A :=
  W.move (.leftUnit R) (Row.prodUnit A) (W.ten x (W.o R 1))

/-- Orthogonality across tensor factors, the consequence of convolution
(together with the distance formula on tight spaces) we need here. -/
class Orthogonal : Prop where
  sq {R S : Rack C} {A B : Row I} (x x' : W R A) (y y' : W S B) :
    dist (W.ten x y) (W.ten x' y') ^ 2 =
      dist x x' ^ 2 + dist y y' ^ 2 + 2 * (len x - len x') * (len y - len y')

end RowWeb

namespace Row

/-- Simultaneous permutation of copies, and reindexing separately per copy. -/
def copyIso (K L : Slot) {A B : Row I} (e : K ≃ L) (a : K → A.Iso B) :
    Iso (K.row * A) (L.row * B) := fun i =>
  { toFun := fun x => (e x.1, a x.1 i x.2)
    invFun := fun y => (e.symm y.1, (a (e.symm y.1) i).symm y.2)
    left_inv := by rintro ⟨k,x⟩; simp
    right_inv := by rintro ⟨l,y⟩; simp }

abbrev copyPerm (K L : Slot) (A : Row I) (e : K ≃ L) :
    Iso (K.row * A) (L.row * A) :=
  Iso.prod (fun _ => e) (.refl A)

/-- Exchange outer two rows. -/
abbrev prodExch (A B D : Row I) :
    Iso (A*(B*D)) (B*(A*D)) :=
  (prodAssoc _ _ _).symm.trans (((prodComm A B).prod (.refl D)).trans (prodAssoc _ _ _))
end Row

namespace RowWeb
variable (W : RowWeb I C)

class TrayData where
  stack (K : Slot) {R A} : (K → W R A) → W R (K.row * A)
  mix (K : Slot) {R A} : K.GLQ → W R (K.row * A) → W R (K.row * A)

section
variable [TrayData W] {R : Rack C} {A : Row I}

abbrev stack (K : Slot) : (K → W R A) → W R (K.row * A) :=
  TrayData.stack K
abbrev mix (K : Slot) : K.GLQ → W R (K.row * A) → W R (K.row * A) :=
  TrayData.mix K

abbrev diag (K : Slot) (x : W R A) : W R (K.row * A) :=
  W.stack K (fun _ => x)

/-- Two-element slot for the shear identity. -/
abbrev duo : Slot := .ofSlots Slots.two

abbrev pairStack (x y : W R A) : W R (duo.row * A) :=
  W.stack duo (fun | false => x | true => y)
abbrev shear (x y : W R A) : W R (duo.row * A) :=
  W.mix duo Slots.boolShear (W.pairStack x y)

/-- Mix a slot directly, not its stack register. -/
def stir (K : Slot) (g : K.GLQ) (x : W R K.row) : W R K.row :=
  W.reindex (Row.prodUnit _) (W.mix K g (W.reindex (Row.prodUnit _).symm x))

end

/-- Uniform direct sums and rational mixtures. -/
class Trays [TrayData W] : Prop where
  stack_inf (K : Slot) {R A} (x y : K → W R A) :
    W.stack K (fun k => x k ⊓ y k) = W.stack K x ⊓ W.stack K y
  stack_sup (K : Slot) {R A} (x y : K → W R A) :
    W.stack K (fun k => x k ⊔ y k) = W.stack K x ⊔ W.stack K y
  stack_shift (K : Slot) {R A} (x : K → W R A) (s) :
    W.stack K (fun k => shift (x k) s) = shift (W.stack K x) s
  dist_stack (K : Slot) {R A} (x y : K → W R A) :
    dist (W.stack K x) (W.stack K y) ^ 2 = (∑ k, dist (x k) (y k) ^ 2) / Fintype.card K
  stack_const (K : Slot) {R A} (x : W R A) :
    W.stack K (fun _ => x) = W.ltensor (W.o 1 K.row) x
  stack_ten (K : Slot) {R S A B} (x : K → W R A) (y : W S B) :
    W.reindex (Row.prodAssoc K.row A B) (W.ten (W.stack K x) y) =
      W.stack K (fun k => W.ten (x k) y)
  move_stack (K L : Slot) {R S : Rack C} {A B : Row I} (e : R.Iso S) (p : K ≃ L)
      (a : K → A.Iso B) (x : K → W R A) :
    W.move e (Row.copyIso K L p a) (W.stack K x) =
      W.stack L (fun l => W.move e (a (p.symm l)) (x (p.symm l)))
  fuse_stack (K L : Slot) {R A} (x : K → L → W R A) :
    W.reindex (Row.prodAssoc K.row L.row A).symm (W.stack K (fun k => W.stack L (x k))) =
      W.stack (K*L) (fun p => x p.1 p.2)

  mix_id (K : Slot) {R A} (x : W R (K.row * A)) :
    W.mix K (.refl ..) x = x
  mix_trans (K : Slot) {R A} (g h : K.GLQ) (x : W R (K.row * A)) :
    W.mix K (g.trans h) x = W.mix K h (W.mix K g x)
  mix_inf (K : Slot) {R A} (g : K.GLQ) (x y : W R (K.row * A)) :
    W.mix K g (x ⊓ y) = W.mix K g x ⊓ W.mix K g y
  mix_shift (K : Slot) {R A} (g : K.GLQ) (x : W R (K.row * A)) (s) :
    W.mix K g (shift x s) = shift (W.mix K g x) s
  dist_mix (K : Slot) {R A} (g : K.GLQ) (x y : W R (K.row * A)) :
    dist (W.mix K g x) (W.mix K g y) = dist x y
  mix_move (K : Slot) {R S : Rack C} {A B : Row I} (g : K.GLQ) (e : R.Iso S) (a : A.Iso B)
      (x : W R (K.row * A)) :
    W.mix K g (W.move e (.prod (.refl K.row) a) x) =
      W.move e (.prod (.refl K.row) a) (W.mix K g x)
  mix_ten (K : Slot) {R S A B} (g : K.GLQ) (x : W R (K.row * A)) (y : W S B) :
    W.mix K g (W.reindex (Row.prodAssoc K.row A B) (W.ten x y)) =
      W.reindex (Row.prodAssoc K.row A B) (W.ten (W.mix K g x) y)
  mix_stack (K L : Slot) {R A} (g : K.GLQ) (x : L → W R (K.row * A)) :
    W.mix K g (W.reindex (Row.prodExch L.row K.row A) (W.stack L x)) =
      W.reindex (Row.prodExch L.row K.row A) (W.stack L (fun l => W.mix K g (x l)))
  mix_const (K : Slot) {R A} (g : K.GLQ) (x : W R A) :
    W.mix K g (W.stack K (fun _ => x)) = W.stack K (fun _ => x)
  mix_only (K : Slot) {R A} (g : K.GLQ) (i j : K) (hg : K.slots.Single g i j)
      (x u : W R A) (h : u ≤ x) :
    W.mix K g (W.stack K (K.slots.only i x u)) = W.stack K (K.slots.only j x u)
  shear_elim {R A} (x y u v : W R A) (h₁ : u ≤ x) (h₂ : u ≤ y) (h₃ : x ≤ v) (h₄ : y ≤ v) :
    W.shear x y ⊓ W.pairStack v u = W.pairStack (x ⊓ y) u ∧
      W.shear x y ⊔ W.pairStack v u = W.pairStack v (x ⊔ y)

/-- Window conditions akin to `BSD.C02.Windows`. The representation condition is
phrased for any `Win.Box` embedded in our window (easier for transfer to the
fixed-point space). -/
class Windowed [TrayData W] : Prop where
  axis {R A} (K : Slot) (i : K) {x y : W R A} {z : W R (K.row * A)} :
    W.diag K x ≤ z → z ≤ W.stack K (K.slots.only i y x) →
      ∃ a, W.stack K (K.slots.only i a x) = z
  mix_fuse (K L : Slot) {R A} (g : K.GLQ) (x : W R (K.row * (L.row * A))) :
    W.reindex (Row.prodAssoc K.row L.row A).symm (W.mix K g x) =
      W.mix (K * L) (Win.outer K.slots L.slots g) (W.reindex (Row.prodAssoc K.row L.row A).symm x)
  rep {R A} {x y : W R A} (h : x ≤ y) (B : Win.Box.{1})
      (e : ∀ K : Slot, B K.slots → W R (K.row * A))
      (inj : ∀ K, Function.Injective (e K))
      (bot : ∀ K, e K ⊥ = W.diag K x)
      (top : ∀ K, e K ⊤ = W.diag K y)
      (inf : ∀ K u v, e K (u ⊓ v) = e K u ⊓ e K v)
      (sup : ∀ K u v, e K (u ⊔ v) = e K u ⊔ e K v)
      (mix : ∀ K g u, e K (B.mix K.slots g u) = W.mix K g (e K u))
      (perm : ∀ (K L : Slot) p u, e L (B.perm K.slots L.slots p u) =
        W.reindex (Row.copyPerm K L A p) (e K u))
      (block : ∀ (K L : Slot) u, e (K*L) (B.block K.slots L.slots u) =
        W.reindex (Row.prodAssoc K.row L.row A).symm (W.stack K (fun k => e L (u k)))) :
    Nonempty (Win.Box.Rep B)

end RowWeb

/-! ## Pullback -/

namespace RowWeb

variable (W : RowWeb I C) {J : Type v} (f : I → J)

-- Need explicit helper iso pull to control unification.
abbrev pullIso {A B : Row J} (e : A.Iso B) : Row.Iso (A ∘ f) (B ∘ f) :=
  fun i => e (f i)

/-- Reindex the row family. -/
@[implicit_reducible]
def pull : RowWeb J C where
  Pt R A := W R (A ∘ f)
  move e a := W.move e (pullIso f a)
  ten x y := W.ten x y
  rate_one R A := W.rate_one R (A ∘ f)
  move_refl x := W.move_refl x
  move_trans e g a b x := W.move_trans e g (pullIso f a) (pullIso f b) x
  move_prod e g a b x y := W.move_prod e g (pullIso f a) (pullIso f b) x y
  move_swap x y := W.move_swap x y
  move_assoc x y z := W.move_assoc x y z
  move_rightUnit x := W.move_rightUnit x
  move_zero e a := W.move_zero e (pullIso f a)
  move_inf e a := W.move_inf e (pullIso f a)
  move_shift e a := W.move_shift e (pullIso f a)
  dist_move e a := W.dist_move e (pullIso f a)
  ten_zero R S A B := W.ten_zero R S (A ∘ f) (B ∘ f)
  inf_ten x y z := W.inf_ten x y z
  sup_ten x y z := W.sup_ten x y z
  shift_ten x s y := W.shift_ten x s y
  dist_ten_r x y z := W.dist_ten_r x y z

instance [Orthogonal W] : Orthogonal (W.pull f) where
  sq {R S A B} := Orthogonal.sq (W := W) (R := R) (S := S) (A := A ∘ f) (B := B ∘ f)

instance [TrayData W] : TrayData (W.pull f) where
  stack K {R A} := W.stack K (R := R) (A := A ∘ f)
  mix K {R A} := W.mix K (R := R) (A := A ∘ f)

instance [TrayData W] [Trays W] : Trays (W.pull f) where
  stack_inf K {R A} :=
    Trays.stack_inf (W := W) (R := R) (A := A ∘ f) K
  stack_sup K {R A} :=
    Trays.stack_sup (W := W) (R := R) (A := A ∘ f) K
  stack_shift K {R A} :=
    Trays.stack_shift (W := W) (R := R) (A := A ∘ f) K
  dist_stack K {R A} :=
    Trays.dist_stack (W := W) (R := R) (A := A ∘ f) K
  stack_const K {R A} :=
    Trays.stack_const (W := W) (R := R) (A := A ∘ f) K
  stack_ten K {R S A B} :=
    Trays.stack_ten (W := W) (R := R) (S := S) (A := A ∘ f) (B := B ∘ f) K
  move_stack K L {R S A B} e p a :=
    Trays.move_stack (W := W) (R := R) (S := S) (A := A ∘ f) (B := B ∘ f) K L
      e p (fun k => pullIso f (a k))
  fuse_stack K L {R A} :=
    Trays.fuse_stack (W := W) (R := R) (A := A ∘ f) K L
  mix_id K {R A} :=
    Trays.mix_id (W := W) (R := R) (A := A ∘ f) K
  mix_trans K {R A} :=
    Trays.mix_trans (W := W) (R := R) (A := A ∘ f) K
  mix_inf K {R A} :=
    Trays.mix_inf (W := W) (R := R) (A := A ∘ f) K
  mix_shift K {R A} :=
    Trays.mix_shift (W := W) (R := R) (A := A ∘ f) K
  dist_mix K {R A} :=
    Trays.dist_mix (W := W) (R := R) (A := A ∘ f) K
  mix_move K {R S A B} g e a :=
    Trays.mix_move (W := W) (R := R) (S := S) (A := A ∘ f) (B := B ∘ f) K
      g e (pullIso f a)
  mix_ten K {R S A B} :=
    Trays.mix_ten (W := W) (R := R) (S := S) (A := A ∘ f) (B := B ∘ f) K
  mix_stack K L {R A} :=
    Trays.mix_stack (W := W) (R := R) (A := A ∘ f) K L
  mix_const K {R A} :=
    Trays.mix_const (W := W) (R := R) (A := A ∘ f) K
  mix_only K {R A} :=
    Trays.mix_only (W := W) (R := R) (A := A ∘ f) K
  shear_elim {R A} := Trays.shear_elim (W := W) (R := R) (A := A ∘ f)

instance [TrayData W] [Windowed W] : Windowed (W.pull f) where
  axis {R A} := Windowed.axis (W := W) (R := R) (A := A ∘ f)
  mix_fuse K L {R A} := Windowed.mix_fuse (W := W) (R := R) (A := A ∘ f) K L
  rep {R A} := Windowed.rep (W := W) (R := R) (A := A ∘ f)

end RowWeb

/-- Some interfaces work on an admissible class of rows. -/
structure Roster (I : Type u) where
  allows : Row I → Prop
  slot (K : Slot) : allows K.row
  mul {A B} : allows A → allows B → allows (A*B)

namespace Assign

variable {Ω : Type v} (W : Ω → RowWeb I C)

/-- Predicates for common points (on fixed finite rows). -/
abbrev CommonPred := ∀ {R : Rack C} {K : Slot}, (∀ ω, W ω R K.row) → Prop

/-- Properties required of the common-point predicate. -/
structure CommonLaws [∀ ω, (W ω).TrayData] (common : CommonPred W) : Prop where
  zero (R : Rack C) (K : Slot) : common (R := R) (K := K) (fun _ => 0)
  move {R S : Rack C} (e : R.Iso S) (K L : Slot) (p : K ≃ L) {x : ∀ ω, W ω R K.row} :
    common x → common (K := L) (fun ω => (W ω).move e (fun _ => p) (x ω))
  ten {R S : Rack C} {K L : Slot} {x : ∀ ω, W ω R K.row} {y : ∀ ω, W ω S L.row} :
    common x → common y → common (K := K*L) (fun ω => (W ω).ten (x ω) (y ω))
  stack {R : Rack C} (K : Slot) {L : Slot} (x : K → ∀ ω, W ω R L.row) :
    (∀ k, common (x k)) → common (K := K*L) (fun ω => (W ω).stack K (fun k => x k ω))
  len_eq {R : Rack C} {K : Slot} {x : ∀ ω, W ω R K.row} :
    common x → ∀ ω ω', len (x ω) = len (x ω')
  dist_eq {R : Rack C} {K : Slot} {x y : ∀ ω, W ω R K.row} :
    common x → common y → ∀ ω ω', dist (x ω) (y ω) = dist (x ω') (y ω')

/-- Family of paths. We use paths, not `Tits`, in this interface. -/
abbrev Paths (A : Row I) := ∀ ω, ℝ → W ω 1 A

/-- Test-ray predicate. -/
abbrev TestPred := ∀ {A}, Paths W A → Prop

/-- Predicate for rays with a promised bound. -/
abbrev VowPred := ∀ {A}, Paths W A → ℝ → Prop

variable (ρ : Roster I)

/-- Properties required of the test predicate. -/
structure TestLaws [∀ ω, (W ω).TrayData] (test : TestPred W) : Prop where
  scalar {A} (h : ρ.allows A) (c : ℝ) :
    test (A := A) (fun _ t => shift 0 (c * max t 0))
  reindex {A B} (hA : ρ.allows A) (hB : ρ.allows B) (a : A.Iso B) {x : Paths W A} :
    test x → test (fun ω t => (W ω).reindex a (x ω t))
  tensor {A B} (hA : ρ.allows A) (hB : ρ.allows B) {x : Paths W A} {y : Paths W B} :
    test x → test y → test (fun ω t => (W ω).ltensor (x ω t) (y ω t))
  stack (K : Slot) {A} (hA : ρ.allows A) (x : K → Paths W A) :
    (∀ k, test (x k)) → test (fun ω t => (W ω).stack K (fun k => x k ω t))
  mix (K : Slot) {A} (hA : ρ.allows A) (g : K.GLQ) {x : Paths W (K.row * A)} :
    test x → test (fun ω t => (W ω).mix K g (x ω t))
  dil {A} (hA : ρ.allows A) {x : Paths W A} {s : ℝ} (hs : 0 < s) :
    test x → test (fun ω t => x ω (s * t))

/-- Properties required of families of specified rays. -/
structure VowLaws (test : TestPred W) (vow : VowPred W) : Prop where
  of_test {A} (hA : ρ.allows A) {x : Paths W A} :
    test x → vow x 0
  tensor {A B} (hA : ρ.allows A) (hB : ρ.allows B) {x : Paths W A} {y : Paths W B} {c d} :
    vow x c → vow y d → vow (fun ω t => (W ω).ltensor (x ω t) (y ω t)) (c + d)
  dil {A} (hA : ρ.allows A) {x : Paths W A} {c} {s : ℝ} (hs : 0 < s) :
    vow x c → vow (fun ω t => x ω (s * t)) (s * c)
  nonneg {A} (hA : ρ.allows A) {x : Paths W A} {c} :
    vow x c → 0 ≤ c
  isRay {A} (hA : ρ.allows A) {x : Paths W A} {c} :
    vow x c → ∀ ω, IsRay (x ω)
  nonpos {A} (hA : ρ.allows A) {x : Paths W A} {c} :
    vow x c → ∀ ω, ∀ t : ℝ, t ≤ 0 → x ω t = 0
  size_eq {A} (hA : ρ.allows A) {x : Paths W A} {c} :
    vow x c → ∀ ω ω' t, AR.size (x ω t) = AR.size (x ω' t)
  len_eq {A} (hA : ρ.allows A) {x : Paths W A} {c} :
    vow x c → ∀ ω ω' t, len (x ω t) = len (x ω' t)
  tight {A} (hA : ρ.allows A) {x : Paths W A} {c} :
    vow x c → ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧
      ∀ ω, ∀ t : ℝ, 0 < t → dist (x ω t) (clip (x ω t) (-(M*t)) (M*t)) ≤ ε * t

/-- Source point for one comparison: specified ray times a further test,
rows reordered, layout padded. -/
def source (U : RowWeb I C) (R : Rack C) {A B D : Row I}
    (x : U 1 A) (k : U 1 (B*D)) : U R ((A*B)*D) :=
  U.pad R (U.reindex (Row.prodAssoc A B D).symm (U.ltensor x k))

def Comparison (common : CommonPred W) (test : TestPred W)
    (vow : VowPred W) (cmp : (Ω → ℝ) → ℝ → Prop) : Prop :=
  ∀ (R : Rack C) {A : Row I}, ρ.allows A → ∀ (K D : Slot)
    (x : Paths W A) (c : ℝ) (m : Paths W (A*K.row)) (k : Paths W (K.row*D.row))
    (y : ∀ ω, W ω R D.row),
    vow x c → test m → test k → common y →
    cmp (fun ω =>
      -rayPair (fun t => source (W ω) R (x ω t) (k ω t))
        ((W ω).ltensor (m ω 1) (y ω))) c

end Assign
end OAI.NumberTheory.BSD.C02
