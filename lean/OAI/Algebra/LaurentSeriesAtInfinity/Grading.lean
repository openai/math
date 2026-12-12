import OAI.Algebra.LaurentSeriesAtInfinity.Basic
import OAI.CategoryTheory.DG.DGCat.Limits

/-!
Homogeneous series and the passage to classes of their coefficients after localization.
-/

namespace OAI.Algebra.LaurentSeriesAtInfinity

noncomputable section

open BigradedComplex OAI.CategoryTheory.BigradedDG

/-! Laurent total arrows. -/

variable {X Y Z : Cochain} {r s : Degree} {i j : ℤ}

def degreeShift (i : ℤ) : Degree := (2*i, -2*i)

lemma degreeShift_zero : degreeShift 0 = 0 := rfl

lemma degreeShift_add (i j) : degreeShift (i+j) = degreeShift i + degreeShift j := by
  ext <;> simp [degreeShift] <;> omega

lemma degreeShift_sub (i j) : degreeShift (i-j) = degreeShift i - degreeShift j := by
  ext <;> simp [degreeShift] <;> omega

lemma degreeShift_even (r i) : sign ℂ (r + degreeShift i) = sign ℂ r := by
  norm_num [degreeShift, sign, zpow_add₀, zpow_mul]

def Homogeneous (r : Degree) (x : LaurentSeriesAtInfinity X) : Prop :=
  ∀ i, x i ∈ X.G (r + degreeShift i)

variable {x x' : LaurentSeriesAtInfinity X}

lemma homogeneous_zero : Homogeneous r (0 : LaurentSeriesAtInfinity X) :=
  fun _ => Submodule.zero_mem _

lemma Homogeneous.add (h : Homogeneous r x) (k : Homogeneous r x') : Homogeneous r (x+x') :=
  fun i => Submodule.add_mem _ (h i) (k i)

lemma Homogeneous.neg (h : Homogeneous r x) : Homogeneous r (-x) :=
  fun i => Submodule.neg_mem _ (h i)

lemma Homogeneous.sub (h : Homogeneous r x) (k : Homogeneous r x') : Homogeneous r (x-x') :=
  fun i => Submodule.sub_mem _ (h i) (k i)

lemma Homogeneous.smul (h : Homogeneous r x) (c : ℂ) : Homogeneous r (c • x) :=
  fun i => Submodule.smul_mem _ _ (h i)

lemma Homogeneous.at_zero (h : Homogeneous r x) : x 0 ∈ X.G r := by
  simpa only [degreeShift_zero, add_zero] using h 0

lemma homogeneous_single {a : X} (h : a ∈ X.G (r + degreeShift i)) :
    Homogeneous r (single i a) := by
  intro k; rw [single_eq]; split
  · subst k; exact h
  exact Submodule.zero_mem _

lemma homogeneous_const {a : X} (h : a ∈ X.G r) : Homogeneous r (single 0 a) :=
  homogeneous_single (by rwa [degreeShift_zero, add_zero])

def proj (r : Degree) : LaurentSeriesAtInfinity X →ₗ[ℂ] LaurentSeriesAtInfinity X :=
  diagonal (fun i => X.cx.proj (r+degreeShift i))

lemma proj_eq (r : Degree) (x : LaurentSeriesAtInfinity X) (i) :
    proj r x i = X.cx.proj (r+degreeShift i) (x i) := rfl

lemma homogeneous_proj (r : Degree) (x : LaurentSeriesAtInfinity X) : Homogeneous r (proj r x) :=
  fun _ => X.cx.mem_component.mpr (X.cx.proj_idempotent ..)

lemma Homogeneous.proj (h : Homogeneous r x) : proj r x = x :=
  ext (fun i => X.cx.mem_component.mp (h i))

lemma Bound.proj (h : x.Bound i) (r) : Bound (proj r x) i := h.diagonal _

def d : LaurentSeriesAtInfinity X →ₗ[ℂ] LaurentSeriesAtInfinity X := map X.d

def sgn : LaurentSeriesAtInfinity X →ₗ[ℂ] LaurentSeriesAtInfinity X := map X.parity

lemma d_eq (x : LaurentSeriesAtInfinity X) (i) : d x i = X.d (x i) := rfl

lemma sgn_eq (x : LaurentSeriesAtInfinity X) (i) : sgn x i = X.parity (x i) := rfl

lemma d_single (i) (a : X) : d (single i a) = single i (X.d a) := map_single ..

lemma sgn_single (i) (a : X) : sgn (single i a) = single i (X.parity a) := map_single ..

lemma d_d (x : LaurentSeriesAtInfinity X) : d (d x) = 0 := ext fun _ => X.cx.d_sq _

lemma sgn_sgn (x : LaurentSeriesAtInfinity X) : sgn (sgn x) = x := ext fun _ => X.parity_twice _

lemma sgn_d (x : LaurentSeriesAtInfinity X) : sgn (d x) = -d (sgn x) := ext fun _ => X.parity_d _

lemma Bound.d (h : x.Bound i) : Bound (d x) i := h.map _

lemma Bound.sgn (h : x.Bound i) : Bound (sgn x) i := h.map _

lemma Homogeneous.map (h : Homogeneous r x) (f : Hom X Y) : Homogeneous r (map f.map x) :=
  fun i => f.preservesDegree (h i)

lemma Homogeneous.d (h : Homogeneous r x) : Homogeneous (r+step) (d x) :=
  fun i => by rw [add_right_comm]; exact X.cx.d_mem (h i)

lemma Homogeneous.sgn (h : Homogeneous r x) : sgn x = sign ℂ r • x :=
  ext fun i => by rw [sgn_eq, X.parity_G (h i), degreeShift_even]; rfl

lemma Homogeneous.sgn_zero (h : Homogeneous 0 x) : LaurentSeriesAtInfinity.sgn x = x := by rw [h.sgn]; simp [sign]

lemma Homogeneous.sgn_step (h : Homogeneous step x) : LaurentSeriesAtInfinity.sgn x = -x := by rw [h.sgn]; simp [sign]

lemma Homogeneous.signed (h : Homogeneous r x) : Homogeneous r (LaurentSeriesAtInfinity.sgn x) := by
  rw [h.sgn]; exact h.smul _

lemma Homogeneous.convolution (p : Pairing X Y Z) {x y} (h : Homogeneous r x)
    (k : Homogeneous s y) :
    Homogeneous (r+s) (convolution p.e x y) := by
  obtain ⟨i, b⟩ := bound x
  obtain ⟨j, c⟩ := bound y
  intro l
  rw [Bound.convolution_eq _ b c]
  apply Submodule.sum_mem; intro n _
  rw [show degreeShift l = degreeShift n + degreeShift (l-n) by rw [degreeShift_sub]; abel, add_add_add_comm]
  exact p.deg (h _) (k _)

lemma d_convolution (p : Pairing X Y Z) (x y) :
    d (convolution p.e x y) = convolution p.e (d x) y + convolution p.e (sgn x) (d y) := by
  obtain ⟨i, b⟩ := bound x
  obtain ⟨j, c⟩ := bound y
  apply ext; intro k
  rw [d_eq, Bound.convolution_eq _ b c, add_eq, Bound.convolution_eq _ b.d c,
      Bound.convolution_eq _ b.sgn c.d,
    map_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => p.deriv ..

lemma sgn_convolution (p : Pairing X Y Z) (x y) :
    sgn (convolution p.e x y) = convolution p.e (sgn x) (sgn y) := by
  obtain ⟨i, b⟩ := bound x
  obtain ⟨j, c⟩ := bound y
  apply ext; intro k
  rw [sgn_eq, Bound.convolution_eq _ b c, Bound.convolution_eq _ b.sgn c.sgn, map_sum]
  exact Finset.sum_congr rfl fun _ _ => p.parity_e ..

lemma map_d (f : Hom X Y) (x) : map f.map (d x) = d (map f.map x) :=
  ext fun _ => f.comm _

lemma map_sgn (f : Hom X Y) (x) : map f.map (sgn x) = sgn (map f.map x) :=
  ext fun _ => X.hom_parity f _

lemma map_convolution {U V W : Cochain}
    {f : X →ₗ[ℂ] U} {g : Y →ₗ[ℂ] V} {h : Z →ₗ[ℂ] W}
    {p : X →ₗ[ℂ] Y →ₗ[ℂ] Z} {q : U →ₗ[ℂ] V →ₗ[ℂ] W}
    (hp : ∀ a b, h (p a b) = q (f a) (g b)) (x y) :
    map h (convolution p x y) = convolution q (map f x) (map g y) := by
  obtain ⟨i, b⟩ := bound x
  obtain ⟨j, c⟩ := bound y
  apply ext; intro k
  rw [map_eq, Bound.convolution_eq _ b c, Bound.convolution_eq _ (b.map _) (c.map _), map_sum]
  exact Finset.sum_congr rfl fun _ _ => hp ..

lemma exists_approximations {α : Type} (ok : ℤ → α → Prop) (near : ℤ → α → α → Prop)
    (x : α) (hx : ok i x)
    (h : ∀ j ≤ i, ∀ y, ok j y → ∃ z, ok (j-1) z ∧ near j y z) :
    ∃ a : ℕ → α, a 0 = x ∧ (∀ n : ℕ, ok (i-n) (a n)) ∧
      (∀ n : ℕ, near (i-n) (a n) (a (n+1))) := by
  let B (n : ℕ) := {y | ok (i-n) y}
  have : ∀ n : ℕ, ∀ y : B n, ∃ z : B (n+1), near (i-n) y z := by
    intro n y
    obtain ⟨z, hz, h'⟩ := h (i-n) (by omega) y y.2
    exact ⟨⟨z, by change ok _ z; rwa [Nat.cast_add, Nat.cast_one, sub_add_eq_sub_sub]⟩, h'⟩
  choose f hf using this
  let g (n) : B n := @Nat.rec (fun n => B n) ⟨x, by change ok _ x; simpa⟩ f n
  exact ⟨fun n => (g n).1, rfl, fun n => (g n).2, fun n => hf n (g n)⟩

lemma Bound.trans {x y z : LaurentSeriesAtInfinity X} (h : Bound (x-y) i) (k : Bound (y-z) i) :
    Bound (x-z) i := by simpa using h.add k

lemma Bound.symm {x y : LaurentSeriesAtInfinity X} (h : Bound (x-y) i) :
    Bound (y-x) i := by simpa using h.neg

lemma Bound.coeff_eq {x y : LaurentSeriesAtInfinity X} (h : Bound (x-y) i) {k} (hk : i < k) :
    x k = y k := sub_eq_zero.mp (h hk)

lemma bound_pred_iff {x : LaurentSeriesAtInfinity X} : Bound x (i-1) ↔ Bound x i ∧ x i = 0 := by
  refine ⟨fun h => ⟨h.weaken (by omega), h (by omega)⟩, fun ⟨h, k⟩ j hj => ?_⟩
  by_cases i = j
  · subst j; exact k
  exact h (by omega)

lemma Bound.of_sub {x y : LaurentSeriesAtInfinity X} (h : Bound (x-y) i) (k : Bound y i) :
    Bound x i := by simpa using h.add k

lemma exists_limit (a : ℕ → LaurentSeriesAtInfinity X) (ha : ∀ n, Homogeneous r (a n))
    (h : ∀ n : ℕ, Bound (a (n+1) - a n) (i-n)) :
    ∃ x, Homogeneous r x ∧ ∀ n, Bound (x - a n) (i-n) := by
  have all {n m : ℕ} (e : n ≤ m) : Bound (a m - a n) (i-n) := by
    induction m, e using Nat.le_induction with
    | base => rw [sub_self]; exact bound_zero
    | succ m he ih => exact ((h m).weaken (by omega)).trans ih
  obtain ⟨j, b⟩ := bound (a 0)
  let t (k : ℤ) := (i-k+1).toNat
  refine ⟨⟨fun k => a (t k) k, max i j, fun k hk =>
    ((all (Nat.zero_le _)).coeff_eq (by omega)).trans (b (by omega))⟩,
    fun k => ha (t k) k, fun n k hk => ?_⟩
  exact sub_eq_zero.mpr
    ((all (show t k ≤ n by unfold t; omega)).coeff_eq (k := k) (by unfold t; omega)).symm

lemma eq_zero_of_all_bounds {x : LaurentSeriesAtInfinity X} (i : ℤ) (h : ∀ n : ℕ, Bound x (i-n)) :
    x = 0 :=
  ext fun k => h (i-k+1).toNat (by omega)

/-- Linear leading term control. -/
structure Symbol (F : LaurentSeriesAtInfinity X → LaurentSeriesAtInfinity Y) (f : X → Y) :
    Prop where
  bound ⦃i x : _⦄ : Bound x i → Bound (F x) i
  top ⦃i x : _⦄ : Bound x i → F x i = f (x i)

namespace Symbol

lemma map (f : X →ₗ[ℂ] Y) : Symbol (LaurentSeriesAtInfinity.map f) f where
  bound _ _ h := h.map _
  top _ _ _ := rfl

lemma d : Symbol LaurentSeriesAtInfinity.d X.d := Symbol.map _

lemma sgn : Symbol LaurentSeriesAtInfinity.sgn X.parity := Symbol.map _

variable {F G : LaurentSeriesAtInfinity X → LaurentSeriesAtInfinity Y} {f g : X → Y}

lemma comp {G : LaurentSeriesAtInfinity Y → LaurentSeriesAtInfinity Z} {g} (hg : Symbol G g)
    (hf : Symbol F f) :
    Symbol (fun x => G (F x)) (fun x => g (f x)) where
  bound _ _ h := hg.bound (hf.bound h)
  top _ _ h := by rw [hg.top (hf.bound h), hf.top h]

lemma add (hf : Symbol F f) (hg : Symbol G g) :
    Symbol (fun x => F x + G x) (fun x => f x + g x) where
  bound _ _ h := (hf.bound h).add (hg.bound h)
  top _ _ h := by rw [add_eq, hf.top h, hg.top h]

lemma neg (hf : Symbol F f) :
    Symbol (fun x => -F x) (fun x => -f x) where
  bound _ _ h := (hf.bound h).neg
  top _ _ h := by rw [neg_eq, hf.top h]

lemma sub (hf : Symbol F f) (hg : Symbol G g) :
    Symbol (fun x => F x - G x) (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma convolutionL (p : X →ₗ[ℂ] Y →ₗ[ℂ] Z) {x} (h : Bound x 0) :
    Symbol (convolution p x) (p (x 0)) where
  bound _ _ k := by simpa using Bound.convolution p h k
  top _ _ k := by simpa using Bound.convolution_add p h k

lemma convolutionR (p : X →ₗ[ℂ] Y →ₗ[ℂ] Z) {y} (h : Bound y 0) :
    Symbol (fun x => convolution p x y) (fun x => p x (y 0)) where
  bound _ _ k := by simpa using Bound.convolution p k h
  top _ _ k := by simpa using Bound.convolution_add p k h

end Symbol

variable {l : Bool}

def AllowedPole (l : Bool) (x : LaurentSeriesAtInfinity X) : Prop := l = false → Bound x 0

lemma Bound.allowedPole (h : Bound x 0) : AllowedPole l x := fun _ => h

lemma allowedPole_true (x : LaurentSeriesAtInfinity X) : AllowedPole true x := fun h => nomatch h

lemma AllowedPole.convolution (p : Pairing X Y Z) {x y} (hx : AllowedPole l x)
    (hy : AllowedPole l y) :
    AllowedPole l (convolution p.e x y) :=
  fun h => Bound.convolution _ (hx h) (hy h)

inductive Valid (l : Bool) : LaurentSeriesAtInfinity X → Prop
  | homogeneous {r : Degree} {x : LaurentSeriesAtInfinity X} (h : Homogeneous r x) (b : AllowedPole l x) : Valid l x
  | add {x y : LaurentSeriesAtInfinity X} (h : Valid l x) (k : Valid l y) : Valid l (x+y)

lemma Valid.allowedPole (h : Valid l x) : AllowedPole l x := by
  induction h with
  | homogeneous _ b => exact b
  | add _ _ h k => exact fun b => (h b).add (k b)

def space (l : Bool) (X : Cochain) : Submodule ℂ (LaurentSeriesAtInfinity X) where
  carrier := {x | Valid l x}
  zero_mem' := Valid.homogeneous (homogeneous_zero (r := 0)) bound_zero.allowedPole
  add_mem' := Valid.add
  smul_mem' c x hx := by
    induction hx with
    | homogeneous g b => exact Valid.homogeneous (g.smul _) (fun h => (b h).smul c)
    | add _ _ h k => rw [smul_add]; exact Valid.add h k

lemma Valid.convolution (p : Pairing X Y Z) {x y} (hx : Valid l x) (hy : Valid l y) :
    Valid l (convolution p.e x y) := by
  induction hx with
  | add _ _ h k => rw [map_add, LinearMap.add_apply]; exact h.add k
  | homogeneous gx bx =>
    induction hy with
    | add _ _ h k => rw [map_add]; exact h.add k
    | homogeneous gy by' => exact .homogeneous (Homogeneous.convolution p gx gy) (AllowedPole.convolution p bx by')

def restrict (F : LaurentSeriesAtInfinity X →ₗ[ℂ] LaurentSeriesAtInfinity Y) {m : Bool}
    (hF : ∀ ⦃r x⦄, Homogeneous r x → AllowedPole l x → Valid m (F x)) :
    space l X →ₗ[ℂ] space m Y :=
  F.restrict (by
    intro x hx; induction hx with
    | homogeneous g b => exact hF g b
    | add _ _ h k => rw [map_add]; exact Valid.add h k)

def levels (l : Bool) (X : Cochain) : Grading ℂ (space l X) where
  proj r := restrict (proj r) (fun _ _ _ b => Valid.homogeneous (homogeneous_proj r _) (fun h => (b h).proj r))
  proj_idempotent r x := Subtype.ext (homogeneous_proj r x.val).proj
  proj_orthogonal r s x h := Subtype.ext (ext fun _ => X.cx.proj_orthogonal _ _ _ (fun e => h (add_right_cancel e)))
  spans p a g := by
    rintro ⟨x, hx⟩
    induction hx with
    | homogeneous gr _ => exact g _ _ (Subtype.ext gr.proj)
    | add _ _ h k => exact a h k

lemma levels_mem {x : space l X} :
    x ∈ (levels l X).component r ↔ Homogeneous r x.val :=
  ⟨fun h => by rw [← (levels l X).mem_component.mp h]; exact homogeneous_proj r _,
   fun h => (levels l X).mem_component.mpr (Subtype.ext h.proj)⟩

structure Differential (X : Cochain) where
  op : LaurentSeriesAtInfinity X →ₗ[ℂ] LaurentSeriesAtInfinity X
  symbol : Symbol op X.d
  homogeneous ⦃r x : _⦄ : Homogeneous r x → Homogeneous (r+step) (op x)
  square_zero (x : _) : op (op x) = 0

namespace Differential
variable (D : Differential X)

def chain (l : Bool) : Cochain where
  V := space l X
  cx := {
    levels l X with
    d := restrict D.op (fun _ _ h b => .homogeneous (D.homogeneous h) (fun e => D.symbol.bound (b e)))
    d_sq := fun x => Subtype.ext (D.square_zero x.val)
    d_mem := fun _ _ h => levels_mem.mpr (D.homogeneous (levels_mem.mp h)) }

def raw {l : Bool} : (D.chain l) →ₗ[ℂ] LaurentSeriesAtInfinity X :=
  (space l X).subtype

lemma mem {u : D.chain l} : u ∈ (D.chain l).G r ↔ Homogeneous r (D.raw u) := levels_mem

lemma valid (u : D.chain l) : Valid l (D.raw u) := u.2

lemma allowedPole (u : D.chain l) : AllowedPole l (D.raw u) := (D.valid u).allowedPole

lemma bound_zero (u : D.chain false) : Bound (D.raw u) 0 := D.allowedPole u rfl

lemma inj : Function.Injective (D.raw (l := l)) := Subtype.val_injective

lemma raw_d (u : D.chain l) : D.raw ((D.chain l).d u) = D.op (D.raw u) := rfl

lemma closed {u : D.chain l} :
    (D.chain l).d u = 0 ↔ D.op (D.raw u) = 0 :=
  D.inj.eq_iff.symm

def pack (g : Homogeneous r x) (b : AllowedPole l x) : D.chain l := ⟨x, Valid.homogeneous g b⟩

lemma raw_pack (g : Homogeneous r x) (b : AllowedPole l x) : D.raw (D.pack g b) = x := rfl

lemma mem_pack (g : Homogeneous r x) (b : AllowedPole l x) :
    D.pack g b ∈ (D.chain l).G r := D.mem.mpr g

def reduce : Hom (D.chain false) X where
  map := (coeff 0).comp D.raw
  preservesDegree _ _ h := (D.mem.mp h).at_zero
  comm u := D.symbol.top (D.bound_zero u)

def hom (E : Differential Y) (F : LaurentSeriesAtInfinity X →ₗ[ℂ] LaurentSeriesAtInfinity Y)
    {m : Bool}
    (hg : ∀ ⦃r x⦄, Homogeneous r x → Homogeneous r (F x))
    (hb : ∀ ⦃x⦄, AllowedPole l x → AllowedPole m (F x))
    (hd : ∀ x, F (D.op x) = E.op (F x)) :
    Hom (D.chain l) (E.chain m) where
  map := restrict F (fun _ _ h k => .homogeneous (hg h) (hb k))
  preservesDegree _ _ h := E.mem.mpr (hg (D.mem.mp h))
  comm u := E.inj (hd (D.raw u))

def localize : Hom (D.chain false) (D.chain true) :=
  D.hom D LinearMap.id (fun _ _ h => h) (fun _ _ => allowedPole_true _) (fun _ => rfl)

def pair (E : Differential Y) (G : Differential Z) (p : Pairing X Y Z)
    (hd : ∀ x y, G.op (convolution p.e x y) = convolution p.e (D.op x) y + convolution p.e (sgn x)
        (E.op y)) :
    Pairing (D.chain l) (E.chain l) (G.chain l) where
  e := LinearMap.mk₂ ℂ (fun x y => ⟨_, Valid.convolution p (D.valid x) (E.valid y)⟩)
    (fun x y z => G.inj (map_add ((convolution p.e).flip (E.raw z)) (D.raw x) (D.raw y)))
    (fun c x y => G.inj (map_smul ((convolution p.e).flip (E.raw y)) c (D.raw x)))
    (fun x y z => G.inj (map_add (convolution p.e (D.raw x)) (E.raw y) (E.raw z)))
    (fun c x y => G.inj (map_smul (convolution p.e (D.raw x)) c (E.raw y)))
  deg _ _ _ _ h k := G.mem.mpr (Homogeneous.convolution p (D.mem.mp h) (E.mem.mp k))
  diff i u h v := G.inj (show
    G.op (convolution p.e (D.raw u) (E.raw v)) =
      convolution p.e (D.op (D.raw u)) (E.raw v) +
      sign ℂ i • convolution p.e (D.raw u) (E.op (E.raw v)) from by rw [hd, (D.mem.mp h).sgn]; simp)

end Differential

lemma single_valid (i) (hi : l = false → i ≤ 0) (a : X) : Valid l (single i a) :=
  X.cx.induction a
    (p := fun b => Valid l (single i b))
    (fun r b h => .homogeneous (r := r - degreeShift i) (homogeneous_single (by simpa))
      (fun e => (bound_single i b).weaken (hi e)))
    (fun _ _ g h => by rw [map_add]; exact g.add h)

namespace Differential

def Coefficientwise (D : Differential X) : Prop := ∀ x, D.op x = d x

namespace Coefficientwise

private def classExtension (X : Cochain) : X →ₗ[ℂ] Morita.Cohomology X :=
  X.onto.exists_extend.choose

private lemma classExtension_eq (a : X) (h : X.d a = 0) :
    classExtension X a = X.cl a h :=
  DFunLike.congr_fun X.onto.exists_extend.choose_spec (⟨a, h⟩ : X.cycles)

variable {D : Differential X} (h : D.Coefficientwise)

def const (h : D.Coefficientwise) (l : Bool) : Hom X (D.chain l) where
  map := (single 0).codRestrict _ (single_valid 0 (by simp))
  preservesDegree _ _ k := D.mem.mpr (homogeneous_const k)
  comm a := D.inj ((h _).trans (d_single 0 a)).symm

def toCoeffClasses (h : D.Coefficientwise) :
    Morita.Cohomology (D.chain l) →ₗ[ℂ] LaurentSeriesAtInfinity (Morita.Cohomology X) :=
  (D.chain l).onClasses
    (((map (classExtension X)).comp D.raw).comp (D.chain l).cycles.subtype)
    (fun u => ext fun i => by
      change classExtension X (D.raw ((D.chain l).d u) i) = 0
      rw [D.raw_d, h, d_eq, classExtension_eq _ (X.dd _)]
      exact (X.cl_eq0 _).mpr ⟨_, rfl⟩)

lemma coeff_closed (h : D.Coefficientwise) (u : D.chain l) (k : (D.chain l).d u = 0) (i) :
    X.d (D.raw u i) = 0 :=
  congrArg (fun z : LaurentSeriesAtInfinity X => z i) ((h _).symm.trans (D.closed.mp k))

lemma toCoeffClasses_coeff (u : D.chain l) (k i) :
    h.toCoeffClasses ((D.chain l).cl u k) i = X.cl (D.raw u i) (h.coeff_closed u k i) :=
  classExtension_eq _ _

lemma toCoeffClasses_zero_iff (u : D.chain l) (c) :
    h.toCoeffClasses ((D.chain l).cl u c) = 0 ↔ ∀ i, D.raw u i ∈ LinearMap.range X.d :=
  ⟨fun e i => (X.cl_eq0 _).mp ((toCoeffClasses_coeff h u c i).symm.trans (by rw [e]; rfl)),
   fun k => ext fun i => (toCoeffClasses_coeff h u c i).trans ((X.cl_eq0 _).mpr (k i))⟩

lemma toCoeffClasses_inj : Function.Injective (h.toCoeffClasses (l := l)) := by
  classical
  rw [injective_iff_map_eq_zero (h.toCoeffClasses (l := l))]
  intro x e
  obtain ⟨u, c, rfl⟩ := (D.chain l).surj x
  choose f ef using (h.toCoeffClasses_zero_iff u c).mp e
  apply ((D.chain l).cl_eq0 _).mpr
  refine (D.chain l).cx.induction_proj (· ∈ LinearMap.range (D.chain l).d)
    (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _) u (fun r => ?_)
  let v : LaurentSeriesAtInfinity X := ⟨fun i => if D.raw u i = 0 then 0 else f i, by
    obtain ⟨i, b⟩ := bound (D.raw u); exact ⟨i, fun j k => ite_eq_left (b k)⟩⟩
  have pv : AllowedPole l v := fun h _ k => ite_eq_left (D.allowedPole u h k)
  have ev (i) : X.d (v i) = D.raw u i := by
    change X.d (if D.raw u i = 0 then 0 else f i) = D.raw u i
    by_cases k : D.raw u i = 0
    · rw [ite_eq_left k, map_zero, k]
    rw [ite_eq_right k]; exact ef i
  exact ⟨D.pack (l := l) (homogeneous_proj (r-step) v) (fun h => (pv h).proj _), D.inj (by
    erw [D.raw_d, h]; apply ext; intro i
    change d (proj (r-step) v) i = proj r (D.raw u) i
    erw [d_eq, proj_eq, sub_add_eq_add_sub, ← X.d_proj, ev]
    rfl)⟩

lemma toCoeffClasses_localize (x : Morita.Cohomology (D.chain false)) :
    h.toCoeffClasses (mapH D.localize x) = h.toCoeffClasses x := by
  obtain ⟨u, c, rfl⟩ := (D.chain _).surj x; rfl

end Coefficientwise
end Differential

end

end OAI.Algebra.LaurentSeriesAtInfinity
