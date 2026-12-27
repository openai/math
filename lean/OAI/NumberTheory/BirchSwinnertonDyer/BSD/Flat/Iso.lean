module

public import Mathlib.Basic.Finite.Sum
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Blocks
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-! Isomorphisms handle reassociation and formatting. Explicit, with concrete
index maps so agree even on changing arrays. In contrast to actual equality
they are robust w.r.t. chosen numbering/order. For example,
`Ten.Iso.powAdd t n m` is an isomorphism `t^(n+m)` to `t^n * t^m`.
Such an isomorphism implies reversible binary-kernel restriction, hence
equality of functionals. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
open BSD.H

variable {P Q K L M : Type}

/-- Isomorphism of boxes -/
structure Box.Iso (b c : Box P) extends b.I ≃ c.I where
  agrees_iff {p i j} : c.fmt.agrees p (toFun i) (toFun j) ↔ b.fmt.agrees p i j

instance {b c : Box P} : CoeFun (Box.Iso b c) (fun _ => b.I → c.I) := ⟨fun e => e.toEquiv⟩

namespace Box.Iso

variable {a b c d : Box P}

def refl (b : Box P) : Iso b b := ⟨Equiv.refl _,Iff.rfl⟩

def symm (e : Iso b c) : Iso c b where
  toEquiv := e.toEquiv.symm
  agrees_iff := by
    intro p i j
    change b.fmt.agrees p (e.toEquiv.symm _) (e.toEquiv.symm _) ↔ _
    rw [← e.agrees_iff]
    simp

def trans (e : Iso b c) (f : Iso c d) : Iso b d :=
  ⟨e.toEquiv.trans f.toEquiv, f.agrees_iff.trans e.agrees_iff⟩

@[simp] theorem symm_apply_apply (e : Iso b c) (i) : e.symm (e i) = i :=
  e.left_inv i

@[simp] theorem apply_symm_apply (e : Iso b c) (j) : e (e.symm j) = j :=
  e.right_inv j

@[simp] theorem trans_apply (e : Iso b c) (f : Iso c d) (i) :
    e.trans f i = f (e i) := rfl

@[simp] theorem refl_apply (i : b.I) : refl b i = i := rfl

@[simp] theorem agrees_apply (e : Iso b c) (p i j) :
    c.fmt.agrees p (e i) (e j) ↔ b.fmt.agrees p i j := e.agrees_iff

theorem injective (e : Iso b c) : Function.Injective e := e.toEquiv.injective

theorem surjective (e : Iso b c) : Function.Surjective e := e.toEquiv.surjective

def toEmb (e : Iso b c) : Emb b c := ⟨e,e.agrees_iff⟩

@[simp] theorem toEmb_apply (e : Iso b c) (i) : e.toEmb i = e i := rfl

theorem on_iff (e : Iso b c) (s) : b.On s ↔ c.On s :=
  ⟨fun h => e.symm.toEmb.on h, fun h => e.toEmb.on h⟩

def prod (e : Iso a b) (f : Iso c d) : Iso (a.prod c) (b.prod d) :=
  ⟨.prodCongr e.toEquiv f.toEquiv, and_congr e.agrees_iff f.agrees_iff⟩

def pi [Finite L] {b c : L → Box P} (e : ∀ l, Iso (b l) (c l)) :
    Iso (Box.pi b) (Box.pi c) :=
  ⟨.piCongrRight (fun l => (e l).toEquiv),
    forall_congr' fun l => (e l).agrees_iff⟩

def prodAssoc (a b c : Box P) :
    Iso ((a.prod b).prod c) (a.prod (b.prod c)) :=
  ⟨.prodAssoc .., and_assoc.symm⟩

def prodComm (a b : Box P) : Iso (a.prod b) (b.prod a) :=
  ⟨.prodComm .., and_comm⟩

def prodUnit (a : Box P) : Iso (a.prod (unit P)) a :=
  ⟨.prodPUnit .., ⟨fun h => ⟨h,trivial⟩,And.left⟩⟩

def push (e : Iso b c) (f : P → Q) : Iso (b.push f) (c.push f) :=
  ⟨e.toEquiv,forall_congr' fun _ => forall_congr' fun _ => e.agrees_iff⟩

variable [Finite L] [Finite M]

def piReindex (b : L → Box P) (e : M ≃ L) :
    Iso (Box.pi b) (Box.pi fun m => b (e m)) :=
  ⟨Equiv.piCongrLeft' (fun l => (b l).I) e.symm,
    fun {p i j} =>
      (e.surjective.forall (p := fun l => (b l).fmt.agrees p (i l) (j l))).symm⟩

def piSum (b : L ⊕ M → Box P) :
    Iso (Box.pi b)
      ((Box.pi fun l => b (.inl l)).prod (Box.pi fun m => b (.inr m))) :=
  ⟨.sumPiEquivProdPi (fun x => (b x).I), fun {p i j} =>
    (Sum.forall (p := fun x => (b x).fmt.agrees p (i x) (j x))).symm⟩

def piOption (b : Option L → Box P) :
    Iso (Box.pi b) ((b none).prod (Box.pi fun l => b (some l))) :=
  ⟨.piOptionEquivProd, fun {p i j} =>
    (Option.forall (p := fun x => (b x).fmt.agrees p (i x) (j x))).symm⟩

def piSigma {A : L → Type} [∀ l, Finite (A l)] (b : (Σ l, A l) → Box P) :
    Iso (Box.pi b) (Box.pi fun l => Box.pi fun a => b ⟨l,a⟩) :=
  ⟨.piCurry (fun l a => (b ⟨l,a⟩).I),fun {p i j} =>
    (Sigma.forall (p := fun x => (b x).fmt.agrees p (i x) (j x))).symm⟩

def piProd (b c : L → Box P) :
    Iso (Box.pi fun l => (b l).prod (c l)) ((Box.pi b).prod (Box.pi c)) :=
  ⟨.arrowProdEquivProdArrow .., forall_and.symm⟩

def piEmpty [IsEmpty L] (b : L → Box P) : Iso (Box.pi b) (unit P) :=
  ⟨Equiv.ofUnique (α := ∀ l, (b l).I) (β := Unit),
    iff_of_true trivial (fun l => isEmptyElim l)⟩

def piUnique [Unique L] (b : L → Box P) : Iso (Box.pi b) (b default) :=
  ⟨.piUnique .., ⟨fun h l => by cases Subsingleton.elim default l; exact h,
    fun h => h default⟩⟩

end Box.Iso

namespace Ten

structure Iso (t u : Ten P K) extends Box.Iso t.toBox u.toBox where
  val_eq (i) : u.val (toEquiv i) = t.val i

variable {t u v w : Ten P K}

instance : CoeFun (Iso t u) (fun _ => t.I → u.I) := ⟨fun e => e.toEquiv⟩

namespace Iso

attribute [simp] val_eq

def refl (t : Ten P K) : Iso t t := ⟨.refl _,fun _ => rfl⟩

def symm (e : Iso t u) : Iso u t :=
  ⟨e.toIso.symm, fun i => (e.val_eq _).symm.trans (congrArg _ (e.right_inv i))⟩

def trans (e : Iso t u) (f : Iso u v) : Iso t v :=
  ⟨e.toIso.trans f.toIso, fun i => (f.val_eq _).trans (e.val_eq i)⟩

def push (e : Iso t u) (f : P → Q) : Iso (t.push f) (u.push f) :=
  ⟨e.toIso.push f, e.val_eq⟩

def mapCoeff (e : Iso t u) (f : K → L) : Iso (t.mapCoeff f) (u.mapCoeff f) :=
  ⟨e.toIso, fun i => congrArg _ (e.val_eq i)⟩

theorem nz_iff [Zero K] (e : Iso t u) : t.NZ ↔ u.NZ := by
  simp only [Ten.nz_iff]
  rw [e.surjective.exists]
  simp

variable [CommMonoid K]

def mul (e : Iso t u) (f : Iso v w) : Iso (t*v) (u*w) :=
  ⟨e.toIso.prod f.toIso, fun i => congrArg₂ _ (e.val_eq i.1) (f.val_eq i.2)⟩

def mulComm (t u : Ten P K) : Iso (t*u) (u*t) :=
  ⟨.prodComm .., fun _ => mul_comm ..⟩

def mulAssoc (t u v : Ten P K) : Iso (t*u*v) (t*(u*v)) :=
  ⟨.prodAssoc .., fun _ => (mul_assoc ..).symm⟩

def mulOne (t : Ten P K) : Iso (t*1) t :=
  ⟨.prodUnit .., fun _ => (mul_one ..).symm⟩

def oneMul (t : Ten P K) : Iso (1*t) t := (mulComm ..).trans (mulOne t)

def scalarMul (x : K) (t : Ten P K) : Iso (scalar x * t) (x • t) :=
  ⟨(oneMul t).toIso, fun _ => rfl⟩

variable [Finite L] [Finite M]

def pi {t u : L → Ten P K} (e : ∀ l, Iso (t l) (u l)) :
    Iso (Ten.pi t) (Ten.pi u) :=
  ⟨.pi (fun l => (e l).toIso),fun i => finprod_congr (fun l => (e l).val_eq (i l))⟩

def pow (e : Iso t u) (n : ℕ) : Iso (t^n) (u^n) :=
  pi fun _ : Fin n => e

def piReindex (t : L → Ten P K) (e : M ≃ L) :
    Iso (Ten.pi t) (Ten.pi fun m => t (e m)) :=
  ⟨.piReindex _ e,fun i => finprod_comp_equiv e (f := fun l => (t l).val (i l))⟩

def piSum (t : L ⊕ M → Ten P K) :
    Iso (Ten.pi t)
      (Ten.pi (fun l => t (.inl l)) * Ten.pi fun m => t (.inr m)) :=
  ⟨.piSum (fun l => (t l).toBox),fun i => by
    let := Fintype.ofFinite L
    let := Fintype.ofFinite M
    simp only [mul_val,pi_val,finprod_eq_prod_of_fintype]
    exact (Fintype.prod_sum_type (fun l => (t l).val (i l))).symm⟩

def piOption (t : Option L → Ten P K) :
    Iso (Ten.pi t) (t none * Ten.pi fun l => t (some l)) :=
  ⟨.piOption (fun l => (t l).toBox),fun i => by
    let := Fintype.ofFinite L
    simp only [mul_val,pi_val,finprod_eq_prod_of_fintype]
    exact (Fintype.prod_option (fun l => (t l).val (i l))).symm⟩

def piSigma {A : L → Type} [∀ l, Finite (A l)] (t : (Σ l, A l) → Ten P K) :
    Iso (Ten.pi t) (Ten.pi fun l => Ten.pi fun a => t ⟨l,a⟩) :=
  ⟨.piSigma (fun l => (t l).toBox),fun i => by
    let := Fintype.ofFinite L
    let : ∀ l, Fintype (A l) := fun _ => Fintype.ofFinite _
    simp only [pi_val,finprod_eq_prod_of_fintype]
    exact (Fintype.prod_sigma (fun l => (t l).val (i l))).symm⟩

def piMul (t u : L → Ten P K) :
    Iso (Ten.pi fun l => t l * u l) (Ten.pi t * Ten.pi u) :=
  ⟨.piProd _ _, fun _ => by
    let := Fintype.ofFinite L
    simp only [mul_val,pi_val,finprod_eq_prod_of_fintype, ← Finset.prod_mul_distrib]
    rfl⟩

def piEmpty [IsEmpty L] (t : L → Ten P K) : Iso (Ten.pi t) 1 :=
  ⟨.piEmpty _, fun i => by
    change 1 = (Ten.pi t).val i
    let := Fintype.ofFinite L
    simp [finprod_eq_prod_of_fintype]⟩

def piUnique [Unique L] (t : L → Ten P K) : Iso (Ten.pi t) (t default) :=
  ⟨.piUnique (fun l => (t l).toBox), fun i => by
    let := Fintype.ofFinite L
    change (t default).val (i default) = _
    simp [finprod_eq_prod_of_fintype]⟩

def powZero (t : Ten P K) : Iso (t ^ (0:ℕ)) 1 :=
  piEmpty fun _ : Fin 0 => t

def powOne (t : Ten P K) : Iso (t ^ (1:ℕ)) t :=
  piUnique fun _ : Fin 1 => t

def powAdd (t : Ten P K) (m n : ℕ) : Iso (t^(m+n)) (t^m*t^n) :=
  (piReindex (fun _ => t) (@finSumFinEquiv m n)).trans (piSum _)

def powMul (t : Ten P K) (m n : ℕ) : Iso (t^(m*n)) ((t^m)^n) :=
  (piReindex (fun _ => t) ((Equiv.sigmaEquivProd (Fin n) (Fin m)).trans
    ((Equiv.prodComm ..).trans finProdFinEquiv))).trans (piSigma _)

def mulPow (t u : Ten P K) (n : ℕ) : Iso ((t*u)^n) (t^n*u^n) :=
  piMul (fun _ : Fin n => t) (fun _ => u)

def powSucc (t : Ten P K) (n : ℕ) : Iso (t^(n+1)) (t^n*t) :=
  (powAdd t n 1).trans (mul (.refl _) (powOne t))

end Iso

section push

theorem of_fmt_eq {I : Type} [Finite I] {f g : Format P I} (e : f = g)
    (u : I → K) : of f u = of g u := by cases e; rfl

theorem push_congr (t : Ten P K) {f g : P → Q}
    (h : ∀ p ∈ t.support, f p = g p) : t.push f = t.push g := by
  change of (t.fmt.map f) t.val = of (t.fmt.map g) t.val
  apply of_fmt_eq
  ext q i j
  simp only [Format.map_agrees]
  refine forall_congr' fun p => ?_
  by_cases hp : p ∈ t.support
  · rw [h p hp]
  · simp [t.on_support p hp i j]

@[simp] theorem push_id (t : Ten P K) : t.push id = t :=
  of_fmt_eq t.fmt.map_id _

@[simp] theorem push_push {R : Type} (t : Ten P K) (f : P → Q) (g : Q → R) :
    (t.push f).push g = t.push (fun p => g (f p)) :=
  of_fmt_eq (t.fmt.map_map f g) _

@[simp] theorem push_mul [Mul K] (t u : Ten P K) (f : P → Q) :
    (t*u).push f = t.push f * u.push f :=
  of_fmt_eq (Format.map_prod f) _

@[simp] theorem push_pi [CommMonoid K] [Finite L] (t : L → Ten P K) (f : P → Q) :
    (pi t).push f = pi (fun l => (t l).push f) :=
  of_fmt_eq (Format.map_pi _ f) _

@[simp] theorem push_pow [CommMonoid K] (t : Ten P K) (n : ℕ) (f : P → Q) :
    (t^n).push f = t.push f ^ n :=
  push_pi (fun _ : Fin n => t) f

@[simp] theorem push_scalar (x : K) (f : P → Q) :
    (scalar x).push f = scalar x :=
  of_fmt_eq (I := Unit) (Subsingleton.elim ..) _

@[simp] theorem push_one [One K] (f : P → Q) :
    (1 : Ten P K).push f = 1 := push_scalar 1 f

@[simp] theorem push_wire [Zero K] [One K] (p q : P) (I : Type) [Finite I] (f : P → Q) :
    (wire K p q I).push f = wire K (f p) (f q) I :=
  of_fmt_eq (show ((Format.leg p I).prod (Format.leg q I)).map f =
    (Format.leg (f p) I).prod (Format.leg (f q) I) by simp) _

end push

end Ten
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
