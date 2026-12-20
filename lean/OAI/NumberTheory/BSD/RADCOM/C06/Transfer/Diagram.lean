module
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Atom
public import OAI.NumberTheory.BSD.RADCOM.C06.PP.TensorDefs
import OAI.NumberTheory.BSD.RADCOM.Cat.Cancel

/-!
# The pure wall quiver

A diagram has two kinds of arrows, wall action and finite permutation
action on widths. From it we get a representation of the pure wall
quiver. We verify coherence on this representation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer

open Sheet PP

/-- Diagram on global widths. Only evaluated at valid atoms and widths. -/
@[ext] structure Dia (C : Sheet) where
  ob : HMat ℕ → C.Ob
  arrow : Atom → HMat ℕ → C.Arr

namespace Dia

variable {C : Sheet}

section
variable (d : Dia C)

/-- Atom action typed. -/
def Typed : Prop :=
  ∀ ⦃u : Atom⦄, u.Valid → ∀ ⦃A⦄, Width A →
    d.arrow u A :ₒ d.ob A ⟶ d.ob (u.go A)

structure Valid : Prop where
  on : d.Typed
  one {A} : Width A → d.arrow (.perm 1) A = (d.ob A).id
  mul {A} : Width A → ∀ (σ τ : FPerm),
    d.arrow (.perm σ) (A.ren τ) ⊚ d.arrow (.perm τ) A =
      d.arrow (.perm (σ*τ)) A
  act {p} : Allowed p → ∀ {A}, Width A → ∀ σ,
    d.arrow (.perm σ) (A + p.wt) ⊚ d.arrow (.wall p) A =
      d.arrow (.wall (p.ren σ)) (A.ren σ) ⊚ d.arrow (.perm σ) A
  comm {p q} : Allowed p → Allowed q → ∀ {A}, Width A →
    d.arrow (.wall q) (A + p.wt) ⊚ d.arrow (.wall p) A =
      d.arrow (.wall p) (A + q.wt) ⊚ d.arrow (.wall q) A

structure Hom (d' : Dia C) (f : HMat ℕ → C.Arr) : Prop where
  on {A} : Width A → f A :ₒ d.ob A ⟶ d'.ob A
  comm {u : Atom} : u.Valid → ∀ {A}, Width A →
    d'.arrow u A ⊚ f A = f (u.go A) ⊚ d.arrow u A

end

variable {d : Dia C} {A : HMat ℕ} {s t : Finset ℕ}

/-- Equivariance for injections extended to permutations on the active axes. -/
theorem Valid.equiv (h : d.Valid) {u : Atom} (v : u.Valid) (on : u.On s)
    (a : Width A) {e : ℕ ↪ ℕ} {σ : FPerm} (he : Set.EqOn σ e s) :
    d.arrow (.perm σ) (u.go A) ⊚ d.arrow u A =
      d.arrow (u.push e) (A.ren σ) ⊚ d.arrow (.perm σ) A := by
  cases u with
  | wall p =>
    rw [Atom.go_wall, Atom.push_wall, h.act (p := p) v a, Wall.ren_congr (p := p) on he]
  | perm τ =>
    rw [Atom.go_perm, Atom.push_perm, h.mul a, h.mul a,
      FPerm.On.intertwine (σ := τ) on he]

theorem Valid.disjoint (h : d.Valid) {u u' : Atom} (v : u.Valid) (on : u.On s)
    (v' : u'.Valid) (on' : u'.On t) (disj : Disjoint s t) (a : Width A) :
    d.arrow u' (u.go A) ⊚ d.arrow u A = d.arrow u (u'.go A) ⊚ d.arrow u' A := by
  cases u with
  | perm σ =>
    have eq : Set.EqOn σ (Function.Embedding.refl _) t := fun _ =>
      FPerm.On.fix on disj
    rw [h.equiv v' on' a eq, Atom.push_refl]; rfl
  | wall p =>
    cases u' with
    | perm τ =>
      have eq : Set.EqOn τ (Function.Embedding.refl _) s := fun _ =>
        FPerm.On.fix on' disj.symm
      rw [h.equiv v on a eq, Atom.push_refl]; rfl
    | wall q => exact h.comm v v' a

end Dia

/-- Pure-wall quiver. -/
abbrev wallQ (g : Grid) : Shape where
  Lane := Lane g
  Edge := Lane.Edge

variable {g : Grid}

def wallBraid (g : Grid) : Braid (wallQ g) where
  left x := Lane.left x
  right := Lane.right
  swap := Lane.swap

namespace Dia
variable {C : Sheet}

/-- Representation obtained by evaluating each lane at its deviation
stacked with an arbitrary fixed deviation, and edges as atom actions. -/
def wallStack (d : Dia C) (g : Grid) (B : HMat ℕ) : Rep (wallQ g) C where
  ob (x : Lane g) := d.ob (x.stack B)
  arr {x} {y} (e : Lane.Edge x y) := d.arrow e.atom (Lane.stack x B)

def wallRep (d : Dia C) (g : Grid) : Rep (wallQ g) C where
  ob (x : Lane g) := d.ob x.dev
  arr {x} {y} (e : Lane.Edge x y) := d.arrow e.atom (Lane.dev x)

theorem wallStack_zero (d : Dia C) (g) : d.wallStack g 0 = d.wallRep g := by
  unfold wallStack wallRep
  simp only [Lane.stack_zero]

variable {d : Dia C} {B : HMat ℕ}

theorem Typed.wallStack (h : d.Typed) (b : Width B) : (d.wallStack g B).Valid := by
  intro (x : Lane g) (y : Lane g) (e : Lane.Edge x y)
  have on := h e.valid (x.width_stack b)
  rw [e.go_stack] at on
  exact on

theorem Typed.wallRep (h : d.Typed) : (d.wallRep g).Valid :=
  wallStack_zero d g ▸ h.wallStack .zero

/-- Padding actions intertwine the representations. -/
theorem Valid.wallStack_hom (h : d.Valid) {u : Atom} (v : u.Valid) (b : Width B) :
    (d.wallStack g B).Hom (d.wallStack g (u.go B))
      (fun x : Lane g => d.arrow (u.push x.arity.up) (x.stack B)) where
  on (x : Lane g) := by
    have on := h.on (v.push x.arity.up) (x.width_stack b)
    rw [Lane.stack_go] at on
    exact on
  nat {x y : Lane g} (e : Lane.Edge x y) := by
    obtain ⟨s,hs⟩ := u.exists_on
    have eq := h.disjoint e.valid e.support (v.push x.arity.up) (hs.push _)
      (x.arity.disjoint s) (x.width_stack b)
    rw [e.go_stack, Lane.stack_go] at eq
    conv at eq => lhs; rw [e.arity]
    exact eq.symm

private theorem wr_eq {x y x' y' : Lane g} (e : Lane.Edge x y) (e' : Lane.Edge x' y')
    (h : x = x') (k : e.atom = e'.atom) :
    (d.wallRep g).arr e = (d.wallRep g).arr e' :=
  congr (congrArg d.arrow k) (congrArg Lane.dev h)

/-- Coherence in the pure wall part. -/
theorem Valid.wall_coherent (h : d.Valid) :
    (wallBraid g).Coherent (d.wallRep g) where
  left_one {x y : Lane g} (f : Lane.Edge x y) := by
    refine wr_eq _ _ (one_mul x) ?_
    change f.atom.push ((1 : Lane g).arity.up) = f.atom
    rw [Lane.arity_one, Arity.up_zero, Atom.push_refl]
  right_one f := wr_eq _ _ (mul_one _) rfl
  left_left (x y : Lane g) {_ _} f := by
    refine wr_eq _ _ (mul_assoc ..) ?_
    change (Lane.Edge.atom f).push ((x*y).arity.up) =
      ((Lane.Edge.atom f).push y.arity.up).push x.arity.up
    rw [Atom.push_push, Lane.arity_mul, Arity.up_add_eq]
  left_right x {_ _} f z := wr_eq _ _ (mul_assoc ..) rfl
  right_right f y z := wr_eq _ _ (mul_assoc ..) rfl
  interchange {x x' y y' : Lane g} (f : Lane.Edge x x') (f' : Lane.Edge y y') := by
    have eq := ((h.wallStack_hom (g := g) f'.valid y.valid).nat f).symm
    rw [f'.go] at eq
    exact eq
  swap_swap (x y : Lane g) := by
    have hy : (x*y).dev.ren (x.arity.braid y.arity) = (y*x).dev :=
      (Lane.swap x y).go
    have eq := h.mul (x*y).valid (y.arity.braid x.arity) (x.arity.braid y.arity)
    rw [hy, Arity.braid_braid, h.one (x*y).valid] at eq
    exact eq
  swap_nat {x x' : Lane g} (f : Lane.Edge x x') (y : Lane g) := by
    have hy : (x*y).dev.ren (x.arity.braid y.arity) = (y*x).dev :=
      (Lane.swap x y).go
    have hf : f.atom.go (x*y).dev = (x'*y).dev :=
      (Lane.right f y).go
    have eq := h.equiv f.valid f.support (x*y).valid (e := y.arity.up)
      (σ := x.arity.braid y.arity) (fun _ => x.arity.braid_left y.arity)
    rw [hy,hf] at eq
    conv at eq => lhs; rw [f.arity]
    exact eq
  swap_mul (x y z : Lane g) := by
    let τ := (y.arity.braid z.arity).push x.arity.up
    have hy : (x*(y*z)).dev.ren τ = (x*(z*y)).dev := (Lane.left x (Lane.swap y z)).go
    have hb : x.arity.braid z.arity * τ = (x*y).arity.braid z.arity :=
      (x.arity.add_braid ..).symm
    have eq := h.mul (x*(y*z)).valid (x.arity.braid z.arity) τ
    rw [hy, hb, ← mul_assoc x z y] at eq
    conv at eq => rhs; rw [← mul_assoc x y z]
    exact eq.symm


theorem Hom.wallRep {d' : Dia C} {f} (h : d.Hom d' f) :
    (d.wallRep g).Hom (d'.wallRep g) (fun x : Lane g => f x.dev) where
  on x := h.on (Lane.valid x)
  nat {x y : Lane g} (e : Lane.Edge x y) := by
    have h := h.comm e.valid x.valid
    rw [e.go] at h
    exact h

theorem Valid.iso_perm (h : d.Valid) (b : Width B) (σ) :
    (d.arrow (.perm σ) B).Iso := by
  have hi := h.mul (b.ren σ) σ σ⁻¹
  rw [mul_inv_cancel, h.one (b.ren σ), HMat.ren_ren, ← FPerm.coe_mul, inv_mul_cancel,
    FPerm.coe_one, HMat.ren_id] at hi
  constructor
  · apply Arr.Mono.of_comp (g := d.arrow (.perm σ⁻¹) (B.ren σ))
    rw [h.mul b, inv_mul_cancel, h.one b]
    exact Ob.mono_id _
  · apply Arr.Epi.of_comp (f := d.arrow (.perm σ⁻¹) (B.ren σ))
    rw [hi]
    exact Ob.epi_id _

/-- Precompose by an embedding of axes. -/
def rename (d : Dia C) (e : ℕ ↪ ℕ) : Dia C where
  ob A := d.ob (A.ren e)
  arrow u A := d.arrow (u.push e) (A.ren e)

theorem Typed.rename (h : d.Typed) (e) : (d.rename e).Typed := by
  intro u hu A a
  have p := h (hu.push e) (a.ren e)
  rw [Atom.go_push] at p
  exact p

theorem Valid.rename (h : d.Valid) (e) : (d.rename e).Valid := by
  have dev (A : HMat ℕ) (σ : FPerm) : (A.ren e).ren (σ.push e) = (A.ren σ).ren e :=
    Atom.go_push (.perm σ) e A
  refine ⟨h.on.rename e, ?_, ?_, ?_, ?_⟩
  · intro A a
    simp only [Dia.rename, Atom.push_perm, FPerm.push_one]
    exact h.one (a.ren e)
  · intro A a σ τ
    simp only [Dia.rename, Atom.push_perm, FPerm.push_mul]
    rw [← dev]
    exact h.mul (a.ren e) _ _
  · intro p hp A a σ
    simp only [Dia.rename, Atom.push_perm, Atom.push_wall, HMat.ren_add]
    have eq : (p.ren σ).ren e = (p.ren e).ren (σ.push e) := by
      rw [Wall.ren_ren, Wall.ren_ren]
      exact congrArg p.ren (funext (σ.push_apply e)).symm
    rw [eq, ← dev, ← Wall.wt_ren]
    exact h.act (hp.ren e.injective) (a.ren e) _
  · intro p q hp hq A a
    simp only [Dia.rename, Atom.push_wall, HMat.ren_add, ← Wall.wt_ren]
    exact h.comm (hp.ren e.injective) (hq.ren e.injective) (a.ren e)

/-- Precomposing by an injection doesn't change the quiver representation,
up to isomorphism: imitate on each arity by a finite permutation. -/
theorem Valid.rename_iso (h : d.Valid) (e : ℕ ↪ ℕ) :
    ∃ f, (d.wallRep g).Hom ((d.rename e).wallRep g) f ∧ ∀ x, (f x).Iso := by
  choose σ hs using fun a : Arity g => FPerm.extends_inj a.axes e.injective
  refine ⟨fun x : Lane g => d.arrow (.perm (σ x.arity)) x.dev, ⟨?_,?_⟩,
    fun x => h.iso_perm (Lane.valid _) _⟩
  · intro (x : Lane g)
    have on := h.on (u := .perm (σ x.arity)) trivial x.valid
    rw [Atom.go_perm, x.support.ren_congr (hs _)] at on
    exact on
  · intro (x : Lane g) (y : Lane g) (f : Lane.Edge x y)
    have eq := h.equiv f.valid f.support x.valid (hs x.arity)
    rw [f.go, x.support.ren_congr (hs _)] at eq
    conv at eq => lhs; rw [f.arity]
    exact eq.symm

end Dia
end OAI.NumberTheory.BSD.RADCOM.C06.Transfer
