module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.LES
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.Algebra.Module.ZMod

/-! # ℓ-adic towers; limits and rationalization -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open Function

/-- Inverse system, level n killed by ℓ^(n+1). -/
structure Tower (ℓ : ℕ) where
  obj : ℕ → Ab
  step (n : ℕ) : obj (n+1) →+ obj n
  killed (n : ℕ) (x : obj n) : (ℓ ^ (n+1) : ℕ) • x = 0

namespace Tower

variable {ℓ : ℕ} (T U V : Tower ℓ)

@[ext]
structure Hom where
  app (n : ℕ) : T.obj n →+ U.obj n
  comm (n : ℕ) (x : T.obj (n+1)) : U.step n (app _ x) = app _ (T.step n x)

@[ext]
structure Pair where
  app (n : ℕ) : T.obj n →+ U.obj n →+ V.obj n
  comm (n : ℕ) (x : T.obj (n+1)) (y : U.obj (n+1)) :
    V.step n (app _ x y) = app _ (T.step n x) (U.step n y)

@[simps]
def id : T.Hom T where
  app _ := AddMonoidHom.id _
  comm _ _ := rfl

variable {T U V}

@[simps]
def Hom.comp (g : U.Hom V) (f : T.Hom U) : T.Hom V where
  app n := (g.app n).comp (f.app n)
  comm _ _ := by simp only [AddMonoidHom.coe_comp, Function.comp_apply, comm]

instance : Zero (T.Hom U) := ⟨⟨0, by simp⟩⟩
instance : Add (T.Hom U) := ⟨fun f g => ⟨f.app + g.app, by simp [Hom.comm]⟩⟩
instance : Neg (T.Hom U) := ⟨fun f => ⟨-f.app, by simp [Hom.comm]⟩⟩

instance : AddCommGroup (T.Hom U) where
  add_assoc a b c := Hom.ext (add_assoc a.app b.app c.app)
  zero_add a := Hom.ext (zero_add a.app)
  add_zero a := Hom.ext (add_zero a.app)
  add_comm a b := Hom.ext (add_comm a.app b.app)
  neg_add_cancel a := Hom.ext (neg_add_cancel a.app)
  nsmul := nsmulRec
  zsmul := zsmulRec

@[simp] lemma Hom.zero_app (n) : (0 : T.Hom U).app n = 0 := rfl
@[simp] lemma Hom.add_app (f g : T.Hom U) (n) : (f + g).app n = f.app n + g.app n := rfl
@[simp] lemma Hom.neg_app (f : T.Hom U) (n) : (-f).app n = -f.app n := rfl

def Hom.Injective (f : T.Hom U) := ∀ n, Function.Injective (f.app n)
def Hom.Surjective (f : T.Hom U) := ∀ n, Function.Surjective (f.app n)
def Hom.Bijective (f : T.Hom U) := ∀ n, Function.Bijective (f.app n)
def Exact (f : T.Hom U) (g : U.Hom V) := ∀ n, Function.Exact (f.app n) (g.app n)
def SES (f : T.Hom U) (g : U.Hom V) := ∀ n, ShortExact (f.app n) (g.app n)

def FiniteLevels (T : Tower ℓ) : Prop := ∀ n, Finite (T.obj n)

/-! ## Inverse limit -/

@[ext]
structure lim (T : Tower ℓ) where
  val (n : ℕ) : T.obj n
  compat (n : ℕ) : T.step n (val (n+1)) = val n

instance : Zero T.lim := ⟨⟨0, by simp⟩⟩
instance : Add T.lim := ⟨fun x y => ⟨x.val + y.val, by simp [lim.compat]⟩⟩
instance : Neg T.lim := ⟨fun x => ⟨-x.val, by simp [lim.compat]⟩⟩

instance : AddCommGroup T.lim where
  add_assoc a b c := lim.ext (add_assoc a.val b.val c.val)
  zero_add a := lim.ext (zero_add a.val)
  add_zero a := lim.ext (add_zero a.val)
  add_comm a b := lim.ext (add_comm a.val b.val)
  neg_add_cancel a := lim.ext (neg_add_cancel a.val)
  nsmul := nsmulRec
  zsmul := zsmulRec

@[simp] lemma lim.zero_val (n) : (0 : T.lim).val n = 0 := rfl
@[simp] lemma lim.add_val (x y : T.lim) (n) : (x+y).val n = x.val n + y.val n := rfl
@[simp] lemma lim.neg_val (x : T.lim) (n) : (-x).val n = -x.val n := rfl

def π (T : Tower ℓ) (n : ℕ) : T.lim →+ T.obj n :=
  .mk' (fun x => x.val n) (fun _ _ => rfl)

lemma π_apply (n) (x : T.lim) : T.π n x = x.val n := rfl

@[simp] lemma lim.sub_val (x y : T.lim) (n) : (x-y).val n = x.val n - y.val n :=
  map_sub (T.π n) x y

@[simp] lemma lim.nsmul_val (k : ℕ) (x : T.lim) (n) : (k • x).val n = k • x.val n :=
  map_nsmul (T.π n) k x

lemma lim.ext' {x y : T.lim} (h : ∀ n, x.val n = y.val n) : x = y :=
  lim.ext (funext h)

/-! ## Scalar action -/

variable [Fact ℓ.Prime]
variable {M : Type*} {N : Type*} [AddCommGroup M] [AddCommGroup N]

@[instance_reducible]
def moduleOfKilled {n : ℕ} (h : ∀ x : M, (ℓ ^ n : ℕ) • x = 0) :
    Module ℤ_[ℓ] M :=
  letI := AddCommGroup.zmodModule h
  Module.compHom M (PadicInt.toZModPow n)

lemma map_smul_padic [Module ℤ_[ℓ] M] [Module ℤ_[ℓ] N] {n : ℕ}
    (f : M →+ N) (h : ∀ y : N, (ℓ ^ n : ℕ) • y = 0) (a : ℤ_[ℓ]) (x : M) :
    f (a • x) = a • f x := by
  obtain ⟨m,b,e⟩ : ∃ (m : ℕ) (b : ℤ_[ℓ]), a = m + ((ℓ ^ n : ℕ) : ℤ_[ℓ]) * b := by
    refine ⟨(PadicInt.toZModPow n a).val, ?_⟩
    have : (ℓ : ℤ_[ℓ]) ^ n ∣ a - (PadicInt.toZModPow n a).val := by
      rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub,
        map_natCast, ZMod.natCast_zmod_val, sub_self]
    obtain ⟨b,hb⟩ := this
    exact ⟨b, by rw [Nat.cast_pow, ← hb, add_sub_cancel]⟩
  rw [e]
  simp only [add_smul, mul_smul, Nat.cast_smul_eq_nsmul, map_add, map_nsmul, h]

@[instance_reducible]
def objModule (T : Tower ℓ) (n) : Module ℤ_[ℓ] (T.obj n) :=
  moduleOfKilled (T.killed n)

attribute [local instance] objModule

instance : SMul ℤ_[ℓ] T.lim where
  smul a x := ⟨a • x.val, fun n => (map_smul_padic _ (T.killed n) a _).trans
    (congrArg (a • ·) (x.compat n))⟩

instance : Module ℤ_[ℓ] T.lim where
  one_smul x := lim.ext (one_smul ℤ_[ℓ] x.val)
  mul_smul a b x := lim.ext (mul_smul a b x.val)
  smul_zero a := lim.ext (smul_zero a)
  smul_add a x y := lim.ext (smul_add a x.val y.val)
  add_smul a b x := lim.ext (add_smul a b x.val)
  zero_smul x := lim.ext (zero_smul ℤ_[ℓ] x.val)

/-- Any additive map into the limit is linear. -/
def linear [Module ℤ_[ℓ] M] (f : M →+ T.lim) : M →ₗ[ℤ_[ℓ]] T.lim where
  __ := f
  map_smul' a x := lim.ext' fun n =>
    map_smul_padic ((T.π n).comp f) (T.killed n) a x

def Hom.lim (f : T.Hom U) : T.lim →ₗ[ℤ_[ℓ]] U.lim :=
  linear (.mk'
    (fun x => ⟨fun n => f.app _ (x.val n), fun n =>
      (f.comm n _).trans (congrArg _ (x.compat n))⟩)
    (fun x y => Tower.lim.ext' fun n => map_add (f.app n) (x.val n) (y.val n)))

@[simp] lemma Hom.lim_val (f : T.Hom U) (x n) :
    (f.lim x).val n = f.app n (x.val n) := rfl

def Pair.left (p : T.Pair U V) (x : T.lim) : U.Hom V where
  app n := p.app n (x.val n)
  comm n y := (p.comm n _ y).trans (by rw [x.compat])

def Pair.flip (p : T.Pair U V) : U.Pair T V where
  app n := (p.app n).flip
  comm n x y := p.comm n y x

def Pair.lim (p : T.Pair U V) : T.lim →ₗ[ℤ_[ℓ]] U.lim →ₗ[ℤ_[ℓ]] V.lim where
  toFun x := (p.left x).lim
  map_add' x y := LinearMap.ext fun z => map_add (p.flip.left z).lim x y
  map_smul' a x := LinearMap.ext fun z => map_smul (p.flip.left z).lim a x

@[simp] lemma Pair.lim_val (p : T.Pair U V) (x y n) :
    (p.lim x y).val n = p.app n (x.val n) (y.val n) := rfl

/-! ## Rationalization -/

open scoped TensorProduct

def Q (T : Tower ℓ) := ℚ_[ℓ] ⊗[ℤ_[ℓ]] T.lim

instance : AddCommGroup T.Q := inferInstanceAs (AddCommGroup (ℚ_[ℓ] ⊗[ℤ_[ℓ]] T.lim))

instance : Module ℚ_[ℓ] T.Q := inferInstanceAs (Module _ (ℚ_[ℓ] ⊗[ℤ_[ℓ]] T.lim))

instance : Module ℤ_[ℓ] T.Q := inferInstanceAs (Module _ (ℚ_[ℓ] ⊗[ℤ_[ℓ]] T.lim))

instance : IsScalarTower ℤ_[ℓ] ℚ_[ℓ] T.Q :=
  inferInstanceAs (IsScalarTower ℤ_[ℓ] ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] T.lim))

def of (T : Tower ℓ) : T.lim →ₗ[ℤ_[ℓ]] T.Q := TensorProduct.mk _ _ _ 1

def extend [Module ℤ_[ℓ] M] [Module ℚ_[ℓ] M] [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] M]
    (f : T.lim →ₗ[ℤ_[ℓ]] M) : T.Q →ₗ[ℚ_[ℓ]] M :=
  TensorProduct.AlgebraTensorModule.lift (LinearMap.toSpanSingleton _ _ f)

lemma extend_of [Module ℤ_[ℓ] M] [Module ℚ_[ℓ] M] [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] M]
    (f : T.lim →ₗ[ℤ_[ℓ]] M) (x) :
    extend f (T.of x) = f x := by
  change TensorProduct.AlgebraTensorModule.lift _ (1 ⊗ₜ x) = _
  simp

def Qmap : (T.lim →ₗ[ℤ_[ℓ]] U.lim) →ₗ[ℤ_[ℓ]] T.Q →ₗ[ℚ_[ℓ]] U.Q :=
  LinearMap.baseChangeHom _ _ _ _

lemma Qmap_of (f : T.lim →ₗ[ℤ_[ℓ]] U.lim) (x) :
    Qmap f (T.of x) = U.of (f x) :=
  LinearMap.baseChange_tmul ..

def Hom.Q (f : T.Hom U) : T.Q →ₗ[ℚ_[ℓ]] U.Q :=
  Qmap f.lim

lemma Hom.Q_of (f : T.Hom U) (x) : f.Q (T.of x) = U.of (f.lim x) :=
  Qmap_of _ _

def Pair.Q (p : T.Pair U V) : T.Q →ₗ[ℚ_[ℓ]] U.Q →ₗ[ℚ_[ℓ]] V.Q :=
  extend (Qmap.comp p.lim)

lemma Pair.Q_left (p : T.Pair U V) (x) : p.Q (T.of x) = (p.left x).Q :=
  extend_of (Qmap.comp p.lim) x

lemma Pair.Q_of (p : T.Pair U V) (x y) :
    p.Q (T.of x) (U.of y) = V.of (p.lim x y) := by
  rw [p.Q_left, Hom.Q_of]
  rfl

@[elab_as_elim]
lemma Q_induction {P : T.Q → Prop}
    (of : ∀ x, P (T.of x))
    (add : ∀ x y, P x → P y → P (x + y))
    (smul : ∀ (a : ℚ_[ℓ]) x, P x → P (a • x)) (x : T.Q) : P x := by
  induction x using TensorProduct.inductionOn with
  | tmul a y =>
    have e : a ⊗ₜ[ℤ_[ℓ]] y = a • (1 ⊗ₜ y) := by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [e]
    exact smul _ (T.of y) (of y)
  | add => exact add _ _ ‹_› ‹_›

lemma Q_ext [Module ℚ_[ℓ] M] {f g : T.Q →ₗ[ℚ_[ℓ]] M}
    (h : ∀ x, f (T.of x) = g (T.of x)) : f = g := by
  apply LinearMap.ext; intro x
  induction x using Q_induction with
  | of => exact h _
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | smul a x hx => rw [map_smul, map_smul, hx]

lemma id_lim : T.id.lim = LinearMap.id := rfl

lemma Hom.comp_lim (g : U.Hom V) (f : T.Hom U) :
    (g.comp f).lim = g.lim.comp f.lim := rfl

lemma Hom.zero_lim : (0 : T.Hom U).lim = 0 := rfl

lemma Hom.add_lim (f g : T.Hom U) : (f+g).lim = f.lim + g.lim := rfl

lemma id_Q : T.id.Q = LinearMap.id :=
  Q_ext fun x => Hom.Q_of _ x

lemma Hom.comp_Q (g : U.Hom V) (f : T.Hom U) :
    (g.comp f).Q = g.Q.comp f.Q := by
  apply Q_ext; intro
  rw [Q_of, comp_lim, LinearMap.comp_apply, LinearMap.comp_apply, Q_of, Q_of]

lemma Hom.zero_Q : (0 : T.Hom U).Q = 0 :=
  map_zero Qmap

lemma Hom.add_Q (f g : T.Hom U) : (f+g).Q = f.Q + g.Q :=
  map_add Qmap f.lim g.lim

variable {T' U' V' : Tower ℓ}

lemma comm_Q {f : T.Hom U} {g : U.Hom V} {f' : T.Hom U'} {g' : U'.Hom V}
    (h : ∀ n x, g.app n (f.app n x) = g'.app n (f'.app n x)) (x : T.Q) :
    g.Q (f.Q x) = g'.Q (f'.Q x) := by
  have : g.comp f = g'.comp f' := Hom.ext (funext fun n => AddMonoidHom.ext (h n))
  apply DFunLike.congr_fun (f := g.Q.comp f.Q) (g := g'.Q.comp f'.Q)
  rw [← Hom.comp_Q, ← Hom.comp_Q, this]

def Pair.Comm (p : T.Pair U V) (p' : T'.Pair U' V')
    (f : T.Hom T') (g : U.Hom U') (h : V.Hom V') : Prop :=
  ∀ n x y, h.app n (p.app n x y) = p'.app n (f.app n x) (g.app n y)

variable {p : T.Pair U V} {p' : T'.Pair U' V'}
  {f : T.Hom T'} {g : U.Hom U'} {h : V.Hom V'}

lemma Pair.Comm.lim (c : p.Comm p' f g h) (x y) :
    h.lim (p.lim x y) = p'.lim (f.lim x) (g.lim y) :=
  Tower.lim.ext' fun n => c n (x.val n) (y.val n)

lemma Pair.Comm.Q (c : p.Comm p' f g h) (x y) :
    h.Q (p.Q x y) = p'.Q (f.Q x) (g.Q y) := by
  induction x using Q_induction with
  | add x z hx hz => simp only [map_add, LinearMap.add_apply, hx, hz]
  | smul a x hx => simp only [map_smul, LinearMap.smul_apply, hx]
  | of x =>
    rw [Hom.Q_of, Q_left, Q_left]
    exact comm_Q (fun n z => c n (x.val n) z) y

end Tower

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
