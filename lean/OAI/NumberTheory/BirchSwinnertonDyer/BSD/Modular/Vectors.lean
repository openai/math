module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.VectorsBase
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Start.Trace

/-!
# The characteristic-zero module with Galois and trace

The `Spectral` API applies to `X.V` definitionally.
In particular, `Spectral.ext` uses pointwise evaluation at tests;
`Spectral.fixed_iff`, `fixedAt_iff`, `newAt_iff` transfer fixed-vector
conditions; `Spectral.smooth`, `central` apply everywhere.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular

namespace Spectral

open Auto

variable {p : Nat.Primes} {t : Packet p}

instance : SMul Gℚ (Spectral t) := ⟨point⟩

@[simp] theorem gal_apply (g : Gℚ) (x : Spectral t) (u : Tests p) :
    (g • x) u = g • x u := rfl

instance : DistribMulAction Gℚ (Spectral t) where
  smul_zero _ := ext fun _ => smul_zero _
  smul_add _ _ _ := ext fun _ => smul_add ..
  one_smul _ := ext fun _ => one_smul ..
  mul_smul _ _ _ := ext fun _ => mul_smul ..

instance : SMulCommClass Gℚ ℤ_[p] (Spectral t) :=
  ⟨fun g z x => ext fun u => smul_comm g z (x u)⟩

instance : SMulCommClass Gℚ (Cp p) (Spectral t) :=
  ⟨fun _ _ _ => ext fun _ => rfl⟩

instance : SMulCommClass Gℚ G (Spectral t) :=
  ⟨fun g z x => ext fun u => smul_comm g z (x u)⟩

instance : SMulCommClass G Gℚ (Spectral t) := .symm ..
instance : SMulCommClass ℤ_[p] Gℚ (Spectral t) := .symm ..
instance : SMulCommClass (Cp p) Gℚ (Spectral t) := .symm ..
instance : SMulCommClass ℤ_[p] G (Spectral t) := .symm ..
instance : SMulCommClass (Cp p) G (Spectral t) := .symm ..

end Spectral

namespace Start

open Auto Common B Filter Topology

variable {p q : Nat.Primes} (X : Start p)

/-- Our smooth Cp-space. Evaluation `x u : X.H` at tests `u : Tests p`. -/
abbrev V := Spectral X.packet

/-- Trace on V. -/
def vt (g : Gℚ) : AddMonoid.End X.V where
  toFun x := g • x + (cyc ℚ p g).val • g⁻¹ • x
  map_zero' := by simp
  map_add' _ _ := by rw [smul_add, smul_add, smul_add, add_add_add_comm]

theorem vt_eq (g : Gℚ) (x : X.V) :
    X.vt g x = g • x + (cyc ℚ p g).val • g⁻¹ • x := rfl

@[simp] theorem vt_apply (g : Gℚ) (x : X.V) (u : Tests p) :
    X.vt g x u = X.t g (x u) := rfl

theorem vt_comm (g h : Gℚ) : Commute (X.vt g) (X.vt h) :=
  DFunLike.ext _ _ fun x => Spectral.ext fun u => by
    simp only [end_mul_apply, vt_apply]
    rw [← end_mul_apply, ← end_mul_apply]
    exact DFunLike.congr_fun (X.t_comm g h).eq (x u)

theorem vt_conj (u g : Gℚ) : X.vt (u*g*u⁻¹) = X.vt g :=
  DFunLike.ext _ _ fun _ => Spectral.ext fun _ => by rw [vt_apply, vt_apply, t_conj]

theorem vt_smul (g : Gℚ) (c : Cp p) (x : X.V) :
    X.vt g (c • x) = c • X.vt g x := Spectral.ext fun _ => rfl

theorem vt_translate (g : Gℚ) (a : G) (x : X.V) :
    X.vt g (a • x) = a • X.vt g x :=
  Spectral.ext fun _ => by simp only [vt_apply, Spectral.translate_apply, t_translate]

theorem vt_gal (g h : Gℚ) (x : X.V) :
    X.vt g (h • x) = h • X.vt g x :=
  Spectral.ext fun _ => by simp only [vt_apply, Spectral.gal_apply, t_gal]

theorem fixed_vt {K : Level} {x : X.V} (hx : Fixed K x) (g) : Fixed K (X.vt g x) :=
  fun a ha => by rw [← vt_translate, hx a ha]

theorem vt_frob (h : q ≠ p) {x : X.V} (hx : FixedAt q ⊤ x) :
    X.vt (Frob q) x = hecke q x :=
  Spectral.ext fun u => by rw [vt_apply, t_frob _ h (x.fixedAt_iff.mp hx u), x.hecke_apply]

@[simp] theorem op_apply (P : Expr p Gℚ) (x : X.V) (u : Tests p) :
    P.op X.vt x u = P.op X.t (x u) :=
  P.map_op X.vt X.t (Spectral.apply u).toAddMonoidHom
    (fun _ _ => rfl) (fun _ _ => rfl) x

theorem vop_smul (P : Expr p Gℚ) (c : Cp p) (x : X.V) :
    P.op X.vt (c • x) = c • P.op X.vt x :=
  Spectral.ext fun _ => by simp

/-- Trace eigenvector. May be zero. -/
def Eigen (ρ : GRep Gℚ (Cp p)) (x : X.V) : Prop :=
  ∀ g, X.vt g x = ρ.tr g • x


/-- Occurrence of an eigenpacket within a given region.

We allow arbitrary regions (e.g. a level sector) and require a
nonzero vector whose *every* evaluation belongs to that region.
The index `ρ` is in a chosen basis as in `Lift`; the index is not
required unique for a given eigensystem.
-/
def Occurs (S : Set X.H) (ρ : GRep Gℚ (Cp p)) : Prop :=
  X.Lift ρ ∧ ∃ x, x ≠ 0 ∧ X.Eigen ρ x ∧ ∀ u, x u ∈ S

variable {X} {ρ : GRep Gℚ (Cp p)} {x y : X.V}

namespace Eigen

@[simp] theorem zero : X.Eigen ρ 0 := fun _ => by simp

theorem add (hx : X.Eigen ρ x) (hy : X.Eigen ρ y) : X.Eigen ρ (x+y) :=
  fun _ => by rw [map_add, hx, hy, smul_add]

theorem smul (hx : X.Eigen ρ x) (c : Cp p) : X.Eigen ρ (c • x) :=
  fun _ => by rw [vt_smul, hx, smul_comm]

theorem translate (hx : X.Eigen ρ x) (a : G) : X.Eigen ρ (a • x) :=
  fun _ => by rw [vt_translate, hx, smul_comm]

theorem gal (hx : X.Eigen ρ x) (h : Gℚ) : X.Eigen ρ (h • x) :=
  fun _ => by rw [vt_gal, hx, smul_comm]

theorem hecke (hx : X.Eigen ρ x) (h : q ≠ p) (hfix : FixedAt q ⊤ x) :
    hecke q x = ρ.tr (Frob q) • x := by rw [← X.vt_frob h hfix, hx]


theorem op (hx : X.Eigen ρ x) (P : Expr p Gℚ) :
    P.op X.vt x = P.eval ρ.tr • x := by
  induction P with
  | C z => rw [Expr.op_C_apply, Expr.eval_C, algebraMap_smul]
  | X g => rw [Expr.op_X, Expr.eval_X, hx]
  | add P Q i j =>
      rw [Expr.add_def, Expr.eval_add, Expr.op_add, add_smul, ← i, ← j]; rfl
  | mul P Q i j =>
      rw [Expr.mul_def, Expr.eval_mul, Expr.op_mul, end_mul_apply, j,
        vop_smul, i, mul_comm, mul_smul]

theorem op_test (hx : X.Eigen ρ x) (P : Expr p Gℚ) (u : Tests p) :
    P.op X.t (x u) = (P.eval ρ.tr • x) u := by rw [← op_apply, hx.op]

end Eigen

def eigenspace (X : Start p) (ρ : GRep Gℚ (Cp p)) : Submodule (Cp p) X.V where
  carrier := {x | X.Eigen ρ x}
  zero_mem' := Eigen.zero
  add_mem' := Eigen.add
  smul_mem' c _ hx := Eigen.smul hx c

theorem mem_eigenspace : x ∈ X.eigenspace ρ ↔ X.Eigen ρ x := Iff.rfl

namespace Occurs

variable {S T : Set X.H}

theorem mono (h : X.Occurs S ρ) (hst : S ⊆ T) : X.Occurs T ρ := by
  obtain ⟨hl,x,hx,he,hm⟩ := h
  exact ⟨hl,x,hx,he,fun u => hst (hm u)⟩

theorem lift (h : X.Occurs S ρ) : X.Lift ρ := h.1


theorem eval_zero (h : X.Occurs S ρ) (P : Expr p Gℚ)
    (hann : ∀ x ∈ S, P.op X.t x = 0) :
    P.eval ρ.tr = 0 := by
  obtain ⟨-,x,hx,he,hm⟩ := h
  have e : P.eval ρ.tr • x = 0 :=
    Spectral.ext fun u => by rw [← he.op_test, hann _ (hm u), Spectral.zero_apply]
  exact (smul_eq_zero.mp e).resolve_right hx

end Occurs

end Start
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular
