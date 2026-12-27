module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Fleet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Pow
public import OAI.NumberTheory.BirchSwinnertonDyer.Ops
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WW.Lift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Mark.CabinDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CoeffGeo

/-!
# Retracts of word spaces
-/

@[expose] public section
noncomputable section

/-! ## Retracts in integral coordinates -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSDSpec.Trace.Sato
open BSD _root_.Matrix Matrix Filter Function
open scoped Kronecker Topology

variable {G : Type} [Group G]
  {n : Type} [Fintype n] [DecidableEq n]
  {m : Type} [Fintype m] [DecidableEq m]

/-- A specified equivariant retract. -/
structure Socket (U : Stack G m) (V : Stack G n) where
  i : Matrix n m ℤ
  r : Matrix m n ℤ
  ri : r * i = 1
  sub (c g) : (V c g).val * i.castInt ℂ = i.castInt ℂ * (U c g).val
  quo (c g) : (U c g).val * r.castInt ℂ = r.castInt ℂ * (V c g).val

namespace Socket

variable {U : Stack G m} {V : Stack G n} (s : Socket U V)
  {R : Type} [Ring R]

@[simp] theorem cancel : s.r.castInt R * s.i.castInt R = 1 := by
  rw [← castInt_mul, s.ri, castInt_one]

/-- Extend an integral tensor. -/
def pack (t : Matrix m m ℤ) : Matrix n n ℤ :=
  s.i * t * s.r

theorem pack_mul (a b : Matrix m m ℤ) : s.pack (a * b) = s.pack a * s.pack b := by
  simp only [pack, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc s.r, s.ri, Matrix.one_mul]

theorem pack_cast (t : Matrix m m ℤ) :
    (s.pack t).castInt R = s.i.castInt R * t.castInt R * s.r.castInt R := by
  simp [pack]

local notation "widen(" t ")" => s.i.castInt ℂ * t * s.r.castInt ℂ

theorem extend {c g} {t : Matrix m m ℂ}
    (h : (U c g).val * t = t * (U c g).val) :
    (V c g).val * widen(t) = widen(t) * (V c g).val := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, s.sub, Matrix.mul_assoc _ _ t, h]
  simp only [Matrix.mul_assoc, s.quo]

theorem narrow {c g} {t : Matrix m m ℂ} {z : Matrix n n ℂ}
    (h : (V c g).val * widen(t) = z * (V c g).val) :
    (U c g).val * t = (s.r.castInt ℂ * z * s.i.castInt ℂ) * (U c g).val := by
  simp only [Matrix.mul_assoc]
  rw [← s.sub, ← Matrix.mul_assoc z, ← h, Matrix.mul_assoc, Matrix.mul_assoc,
    s.cancel, Matrix.mul_one, ← Matrix.mul_assoc _ (s.i.castInt ℂ), s.sub]
  simp only [← Matrix.mul_assoc, s.cancel, Matrix.one_mul]

include s in
theorem abroad [TopologicalSpace G] (h : Abroad V) : Abroad U := by
  intro t ht g
  obtain ⟨u, hu⟩ := h (t := s.pack t)
    (by rw [s.pack_cast]; exact ht.mono fun _ => s.extend) g
  simp_rw [s.pack_cast] at hu
  refine ⟨s.r * u * s.i, fun c => ?_⟩
  rw [castInt_mul, castInt_mul]
  exact s.narrow (hu c)

def same (V : Stack G n) : Socket V V where
  i := 1
  r := 1
  ri := Matrix.one_mul _
  sub _ _ := by simp
  quo _ _ := by simp

variable {l : Type} [Fintype l] [DecidableEq l]
  {k : Type} [Fintype k] [DecidableEq k]

def product {U' : Stack G l} {V' : Stack G k} (t : Socket U' V') :
    Socket (fun c => kron (U c) (U' c)) (fun c => kron (V c) (V' c)) where
  i := s.i ⊗ₖ t.i
  r := s.r ⊗ₖ t.r
  ri := by rw [← mul_kronecker_mul, s.ri, t.ri, one_kronecker_one]
  sub _ _ := by
    rw [castInt_kronecker, val_kron, val_kron, ← mul_kronecker_mul, s.sub, t.sub, mul_kronecker_mul]
  quo _ _ := by
    rw [castInt_kronecker, val_kron, val_kron, ← mul_kronecker_mul, s.quo, t.quo, mul_kronecker_mul]

def reindex (e : m ≃ l) : Socket (fun c => relabel e (U c)) V where
  i := s.i.submatrix id e.symm
  r := s.r.submatrix e.symm id
  ri := by rw [← submatrix_mul _ _ _ _ _ bijective_id, s.ri, submatrix_one _ e.symm.injective]
  sub c g := by
    refine ((submatrix_mul _ (s.i.castInt ℂ) id id e.symm bijective_id).symm).trans ?_
    rw [s.sub, submatrix_mul _ _ _ _ _ e.symm.bijective]
    rfl
  quo c g := by
    refine (submatrix_mul_equiv _ (s.r.castInt ℂ) e.symm e.symm id).trans ?_
    rw [s.quo, submatrix_mul _ _ _ _ _ bijective_id]
    rfl

end Socket

abbrev Stack.pull (V : Stack G n) {H : Type} [Group H] (j : H →* G) : Stack H n :=
  fun c => (V c).comp j

theorem Abroad.pull [TopologicalSpace G] {V : Stack G n} (h : Abroad V)
    {H : Type} [Group H] [TopologicalSpace H] {j : H →* G}
    (hc : Continuous j) (ho : IsOpenMap j) :
    Abroad (V.pull j) := by
  have eq : map j (𝓝 1) = 𝓝 1 := by simpa using ho.map_nhds_eq (hc.continuousAt (x := 1))
  have same (t) : SoftCentre (V.pull j) t ↔ SoftCentre V t := by
    unfold SoftCentre
    rw [← eq]; rfl
  intro t ht g
  exact h ((same _).mp ht) (j g)

end BSDSpec.Trace.Sato

/-! ## Restricted retracts of positive words -/

namespace BSDSpec.Trace.Sato
open BSD _root_.Matrix Matrix Filter P4 Abelian
open scoped Kronecker Topology

variable (W : WW Unit)

def canvas : Stack (Galois ℚ) W.ι :=
  fun c => (c.z.mapMatrix.toMonoidHom.comp (W.coeff.act c.ℓ)).toHomUnits

theorem val_canvas (c g) :
    (canvas W c g).val = (W.coeff.act c.ℓ g).map c.z := rfl

theorem inj_z (c : View) : Function.Injective c.z :=
  (algebraMap ℚ_[c.ℓ] ℂ).injective.comp (fun _ _ => PadicInt.ext)

theorem z_cast {n m : Type} (c : View) (t : Matrix n m ℤ) :
    (t.castInt _).map c.z = t.castInt ℂ := by ext; simp

theorem transport (c) (t u : Matrix W.ι W.ι ℤ) (g) :
    (canvas W c g).val * t.castInt ℂ = u.castInt ℂ * (canvas W c g).val ↔
      W.coeff.act c.ℓ g * t.castInt _ = u.castInt _ * W.coeff.act c.ℓ g := by
  symm
  rw [← (Matrix.map_injective (inj_z c)).eq_iff]
  simp only [Matrix.map_mul, z_cast, val_canvas]

theorem lift_canvas {t} (h : SoftCentre (canvas W) (t.castInt ℂ)) :
    ∃ f : Coeff.GeoMap W.coeff W.coeff, f.matrix = t :=
  W.global_tensor W little.ℓ t <| h.mono fun g => (transport W little t t g).mp

theorem abroad_canvas : Abroad (canvas W) := by
  intro t ht g
  obtain ⟨f, rfl⟩ := lift_canvas W ht
  exact ⟨f.conj g, fun c => (transport ..).mpr (f.spec c.ℓ g)⟩

variable {G : Type} [Group G]
  {n : Type} [Fintype n] [DecidableEq n]
  {m : Type} [Fintype m] [DecidableEq m] {j : G →* Galois ℚ} {U : Stack G n} {V : Stack G m}

theorem canvas_product (Y : WW Unit) :
    (canvas (W * Y)).pull j =
      (fun c => kron ((canvas W).pull j c) ((canvas Y).pull j c)) := by
  funext c
  refine MonoidHom.ext fun g => Units.ext ?_
  change (canvas (W * Y) c (j g)).val = (canvas W c (j g)).val ⊗ₖ (canvas Y c (j g)).val
  simp only [val_canvas]
  ext
  exact map_mul c.z _ _

def Bare (j : G →* Galois ℚ) (V : Stack G m) : Prop :=
  ∃ W : WW Unit, W.All (fun a _ => a.neg = false) ∧
    Nonempty (Socket V ((canvas W).pull j))

namespace Bare

theorem product (hU : Bare j U) (hV : Bare j V) : Bare j (fun c => kron (U c) (V c)) := by
  obtain ⟨X, hX, ⟨s⟩⟩ := hU
  obtain ⟨Y, hY, ⟨t⟩⟩ := hV
  refine ⟨X * Y, by simpa using And.intro hX hY, ?_⟩
  rw [canvas_product]
  exact ⟨s.product t⟩

theorem reindex (h : Bare j U) (e : n ≃ m) :
    Bare j (fun c => relabel e (U c)) := by
  obtain ⟨X, hX, ⟨s⟩⟩ := h
  exact ⟨X, hX, ⟨s.reindex e⟩⟩

theorem one : Bare j (fun _ => (1 : G →* GL n ℂ)) := by
  let X : WW Unit := .base (.fin (Fintype.card n))
  have self : Bare j ((canvas X).pull j) :=
    ⟨X, by simp [X], ⟨Socket.same _⟩⟩
  let e : X.ι ≃ n := (Fintype.equivFin n).symm
  convert self.reindex e using 1
  funext c
  refine MonoidHom.ext fun g => Units.ext ?_
  rw [val_relabel]
  change 1 = Matrix.reindex e e (Matrix.map 1 c.z)
  simp

theorem abroad [TopologicalSpace G] (h : Bare j V) (hc : Continuous j) (ho : IsOpenMap j) :
    Abroad V := by
  obtain ⟨X, _, ⟨s⟩⟩ := h
  exact s.abroad ((abroad_canvas X).pull hc ho)

end Bare

end BSDSpec.Trace.Sato

/-! ## A Betti marking in positive words -/

namespace BSDSpec.Trace.Sato
open BSD _root_.Matrix Matrix Filter Common Abelian P4
open scoped Kronecker Topology


variable {K : Type} [Field K] [NumberField K] [Places K] [Algebra K ℂ]
  {A : Points K} {η : AlgebraicClosure K →ₐ[K] ℂ} {M : Mark A η}

theorem Mark.Cabin.bare (s : M.Cabin) : Bare s.j M.rho := by
  refine ⟨.atom (.plus s.X.primary) (), by simp, ⟨⟨s.I, s.R, s.retract, ?_, ?_⟩⟩⟩
  · intro c g
    have e := congrArg (fun m => Matrix.map m c.z) (s.i_move c.ℓ g)
    simp only [Matrix.map_mul, z_cast] at e
    exact e
  · intro c g
    have e := congrArg (fun m => Matrix.map m c.z) (s.r_move c.ℓ g)
    simp only [Matrix.map_mul, z_cast] at e
    exact e

end BSDSpec.Trace.Sato

end OAI.NumberTheory.BirchSwinnertonDyer
