module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment.Lattice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment.NS
public import Mathlib.RepresentationTheory.Invariants
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProjectiveSaw
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PanelLink

/-!
# Polarization comparison for divisors
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment

open BSD.Common CategoryTheory
open scoped TensorProduct

variable {K : Type} [Field K]

namespace NS

open GS Var

/-! ## Cross bundles and classifying homomorphisms -/

def dbl (A : AV K) : NS A →+ (A.space.prod A.space).Pics :=
  QuotientAddGroup.lift _ _ le_rfl

lemma dbl_cl (A : AV K) (p) :
    dbl A (cl A p) = A.crossCls p := rfl

lemma dbl_monic (A : AV K) : Function.Injective (dbl A) := by
  refine (injective_iff_map_eq_zero _).mpr fun x => ?_
  obtain ⟨p,rfl⟩ := cl_surjective A x
  exact (cl_eq_zero ..).mpr

section

variable {A B : AV K} (P : Biext A.toGS B.toGS)

/-- The class P(x,f y). -/
def cloth : (A.toGS ⟶ B.toGS) →+ (A.space.prod A.space).Pics :=
  .mk' (fun f => pairCls (Var.fst A.toGS _) (push f (Var.snd _ A.toGS)) P.line.cl)
    (fun f g => by
      let a := Var.snd A.space A.toGS
      exact P.biPrimitive.right_add (Var.fst A.toGS _) (push f a) (push g a))

theorem classify (h : P.Universal) (x : NS A) :
    ∃! f, cloth P f = dbl A x := by
  obtain ⟨p,rfl⟩ := cl_surjective A x
  obtain ⟨Q,hQ⟩ := (Biext.exists_iff _).mpr (A.cubical p).biPrimitive
  have : ∃! f, P.IsAdjoint Q (𝟙 _) f := h (.id K) Q (𝟙 _)
  refine (existsUnique_congr ?_).mp this
  intro f
  rw [Biext.isAdjoint_iff, dbl_cl, ← hQ]
  rw [show push (𝟙 _) (Var.fst A.toGS _) = Var.fst A.toGS A.space from rfl, pairCls_fst_snd]
  rfl


lemma cloth_injective (h : P.Universal) : Function.Injective (cloth P) :=
  (injective_iff_map_eq_zero _).mpr fun _ e =>
    (classify P h 0).unique (by rw [e, map_zero]) (by rw [map_zero, map_zero])

def phi (h : P.Universal) : NS A →+ (A.toGS ⟶ B.toGS) :=
  .mk' (fun x => (classify P h x).choose) (by
    intro x y
    apply cloth_injective P h
    rw [map_add (cloth P), (classify P h x).choose_spec.1, (classify P h y).choose_spec.1,
      (classify P h (x+y)).choose_spec.1, map_add])

lemma phi_eq (h : P.Universal) (x) :
    cloth P (phi P h x) = dbl A x :=
  (classify P h x).choose_spec.1

lemma phi_injective (h : P.Universal) : Function.Injective (phi P h) :=
  fun _ _ e => dbl_monic A (by rw [← phi_eq P h, ← phi_eq P h, e])

variable {L : Type} [Field L] (i : K →+* L)

lemma cloth_bc (f) :
    cloth (A := A.bc i) (B := B.bc i) (P.bc i) (f.bc i) =
      (A.space.prod A.space).bcCls i (cloth P f) :=
  (bcCls_pair (Var.fst A.toGS _) (push f (Var.snd _ A.toGS)) P.line.cl i).symm

lemma phi_bc (h : P.Universal) (x) :
    phi (A := A.bc i) (B := B.bc i) (P.bc i) (h.bc i) (bc A i x) = (phi P h x).bc i := by
  apply cloth_injective _ (h.bc i)
  rw [phi_eq, cloth_bc, phi_eq]
  obtain ⟨x,rfl⟩ := cl_surjective A x
  exact (bc_cross x i).symm


/-- P on a graph. -/
def graph : (A.toGS ⟶ B.toGS) →+ NS A :=
  (cl A).comp ((pairCls (gen A.toGS) (gen A.toGS)).comp (cloth P))

lemma pair_cloth (f) {X : Sch K} (a b : A.Var X) :
    pairCls a b (cloth P f) = pairCls a (push f b) P.line.cl := by
  rw [show cloth P f =
    pairCls (Var.fst A.toGS _) (push f (Var.snd _ A.toGS)) P.line.cl from rfl,
    pairCls_pairCls]
  rfl

lemma dbl_graph (f) :
    dbl A (graph P f) = cloth P f + swapCls _ _ (cloth P f) := by
  let a := Var.fst A.toGS A.space
  let b := Var.snd A.space A.toGS
  let g := gen A.toGS
  suffices pairCls a b (A.crossCls (pairCls g g (cloth P f))) =
      pairCls a b (cloth P f) + pairCls b a (cloth P f) by
    rw [show a = Var.fst .. from rfl, show b = Var.snd .. from rfl,
      pairCls_fst_snd, pairCls_fst_snd] at this
    exact this
  rw [pair_cross, zero_pullCls_local]
  simp only [g, pullCls_pairCls, pair_cloth, precomp_gen, precomp_push, map_add]
  rw [P.biPrimitive.left, P.biPrimitive.right_add, P.biPrimitive.right_add]
  abel


lemma graph_phi (h : P.Universal) (x) :
    graph P (phi P h x) = x + x := by
  apply dbl_monic
  rw [dbl_graph, phi_eq, map_add]
  obtain ⟨x,rfl⟩ := cl_surjective A x
  rw [dbl_cl, swap_cross]


lemma phi_graph (h : P.Universal) {u} (s : P.IsAdjoint P.flip u u)
    {f g} (e : P.IsAdjoint P f g) :
    phi P h (graph P (f ≫ u)) = (f ≫ u) + (u ≫ g) := by
  apply cloth_injective P h
  rw [phi_eq, dbl_graph, map_add]
  refine congrArg (_ + ·) ?_
  let a := Var.fst A.toGS A.space
  let b := Var.snd A.space A.toGS
  change pairCls b a (cloth P (f ≫ u)) = pairCls a (push g (push u b)) P.line.cl
  rw [pair_cloth, e.pair_eq,
    show push (f ≫ u) a = push u (push f a) from rfl, s.pair_eq]
  exact pairCls_swap (push f a) (push u b) P.line.cl

end


variable (A : AV K)

/-- The integral classifying map. -/
def classifyOver {L : Type} [Field L] (i : K →+* L) :
    NS (A.bc i) →+ ((A.bc i).toGS ⟶ (A.dual.bc i).toGS) :=
  phi (A.poincare.bc i) (A.poincare_isDuality.bc i).1

lemma classify_bcAlong {L M : Type} [Field L] [Field M] (i : K →+* L)
    {k : K →+* M} (j : L →+* M) (h : j.comp i = k) (x) :
    classifyOver A k (bcAlong A j h x) =
      (classifyOver A i x).bcMap j h := by
  subst k
  exact phi_bc (A := A.bc i) (B := A.dual.bc i) _ j (A.poincare_isDuality.bc i).1 x

theorem lattice : Module.Finite ℤ (NS A) ∧ Module.Free ℤ (NS A) := by
  let i := (phi A.poincare A.poincare_isDuality.1).toIntLinearMap
  let e := (LinearEquiv.ofInjective i (phi_injective A.poincare A.poincare_isDuality.1)).symm
  exact ⟨Module.Finite.equiv e, Module.Free.of_equiv e⟩

end NS


/-! ## Rational comparison -/

variable (A : AV K)
variable (L R : Type) [Field L] [Algebra K L] [Field R]

abbrev Leaves :=
  R ⊗[ℤ] NS (A.bc (algebraMap K L))

namespace NS

def through : Leaves A L R →ₗ[R] Room A.toGS A.dual.toGS L R :=
  (classifyOver A _).toIntLinearMap.baseChange R

def writeMap : Room A.toGS A.dual.toGS L R →ₗ[R] Leaves A L R :=
  (graph (A := A.bc _) (B := A.dual.bc _) (A.poincare.bc (algebraMap K L))).toIntLinearMap.baseChange R

variable {L R} {M : Type} [Field M] [Algebra K M]

def extend (i : L →ₐ[K] M) : Leaves A L R →ₗ[R] Leaves A M R :=
  (bcAlong A i.toRingHom i.comp_algebraMap).toIntLinearMap.baseChange R

lemma through_extend (i : L →ₐ[K] M) (x : Leaves A L R) :
    through A M R (extend A i x) = move i (through A L R x) := by
  induction x using _root_.TensorProduct.inductionOn with
  | add _ _ e f => simp only [map_add, e, f]
  | tmul a x =>
    exact congrArg (a ⊗ₜ[ℤ] ·) (classify_bcAlong A _ i.toRingHom i.comp_algebraMap x)

lemma write_through (x : Leaves A L R) :
    writeMap A L R (through A L R x) = x + x := by
  induction x using _root_.TensorProduct.inductionOn with
  | add _ _ e f => rw [map_add, map_add, e, f, add_add_add_comm]
  | tmul a x =>
    rw [← TensorProduct.tmul_add]
    exact congrArg (a ⊗ₜ[ℤ] ·) (graph_phi (B := A.dual.bc _) _ (A.poincare_isDuality.bc _).1 x)


end NS

variable {A}

namespace Polar

open NS

variable (p : Polar A) [CharZero R]

def index : Leaves A L R →ₗ[R] Room A.toGS A.toGS L R :=
  (post A.toGS L R p.isog).symm.toLinearMap ∘ₗ through A L R

/-- Rational inverse: half the graph bundle. -/
def read : Room A.toGS A.toGS L R →ₗ[R] Leaves A L R :=
  (2 : R)⁻¹ • (writeMap A L R ∘ₗ (post A.toGS L R p.isog).toLinearMap)


variable {L R}

lemma post_index (x) :
    post A.toGS L R p.isog (p.index L R x) = through A L R x :=
  (post A.toGS L R p.isog).apply_symm_apply _

lemma read_apply (x) :
    p.read L R x = (2 : R)⁻¹ • writeMap A L R (post A.toGS L R p.isog x) :=
  rfl

lemma read_index (x) : p.read L R (p.index L R x) = x := by
  rw [read_apply, post_index, write_through, ← two_smul R, inv_smul_smul₀ (by norm_num)]

lemma index_injective : Function.Injective (p.index L R) :=
  Function.LeftInverse.injective p.read_index

lemma post_tmul (a : R) (f : A.HomOver A.toGS L) :
    post A.toGS L R p.isog (a ⊗ₜ f) = a ⊗ₜ (f ≫ p.u.baseChange L) := by
  rw [post_apply, coreMap, tcomp_tmul, one_mul]

lemma index_read (x) :
    p.index L R (p.read L R x) = (2 : R)⁻¹ • (x + p.rose L R x) := by
  induction x using _root_.TensorProduct.inductionOn with
  | add _ _ e f =>
    rw [map_add, map_add, e, f, ← smul_add, add_add_add_comm, map_add]
  | tmul a f =>
    apply (post A.toGS L R p.isog).injective
    rw [post_index, read_apply, map_smul, map_smul, map_add, post_rose_tmul, post_tmul,
      ← TensorProduct.tmul_add]
    exact congrArg (fun y => (2 : R)⁻¹ • (a ⊗ₜ[ℤ] y)) (phi_graph
      (A := A.bc (algebraMap K L)) (B := A.dual.bc (algebraMap K L))
      (u := p.u.baseChange L) (f := f) (g := AV.dualOver f)
      (A.poincare.bc (algebraMap K L)) (A.poincare_isDuality.bc (algebraMap K L)).1
      (p.pol.symmetric.bc (algebraMap K L)) (AV.dualOver_isAdjoint f))


lemma sym_display (x) :
    x + p.rose L R x =
      p.index L R (p.read L R x) + p.index L R (p.read L R x) := by
  rw [← two_smul R (p.index L R _), index_read, smul_inv_smul₀ (by norm_num)]

lemma symmetric (x) :
    p.rose L R (p.index L R x) = p.index L R x := by
  have := p.sym_display (p.index L R x)
  rwa [read_index, add_right_inj] at this

lemma symmetric_iff (x) :
    p.rose L R x = x ↔ x ∈ (p.index L R).range := by
  constructor
  · intro h
    exact ⟨p.read L R x, by rw [index_read, h, ← two_smul R, inv_smul_smul₀ (by norm_num)]⟩
  · rintro ⟨y,rfl⟩
    exact p.symmetric y

lemma involutive : Function.Involutive (p.rose L R) := by
  intro x
  apply add_left_cancel (a := p.rose L R x)
  rw [← map_add, sym_display, map_add, symmetric, ← sym_display, add_comm]

variable {M : Type} [Field M] [Algebra K M]

lemma index_extend (i : L →ₐ[K] M) (x) :
    p.index M R (extend A i x) = move i (p.index L R x) := by
  apply (post A.toGS M R p.isog).injective
  rw [post_index, post_move, post_index, through_extend]

lemma read_move (i : L →ₐ[K] M) (x) :
    p.read M R (move i x) = extend A i (p.read L R x) := by
  apply p.index_injective
  rw [index_read, index_extend, index_read, rose_move, map_smul, map_add]

end Polar

variable (A) [CharZero R]

namespace NS

lemma finite : Module.Finite R (Leaves A L R) :=
  Module.Finite.of_injective _ (Polar.exists A).some.index_injective

local notation "Ω" => AlgebraicClosure K

def act : Representation R (Ω ≃ₐ[K] Ω) (Leaves A Ω R) where
  toFun g := extend A g.toAlgHom
  map_one' := by
    obtain ⟨p⟩ := Polar.exists A
    refine LinearMap.ext fun x => p.index_injective ?_
    rw [Polar.index_extend]
    exact move_id _
  map_mul' g h := by
    obtain ⟨p⟩ := Polar.exists A
    refine LinearMap.ext fun x => p.index_injective ?_
    rw [Module.End.mul_apply, Polar.index_extend, Polar.index_extend, Polar.index_extend, move_move]
    rfl

variable [CharZero K]

lemma descent (x : Leaves A Ω R) :
    x ∈ (act A R).invariants ↔ x ∈ (extend A (Algebra.ofId K Ω)).range := by
  obtain ⟨p⟩ := Polar.exists A
  have fixed (g) : act A R g x = x ↔
      galRoom A.toGS A.toGS Ω R g (p.index Ω R x) = p.index Ω R x := by
    rw [← p.index_injective.eq_iff]
    change p.index _ _ (extend A _ x) = _ ↔ _
    rw [p.index_extend]
    rfl
  simp_rw [Representation.mem_invariants, fixed]
  rw [← descent_ground_iff]
  constructor
  · rintro ⟨f,h⟩
    exact ⟨p.read K R f, by rw [← Polar.read_move, h, Polar.read_index]⟩
  · rintro ⟨y,rfl⟩
    exact ⟨_, (p.index_extend _ y).symm⟩


open Module

lemma invariant_rank :
    finrank R (act A R).invariants = finrank ℤ (NS A) := by
  obtain ⟨p⟩ := Polar.exists A
  let i := Algebra.ofId K Ω
  have inj : Function.Injective (extend A i (R := R)) := by
    intro x y e
    apply p.index_injective
    apply move_injective i
    rw [← p.index_extend, ← p.index_extend, e]
  have : (act A R).invariants = (extend A i).range := SetLike.ext (descent A R)
  rw [this, ← (LinearEquiv.ofInjective _ inj).finrank_eq]
  have := (lattice A).2
  exact finrank_baseChange (R := R) (S := ℤ) (M' := NS A)

end NS

open Module

/-- Predicted pole order from the divisor side. -/
def picard : ℕ := finrank ℚ (NS.act A ℚ).invariants

lemma picard_eq [CharZero K] (p : Polar A) :
    (picard A : R) =
      (finrank R (Room A.toGS A.toGS K R) + LinearMap.trace R _ (p.rose K R)) / 2 := by
  rw [picard, NS.invariant_rank]
  have h : finrank R (Leaves A K R) = finrank ℤ (NS A) := by
    have := (NS.lattice A).2
    exact finrank_baseChange (R := R) (S := ℤ) (M' := NS A)
  have := NS.finite A K R
  rw [← h, ← LinearMap.trace_one, show 1 = p.read K R ∘ₗ p.index K R from
    (LinearMap.ext p.read_index).symm, LinearMap.trace_comp_comm']

  have : p.index K R ∘ₗ p.read K R = (2 : R)⁻¹ • (1 + p.rose K R) :=
    LinearMap.ext p.index_read
  rw [this, map_smul, map_add, LinearMap.trace_one, smul_eq_mul, ← div_eq_inv_mul]

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment
