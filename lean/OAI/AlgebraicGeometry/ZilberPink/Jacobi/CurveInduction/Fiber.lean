module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.CurveInduction.FreeChart
import OAI.NumberTheory.Transcendence.Curves.Cover.Splitting
import OAI.NumberTheory.Transcendence.Curves.Cover.Analytic

/-!
# EtaleChart fibers

Using splitting, fibers, covering from Curves. Norm-shrink precisely removes
base points where the next sign function vanishes on some sheet.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi.CurveInduction

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems FlagGeneration.CurveDetection Coefficients Tangent Transport
open Filter _root_.Topology
open scoped unitInterval Matrix.Norms.Elementwise

variable {S : Hall} {b : CurveInduction S}

open MvPolynomial

abbrev Slot (b : CurveInduction S) := Option b.ι → ℂ

def coord (b : CurveInduction S) (h : b.Y.A) (y : b.Y.Pt) : b.Slot :=
  fun i => y (splice b.ξ (b.Q h) i)

lemma coord_t_ne (h : b.Y.A) (y : b.Y.Pt) (hx : b.coord h y none ≠ 0) : y b.t ≠ 0 :=
  fun z => hx (by change y (b.t * _) = 0; rw [map_mul,z,zero_mul])

namespace EtaleChart

variable {h : b.Y.A} (c : b.EtaleChart h)

lemma coord_slot (z : c.Z.Pt) :
    c.B.coord (c.pi.pt z) = b.coord h (c.port.loc.pt z) :=
  funext fun _ => by change z (c.pi.ψ _) = _; rw [pi_X]; rfl

lemma cut_val (y : b.Y.Pt) : y c.cut = c.B.eval (b.coord h y) := by
  let a : b.Y.A →ₐ[S.E] ℂ := { y.toRingHom with commutes' := y.commutes }
  exact comp_aeval_apply _ a _

lemma port_range (y : b.Y.Pt) :
    y ∈ Set.range c.port.loc.pt ↔ b.coord h y ∈ c.B.good := by
  rw [c.port.range_pt, Set.mem_ofPred_eq,cut_val]; rfl

section

-- specific clip instance scoped in section
local instance sheetAlg : Algebra c.B.A c.Z.A := c.pi.ψ.toAlgebra

local instance : IsScalarTower S.E c.B.A c.Z.A :=
  .of_algebraMap_eq fun x => (c.pi.comm x).symm

local instance : Module.Finite c.B.A c.Z.A := c.full.2.1
local instance : Algebra.Etale c.B.A c.Z.A := c.full.1
local instance : Module.Free c.B.A c.Z.A := c.full.2.2

lemma covering : IsCoveringMap c.pi.pt :=
  Sol.isCoveringMap_restrict (R := S.E) (B := c.Z.A) c.B.A

lemma finite (x : c.B.H.Pt) : {z | c.pi.pt z = x}.Finite :=
  Sol.finite_restrictFiber (R := S.E) (A := c.B.A) c.Z.A x

lemma closed : IsClosedMap c.pi.pt :=
  (Sol.isProperMap_restrict (R := S.E) (B := c.Z.A) c.B.A).isClosedMap

lemma surj : Function.Surjective c.pi.pt :=
  Set.range_eq_univ.mp (IsClopen.eq_univ
    ⟨c.closed.isClosed_range, c.covering.isOpenMap.isOpen_range⟩ (Set.range_nonempty _))

lemma norm_nonzero (u : c.Z.A) (x : Sol (algebraMap S.E ℂ) c.B.A) :
    x (Algebra.norm c.B.A u) ≠ 0 ↔ ∀ z, c.pi.pt z = x → z u ≠ 0 := by
  have : Finite {z // c.pi.pt z = x} := (c.finite x).to_subtype
  let := Fintype.ofFinite {z // c.pi.pt z = x}
  let e : {z // c.pi.pt z = x} ≃ Sol x.toRingHom c.Z.A :=
    Sol.restrictFiberEquiv _ x
  change x.toRingHom _ ≠ 0 ↔ _
  rw [((Sol.isSplitting x.toRingHom).reindex e).norm u, Finset.prod_ne_zero_iff]
  exact ⟨fun h z hz => h ⟨z,hz⟩ (Finset.mem_univ _), fun h i _ => h i.val i.property⟩

lemma matrix_sheet {ι : Type} [Fintype ι] [DecidableEq ι]
    (v : Module.Basis ι c.B.A c.Z.A)
    (x : Sol (algebraMap S.E ℂ) c.B.A)
    (z : ι → c.Z.Pt) (hover : ∀ i, c.pi.pt (z i) = x)
    (inj : Function.Injective z) :
    IsUnit (Matrix.of fun i j => z i (v j)) := by
  let e : {p // c.pi.pt p = x} ≃ Sol x.toRingHom c.Z.A :=
    Sol.restrictFiberEquiv _ x
  let z' (i : ι) := e ⟨z i, hover i⟩
  have split : Sol.IsSplitting z' := .of_injective
    (fun _ _ eq => inj (congrArg Subtype.val (e.injective eq)))
    (Module.finrank_eq_card_basis v).symm
  rw [Matrix.isUnit_iff_isUnit_det]
  exact (Sol.IsSplitting.iff_isUnit_det v).mp split

private lemma pretrim (u : b.Y.A) :
    ∃ p : b.Poly, ∀ x ∈ c.B.good, (aeval x (c.B.poly * p) ≠ 0 ↔
      ∀ y, b.coord h y = x → y u ≠ 0) := by
  obtain ⟨n,p,hp⟩ := IsLocalization.Away.surj c.B.poly
    (Algebra.norm c.B.A (c.port.loc.ψ u))
  have criterion (x : c.B.H.Pt) :
      aeval (c.B.coord x) p ≠ 0 ↔ ∀ y, b.coord h y = c.B.coord x → y u ≠ 0 := by
    rw [← c.B.apply_alg]
    change x (algebraMap _ _ p) ≠ 0 ↔ _
    rw [← hp, map_mul, map_pow, mul_ne_zero_iff, and_iff_left]
    swap; exact pow_ne_zero n ((c.B.unit.map x.toRingHom).ne_zero)
    refine (c.norm_nonzero _ x).trans ?_
    constructor
    · intro hh y e
      obtain ⟨z,rfl⟩ := (c.port_range y).mpr (e ▸ (c.B.good_coord x))
      exact hh z (c.B.injective_coord ((c.coord_slot _).trans e))
    · intro hh z e
      exact hh _ ((c.coord_slot z).symm.trans (congrArg _ e))
  have test (x) (hx : x ∈ c.B.good) :
      aeval x (c.B.poly * p) ≠ 0 ↔ ∀ y, b.coord h y = x → y u ≠ 0 := by
    rw [map_mul, mul_ne_zero_iff, and_iff_right (show aeval x c.B.poly ≠ 0 from hx)]
    simpa only [c.B.coord_point] using criterion (c.B.point x hx)
  exact ⟨p, test⟩

private lemma new_bed (x : b.ι → ℂ) (p : b.Poly) (ne : aeval (splice x 0) p ≠ 0) :
    ∃ B : BoundaryPair S.E b.ι, B.poly = p := by
  refine ⟨⟨⟨p, fun eq => ne (by rw [eq,map_zero])⟩, ?_⟩, rfl⟩
  intro eq
  apply ne
  have e : splice x 0 = fun i => aeval (R := S.E) x (splice X 0 i) := by
    funext i; cases i <;> simp [splice]
  change aeval _ p = 0 at eq
  rw [e, ← comp_aeval_apply, eq, map_zero]

lemma trim (g : b.Y.A) :
    ∃ c' : b.EtaleChart h,
      IsUnit (c'.port.loc.ψ (1 + b.Q h * g)) ∧
      ∀ x ∈ c.B.good, (∀ y, b.coord h y = x → y (1 + b.Q h * g) ≠ 0) → x ∈ c'.B.good := by
  let u := 1 + b.Q h * g
  obtain ⟨p,test⟩ := c.pretrim u
  obtain ⟨x,hx⟩ := c.B.face.nonempty_good
  have ne := (test _ ((c.B.good_face x).mp hx)).mpr (fun y e => by
    have hz : y (b.Q h) = 0 := congrFun e none
    dsimp only [u]
    rw [map_add, map_mul, hz, zero_mul, map_one, add_zero]
    exact one_ne_zero)
  obtain ⟨B,eB⟩ := new_bed _ _ ne
  let c' := c.subclip B (by rw [eB]; exact dvd_mul_right ..)
  refine ⟨c', ?_, fun x hx hh => ?_⟩
  swap
  · change aeval x B.poly ≠ 0
    rw [eB]
    exact (test x hx).mpr hh
  apply unit_hall c'.Z.H
  intro z
  let y := c'.port.loc.pt z
  have hy : aeval (b.coord h y) (c.B.poly * p) ≠ 0 := by
    rw [← eB]
    exact (c'.port_range _).mp ⟨z,rfl⟩
  refine (test _ ?_).mp hy y rfl
  rw [map_mul, mul_ne_zero_iff] at hy
  exact hy.1

end

end EtaleChart

end OAI.AlgebraicGeometry.ZilberPink.Jacobi.CurveInduction
