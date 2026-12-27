module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Coded
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.HMon
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PencilData.LineData
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Radical
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CurveDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineEval


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open Common Module
open scoped PowerSeries
local notation "𝕂" => AlgebraicClosure ℚ

/-- A geometric pencil and choices. `x`, `y` are the sections defining the map to
projective space. `split` are homogeneous generators, free over `x`,`y`. -/
structure GPencilProto (X : Curve 𝕂) (L : LineBundle X.toSch) (x y : L.Section) where
  P : Pencil
  coded : P.Coded
  radical : P.Radical
  deg_eq : (P.deg : ℤ) = L.degree
  generate (p : X.pts 𝕂) : x.app p ≠ 0 ∨ y.app p ≠ 0
  points : X.pts 𝕂 ≃ P.Point
  split (g : P.Gen) : (L ^ P.start g).Section
  basis (d : ℕ) : Basis (P.HMon d) 𝕂 (L^d).Section
  split_unit :
    (split P.unit).regrade ((P.good.start_eq_zero _).mpr rfl) = LineBundle.Section.one
  basis_eq (d : ℕ) (m : P.HMon d) :
    basis d m =
      ((split m.1.gen).gmul (x.pow m.1.x)).gmul' (y.pow m.1.y) m.2
  param (p : X.pts 𝕂) : X.Param p
  frame (p : X.pts 𝕂) : (L.fiber (param p).arc).Frame
  tX (p) : P.tX (points p) = L.taylor (param p).arc (frame p) x
  tY (p) : P.tY (points p) = L.taylor (param p).arc (frame p) y
  tGen (p g) : P.tGen (points p) g =
    (L ^ P.start g).taylor (param p).arc ((frame p).pow _) (split g)

namespace GPencilProto
variable {X : Curve (AlgebraicClosure ℚ)} {L : LineBundle X.toSch}
  {x y : L.Section} (G : GPencilProto X L x y)

/-- Splitting generators with their degrees (up to reordering). -/
def support : Set (Σ n : ℕ, (L^n).Section) :=
  Set.range fun g => ⟨_, G.split g⟩

variable (X L x y) in
/-- Pencils available with a given support. -/
def available (s : Set (Σ n : ℕ, (L^n).Section)) (P : PencilData) : Prop :=
  ∃ H : GPencilProto X L x y, H.support = s ∧ H.P.toPencilData = P

open Classical PencilData in
/-- Choose a representative, giving priority to the standard line pencil. -/
def select (p : PencilData → Prop) : PencilData :=
  if p projectiveLine then projectiveLine else @epsilon _ ⟨projectiveLine⟩ p

def Canonical : Prop :=
  G.P.toPencilData = select (available X L x y G.support)

theorem canonical_line (h : G.P.toPencilData = PencilData.projectiveLine) : G.Canonical := by
  rw [Canonical, select, _root_.ite_eq_left ⟨G,rfl,h⟩]
  exact h

theorem exists_canonical : ∃ H : GPencilProto X L x y, H.Canonical ∧ H.support = G.support := by
  have : available X L x y G.support (select (available X L x y G.support)) := by
    unfold select
    split
    · assumption
    · exact Classical.epsilon_spec ⟨_,G,rfl,rfl⟩
  obtain ⟨H,h,h'⟩ := this
  exact ⟨H, by rwa [Canonical, h], h⟩

end GPencilProto

/-- We restrict the slot palette to one `Pencil` per geometric input
(curve with sections and splitting support, up to isomorphism), suppressing
noise such as arbitrary relabellings of the points. For the resulting countable
palette (including transport along isomorphisms), see
[Pivot](Pivot.lean) and
[Matchbook](../../BSDSpec/SAC/Matchbook.lean). -/
structure GPencilData (X : Curve 𝕂) (L : LineBundle X.toSch) (x y : L.Section)
    extends GPencilProto X L x y where
  canonical : toGPencilProto.Canonical

/-- Underlying geometric data. -/
structure PencilCore where
  X : Curve 𝕂
  L : LineBundle X.toSch
  x : L.Section
  y : L.Section

/-- A bundled geometric pencil. -/
structure GPencil extends PencilCore, GPencilData X L x y

def Pencil.IsGeom (P : Pencil) : Prop := ∃ G : GPencil, G.P = P

theorem Pencil.IsGeom.radical {P : Pencil} (h : P.IsGeom) : P.Radical := by
  obtain ⟨G,rfl⟩ := h
  exact G.radical

theorem Pencil.IsGeom.coded {P : Pencil} (h : P.IsGeom) : P.Coded := by
  obtain ⟨G,rfl⟩ := h
  exact G.coded

namespace GPencilData
variable {X : Curve (AlgebraicClosure ℚ)} {L : LineBundle X.toSch}
  {x y : L.Section} (G : GPencilData X L x y)

/-- Bundle. -/
def bundle : GPencil := ⟨⟨X,L,x,y⟩,G⟩

theorem isGeom : G.P.IsGeom := ⟨G.bundle,rfl⟩

theorem read_basis {S : Type} [CommRing S] {f : 𝕂 →+* S}
    (u : L.Total f) (d : ℕ) (m : G.P.HMon d) :
    u.read (G.basis d m) =
      u.read (G.split m.1.gen) * u.coord x ^ m.1.x * u.coord y ^ m.1.y := by
  simp [G.basis_eq]

/-- The Taylor expansion map at a point with the specified frame and parameter. -/
def taylor (p : X.pts 𝕂) (d : ℕ) : (L^d).Section →ₗ[𝕂] 𝕂⟦X⟧ :=
  (L^d).taylor (G.param p).arc ((G.frame p).pow d)

theorem taylor_basis (p : X.pts 𝕂) (d : ℕ) (m : G.P.HMon d) :
    G.taylor p d (G.basis d m) = G.P.term (G.points p) m.1 := by
  rw [PencilData.term, G.tGen, G.tX, G.tY]
  exact G.read_basis ⟨(G.param p).arc,G.frame p⟩ d m

/-- Monomial coordinates to sections. -/
def sections (d : ℕ) : (G.P.HMon d → 𝕂) ≃ₗ[𝕂] (L^d).Section :=
  (G.basis d).equivFun.symm

theorem sections_apply (d : ℕ) (a : G.P.HMon d → 𝕂) :
    G.sections d a = ∑ m, a m • G.basis d m :=
  (G.basis d).equivFun_symm_apply _

theorem taylor_sections (p : X.pts 𝕂) (d : ℕ) (a : G.P.HMon d → 𝕂) :
    G.taylor p d (G.sections d a) = G.P.expansion (G.points p) (G.P.inflate d a) := by
  simp [sections_apply, taylor_basis, Pencil.expansion_inflate]

theorem coeff_taylor_sections (p : X.pts 𝕂) (d : ℕ) (a : G.P.HMon d → 𝕂)
    (m : ℕ) (i : Fin m) :
    PowerSeries.coeff i (G.taylor p d (G.sections d a)) =
      (G.P.taylor (G.points p) d m).mulVec a i := by
  rw [taylor_sections, Pencil.taylor_mulVec]

theorem taylor_injective (p : X.pts 𝕂) (d : ℕ) : Function.Injective (G.taylor p d) := by
  rw [injective_iff_map_eq_zero]
  intro s h
  obtain ⟨a,rfl⟩ := (G.sections d).surjective s
  by_cases ha : a = 0
  · rw [ha, map_zero]
  have hne : G.P.inflate d a ≠ 0 :=
    fun h0 => ha (G.P.inflate_injective d (by rw [h0, map_zero]))
  obtain ⟨D,hD,_⟩ := G.P.good.divisor _ _ (G.P.pure_inflate _ _) hne
  specialize hD (G.points p)
  rw [← taylor_sections, h, PowerSeries.order_zero] at hD
  exact (_root_.ENat.natCast_ne_top _ hD.symm).elim

/-- The pencil multiplication table is indeed that of the sections. -/
theorem sections_table (g h : G.P.Gen) :
    G.sections (G.P.start g + G.P.start h) (fun m => G.P.table g h m.1) =
      (G.split g).gmul (G.split h) := by
  let p := G.points.symm Classical.ofNonempty
  apply G.taylor_injective p
  rw [taylor_sections, G.P.inflate_of_pure _ (G.P.good.table_weight g h),
    G.P.good.expansion_table, G.tGen, G.tGen]
  exact (LineBundle.Total.read_gmul ⟨(G.param p).arc,G.frame p⟩ ..).symm

end GPencilData
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
