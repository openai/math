module

public import OAI.AlgebraicGeometry.ZilberPink.Boundary.Cocompact
public import OAI.AlgebraicGeometry.ZilberPink.Boundary.AlgebraicAction
public import OAI.AlgebraicGeometry.ZilberPink.Boundary.Cell

/-!
# Frame functions

Bundle the input to the Jacobi descent lemma. Transfer to the analytic
quotient and obtain positive weights.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Boundary.Seed.Setup
open OAI.NumberTheory.Transcendence Groups
open Pink Matrix Set
open scoped ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n]
variable (S : Seed n)
open Filter Topology Analytic
open scoped PointedDomain
variable [Needs] [DomainLaws]
open AG
variable {S} {s : System} (T : Setup S s)

structure Frame [QForm T.Y] where
  O : Set T.Y
  I : Type
  f : I → S.jac.dom → ℂ
  cm : ∀ y : T.Y, S.pure.CM y → QPt y
  good : (S.cell T.k).Frames T.KJ O f

namespace Frame

variable {T} [QForm T.Y] (F : T.Frame)

def U : Set T.X := T.R ⁻¹' F.O

lemma zo : ZO F.U := F.good.opens.preimage T.morph

instance : Fact (ZLC F.U) := ⟨F.zo.zlc⟩

lemma nonempty : F.U.Nonempty := F.good.nonempty.preimage T.R_surj

def g (i : F.I) (x : T.X) := F.f i (T.up x)

lemma mem {x} : T.π x ∈ F.U ↔ T.σ (S.r x) ∈ F.O := by
  rw [U,mem_preimage,T.Rπ]

lemma gep (i) {x} (hx : T.π x ∈ F.U) :
    F.g i (T.π x) = F.f i x :=
  T.descent _ x (F.good.invariant i (F.mem.mp hx))

lemma hol (i) {x} (hx : x ∈ F.U) : HolAt (F.g i) x := by
  obtain ⟨j,hj,e⟩ := T.π_section x
  have h := F.good.hol i (x := j x) (F.mem.mp (e.self_of_nhds.symm ▸ hx))
  apply (h.comp hj).congr
  filter_upwards [e,F.zo.isOpen.mem_nhds hx] with y he hy
  rw [Function.comp_apply, ← F.gep i (show T.π (j y) ∈ F.U by rwa [he]), he]

def wt (i : F.I) : ℕ := (F.good.homogeneous i).choose

lemma scale_mem {x} (t) : T.scale t x ∈ F.U ↔ x ∈ F.U := by
  rw [U,mem_preimage,T.R_scale,mem_preimage]

lemma wt_scale (i) {x} (hx : x ∈ F.U) {t} (ht : t ≠ 0) :
    F.g i (T.scale t x) = t ^ F.wt i * F.g i x := by
  obtain ⟨a,rfl⟩ := T.π_surj x
  rw [F.gep i hx, ← wind_blog ht, T.scale_wind, F.gep i (by rwa [← T.scale_wind,F.scale_mem])]
  exact (F.good.homogeneous i).choose_spec a (F.mem.mp hx) _

/-- The test that an index subset still separates fibers. -/
def Separates (B : Set F.I) : Prop :=
  ∀ x ∈ F.U, ∀ y ∈ F.U, T.R x = T.R y → (∀ i ∈ B, F.g i x = F.g i y) → x = y

lemma separates : F.Separates univ := by
  intro x hx y hy e h
  obtain ⟨a,rfl⟩ := T.π_surj x
  obtain ⟨b,rfl⟩ := T.π_surj y
  rw [T.Rπ,T.Rπ] at e
  exact F.good.sep (F.mem.mp hx) e fun i =>
    (F.gep i hx).symm.trans ((h i trivial).trans (F.gep i hy))

lemma nonvanishing {B} (hB : F.Separates B) {x} (hx : x ∈ F.U) :
    ∃ i ∈ B, 0 < F.wt i ∧ F.g i x ≠ 0 := by
  obtain ⟨t,ht⟩ := ((T.finite_scale x x).insert 0).exists_notMem
  have nt : t ≠ 0 := fun h => ht (Or.inl h)
  by_contra! h
  apply ht
  refine Or.inr ⟨nt,hB _ ((F.scale_mem _).mpr hx) _ hx (T.R_scale ..) (fun i hi => ?_)⟩
  rw [F.wt_scale i hx nt]
  rcases (F.wt i).eq_zero_or_pos with hz|hp
  · rw [hz,pow_zero,one_mul]
  · rw [h i hi hp,mul_zero]

end Frame
end OAI.AlgebraicGeometry.ZilberPink.Boundary.Seed.Setup
