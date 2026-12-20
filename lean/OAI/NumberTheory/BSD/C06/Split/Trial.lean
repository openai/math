module

public import OAI.NumberTheory.BSD.C03.Tensor
public import OAI.NumberTheory.BSD.C06.Match.Integral
public import OAI.NumberTheory.BSD.C06.Split.Defs
public import OAI.NumberTheory.BSD.C06.Split.Energy
public import OAI.NumberTheory.BSD.Cat.Grid.CutDefs
public import OAI.NumberTheory.BSD.Prob.Label.StageDefs
import OAI.NumberTheory.BSD.Prob.Label.Stage
import OAI.NumberTheory.BSD.C06.Split.Triangle
public import OAI.NumberTheory.BSD.C03.Ops
import OAI.NumberTheory.BSD.C03.TensorMaps
import OAI.NumberTheory.BSD.C06.Match.IntegralProj

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C06.Split
open ShaFiniteness Stage AC HeckeWeil.AR MeasureTheory Set Filter

variable {A : AC} [A.Tensor] {K : Type} [Group K] [MeasurableSpace K]

structure Anchor (A : AC) [A.Tensor] (K : Type) [Group K] [MeasurableSpace K] where
  X : A.Bundle
  neutral : X.Neutral
  pos : 0 < X.rank
  label : Label (X ⊗ᵦ X).Cut K
  integral : label.Integral (X ⊗ᵦ X)
  cocycle : label.IsCocycle

structure Vertex (a : Anchor A K) (B : A.Bundle) where
  label : Label (B ⊗ᵦ a.X).Cut K
  integral : label.Integral (B ⊗ᵦ a.X)
  triangle : Label.Triangle label a.label label

variable {a : Anchor A K} {B C : A.Bundle}

structure Edge (b : Vertex a B) (c : Vertex a C) where
  label : Label (B ⊗ᵦ C).Cut K
  integral : label.Integral (B ⊗ᵦ C)
  triangle : Label.Triangle label c.label b.label

def Vertex.Invariant (b : Vertex a B) (U : B.Cut) : Prop :=
  b.label.Preserves (U ⊗ₛ ⊤)

def Anchor.vertex (a : Anchor A K) : Vertex a a.X :=
  ⟨a.label, a.integral, a.cocycle⟩

def Anchor.edge (a : Anchor A K) : Edge a.vertex a.vertex :=
  ⟨a.label, a.integral, a.cocycle⟩

variable {b : Vertex a B} {c : Vertex a C}

theorem Edge.total (e : Edge b c) :
    e.label.mass.real univ = B.rank * C.rank := by
  rw [measureReal_def, Label.mass_univ, ENNReal.toReal_ofReal (total_nonneg _)]
  exact B.rank_tens C

section
variable [TopologicalSpace K] [CompactSpace K] [PolishSpace K]

def Anchor.Bound (a : Anchor A K) (s : ℝ) : Prop :=
  ∀ {B C} {b : Vertex a B} {c : Vertex a C} (e : Edge b c), surplus s e.label.mass ≤ 0

structure Edge.Wins (e : Edge b c) (s : ℝ) : Prop where
  bound : a.Bound s
  exact : surplus s e.label.mass = 0
  neutralB : B.Neutral
  neutralC : C.Neutral
  rankB : B.rank = 1
  rankC : C.rank = 1

end
/-! ## Restriction in either vertex -/

omit [A.Tensor] in
private theorem slice {α : Type} [MeasurableSpace α] {B₁ B₂ : A.Bundle}
    (i : B₁ ⟶ᵦ B) (p : B ⟶ᵦ B₂) (h : i.obj.Short p.obj)
    {x : Label B.Cut α} (hx : x.Integral B) (hi : x.Preserves i.fiber.range) :
    ∃ y : Label B₁.Cut α, ∃ z : Label B₂.Cut α,
      y.Integral B₁ ∧ z.Integral B₂ ∧ y.Intertwines i.fiber x ∧
        x.Intertwines p.fiber z ∧ y.mass + z.mass = x.mass := by
  have hf := i.short_fiber h
  have hp : x.Preserves p.fiber.ker := hf.exact.range ▸ hi
  have hy := hi.viaMono hf.injective
  have hz := hp.viaEpi hf.surjective
  exact ⟨_,_, hx.of_mono i h.injective (i.isStrict_of_exact h.exact) hy,
    hx.of_epi p h.surjective hz, hy, hz,
    hy.mass_exact hz hf.injective hf.exact.range hf.surjective⟩

variable {U : B.Cut} {V : C.Cut}

omit [Group K] in
private theorem slice_left (C : A.Bundle)
    (r : B.Good U) {x : Label (B ⊗ᵦ C).Cut K} (hx : x.Integral (B ⊗ᵦ C))
    (h : x.Preserves (U ⊗ₛ ⊤)) :
    ∃ y z, Label.Integral (B.sub U r ⊗ᵦ C) y ∧ Label.Integral (B.quot U r ⊗ᵦ C) z ∧
      y.Intertwines (U.incl ⊗ₕ C.fiber.id) x ∧
      x.Intertwines (U.proj ⊗ₕ C.fiber.id) z ∧ y.mass + z.mass = x.mass := by
  refine slice ((B.incl U r).tens C.id) ((B.proj U r).tens C.id)
    ((B.short U r).tens_id C.flat) hx ?_
  change x.Preserves (U.incl ⊗ₕ C.fiber.id).range
  rw [Obj.Hom.range_tens, U.range_incl, Obj.Hom.range_id]
  exact h

omit [Group K] in
private theorem inter_id (B C : A.Bundle) (x : Label (B ⊗ᵦ C).Cut K) :
    x.Intertwines (B.fiber.id ⊗ₕ C.fiber.id) x := by
  simpa using! x.intertwines_id

theorem Vertex.invariant_top (b : Vertex a B) : b.Invariant ⊤ := by
  unfold Vertex.Invariant
  simp

section
variable [StandardBorelSpace K] [MeasurableMul₂ K]

private theorem Vertex.slice (h : b.Invariant U) (r : B.Good U) :
    ∃ b₁ : Vertex a (B.sub U r), ∃ b₂ : Vertex a (B.quot U r),
      b₁.label.Intertwines (U.incl ⊗ₕ a.X.fiber.id) b.label ∧
      b.label.Intertwines (U.proj ⊗ₕ a.X.fiber.id) b₂.label := by
  obtain ⟨y,z,hy,hz,ky,kz,_⟩ := slice_left a.X r b.integral h
  have h₀ := inter_id a.X a.X a.label
  refine ⟨⟨y,hy,?_⟩, ⟨z,hz,?_⟩, ky,kz⟩
  · exact b.triangle.of_injective U.incl_injective Function.injective_id Function.injective_id ky h₀ ky
  · exact b.triangle.of_surjective U.proj_surjective Function.surjective_id Function.surjective_id kz h₀ kz

namespace Edge
variable (e : Edge b c)

theorem invariant_left (hC : 0 < C.rank) (h : e.label.Preserves (U ⊗ₛ ⊤)) : b.Invariant U :=
  e.triangle.preserves hC h c.invariant_top

variable [MeasurableInv K]

theorem invariant_right (hB : 0 < B.rank) (h : e.label.Preserves (⊤ ⊗ₛ V)) : c.Invariant V :=
  e.triangle.preserves_right hB h b.invariant_top

theorem preserves (hU : b.Invariant U) (hV : c.Invariant V) :
    e.label.Preserves (U ⊗ₛ V) :=
  e.triangle.preserves_left a.pos hV hU

theorem sliceLeft (h : b.Invariant U) (r : B.Good U) :
    ∃ b₁ : Vertex a (B.sub U r), ∃ b₂ : Vertex a (B.quot U r),
    ∃ y : Edge b₁ c, ∃ z : Edge b₂ c,
      y.label.Intertwines (U.incl ⊗ₕ C.fiber.id) e.label ∧
      y.label.mass + z.label.mass = e.label.mass := by
  obtain ⟨b₁,b₂,h₁,h₂⟩ := Vertex.slice h r
  obtain ⟨y,z,hy,hz,ky,kz,m⟩ := slice_left C r e.integral (e.preserves h c.invariant_top)
  refine ⟨b₁,b₂,⟨y,hy,?_⟩,⟨z,hz,?_⟩,ky,m⟩
  · exact e.triangle.of_injective U.incl_injective Function.injective_id Function.injective_id
      ky (inter_id C a.X c.label) h₁
  · exact e.triangle.of_surjective U.proj_surjective Function.surjective_id Function.surjective_id
      kz (inter_id C a.X c.label) h₂

theorem sliceRight (h : c.Invariant V) (r : C.Good V) :
    ∃ c₁ : Vertex a (C.sub V r), ∃ c₂ : Vertex a (C.quot V r),
    ∃ y : Edge b c₁, ∃ z : Edge b c₂,
      y.label.Intertwines (B.fiber.id ⊗ₕ V.incl) e.label ∧
      y.label.mass + z.label.mass = e.label.mass := by
  obtain ⟨c₁,c₂,h₁,h₂⟩ := Vertex.slice h r
  have hv : e.label.Preserves (B.fiber.id ⊗ₕ V.incl).range := by
    rw [Obj.Hom.range_tens, V.range_incl, Obj.Hom.range_id]
    exact e.preserves b.invariant_top h
  obtain ⟨y,z,hy,hz,ky,kz,m⟩ := slice (B.id.tens (C.incl V r)) (B.id.tens (C.proj V r))
    ((C.short V r).id_tens B.flat) e.integral hv
  refine ⟨c₁,c₂,⟨y,hy,?_⟩,⟨z,hz,?_⟩,ky,m⟩
  · exact e.triangle.of_injective Function.injective_id V.incl_injective Function.injective_id
      ky h₁ (inter_id B a.X b.label)
  · exact e.triangle.of_surjective Function.surjective_id V.proj_surjective Function.surjective_id
      kz h₂ (inter_id B a.X b.label)

end Edge
end

/-! ## Rigidity on rectangles -/

namespace Edge.Wins

variable [TopologicalSpace K] [CompactSpace K] [PolishSpace K]
variable {B₀ C₀ : A.Bundle} {b₀ : Vertex a B₀} {c₀ : Vertex a C₀}
variable {w : Edge b₀ c₀} {s : ℝ}

theorem total (h : w.Wins s) : w.label.mass.real univ = 1 := by
  rw [w.total, h.rankB, h.rankC, mul_one]

variable [BorelSpace K] [MeasurableMul₂ K] [MeasurableInv K]

theorem rectangle (h : w.Wins s) (e : Edge b c)
    (hp : Proportional e.label.mass w.label.mass)
    (hU : b.Invariant U) (hV : c.Invariant V) (r : B.Good U) (r' : C.Good V) (t : Set K) :
    len ((U ⊗ₛ V) ⊓ e.label.ev t) = len (w.label.ev t) * (len U * len V) := by
  obtain ⟨_,_,x,x',hx,m⟩ := e.sliceLeft hU r
  rw [← m] at hp
  have px := hp.part h.exact (h.bound x) (h.bound x')
  obtain ⟨_,_,y,y',hy,m'⟩ := x.sliceRight hV r'
  rw [← m'] at px
  have py := px.part h.exact (h.bound y) (h.bound y')
  have hf : y.label.Intertwines (U.incl ⊗ₕ V.incl) e.label := by
    simpa only [Obj.Hom.tens_comp_tens, Obj.Hom.comp_id, Obj.Hom.id_comp] using! hx.comp hy
  have he := hf.map_ev t
  rw [Obj.Hom.range_tens, U.range_incl, V.range_incl] at he
  rw [← he, Obj.Hom.len_map_of_injective
    (Obj.Hom.tens_injective U.incl_injective V.incl_injective),
    y.label.len_ev, py.scale h.total, y.total, B.rank_sub, C.rank_sub, w.label.len_ev]

end Edge.Wins
end OAI.NumberTheory.BSD.C06.Split
