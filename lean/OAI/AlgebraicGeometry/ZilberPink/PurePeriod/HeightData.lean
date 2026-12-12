module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.AlgebraicFlagLine
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.HeightDifference
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.FrameNormalization

/-!
# HeightData for a FlagLine

From the twisted frames over Qbar we get a totem `A, B`, arrays
valued in H^M/L and H^M. In particular `A` uses the frames, the
polarization, and the polynomial representation for the FlagLine.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator
open Spec AG _root_.AlgebraicGeometry.PSpace
variable {s : PureDomain} {V : PeriodQuotient s}
namespace SNCModel
variable {C : SNCModel V} {N : ℕ} {x : C.T} {d : s.D} {i : C.ι}
variable [QForm V.X] [QForm C.T] {e : C.T → Mat s.n}
variable {P : FormEmbedding V}

structure HeightData (C : SNCModel V) [QForm C.T] (P : FormEmbedding V) where
  gold : C.AlgebraicSNCModel
  N : ℕ
  l : ℕ
  hom : ∀ (c : ℂ) (A), P.L.R (c • A) = c ^ l • P.L.R A
  c : ℂ
  song : C.PeriodScaling P c
  ι : Type
  [fin : Finite ι]
  f : ι → C.TwistedFrame N
  constantFrame (i : ι) : (f i).ConstantFrame
  span (x : C.T) : ∃ i, IsUnit ((f i).raw x)

attribute [instance] HeightData.fin

lemma AlgebraicSNCModel.heightData (G : C.AlgebraicSNCModel) (P : FormEmbedding V) : Nonempty (HeightData C P) := by
  obtain ⟨N,hN⟩ := (C.generates G.bright).exists
  obtain ⟨c,hc⟩ := G.sing P
  obtain ⟨l,hl⟩ := P.L.homogeneous
  choose f h u using G.constantFrame hN
  let v x := {y | IsUnit ((f x).raw y)}
  have mem x : v x ∈ 𝓝 x :=
    (((f x).woven (u x)).eventually.filter_mono nhds_le_znhds).mono fun _ hy => hy.unit
  obtain ⟨t,k⟩ := CompactSpace.elim_nhds_subcover v mem
  exact ⟨G,N,l,hl,c,hc,t,fun i => f i,fun i => h i,fun x => by
    have : x ∈ ⋃ i ∈ t, v i := by rw [k]; trivial
    obtain ⟨i,m,e⟩ := mem_iUnion₂.mp this
    exact ⟨⟨i,m⟩,e⟩⟩

namespace HeightData
variable (E : HeightData C P)

def M := E.N * E.l

abbrev I := E.ι × P.L.m
abbrev J := C.ι ⊕ (P.ι × E.I)

def word (x : C.T) (j) :=
  E.c * C.extendSection P.L (P.f j) x

def A (x : C.T) (k : E.I) :=
  (P.L.R (((E.f k.1).raw x)ᵀ * C.Q x) *ᵥ P.L.baseGenerator) k.2

def B (x : C.T) : E.J → ℂ :=
  Sum.elim (fun j => C.projModel.v x j ^ E.M) (tie (E.word x) (E.A x))

lemma A_ne (x) : E.A x ≠ 0 := by
  obtain ⟨j,h⟩ := E.span x
  intro z
  apply P.L.baseGenerator_ne
  apply mulVec_injective_of_isUnit
    (P.L.unit (((isUnit_transpose _).mpr h).mul (C.Q_unit x)))
  rw [mulVec_zero]
  exact funext fun k => congrFun z (j,k)

lemma B_ne (x) : E.B x ≠ 0 := by
  obtain ⟨i,h⟩ := C.projModel.some x
  exact fun z => pow_ne_zero _ h (congrFun z (.inl i))

def t (x : C.T) : HeightDifference E.I E.J :=
  ⟨E.A x,E.B x,E.A_ne x,E.B_ne x⟩

def cost (d) := (E.t (C.p d)).heightDiff

lemma beam (j d) :
    C.beam P.L (fun x => E.word x j) d = E.c • P.f j d :=
  (C.beam_mul P.L (by rfl)).trans (congrArg (E.c • ·) (congrFun (C.beam_extendSection (P.form j)) d))

lemma word_ne {j} (h : P.f j d ≠ 0) : E.word (C.p d) j ≠ 0 :=
  mt (C.beam_zero_iff P.L (fun x => E.word x j) d).mpr
    (by rw [E.beam]; exact smul_ne_zero E.song.1 h)

lemma rep (d) : Rep (P.φ (V.p d)) (E.word (C.p d)) := by
  apply CP.rep_smul (w := fun j => C.extendSection P.L (P.f j) (C.p d)) _ E.song.1
  refine P.reps (C.beam_mem P.L 1 d)
    (mt (C.beam_zero_iff P.L 1 d).mp one_ne_zero) (fun i => ?_)
  exact (congrFun (C.beam_extendSection (P.form i)) d).symm.trans
    (C.beam_mul P.L (by rw [Pi.one_apply,mul_one]))

end HeightData
end SNCModel
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
