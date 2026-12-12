module

public import OAI.AlgebraicGeometry.ZilberPink.Boundary.Frame
public import OAI.AlgebraicGeometry.ZilberPink.Boundary.Growth

/-!
# Algebraicity on fibers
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

def fiber (y : T.Y) := T.R ⁻¹' {y}

lemma zc_fiber (y) : ZC (T.fiber y) := zc_singleton.preimage T.morph

instance (y) : Fact (ZLC (T.fiber y)) := ⟨(T.zc_fiber y).zlc⟩

def fiberScale (y : T.Y) (p : T.fiber y × Puncture) : T.fiber y :=
  ⟨T.scale p.2 p.1, (T.R_scale ..).trans p.1.prop⟩

lemma fiberCover (y : T.Y) : ∃ K : Set (T.fiber y), IsCompact K ∧
    ∀ z, ∃ w ∈ K, ∃ t, z = T.fiberScale y (w,t) := by
  obtain ⟨C,hC,cover⟩ := T.cocompact y
  refine ⟨_,(T.zc_fiber y).isClosed.isClosedEmbedding_subtypeVal.isCompact_preimage hC, fun z => ?_⟩
  obtain ⟨c,hc,t,ht,e⟩ := cover.self_of_nhds z z.prop
  exact ⟨⟨c, show T.R c = y by rw [← T.R_scale t,e]; exact z.prop⟩,
    hc,⟨t,ht⟩,Subtype.ext e.symm⟩

namespace Frame

variable {T} [QForm T.Y] (F : T.Frame)

variable {y : T.Y}

lemma fiber_subset (hy : y ∈ F.O) : T.fiber y ⊆ F.U :=
  fun x he => show T.R x ∈ F.O from (show T.R _ = y from he).symm ▸ hy

lemma fiber_hol (hy : y ∈ F.O) (i) (z : T.fiber y) :
    HolAt (fun x : T.fiber y => F.g i x) z :=
  (F.hol i (F.fiber_subset hy z.prop)).comp regAt_subtype_val

def fiberConing (hy : y ∈ F.O) : Coning (T.fiber y) where
  act := T.fiberScale y
  morph := by
    apply imm_val.morph_of_comp
    change Morph (fun p : T.fiber y × Puncture => T.scale p.2.val p.1.val)
    have h := T.scale_morph.comp (morph_val (s := T.fiber y) |>.prodMap Morph.id)
    exact h
  nonvanishing z := by
    obtain ⟨i,-,hi,hne⟩ := F.nonvanishing F.separates (F.fiber_subset hy z.prop)
    exact ⟨fun x => F.g i x, _, hi, hne,
      continuous_iff_continuousAt.mpr (fun x => (F.fiber_hol hy i x).continuousAt),
      fun x t => F.wt_scale i (F.fiber_subset hy x.prop) t.prop⟩
  cover := T.fiberCover y

lemma fiber_graph [Coning.Compactifications] (hy : y ∈ F.O) (i) :
    ZC {p : T.X × ℂ | T.R p.1 = y ∧ F.g i p.1 = p.2} := by
  let G := {p : T.fiber y × ℂ | F.g i p.1 = p.2}
  have h : ZC G := Coning.zc_graph (C := F.fiberConing hy) (F.fiber_hol hy i)
    ⟨F.wt i, fun z t => F.wt_scale i (F.fiber_subset hy z.prop) t.prop⟩
  have e : {p : T.X × ℂ | T.R p.1 = y ∧ F.g i p.1 = p.2} =
      Prod.map Subtype.val (fun x => x) '' G := by
    apply Subset.antisymm
    · exact fun p hp => ⟨(⟨p.1,hp.1⟩,p.2),hp.2,rfl⟩
    · rintro _ ⟨p,hp,rfl⟩
      exact ⟨p.1.prop,hp⟩
  rw [e]
  exact h.image ((T.zc_fiber y).closedImm_val.prodMap ClosedImm.id)

end Frame
end OAI.AlgebraicGeometry.ZilberPink.Boundary.Seed.Setup
