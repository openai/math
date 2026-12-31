module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Swing
public import OAI.NumberTheory.Langlands.ToriEdge

/-!
# Partners for absolute visits or high visits
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open Filter _root_.Topology LatticeModifications FieldSetup

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I : Type} {U : UFrame I} {x : Ramp g.clock I}

namespace AbsPlan

lemma OK.shield {p : AbsPlan g K} (h : p.OK) :
    ∃ J, g.d.Ready J ∧ ∀ v ∈ p.visits, g.Shield J v.l v.r := by
  by_cases w : ∀ v ∈ p.extra, v.l = v.r
  · refine ⟨_,g.d.ready_cold,fun v hv => .inl ?_⟩
    obtain rfl | h := List.mem_cons.mp hv
    · rfl
    · exact w v h
  push Not at w
  obtain ⟨a,ha,e⟩ := w
  obtain ⟨J,hj,se⟩ := g.exists_shield _ _ (h.extra a ha).left (h.extra a ha).wall
  refine ⟨J,hj,fun v hv => ?_⟩
  obtain rfl | h' := List.mem_cons.mp hv
  · exact .inl rfl
  · rw [h.wall a ha e,List.mem_singleton] at h'
    rw [h']
    exact se

end AbsPlan

namespace LongVisit

variable {v v' : LongVisit g K I}

lemma Swing.turned (h : v.Swing U x)
    (l : g.setup.Scope v.d.p) (eq : l.theta = g.frob v.d.F) :
    ∀ᶠ i in U.f, g.d.turned l.perm (v.fold i).turn = g.d.letter := by
  have : l.perm = g.perm v.d.F := by
    unfold Scope.perm
    rw [eq]
    rfl
  rw [this]
  exact h.restores.mono fun _ hf => (g.fixes_frobs_iff ..).mp hf

variable {B : Finset Nat.Primes}
    (l : ∀ d : Donor K, d.p ∉ g.S₀ → g.setup.Scope d.p)

lemma Duet.shares (h : v.Duet v' U) (hv : v.Swing U x) (hv' : v'.Swing U x)
    (eq : ∀ d hd, (l d hd).theta = g.frob d.F)
    (edge : g.EdgeLaw B U.f) :
    (g.maple g.d.hi Unit).Shares B U.f
      (g.drive (l v.d hv.good) Unit v.k)
      (g.drive (l v'.d hv'.good) Unit v'.k) := by
  obtain rfl | ⟨n,t,ht⟩ := h
  · exact edge.self _ _
  apply edge.high _ _ _ _ _ n hv'.nonneg
    (hv.turned _ (eq ..)) (hv'.turned _ (eq ..))
  obtain ⟨C,ch,cc⟩ := exists_compact_mem_nhds t
  exact ⟨C,ch,ht cc⟩

end LongVisit

end OAI.NumberTheory.Langlands.ArithmeticShtukas

