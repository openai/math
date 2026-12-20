module
public import OAI.NumberTheory.EllipticRank.Apex.Chorus.Lift
public import OAI.NumberTheory.EllipticRank.Apex.Weave.Lens
public import OAI.NumberTheory.EllipticRank.Apex.Weave.Miss
public import OAI.NumberTheory.EllipticRank.Apex.Weave.Book

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Set
open scoped Pointwise RealInnerProductSpace

variable {S : Scene} {C : Frame S} {U V : Set C.M}

variable {F : Fleet} {G I : Type} [Fintype I]

variable {J : Stencil C F G} {L : Desk C I G}

open Virtual Chip Filter Theater Sheet

variable {K P α : Type} [Field K] [NormedField P] [Finite α] [Nonempty α] {v : K →+* P}
variable {W : World S v α} {T : Theater S v α}

variable {N : Lens J}

lemma chord_kept {A : Type*} [CommRing A] (j : F.Entry) (x : F.Slot → A) :
    chord (Fleet.kept j) x = F.emit x j := by
  symm
  unfold Fleet.emit chord
  refine Finset.sum_bij (fun i _ => (F.x j.1 i j.2.2,F.y j.1 j.2.1 i))
    (fun i _ => mem_pairs.mpr ⟨i,rfl,rfl⟩) ?_ ?_ (fun _ _ => rfl)
  · simp [Fleet.x,Chunk.x]
  · rintro ⟨s,t⟩ h
    obtain ⟨i,rfl,rfl⟩ := mem_pairs.mp h
    exact ⟨i,Finset.mem_univ _,rfl⟩

/-- Use World.action rather than World.e for rewrites. -/
abbrev helm (W : World S v α) (U : Set C.M) := (W.action 0).e C U

lemma High.cut {x : W.A 0} {a} (h : High a x) (c : IsCell U) :
    High a (helm W U x) :=
  (W.contraction 0 C c x).trans h

lemma High.inside {x : W.A 0} {a} (h : High a (helm W U x)) (c : IsCell U)
    (d : IsCell V) (l : V ⊆ U) : High a (helm W V x) := by
  have k := h.cut d
  rwa [helm,helm,(W.action 0).inter C d c, inter_eq_left.mpr l] at k

/-- Semantics of a flat test as a single threshold condition. -/
lemma body_iff (W : World S v α) (c : C.Window U) (w : Word S P α) (a : ℝ) :
    Pass W.profile ⟨C,U,c,0,w,a,0⟩ ↔ High a (helm W U (W.value 0 w)) := by
  change Meets (W.profile 0) w C U (fun r => a+0*r) ↔ _
  simp only [zero_mul,add_zero,Meets,World.profile,W.value_cut]
  refine ⟨fun h => h U Subset.rfl c.cell a (by simp),fun k V l d b hb => ?_⟩
  rcases V.eq_empty_or_nonempty with rfl|⟨x,m⟩
  · change High b (helm W (∅ : Set C.M) (W.value 0 w))
    rw [helm,(W.action 0).empty]
    exact .zero
  exact (k.inside c.cell d l).weaken (hb x m)

end OAI.NumberTheory.EllipticRank.Apex
