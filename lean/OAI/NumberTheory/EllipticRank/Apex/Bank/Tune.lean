module
public import OAI.NumberTheory.EllipticRank.Apex.Bank.Reel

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

namespace Reel
variable (D : Reel T N L)
variable {u : Log S P α}

abbrev Pitch (N : Lens J) := N.Fine → ℝ
abbrev Bass (N : Lens J) := N.Zoom → ℝ

/-- Demand three threshold families: differences at full depth;
slot pieces and output pieces at specified levels (expanded or kept
output, depending on e). -/
def Tune (e : Edges F) (a : Pitch N) (b : Bass N) (u : Log S P α) :=
  (∀ i, High L.d (D.diff i u)) ∧
  (∀ s, High (a s) (D.tone s u)) ∧
  ∀ z, High (b z) (D.note e z u)

variable {D}

omit [Fintype I] in
lemma high_share {d} (x : ∀ s, High d (D.tone s u)) (i) : High d (D.share i u) :=
  .sum (fun s _ => x s)

omit [Fintype I] in
lemma Sound.diff (h : D.Sound u) (i) : High 0 (D.diff i u) := by
  rw [diff_shape]
  exact (h.old i).sub (high_share h.tone i)

/-- From Ask and differences: tune slots to 0 and outputs to Ask threshold. -/
lemma Sound.asked (h : D.Sound u)
    (fit : J.Fits L) (ask : T.Passes (Ask J L D.f) u)
    (dif : ∀ i, High L.d (D.diff i u)) :
    D.Tune J.has (fun _ => 0) (fun z => J.h z.1.1) u := by
  refine ⟨dif,h.tone,fun z => ?_⟩
  rw [pass_ask] at ask
  simp_rw [diff_shape] at dif
  rw [note,trem_has]
  have k := ((High.relative h.old (high_share h.tone) dif (edges J L z.1)).cut
    (N.screen z).cell).weaken (fit.low z.1.1)
  rw [map_sub] at k
  exact k.undo ((ask z.1).inside (J.out _).cell (N.screen z).cell ((N.z z.1).sub z.2))

variable {a : Pitch N} {b : Bass N}

/-- From Full and high-enough slot pieces. -/
lemma response (full : T.Passes (Full L D.f) u)
    (x : ∀ s, High (a s) (D.tone s u))
    {e : Edges F}
    (hi : ∀ s, L.d ≤ a s)
    (sum : ∀ z s t, N.Hits z s t → e z.1 s.1 t.1 → b z ≤ a s + a t) :
    D.Tune e a b u := by
  rw [pass_full] at full
  refine ⟨fun i => ?_,x,fun z => D.high_note u e z x (sum z)⟩
  rw [diff_shape]
  exact (full i).sub (high_share (fun s => (x s).weaken (hi s)) i)

omit [Fintype I] in
/-- Discard terms if their threshold bounds are already automatic. -/
lemma Tune.swap (t : D.Tune J.has a b u) (g : J.Good)
    (high : ∀ z s t, N.Hits z s t → J.has z.1 s.1 t.1 →
      ¬Fleet.kept z.1 s.1 t.1 → b z ≤ a s + a t) :
    D.Tune Fleet.kept a b u := by
  refine ⟨t.1,t.2.1,fun z => ?_⟩
  rw [note_part D u g z]
  exact (t.2.2 z).sub (D.high_note u _ z t.2.1 (fun _ _ m k => high _ _ _ m k.1 k.2))

omit [Fintype I] in
/-- No need to project kept output onto its window: already supported there. -/
lemma trem_body (g : J.Good) (j : F.Entry) :
    helm (T.showAt u) (J.Z j) (D.trem Fleet.kept j u) = D.trem Fleet.kept j u := by
  unfold trem chord
  rw [map_sum]
  refine Finset.sum_congr rfl (fun ⟨s,t⟩ m => ?_)
  exact ((T.showAt u).action 0).mul C (N.win s).cell (N.win t).cell (J.out j).cell
    ((add_subset_add ((N.x s.1).sub s.2) ((N.x t.1).sub t.2)).trans
      (g.kept_sum _ _ _ (mem_pairs.mp m)))
    (D.tone_fixed u s) (D.tone_fixed u t)

omit [Fintype I] in
lemma Sound.trem_flash (h : D.Sound u) (j : F.Entry) :
    F.emit (fun s => T.sw D.w s u) j = D.trem Fleet.kept j u := by
  rw [←chord_kept]
  unfold trem
  exact chord_pull Sigma.fst (fun _ _ => Iff.rfl)
    (fun s => by rw [over_sigma]; exact h.weave s)

/-- A flat kept tune achieves flash and Full. -/
lemma Tune.flash {d : ℝ} {k : F.I → ℝ}
    (t : D.Tune Fleet.kept (fun _ => d) (fun z => 2*d+k z.1.1) u)
    (g : J.Good) (h : D.Sound u) (le : L.d ≤ d) :
    T.Passes (Full L D.f) u ∧ T.Shines D.w d k u := by
  rw [pass_full]
  refine ⟨fun i => ?_,fun s => ?_,fun j => ?_⟩
  · exact (D.diff_shape u i ▸ t.1 i : High _ (_ - _)).redo ((high_share t.2.1 i).weaken le)
  · rw [h.weave]
    exact .sum (fun _ _ => t.2.1 _)
  · rw [h.trem_flash,←trem_body g,helm,(N.z j).view]
    exact .sum (fun i _ => t.2.2 ⟨j,i⟩)

end Reel
end OAI.NumberTheory.EllipticRank.Apex
