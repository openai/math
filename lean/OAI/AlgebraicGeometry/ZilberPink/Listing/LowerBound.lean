module

public import OAI.AlgebraicGeometry.ZilberPink.Listing.OpenTests
public import OAI.AlgebraicGeometry.ZilberPink.Listing.Upper
import OAI.AlgebraicGeometry.ZilberPink.AG.Avoidance
import OAI.AlgebraicGeometry.ZilberPink.Period.LieAlgebra

/-!
# Certifying lower bounds for amplitude

For a component Z of a packet, in any patch we can use
an *open* test for amplitude at least d. Though we only
need this upper bound on d generically, if the test succeeds
at any point (coming from Z) the amplitude of Z is at least d.

Conversely at a generic point the test succeeds even with d
equal to the exact amplitude of Z.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Listing

open OAI.NumberTheory.Transcendence Effective Geo
open AG Set Classical

open Groups (FI)

variable (T : Tile)

open Groups (TensorExpr)
open Period
open DegreeEstimates (Tuned Detects Gap Goal)
open Filter _root_.Topology

variable {T} {X : AffineSystem (T.ipow 1)} {e : TensorExpr}
variable (s : T.Spec) (h : X.Good) (t : Tuned T X)

variable {b d n m : ℕ}

include s in
lemma exists_ample {Y : Set (T.Pow 1)}
    (i : ZI Y) (k : ZK Y) (sub : Y ⊆ T.base 1) : ∃ x ∈ Y, T.a Y ≤ T.a {x} := by
  let avoid := {Z | T.special 1 Z ∧ ¬ Y ⊆ Z}
  have : Countable avoid := ((s.countable 1).mono
    (show avoid ⊆ _ from fun _ hz => hz.1)).to_subtype
  obtain ⟨x,hx,f⟩ := i.exists_avoid k (fun Z : avoid => s.closed Z.prop.1)
    (fun Z => Z.prop.2)
  have sp := s.sp zi_singleton (singleton_subset_iff.mpr (sub hx))
  refine ⟨x,hx,dimZ_mono (s.minimal sp ?_)⟩
  exact of_not_not fun a => f ⟨_,sp,a⟩ (subset_specialClosure _ rfl)

include h

include t in
lemma high_at {p} (w : d ≤ T.a {X.place p}) : high X e m d (X.V.P p) := by
  unfold high
  rw [weight_true X e p h, hodge_true X e p h rfl]
  intro v _ wj fj
  have k := MumfordTate.keeps_iff_pan.mpr ⟨wj,fj⟩
  refine le_trans ?_ (orbitRank_mono _ (le_chord _ _ _ k))
  rwa [show flag X _ = _ from (h.F p).symm, ← mtRank, t.rank]

lemma detects_limit {p}
    (u : Detects T X e b m p) (w : high X e m d (X.V.P p)) : d ≤ b := by
  unfold high at w
  rw [weight_true X e p h, hodge_true X e p h rfl] at w
  obtain ⟨v,l,j,G,f,r⟩ := u
  refine (w v ((mem_scale ..).mpr l) j.2.1 j.2.2).trans ?_
  rwa [chord_of X e v f, show flag X _ = _ from (h.F p).symm]

include s t

lemma lower_criterion {Y} (i : ZI Y) (k : ZK Y) (sub : Y ⊆ T.base 1)
    (g : Goal T X e n m) {p a} (r : (baseStage T).Represents Y n p a) :
    hears X Y (high X e m d) ↔ d ≤ T.a Y := by
  constructor
  · rintro ⟨j,x,hx,xy,w⟩
    let Z := p ∩ (baseStage T).plane a
    have pr : T.fst '' Z = Y := r.2.1
    obtain ⟨z,hz,rfl⟩ := (pr.symm ▸ xy : x ∈ T.fst '' Z)
    have f := mem_closure_iff_frequently.mp (g.detects p Z r.1 (r.comp i) j ⟨hz,hx⟩)
    have v : ∀ᶠ y in 𝓝 (T.fst z), y ∈ X.U j → high X e m d (X.P j y) :=
      eventually_nhdsWithin_iff.mp
        (continuousOn_P h j _ hx ((open_high X e m d).mem_nhds w))
    obtain ⟨u,⟨⟨-,hu⟩,du⟩,e⟩ :=
      (f.and_eventually ((T.morph_fst.continuous.tendsto _).eventually v)).exists
    rw [← pr]
    exact detects_limit h du (e hu)
  · intro w
    obtain ⟨x,xy,u⟩ := exists_ample s i k sub
    obtain ⟨j,hj⟩ := h.cover _ (t.base ▸ sub xy)
    exact ⟨j,x,hj,xy,high_at h t ((h.section_lift _ _ hj).symm ▸ w.trans u)⟩

lemma lower [ERep T.I] [Easy T.I]
    [ERep X.n] [Easy X.n] [ERep X.patch] [Easy X.patch]
    (c : Can (openTask X)) {f : ℕ → ℕ} (hf : Eff f)
    (g : ∀ k, Goal T X e k (f k)) : Can (lowerTask T) := by
  eff_intro Y l i k sub
  eff_obtain r hr := ((baseStage T).can_rep s) Y k sub
  · eff
  rw [← lower_criterion s h t i k.zk sub (g _) hr]
  eff_apply (can_high X e h c)
  all_goals eff

end OAI.AlgebraicGeometry.ZilberPink.Listing
