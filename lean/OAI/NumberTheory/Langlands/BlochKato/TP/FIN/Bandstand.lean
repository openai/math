module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Bench.Sky
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Radio

/-!
# Tails at critical edges

For each edge also restrict to the center critical dot. At fixed
patch height that's an isomorphism from the vertex by Clear. Thus all
legs admit a factorization "iso to critical edge at C, then entry
C→B at that edge". Entry is what we invert locally.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Studio Local CMP

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {A : Stage K} {p : ℕ} [Fact p.Prime]
  {I : Type} [Fintype I] [DecidableEq I]
open Board Function Gauge

namespace Beam

variable {R : Type} [Ring R] {N M M' O : Node K R} {d e e' f}

lemma twoL (p : ℕ) (u x) {a : Beam N d M e} {b : Beam M e O f} {c : Beam N d O f}
    (h : b.comp a = c) (z) :
    (b.tail u x).L p ((a.tail u x).L p z) = (c.tail u x).L p z := by
  rw [←h,Beam.tail_comp,Tower.Hom.comp_L]; rfl

lemma squareL (p : ℕ) (u x) {a : Beam N d M e} {b : Beam M e O f}
    {c : Beam N d M' e'} {k : Beam M' e' O f}
    (h : b.comp a = k.comp c) (z) :
    (b.tail u x).L p ((a.tail u x).L p z) = (k.tail u x).L p ((c.tail u x).L p z) := by
  rw [twoL p u x h z, Beam.tail_comp,Tower.Hom.comp_L]; rfl

end Beam

namespace Bench

variable (Q : Bench A p I) (v : Q.Places)

private lemma cancel {N M X : Node K A.E.R} {d e f}
    (a b : Beam M e X f) (c : Beam N d M e)
    (s : ∀ m, Surjective (c.slot.f m).f)
    (h : a.comp c = b.comp c) : a=b := by
  apply Beam.ext
  ext m y
  obtain ⟨z,rfl⟩ := s m y
  exact congrArg (fun u => ((Beam.slot u).f m).f z) h

/-- Vertex to any cuts, fixed level. -/
abbrev castOut (x r L d) : Beam (Q.socket x r ∅) d (Q.socket x r L) d :=
  (Q.socket x r ∅).res (Set.empty_subset L) d

lemma cast_surj (x r L d m) : Surjective ((Q.castOut x r L d).slot.f m).f :=
  ((Q.socket x r ∅).W.F m).res_surj (Set.empty_subset L) _

lemma crop_cast {x r L L'} (c : (Q.socket x r L).Crop L') (d) :
    (c.beam d).comp (Q.castOut x r L d) = Q.castOut x r L' d := by
  apply Beam.ext
  ext m y
  exact (((Q.socket x r L).W.F m).to_res (Set.empty_subset _)
    _).map_trans ((c m).to _) y

abbrev rawJump (x r s d) : Beam (Q.socket x r ∅) d (Q.socket x s ∅) d :=
  .op (Q.tier.raise x r Q.b.C s Q.b.C) (add_zero _).le

lemma jump_cast (x r s L d) :
    (Q.jump x r s L d).comp (Q.castOut x r L d) =
      (Q.castOut x s L d).comp (Q.rawJump x r s d) :=
  Beam.ext ((Q.tier.raise x r Q.b.C s Q.b.C).cut_res (Set.empty_subset _) (add_zero _).le)

private lemma rectangle {N N₁ N₂ M M₁ M₂ : Node K A.E.R} {d}
    (p : Beam N₁ d N₂ d) (q : Beam M₁ d M₂ d)
    (u : Beam N d M d) (a : Beam N₁ d M₁ d) (b : Beam N₂ d M₂ d)
    (f : Beam N d N₁ d) (g : Beam M d M₁ d)
    (f' : Beam N d N₂ d) (g' : Beam M d M₂ d)
    (s : ∀ m, Surjective (f.slot.f m).f)
    (ha : a.comp f = g.comp u) (hb : b.comp f' = g'.comp u)
    (hp : p.comp f = f') (hq : q.comp g = g') :
    q.comp a = b.comp p := by
  apply cancel _ _ f s
  rw [Beam.comp_assoc,ha,←Beam.comp_assoc,hq,Beam.comp_assoc _ p,hp,hb]

lemma crop_jump {x r s L L'}
    (c : (Q.socket x r L).Crop L') (c' : (Q.socket x s L).Crop L') (d) :
    (c'.beam d).comp (Q.jump x r s L d) =
      (Q.jump x r s L' d).comp (c.beam d) :=
  rectangle (c.beam d) (c'.beam d) (Q.rawJump x r s d) (Q.jump x r s L d)
    (Q.jump x r s L' d) (Q.castOut x r L d) (Q.castOut x s L d)
    (Q.castOut x r L' d) (Q.castOut x s L' d) (Q.cast_surj x r L d)
    (Q.jump_cast ..) (Q.jump_cast ..) (Q.crop_cast ..) (Q.crop_cast ..)

abbrev tipC (e : Edge Q.J) := Q.socket e.x Q.b.C (Q.b.part K e .mid)
abbrev tipB (e : Edge Q.J) := Q.socket e.x Q.b.B (Q.b.part K e .mid)

abbrev betaCrop (e : Edge Q.J) : (Q.vx e.x).Crop (Q.b.part K e .mid) :=
  Node.crop_subset (Set.empty_subset _)

/-- Critical iso. -/
abbrev beta (e : Edge Q.J) :
    Q.bank v (Q.vx e.x) →ₗ[A.E.R] Q.bank v (Q.tipC e) :=
  (Q.betaCrop e).shear p Q.cold v.u

/-- Entry at a critical edge. -/
abbrev tip (e : Edge Q.J) :
    Q.bank v (Q.tipC e) →ₗ[A.E.R] Q.bank v (Q.tipB e) :=
  ((Q.jump e.x Q.b.C Q.b.B (Q.b.part K e .mid) Q.cold).tail v.u e.x).L p

/-- Edge source. -/
abbrev sendX (e : Edge Q.J) :
    Q.bank v (Q.vx e.x) →ₗ[A.E.R] Q.bank v (Q.y e) :=
  Q.entry v e ∘ₗ ((Q.leftX e Q.cold).tail v.u e.x).L p

abbrev staffGauge (N : Node K A.E.R) := (N.root Q.cold v.u).gauge p

namespace Cool
variable {Q} {ok} (g : Q.Cool ok)
include g

/-- Leaf to edge. -/
abbrev sendY (g : Q.Cool ok) (v : Q.Places) (e : Edge Q.J) :
    Q.bank v (Q.vx e.y) →ₗ[A.E.R] Q.bank v (Q.y e) :=
  ((Q.travel e Q.cold Q.cold).across (g.toRig.turn e .c v.u)).L p
    ∘ₗ ((Q.rightX e Q.cold).tail v.u e.y).L p

lemma hand_tipC (e : Edge Q.J) : (Q.tipC e).Handle p {e.x.val,e.y.val} :=
  (Site.view e .mid).handle g.toRig .c

lemma hand_tipB (e : Edge Q.J) : (Q.tipB e).Handle p {e.x.val,e.y.val} :=
  (Site.view e .mid).handle g.toRig .b'

lemma clear_beta (e : Edge Q.J) : (Q.betaCrop e).Clear := by
  apply (Site.vertex e.x).clear (Site.view e .mid) g.toRig .c (y := e.y)
    (S := (Q.b.pane e .mid).run K)
  · simpa [Fan.vertex] using e.val_ne.symm
  · exact Finset.pair_comm _ _
  · rw [Win.run_mass]; exact g.ready.mass e trivial
  · unfold Board.part Edge.cut; rw [side_root]; simp

lemma beta_bij (v : Q.Places) (e) : Bijective (Q.beta v e) :=
  (g.clear_beta e).bij ..

lemma beta_gauge (v : Q.Places) (e) :
    (Q.staffGauge v _).IsoBall (Q.staffGauge v _) (Q.beta v e) :=
  (g.clear_beta e).iso (g.toRig.held.vx e.x) (g.hand_tipC e) _ _

lemma beta_line (v : Q.Places) (e) (n z) :
    Q.beta v e z ∈ Q.line v _ n ↔ z ∈ Q.line v _ n :=
  (g.clear_beta e).fog (g.toRig.held.vx e.x) (g.hand_tipC e)
    (by positivity : 0 ≤ (n:ℝ)*Q.D) z

lemma atB (e : Edge Q.J) : (Q.y e).Crop (Q.b.part K e .mid) :=
  (Site.long e).crop (Site.view e .mid) (g.view_le ..) g.toRig .b'

lemma atC (e : Edge Q.J) : (Q.xx e).Crop (Q.b.part K e .mid) :=
  (Site.long e).crop (Site.view e .mid) (g.view_le ..) g.toRig .c

/-- Radio π. -/
abbrev project (g : Q.Cool ok) (v : Q.Places) (e : Edge Q.J) :
    Q.bank v (Q.y e) →ₗ[A.E.R] Q.bank v (Q.tipB e) :=
  (g.atB e).shear p Q.cold v.u

lemma project_entry (v : Q.Places) (e) (x) :
    g.project v e (Q.entry v e x) =
      Q.tip v e ((g.atC e).shear p Q.cold v.u x) :=
  Beam.squareL p v.u e.x (Q.crop_jump (g.atC e) (g.atB e) Q.cold) x

set_option backward.isDefEq.respectTransparency.types false in
lemma leg (v : Q.Places) (e) (x) :
    g.project v e (Q.sendX v e x) = Q.tip v e (Q.beta v e x) := by
  rw [sendX, LinearMap.comp_apply, g.project_entry]
  apply congrArg
  exact Beam.twoL p v.u e.x (Q.crop_cast (g.atC e) Q.cold) x

lemma gains_sendY (v : Q.Places) (e : Edge Q.J) :
    Gains ((Q.vx e.y).deep p Q.cold v.u) ((Q.y e).deep p Q.cold v.u)
      (g.sendY v e) Q.D (4*p) := by
  intro a b ha hb i z hx
  erw [sendY,LinearMap.comp_apply]
  exact g.access.toMileage.gains (g.toRig.held.xy e) (g.toRig.held.y e) v.mem
      (g.toRig.turn e .c v.u) (Q.travel e Q.cold Q.cold) (fun _ _ h => ⟨_,g.fits e h g.access.cold⟩)
      _ _ ha hb i _ ((Q.rightX e Q.cold).fog hx)

lemma jump_sendY (v : Q.Places) (e : Edge Q.J) (n k : ℕ) (le : k ≤ n+2) :
    ∀ z ∈ Q.line v _ n, g.sendY v e z ∈ Q.line v _ k :=
  (g.gains_sendY v e).jump g.pos.le (by
    have hp : 2 ≤ (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
    linarith) n k le
end Cool
end Bench

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
