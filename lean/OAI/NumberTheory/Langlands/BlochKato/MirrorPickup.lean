module

public import OAI.NumberTheory.Langlands.BlochKato.MirrorBend
public import OAI.NumberTheory.Langlands.BlochKato.MirrorScore

/-! # Mirror symmetry for pickups and bills -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open EN Lab _root_.MeasureTheory
open scoped RealInnerProductSpace

@[instance_reducible] def Fan.rev (F : Fan) : Fan := ⟨F.primes, F.mesh.rev⟩

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {E : Engine B} {A : Lab finiteKit}
  (P : Plan E.remote.flip A) {F : Fan} (t : Tilts G F P.both A)
  (s : Pickup G F P.both)

-- `E` won't be inferred just from its remote in general. Supply explicitly.

namespace Engine

def unflipTilts : Tilts G F.rev P.unflip.both A :=
  fun k p => (t (k.2,k.1) p).rev

def unflipPickup : Pickup G F.rev P.unflip.both :=
  ⟨s.f.check, fun k p z => (s.curve (k.2,k.1) p z.swap).rev⟩

private lemma swap_av (f : P.unflip.both → ℝ) :
    P.unflip.both.avg f = P.both.avg fun k => f (k.2,k.1) := by
  unfold Plan.both
  rw [Lottery.prod_avg, Lottery.prod_avg, Lottery.avg_comm]
  rfl

lemma allows_rev (h : E.flip.Allows P t) : E.Allows P.unflip (unflipTilts P t) where
  good := h.good
  valid k p := by
    rw [P.unflip_cell]
    exact (h.valid _ p).rev

lemma flip_net (h : E.flip.Allows P t) :
    E.flip.net P t = E.net P.unflip (unflipTilts P t) := by
  rw [net, net, flip_cost, Tilts.bill, Tilts.bill, swap_av P]
  have e (k p) : (unflipTilts P t (k.2,k.1) p).bill = (t k p).bill :=
    Bend.rev_bill _ (h.valid k p).active
  simp only [e]; rfl

lemma pickup_rev (h : B.score.Sound) (v : s.Valid B t) :
    (unflipPickup P s).Valid B (unflipTilts P t) where
  test := (Surface.turn_kernel h v.test).1
  meas k p j :=
    (measurable_const (a := j.val⁻¹)).mul
      ((v.meas (k.2,k.1) p (F.mesh.revIdx.symm j)).comp measurable_swap)
  bounded := by
    obtain ⟨C,hb⟩ := v.bounded
    obtain ⟨d,hd⟩ := F.mesh.rays.finite_toSet.bddAbove
    refine ⟨d*|C|,fun k p z => F.mesh.revIdx.forall_congr_right.mp fun j => ?_⟩
    simp only [unflipPickup, Curve.rev_curv]
    have hp := F.mesh.pos _ j.property
    rw [abs_mul, abs_of_pos hp]
    exact mul_le_mul (hd j.property) ((hb ..).trans (le_abs_self C)) (abs_nonneg _)
      (hp.le.trans (hd j.property))
  supported k p z hz := by
    ext j
    simp only [unflipPickup, v.supported _ _ _ hz, Curve.rev]
    exact mul_zero _

lemma charge_rev (h : B.score.Sound) :
    (unflipPickup P s).charge B = s.charge B := by
  rw [Pickup.charge, Pickup.charge, swap_av P]
  simp only [unflipPickup, Surface.norm_check h, Curve.rev_pair]
  congr 1
  exact P.both.avg_congr fun k => Finset.sum_congr rfl fun p _ =>
    integral_swap_leg (fun z => (s.curve k p z).pair (s.curve k p z))

private lemma read_rev
    (f : P.both → (p : F.primes) → F.mesh.Index → PhasePair G p → ℝ)
    (g : P.unflip.both → (p : F.primes) → F.mesh.rev.Index → PhasePair G p → ℝ)
    (h : ∀ k p j z, g (k.2,k.1) p (F.mesh.revIdx j) z.swap = j.val⁻¹ * f k p j z) :
    s.read f = (unflipPickup P s).read g := by
  symm
  rw [Pickup.read, Pickup.read, swap_av P]
  refine P.both.avg_congr fun k => Finset.sum_congr rfl fun p _ => ?_
  refine (F.mesh.revIdx.sum_comp _).symm.trans ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← integral_swap_leg]
  simp only [unflipPickup, Prod.swap_swap, Curve.rev_curv]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp only
  rw [h k]
  have := F.mesh.pos _ j.property
  field_simp
  rfl

lemma flip_signal (h : B.score.Sound) (v : s.Valid B t) (x) :
    E.flip.signal P t s x = E.signal P.unflip (unflipTilts P t) (unflipPickup P s) x := by
  rw [signal, signal]
  congr 1
  · exact flip_spectral h _ v.test x
  refine read_rev P s _ _ fun k p j z => ?_
  rw [P.unflip_cell]
  exact discrepancy_rev E (P.cell k).s (t k p) x j z

lemma flip_w (E : Engine B) (s : Script B.D A) (x) :
    E.flip.w s x = B.turnScore (E.w s.flip x) := rfl

lemma flip_dark (E : Engine B) (p r) (x : State E.X A) (z) :
    E.flip.dark p r x z = r * E.dark p r⁻¹ x z.swap := rfl

lemma flip_background (h : B.score.Sound) (x : State E.X A) :
    E.flip.background s x = E.background (unflipPickup P s) x := by
  rw [background, background, flip_w, Surface.turn_inner h, Script.flip_zero]
  exact congrArg (_ + ·) (read_rev P s _ _ fun k p j z =>
    (inv_mul_cancel_left₀ (F.mesh.pos _ j.property).ne' _).symm)

end Engine
end OAI.NumberTheory.Langlands.BlochKato
