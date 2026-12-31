module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Reset
public import OAI.MathematicalPhysics.NewtonianGravity.One.InputSpec
public import OAI.MathematicalPhysics.NewtonianGravity.One.Calculus
public import OAI.MathematicalPhysics.NewtonianGravity.FastBox
import OAI.MathematicalPhysics.NewtonianGravity.NC.LateCore

/-!
# Removing rotation and speed on microscopic data

Reset by a group element near a given one in the box, applied to a
possibly different group argument near the same one. The result is
microscopically near the corresponding representative group element.
This allows e.g. simultaneous reset at both ends of a join even though
the actual group arguments may differ.

As a corollary, density divided by group weight can be predicted on
knowing the levels and seat *at the representative*.
-/

public section
namespace OAI.MathematicalPhysics.NewtonianGravity.One

open Filter Set
open scoped FastNormed FastBox

namespace Gr

variable {d : ℕ} {ι : Type*} (l : Filter ι) (a : ι → ℝ)

lemma atZeta_box {g : Gr d} (hg : g ∈ box d) : atZeta d g.zeta ∈ box d :=
  ⟨(gb_mem_box d).1, (gb_mem_box d).2.1, hg.2.2⟩

/-- Reset by f, applied at h. -/
structure Resets (g f h : ι → Gr d) : Prop where
  ready : ∀ᶠ i in l, (f i).Ready (h i)
  ang : Moderate l a (fun i => (f i).resetAng)
  coeff : Moderate l a (fun i => ((f i).sigma ^ 2)⁻¹)
  bound : ModLe l a (fun i => (f i).reset (h i) - atZeta d (g i).zeta)
    (fun i => (f i - g i, h i - g i))
  tiny : Tiny l a (fun i => (f i).reset (h i) - atZeta d (g i).zeta)

variable {l a} {g f h : ι → Gr d}

open Metric in
private theorem buffered {E : Type*} [SeminormedAddCommGroup E]
    {x y : ι → E} {s U : Set E} (hs : IsCompact s) (hu : IsOpen U) (hsu : s ⊆ U)
    (hx : ∀ᶠ i in l, x i ∈ s) (hd : Tiny l a (fun i => y i - x i)) : ∀ᶠ i in l, y i ∈ U := by
  obtain ⟨δ, hδ, h⟩ := hs.exists_cthickening_subset_open hu hsu
  exact (hx.and (hd.norm.tendsto.eventually (gt_mem_nhds hδ))).mono fun _ hz =>
    h (mem_cthickening_of_dist_le _ _ _ _ hz.1 ((dist_eq_norm ..).trans_le hz.2.le))

/-- Estimates for resetting between microscopic neighbors. -/
theorem resets (hd : d = 2 ∨ d = 3) (hg : ∀ᶠ i in l, g i ∈ box d)
    (hf : Tiny l a (fun i => f i - g i)) (hh : Tiny l a (fun i => h i - g i)) :
    Resets l a g f h := by
  let s := (fun g => (g,g)) '' box d
  have hs : IsCompact s := (isCompact_box d).image (continuous_id.prodMk continuous_id)
  have r : s ⊆ {x | x.1.Ready x.2} := by
    rintro _ ⟨g,hg,rfl⟩
    exact Ready.refl hd (positive_of_mem_box hg).1
  have hx : ∀ᶠ i in l, (g i,g i) ∈ s := hg.mono fun _ => mem_image_of_mem _
  have hy : Tiny l a (fun i => (f i,h i) - (g i,g i)) := hf.prod hh
  have b : ModLe l a (fun i => (f i).reset (h i) - atZeta d (g i).zeta)
      (fun i => (f i - g i, h i - g i)) := by
    have t : Tame 1 l a (fun i => (g i,g i)) (fun _ x => x.1.reset x.2) :=
      Tame.of_compact hs hx (fun _ hz => (analyticAt_reset (r hz)).contDiffAt)
    have w := t.lip (x' := fun i => (f i,h i)) hy
    refine ModLe.trans (ModBoth.of_eventuallyEq ?_).1 w
    exact hg.mono fun _ hz => congrArg _ (reset_self hd (positive_of_mem_box hz).1).symm
  refine ⟨buffered hs (isOpen_ready hd) r hx hy, ?_, ?_, b, (hf.prod hh).of_modLe b⟩
  · have t : Tame 1 l a g (fun _ => resetAng) :=
      Tame.of_compact (isCompact_box d) hg (fun _ _ => (analyticAt_resetAng _).contDiffAt)
    exact (t.move hf).moderate
  · have t : Tame 1 l a g (fun _ z => (z.sigma ^ 2)⁻¹) :=
      Tame.of_compact (isCompact_box d) hg fun _ hz =>
        (((AnalyticAt.ngFst analyticAt_snd).fun_pow 2).fun_inv
          (pow_ne_zero _ (positive_of_mem_box hz).1.ne')).contDiffAt
    exact (t.move hf).moderate

lemma Resets.energy (h : Resets l a g f h) (e : ι → ℝ) :
    ModLe l a (fun i => (f i).resetEnergy (e i)) e :=
  ModLe.of_le_mul h.coeff.norm (Eventually.of_forall fun _ => by
    rw [resetEnergy, div_eq_mul_inv, norm_mul, mul_comm])

lemma Resets.angular (h : Resets l a g f h) (j : ι → Biv d) :
    ModLe l a (fun i => (f i).resetAng (j i)) j :=
  ModLe.of_le_mul h.ang.norm (Eventually.of_forall fun i => (f i).resetAng.le_opNorm _)

end Gr

namespace Problem
open Seating NC

variable {P : Problem} {α : Type} {l : Filter α} {q : α → P.Query} {p : α → Panel P.D}
  {g f : α → Gr P.D.d} {e : α → ℝ} {a : α → Biv P.D.d} {c : α → Seat P.D.p P.D.d}

local notation "A" => fun i => Query.a (q i)
local notation "gr" => fun i => Seat.gr (c i)

namespace Seating.Visit

lemma group (h : Visit l q p g e a c) : Tiny l A (fun i => (c i).gr - g i) :=
  h.seat.fst.fst

lemma resets (h : Visit l q p g e a c) (hf : Tiny l A (fun i => f i - g i)) :
    Gr.Resets l A g f gr :=
  Gr.resets P.D.hd h.box hf h.group

lemma sigma_pos (h : Visit l q p g e a c) :
    ∀ᶠ i in l, 0 < (c i).gr.sigma :=
  (h.resets (f := gr) h.group).ready.mono fun _ h => h.pos

lemma reset (h : Visit l q p g e a c) (hf : Tiny l A (fun i => f i - g i)) :
    Visit l q p (fun i => Gr.atZeta _ (g i).zeta)
      (fun i => (f i).resetEnergy (e i))
      (fun i => (f i).resetAng (a i))
      (fun i => (f i).resetSeat (c i)) :=
  have r := h.resets (f := f) hf
  ⟨⟨h.query, h.panel, h.box.mono fun _ => Gr.atZeta_box⟩,
    h.energy.of_modLe (r.energy e), h.angular.of_modLe (r.angular a),
    (r.tiny.prod h.seat.fst.snd).prod h.seat.snd⟩

lemma rep (h : Visit l q p g e a c) :
    Visit l q p (fun i => Gr.atZeta _ (g i).zeta)
      (fun i => (c i).gr.resetEnergy (e i))
      (fun i => (c i).gr.resetAng (a i))
      (fun i => (c i).rep) :=
  have r := h.reset (f := gr) h.group
  ⟨r.toBatch, r.energy, r.angular, r.seat.congr (h.sigma_pos.mono fun _ hz =>
    congrArg (· - _) (Gr.resetSeat_rep P.D.hd _ hz))⟩

end Seating.Visit

/-- Cost predictability with representative data only. -/
lemma GoodInput.paid (h : P.GoodInput) {S : Late P.Outer α}
    (hs : Aware S q p) (v : Visit S.l q p g e a c)
    (he : Cheap S (fun i => (c i).gr.resetEnergy (e i)))
    (ha : Cheap S (fun i => (c i).gr.resetAng (a i)))
    (hc : Cheap S (fun i => (c i).rep)) :
    Cheap S (fun i => ((q i).enc (p i)).rho (e i) (a i) (c i) / (c i).gr.weight P.D.p) :=
  (h.cheap hs v.rep he ha hc).rho.congr ((h.warm v).mono fun _ hw => hw.rep.symm)

end Problem
end OAI.MathematicalPhysics.NewtonianGravity.One
