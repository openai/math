module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Stave

/-!
# Symmetry of staves by changing the *observer*

An implementation aid for ADS dann (see “Transition on a stationary toric
background”) and subsequent corridor constructions.

Example application: follow the *axial* dependence of some fields such as
the effective density. It's particularly helpful to work this way if the
proof goes through **scalar** grammars: Cartesian components of tensors,
without pullback, would themselves introduce charges, even on a toric
background.

Hold a base field of Cartesians fixed; use additional spectator parameters
acting on the observer. For instance with (t,z) translating and rotating,
the dependence on (z) will express precisely the axial charges.
This means we also want the geometry, and the solver itself, with respect
to each observer.

This file defines the action on geometry data for a pen (pullbacks
indexed by `Rotate.Iso`; *label space* unchanged). It's set up for
direct verification of a `Rotate.StaveMatch` between a pen and its
pullback, with matching through all ruling movements, slope slots, and
inks. (Here we only do the stave part; e.g. ink would just be scalar
pullback.) Of course the laws for invocation with observers — prices,
which factors and kernels can be played in the grammar, etc. — are
separate issues.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false

@[expose] public section

noncomputable section

section
namespace Breeze

open DSL Rotate Ultra ZoomCalc
open scoped Matrix
variable [Zoom] (i j : Iso)

/-- Change observer by the Euclidean motion `i` (metric pullback). -/
def base (g : K4 → RM) : K4 → RM :=
  fun x => i.mᵀ * g (i.pos x) * i.m

/-- Pullback of a chart. Points of the cylinder, in particular ruling
times, are unchanged. -/
def chart (c : Chart K) : Chart K :=
  { c with
    pos := fun a => i.symm.pos (c.pos a)
    back := fun j x => c.back j (i.pos x)
    share := fun j x => c.share j (i.pos x)
    pad := fun x => c.pad (i.pos x) }

/-- Pullback of tile-phase geometry. -/
def sail (f : Sail K) : Sail K :=
  ⟨fun x => f.flag (i.pos x), fun x => i.mᵀ *ᵥ f.freq (i.pos x)⟩

/-- Pullback of a wing. For example, knit and mask are unchanged. -/
def wing (f : Wing K) : Wing K := { f with chart := chart i f.chart }

/-- Pullback of a stave. -/
def stave (f : Stave K) : Stave K :=
  { f with sail := sail i f.sail, wing := fun e => wing i (f.wing e) }

/-- Pullback of a mast. -/
def mast (m : Mast) : Mast :=
  ⟨fun x => m.mark (i.pos x), fun k x => m.tile k (i.pos x)⟩

variable (g : K4 → RM) (c : Chart K) (f : Sail K) (w : Wing K) (s : Stave K) (m : Mast)

@[simp] theorem base_ident : base .ident g = g := by funext x; simp [base]

@[simp] theorem chart_ident : chart .ident c = c := by simp [chart]

@[simp] theorem sail_ident : sail .ident f = f := by simp [sail]

@[simp] theorem wing_ident : wing .ident w = w := by simp [wing]

@[simp] theorem stave_ident : stave .ident s = s := by simp [stave]

@[simp] theorem mast_ident : mast .ident m = m := by simp [mast]

theorem base_trans : base (i.trans j) g = base i (base j g) := by
  funext x
  simp [base, mul_assoc, Iso.pos_trans]

private theorem pos_inv_trans (x : K4) :
    (i.trans j).symm.pos x = i.symm.pos (j.symm.pos x) := by
  calc
    _ = i.symm.pos (j.symm.pos ((i.trans j).pos ((i.trans j).symm.pos x))) := by
      rw [Iso.pos_trans, Iso.pos_symm_pos, Iso.pos_symm_pos]
    _ = _ := by rw [Iso.pos_pos_symm]

theorem chart_trans : chart (i.trans j) c = chart i (chart j c) := by
  simp only [chart, pos_inv_trans, Iso.pos_trans]

theorem sail_trans : sail (i.trans j) f = sail i (sail j f) := by
  simp [sail, Iso.pos_trans]

theorem wing_trans : wing (i.trans j) w = wing i (wing j w) := by
  simp only [wing, chart_trans]

theorem stave_trans : stave (i.trans j) s = stave i (stave j s) := by
  simp only [stave, sail_trans, wing_trans]

theorem mast_trans : mast (i.trans j) m = mast i (mast j m) := by
  simp only [mast, Iso.pos_trans]

@[simp] theorem base_symm_base : base i.symm (base i g) = g := by
  rw [← base_trans, Iso.symm_trans, base_ident]

@[simp] theorem base_base_symm : base i (base i.symm g) = g := by
  rw [← base_trans, Iso.trans_symm, base_ident]

@[simp] theorem chart_symm_chart : chart i.symm (chart i c) = c := by
  rw [← chart_trans, Iso.symm_trans, chart_ident]

@[simp] theorem chart_chart_symm : chart i (chart i.symm c) = c := by
  rw [← chart_trans, Iso.trans_symm, chart_ident]

@[simp] theorem sail_symm_sail : sail i.symm (sail i f) = f := by
  rw [← sail_trans, Iso.symm_trans, sail_ident]

@[simp] theorem sail_sail_symm : sail i (sail i.symm f) = f := by
  rw [← sail_trans, Iso.trans_symm, sail_ident]

@[simp] theorem wing_symm_wing : wing i.symm (wing i w) = w := by
  rw [← wing_trans, Iso.symm_trans, wing_ident]

@[simp] theorem wing_wing_symm : wing i (wing i.symm w) = w := by
  rw [← wing_trans, Iso.trans_symm, wing_ident]

@[simp] theorem stave_symm_stave : stave i.symm (stave i s) = s := by
  rw [← stave_trans, Iso.symm_trans, stave_ident]

@[simp] theorem stave_stave_symm : stave i (stave i.symm s) = s := by
  rw [← stave_trans, Iso.trans_symm, stave_ident]

@[simp] theorem mast_symm_mast : mast i.symm (mast i m) = m := by
  rw [← mast_trans, Iso.symm_trans, mast_ident]

@[simp] theorem mast_mast_symm : mast i (mast i.symm m) = m := by
  rw [← mast_trans, Iso.trans_symm, mast_ident]

/-- Position on a pulled-back patch. -/
theorem wing_hit (z : K) (a : Coord K) :
    (wing i w).hit z a = i.symm.pos (w.hit z a) := rfl

theorem wing_pos (a : Coord K) :
    (wing i w).chart.pos a = i.symm.pos (w.chart.pos a) := rfl

/-! ### Transport of matching -/

end Breeze
end

section
namespace Rotate

open DSL Ultra ZoomCalc Breeze
open scoped Matrix

variable [Zoom] {pitch : ℝ} {ratio : K} {U : Set K4} {i : Iso} (p q : Iso)
variable {full : Bool} {f g : Wing K} {a b : Coord K}

theorem Patch.breeze (h : Patch ratio i f g a b) :
    Patch ratio ((p.trans i).trans q.symm) (wing p f) (wing q g) a b :=
  { h with
    pos := by rw [Iso.pos_trans, Iso.pos_trans, wing_pos, wing_pos, Iso.pos_pos_symm, h.pos]
    hit := fun z => by
      rw [Iso.pos_trans, Iso.pos_trans, wing_hit, wing_hit, Iso.pos_pos_symm, h.hit] }

theorem Paired.breeze (h : Paired pitch ratio i f g a b) :
    Paired pitch ratio ((p.trans i).trans q.symm) (wing p f) (wing q g) a b :=
  { h with halo := fun hx => (h.halo hx).breeze p q }

theorem SlopePair.breeze {l l' : Launch K} (h : SlopePair i f g l l') :
    SlopePair ((p.trans i).trans q.symm) (wing p f) (wing q g) l l' := by
  intro y a b ht
  obtain ⟨he, hp, hl⟩ := h y ht
  refine ⟨he, ?_, hl⟩
  rw [Iso.pos_trans, Iso.pos_trans, wing_pos, wing_pos, Iso.pos_pos_symm]
  exact congrArg _ hp

theorem BridgePair.breeze {z} (h : BridgePair pitch ratio U i full f g z a b) :
    BridgePair pitch ratio (p.pos ⁻¹' U) ((p.trans i).trans q.symm) full
      (wing p f) (wing q g) z a b where
  here := h.here.breeze p q
  trail ht := by
    obtain ⟨hx, ha⟩ := h.trail ht
    rw [wing_hit, Set.mem_preimage, Iso.pos_pos_symm]
    exact ⟨hx, ha.breeze p q⟩
  slope hf _ hx := (h.slope hf hx).breeze p q

theorem WingMatch.breeze {zs} (h : WingMatch pitch ratio zs U i full f g) :
    WingMatch pitch ratio zs (p.pos ⁻¹' U) ((p.trans i).trans q.symm) full
      (wing p f) (wing q g) where
  left hz ha hx := by
    rw [Set.mem_preimage, wing_hit, Iso.pos_pos_symm] at hx
    exact (h.left hz ⟨ha.shine, ha.canvas⟩ hx).imp fun _ hb => hb.breeze p q
  right hz ha hx := by
    rw [Set.mem_preimage, pos_inv_trans, pos_inv_trans, wing_hit,
      Iso.pos_pos_symm, Iso.symm_symm, Iso.pos_pos_symm] at hx
    exact (h.right hz ⟨ha.shine, ha.canvas⟩ hx).imp fun _ hb => hb.breeze p q

/-- Matching after pulling back each pen, possibly differently. -/
theorem StaveMatch.breeze {flip} {s t : Stave K}
    (h : StaveMatch pitch ratio U i flip full s t) :
    StaveMatch pitch ratio (p.pos ⁻¹' U) ((p.trans i).trans q.symm) flip full
      (stave p s) (stave q t) where
  tiled := h.tiled
  port := h.port
  wing e := (h.wing e).breeze p q
  flag {x} hx := by
    simp only [stave, sail, Iso.pos_trans, Iso.pos_pos_symm]
    exact h.flag hx
  freq {x} hx hb := by
    change p.pos x ∈ U at hx
    simp only [stave, sail, Iso.pos_trans, Iso.pos_pos_symm, h.freq hx hb,
      Matrix.mulVec_smul, Iso.m_trans, Iso.m_symm, Matrix.mulVec_mulVec,
      mul_assoc, p.orth', mul_one]

end Rotate
end

namespace Breeze

open Rotate ZoomCalc

variable [Zoom] (i : Iso) (s : Stave K) (pitch : ℝ) (ratio : K)

theorem match_right (full : Bool) :
    StaveMatch pitch ratio Set.univ i.symm false full s (stave i s) := by
  have h : ((Iso.ident.trans .ident).trans i.symm) = i.symm := by
    apply Iso.ext <;> simp [Iso.pos]
  simpa only [h, Set.preimage_univ, stave_ident] using
    (StaveMatch.refl pitch ratio full s).breeze .ident i

theorem match_left (full : Bool) :
    StaveMatch pitch ratio Set.univ i false full (stave i s) s := by
  simpa only [Iso.symm_symm, stave_symm_stave] using match_right i.symm (stave i s) pitch ratio full

end Breeze

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
