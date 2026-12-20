module

public import OAI.NumberTheory.BSD.C07.Profile.TransferDefs
public import OAI.NumberTheory.BSD.C07.Profile.Generic
public import OAI.NumberTheory.BSD.C07.Profile.Rename
public import OAI.NumberTheory.BSD.Cat.ScaleDefs
public import OAI.NumberTheory.BSD.C08.Persist.EMap

import OAI.NumberTheory.BSD.C07.Persistence.Red
import OAI.NumberTheory.BSD.Cat.LinkCut
import OAI.NumberTheory.BSD.Cat.Scale
import OAI.NumberTheory.BSD.Prob.Label.Embed
import OAI.NumberTheory.BSD.C09.Rect
import OAI.NumberTheory.BSD.C03.Strong.Sat

public section
noncomputable section

namespace OAI.NumberTheory.BSD

open ShaFiniteness Stage Obj HeckeWeil.AR

variable {A A' : AC} [A.Tensor] [A'.Tensor] {pr : Set Nat.Primes}
  {V : PlaceEnv A pr} {V' : PlaceEnv A' pr} {F : V.Map V'}
  {x y : RDiag A pr} {x' y' : RDiag A' pr} {G H : PhaseGroup} {c : ℝ}

theorem PlaceEnv.Map.RLink.rho (l : F.RLink x x')
    (hx : x.Pre V) (hx' : x'.Pre V') (hs : F.F.G.Scales c) :
    x'.rho = c * x.rho := by
  let B : Box := default
  have h : (x'.slot B 0).rank = c * (x.slot B 0).rank :=
    (l.slot B 0).fiber.vol_of_scales hs
  rw [hx'.slot_rank, hx.slot_rank, ← mul_assoc] at h
  exact mul_right_cancel₀ B.m_pos.ne' h

namespace Masks

section Scaling

variable [F.F.G.Scaling] (M : Masks x G) (l : F.RLink x x')

theorem transfer_label (B : Box) (w : ℝ) :
    (M.label B w).Push (l.slot B w).fiber.cut ((M.transfer l).label B w) :=
  (l.slot B w).fiber.exists_embed.choose_spec.isCutHom.push_spec _

theorem transfer_part (B : Box) (w : ℝ) (s : Set (Z G)) :
    (l.slot B w).fiber.relCut (M.part B w s) ((M.transfer l).part B w s) :=
  ((M.transfer_label l B w).ev s).symm

theorem transfer_mask (B : Box) (w : ℝ) (s : Set (Z G)) :
    (l.slot B w).fiber.relCut (M.mask B w s) ((M.transfer l).mask B w s) :=
  ((M.transfer_label l B w).no s).symm

theorem transfer_map (f : G → H) (hf : Measurable f) :
    (M.map f hf).transfer l = (M.transfer l).map f hf :=
  Masks.ext rfl (funext fun B => funext fun w =>
    ((M.transfer_label l B w).map (Z.measurable_remap hf)).eq_push.symm)

private theorem rel_iInf {C D : Stage} [C.Full] [D.Full] {T : AddFun C D}
    [T.RExact] [T.Scaling] {X : C.Obj} {Y : D.Obj} {a : T.Link X Y}
    {ι : Sort*} {U : ι → X.Cut} {W : ι → Y.Cut}
    (h : ∀ i, a.relCut (U i) (W i)) : a.relCut (⨅ i, U i) (⨅ i, W i) :=
  let e := a.exists_embed.choose_spec.isCutHom
  (map_iInf_of_continuous e.continuous e.top e.inf U).trans (iInf_congr h)

theorem transfer_slotKer (B : Box) (w : ℝ) (P : Profile G) :
    (l.slot B w).fiber.relCut (M.slotKer B w P) ((M.transfer l).slotKer B w P) :=
  rel_iInf fun C => rel_iInf fun h => rel_iInf fun _ =>
    (l.res h w).comap (M.transfer_mask l C w _)

theorem transfer_tapeKer (w : ℝ) (k : F.F.G.Link (x.tape w).fiber (x'.tape w).fiber)
    (h : ∀ B : Box, k.relHom (l.slot B w).fiber (x.eval B w).fiber (x'.eval B w).fiber)
    (P : Profile G) :
    k.relCut (M.tapeKer w P) ((M.transfer l).tapeKer w P) :=
  rel_iInf fun B => (h B).comap (M.transfer_slotKer l B w P)

variable {M} {l}

theorem Respects.transfer {N : Masks y G} {k : F.RLink y y'}
    {f : x ⟶ᴰ y} {g : x' ⟶ᴰ y'}
    (h : M.Respects N f) (r : l.Rel k f g) :
    (M.transfer l).Respects (N.transfer k) g :=
  fun B w s hs => (r B w).map_le
    (M.transfer_part l B w s) (N.transfer_part k B w s) (h B w s hs)

theorem Base.transfer (h : M.Base V) (l : F.RLink x x') (hx' : x'.Pre V') :
    (M.transfer l).Base V' where
  pre := hx'
  res hle w s hs := (l.res hle w).map_le
    (M.transfer_part l _ w s) (M.transfer_part l _ w s) (h.res hle w s hs)
  srad B p _ _ hle s hs := (l.srad B p hle).map_le
    (M.transfer_part l B _ s) (M.transfer_part l B _ s) (h.srad B p hle s hs)
  len_part B w s hs := by
    obtain ⟨c, hc⟩ := F.F.G.exists_scales
    rw [← (M.transfer_part l B w s).eq, (l.slot B w).fiber.len_cut_of_scales hc,
      h.len_part B w s hs, ← mul_assoc, ← l.rho h.pre hx' hc]
    rfl

end Scaling

theorem gain_of_link (M : Masks x G) (l : F.RLink x x') (hd : F.F.Degree c 0)
    (k : ∀ B w, F.F.Link (x.slot B w) (x'.slot B w))
    (he : ∀ B w, (k B w).fiber = (l.slot B w).fiber) :
    M.Gain l c where
  mass B w := by
    simpa only [AC.Bundle.mass, zero_mul, add_zero] using hd.degree (k B w).obj
  stable {B} {_} hh w := by
    rw [← he]
    exact ⟨(k B w).good (hh.good w),
      by rw [(k B w).price_degree hd (hh.good w), zero_mul, add_zero]⟩

theorem transfer_slotCost (M : Masks x G) (l : F.RLink x x') [F.F.G.Scaling]
    (hd : F.F.Degree c 0) {B : Box} {P : Profile G} (h : M.SlotGood B P)
    (w : ℝ) (k : F.F.Link (x.slot B w) (x'.slot B w))
    (he : k.fiber = (l.slot B w).fiber) :
    (M.transfer l).slotCost B w P = c * M.slotCost B w P := by
  have hm : (x'.slot B w).mass = c * (x.slot B w).mass := by
    simpa only [AC.Bundle.mass, zero_mul, add_zero] using hd.degree k.obj
  rw [slotCost, ← (M.transfer_slotKer l B w P).eq, ← he, k.price_degree hd (h w),
    zero_mul, add_zero, hm, slotCost, mul_sub]

/-! ## Separation -/

variable {M : Masks x G}

section Sep

variable [GenericAPI] {l : F.RLink x x'}

theorem Gain.slot (g : M.Gain l c) (h : M.Base V) [F.F.G.Scaling]
    {B : Box} {P : Profile G} (gp : M.SlotGood B P) :
    (M.transfer l).SlotGood B P ∧
      ∀ w, (M.transfer l).slotCost B w P ≤ c * M.slotCost B w P := by
  have hk : M.Stable B (fun w => M.slotKer B w P) :=
    ⟨gp, fun _ => h.slot.preserves_slotKer B _ P,
      fun _ _ _ _ => h.slot.map_srad ..⟩
  constructor
  · intro w
    rw [← (M.transfer_slotKer l B w P).eq]
    exact (g.stable hk w).1
  · intro w
    unfold slotCost
    rw [g.mass, mul_sub, ← (M.transfer_slotKer l B w P).eq]
    exact sub_le_sub_left (g.stable hk w).2 _

/-- Separator transfer, including in a coarser labeling.
No gain assumption for cuts stable only at the coarser level. -/
theorem Sep.map_transfer {f : G → H} {hf : Measurable f}
    (sep : (M.map f hf).Sep) (h : M.Base V) (l : F.RLink x x')
    (hx' : x'.Pre V') (hs : F.F.G.Scales c) (g : M.Gain l c) :
    ((M.transfer l).map f hf).Sep := by
  have := hs.scaling
  intro s u cs ou su I
  obtain ⟨C, hC⟩ := sep _ _ cs ou su I
  refine ⟨C, fun B hb => ?_⟩
  obtain ⟨P, p₁, p₂, p₃, gp, hp⟩ := hC B hb
  refine ⟨P, p₁, p₂, p₃, ?_⟩
  rw [slotGood_map] at gp ⊢
  rw [slotCost_map] at hp ⊢
  rw [l.rho h.pre hx' hs, mul_assoc]
  exact ⟨(g.slot h gp).1, ((g.slot h gp).2 _).trans
    (mul_le_mul_of_nonneg_left hp hs.nonneg)⟩

theorem Sep.transfer (sep : M.Sep) (h : M.Base V) (l : F.RLink x x')
    (hx' : x'.Pre V') (hs : F.F.G.Scales c) (g : M.Gain l c) :
    (M.transfer l).Sep := by
  rw [← map_id (M.transfer l)]
  exact Sep.map_transfer (by rw [map_id]; exact sep) h l hx' hs g

end Sep

/-! ## Reduction, alignment and goodness -/

variable {e : V.EMap V'} {R : Rot V G}

section

variable (M) (l : F.RLink x x') [F.F.G.Scaling] (p : pr) (d : ℝ)
  (B : Box) (w : ℝ) (s : Set (Z G))

theorem transfer_specPart :
    ((l.slot B w).red p d).relCut (M.specPart (V.place p) d B w s)
      ((M.transfer l).specPart (V'.place p) d B w s) :=
  (l.slot B w).rel_spec p d (M.transfer_part l B w s)

theorem transfer_specMask :
    ((l.slot B w).red p d).relCut (M.specMask (V.place p) d B w s)
      ((M.transfer l).specMask (V'.place p) d B w s) :=
  (l.slot B w).rel_spec p d (M.transfer_mask l B w s)

theorem transfer_specKer (P : Profile G) :
    ((l.slot B w).red p d).relCut (M.specKer (V.place p) d B w P)
      ((M.transfer l).specKer (V'.place p) d B w P) :=
  (l.slot B w).rel_spec p d (M.transfer_slotKer l B w P)

variable {M} {l}

theorem Special.transfer (h : M.Special V) (l : F.RLink x x') (hx' : x'.Pre V') :
    (M.transfer l).Special V' where
  toBase := h.toBase.transfer l hx'
  split_spec q D t v F hF :=
    ((M.transfer_specPart l q v D t F).inf (M.transfer_specMask l q v D t F)).congr_eq
      (AddFun.Link.rel_bot _) (h.split_spec q D t v F hF)

theorem Raw.transfer (h : M.Raw R) (l : F.RLink x x') (hx' : x'.Pre V')
    (hc : e.Compat F.F c) :
    (M.transfer l).Raw (R.map e) where
  toSpecial := h.toSpecial.transfer l hx'
  align p i d B C hbc w ω s hs := by
    rw [← ((l.cross p hbc.spec w).map (M.transfer_specMask l p d B w _)).eq,
      ← (M.transfer_specMask l p d C w s).eq,
      hc.gap p ω ((V.place p).isLocal_R _ _)]
    have eq : (R.map e).α p ω = R.α p (e.pull p ω) := rfl
    rw [eq, h.align p hbc w (e.pull p ω) hs, mul_zero]

end

variable [GenericAPI]

theorem Candidate.transfer (h : M.Candidate R) (l : F.RLink x x') (hx' : x'.Pre V')
    (hs : F.F.G.Scales c) (hc : e.Compat F.F c) (g : M.Gain l c) :
    (M.transfer l).Candidate (R.map e) :=
  have := hs.scaling
  ⟨h.toRaw.transfer l hx' hc, h.sep.transfer h.toBase l hx' hs g⟩

theorem Good.transfer (h : M.Good R) (l : F.RLink x x') (hx' : x'.Pre V')
    (hs : F.F.G.Scales c) (hc : e.Compat F.F c) (g : M.Gain l c) :
    (M.transfer l).Good (R.map e) :=
  ⟨h.toCandidate.transfer l hx' hs hc g, h.eqDist.map hc.pres⟩

end Masks
end OAI.NumberTheory.BSD
