module
public import OAI.NumberTheory.BSD.RADCOM.C14.Drum.Split
public import OAI.NumberTheory.BSD.RADCOM.C14.Reel.Language

/-!
# Tape algebra on a drum

The generic tape and bundle tape are both reels. `slice` is the
operation on a slot that composes the same radices as a substring.
`ink` is the image of a slot, used as a plus language.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Drum
open Sheet Ob Cut Arr Coh OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} (D : Drum W)

def tape : Reel W.G.Back :=
  ⟨D.ρ, fun w => W.H (D.T w), D.trim D.q, D.trim D.p⟩

def btape : Reel W.C.Back :=
  ⟨D.ρ, fun w => (D.T w).back, D.btrim D.q, D.btrim D.p⟩

@[wt] theorem tape_obj (w) : D.tape.obj w = W.H (D.T w) := rfl
@[wt] theorem btape_obj (w) : D.btape.obj w = (D.T w).back := rfl
theorem tape_full (w) : D.tape.full w = (W.H (D.T w)).full := rfl

def bslice (B : Box) (w a u : ℝ) : W.C.Back.Arr :=
  D.bdel D.p B (a+u) u ⊚ D.bdel D.q B w (a+u)

def slice (B : Box) (w a u : ℝ) : W.G.Back.Arr :=
  W.Harr (D.bslice B w a u)

def ink (B : Box) (w : ℝ) : W.G.Back.Cut := (D.ev B w).im

namespace Good
variable [W.Here] [BackAPI] {D} (h : D.Good)
include h

theorem pair_trim {p q} (hp : p ∈ D.primes) (hq : q ∈ D.primes) (ne : p ≠ q)
    {u v w} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : u+v=w) :
    ((D.trim p w u).pair (D.trim q w v)).Iso := by
  subst w
  rw [trim, trim, btrim, btrim, W.Harr_back, W.Harr_back, ← back_copair, iso_back,
    ← W.η.arr_copair (by rw [(h.rf.valid.tape.rad ..).tgt, (h.rf.valid.tape.rad ..).tgt]) (by wt) (by wt) (by wt)]
  have hh := h.rf.tape.two hp hq ne hu hv
  wt

@[wt] theorem btape : D.btape.Good where
  pre := h.btrim_on _
  suf := h.btrim_on _
  pre_self := h.btrim_self h.q_mem
  suf_self := h.btrim_self h.p_mem
  pre_pre := h.btrim_comp _
  suf_suf := h.btrim_comp _
  comm := h.btrim_comm _ _
  iso hu hv e := by cases e; exact h.two hu hv
  iso' {u v w} hu hv e := by
    subst w
    change ((D.btrim ..).pair (D.btrim ..)).Iso
    rw [btrim, btrim, ← back_copair, iso_back]
    exact h.rf.tape.two h.p_mem h.q_mem h.ne hu hv

@[wt] theorem tape : D.tape.Good where
  pre := h.trim_on _
  suf := h.trim_on _
  pre_self := h.trim_self h.q_mem
  suf_self := h.trim_self h.p_mem
  pre_pre := h.trim_comp _
  suf_suf := h.trim_comp _
  comm := h.trim_comm _ _
  iso := h.pair_trim h.q_mem h.p_mem h.ne.symm
  iso' := h.pair_trim h.p_mem h.q_mem h.ne

@[wt] theorem calibrated : D.tape.Calibrated where
  toGood := h.tape
  pos := h.pos
  len_full hw := by simpa [tape_full] using! h.rank_T hw

theorem Harr_read (w a u) :
    W.Harr (D.btape.read w a u) = D.tape.read w a u := by
  rwₒ [Reel.read, W.Harr_comp]
  rfl

variable {a s u w : ℝ}

theorem Harr_put (hu : 0 ≤ u) (hw : u ≤ w) :
    W.Harr (D.btape.put u w) = D.tape.put u w := by
  refine h.tape.ext (sub_nonneg.mpr hw) hu (sub_add_cancel ..) ?_ ?_
  · rw [h.tape.pre_put hu hw]
    change W.Harr (D.btape.pre ..) ⊚ _ = _
    rwₒ [← W.Harr_comp, h.btape.pre_put hu hw, btape_obj, btape_obj, W.Harr_zero]
    rfl
  · rw [h.tape.suf_put hu hw]
    change W.Harr (D.btape.suf ..) ⊚ _ = _
    rwₒ [← W.Harr_comp, h.btape.suf_put hu hw, btape_obj, W.Harr_id]
    rfl

theorem Harr_rev_put (hu : 0 ≤ u) (hw : u ≤ w) :
    W.Harr (D.btape.rev.put u w) = D.tape.rev.put u w := by
  refine h.tape.rev.ext (sub_nonneg.mpr hw) hu (sub_add_cancel ..) ?_ ?_
  · rw [h.tape.rev.pre_put hu hw]
    change W.Harr (D.btape.rev.pre ..) ⊚ _ = _
    rwₒ [← W.Harr_comp, h.btape.rev.pre_put hu hw,
      Reel.obj_rev, Reel.obj_rev, btape_obj, btape_obj, W.Harr_zero]
    rfl
  · rw [h.tape.rev.suf_put hu hw]
    change W.Harr (D.btape.rev.suf ..) ⊚ _ = _
    rwₒ [← W.Harr_comp, h.btape.rev.suf_put hu hw, Reel.obj_rev, btape_obj, W.Harr_id]
    rfl

theorem pre_ev (B w u) :
    D.tape.pre w u ⊚ D.ev B w = D.ev B u ⊚ D.del D.q B w u :=
  h.trim_ev ..

theorem suf_ev (B w u) :
    D.tape.suf w u ⊚ D.ev B w = D.ev B u ⊚ D.del D.p B w u :=
  h.trim_ev ..

theorem bslice_on (B w a u) :
    D.bslice B w a u :ₒ (D.S B w).back ⟶ (D.S B u).back := by
  unfold bslice; wt

theorem slice_on (B w a u) :
    D.slice B w a u :ₒ W.H (D.S B w) ⟶ W.H (D.S B u) :=
  W.Harr_on (h.bslice_on ..)

@[wt] theorem src_bslice (B w a u) :
    (D.bslice B w a u).src = (D.S B w).back :=
  (h.bslice_on ..).src

@[wt] theorem tgt_bslice (B w a u) :
    (D.bslice B w a u).tgt = (D.S B u).back :=
  (h.bslice_on ..).tgt

@[wt] theorem src_slice (B w a u) :
    (D.slice B w a u).src = W.H (D.S B w) :=
  (h.slice_on ..).src

@[wt] theorem tgt_slice (B w a u) :
    (D.slice B w a u).tgt = W.H (D.S B u) :=
  (h.slice_on ..).tgt


theorem slice_eq (B w a u) :
    D.slice B w a u = D.del D.p B (a+u) u ⊚ D.del D.q B w (a+u) := by
  rwₒ [slice, bslice, W.Harr_comp]
  rfl

theorem bslice_alt (B w a u) :
    D.bslice B w a u = D.bdel D.q B (w-a) u ⊚ D.bdel D.p B w (w-a) :=
  h.bdel_comm _ _ _ (by linarith)

theorem read_bev (B w a u) :
    D.btape.read w a u ⊚ D.bev B w = D.bev B u ⊚ D.bslice B w a u := by
  change (D.btrim .. ⊚ D.btrim ..) ⊚ _ = _
  rw [Arr.comp_assoc, h.btrim_bev, ← Arr.comp_assoc, h.btrim_bev, Arr.comp_assoc, bslice]

theorem read_ev (B w a u) :
    D.tape.read w a u ⊚ D.ev B w = D.ev B u ⊚ D.slice B w a u := by
  rw [Reel.read, Arr.comp_assoc, h.pre_ev, ← Arr.comp_assoc, h.suf_ev, Arr.comp_assoc,
    h.slice_eq]

@[wt] theorem iso_slice (B) (ha : 0 ≤ a) (hw : a+u ≤ w) :
    (D.slice B w a u).Iso := by
  rw [h.slice_eq]
  have hu : u ≤ a+u := le_add_of_nonneg_left ha
  wt

theorem mono_read_ev [DrumAPI] {B : Box} (hm : B.mass ≤ u)
    (ha : 0 ≤ a) (hw : a+u ≤ w) :
    (D.tape.read w a u ⊚ D.ev B w).Mono := by
  rw [h.read_ev]
  have m := (h.iso_slice B ha hw).mono
  have n := h.mono_ev hm
  wt

@[wt] theorem regular_ink (B w) :
    W.Regular (D.T w) (D.ink B w) :=
  (h.bundle_T w).regular_im (h.tgt_bev ..)

theorem tree_ink (B) : D.tape.Tree (D.ink B) := by
  refine Reel.tree_of (fun _ => (h.regular_ink ..).le) ?_ ?_
  · intro u w hu hw
    rwₒ [ink, ← Arr.im_comp, h.pre_ev, (h.iso_del h.q_mem B hw).epi.im_comp, ink]
  · intro u w hu hw
    rwₒ [ink, ← Arr.im_comp, h.suf_ev, (h.iso_del h.p_mem B hw).epi.im_comp, ink]

theorem ink_full [DrumAPI] {B : Box} (hw : w ≤ B.mass) :
    D.ink B w = D.tape.full w := by
  rw [ink, (h.epi_ev hw).im, h.tgt_ev, tape_full]

theorem len_ink [DrumAPI] {B : Box} (hw : B.mass ≤ w) :
    len (D.ink B w) = D.ρ * B.mass := by
  rw [ink, len_im, (h.mono_ev hw).len_eq, h.src_ev, W.rk_H, h.rank_S]

/-- Splitting after reduction; used to identify the wide gate from a narrow one. -/
theorem map_padded (v : W.Place) (d) (hu : 0 ≤ u) (hw : u ≤ w)
    {Y} (hy : Y ≤ (v.bred d (D.T w)).full)
    (hy' : (v.bredArr d (D.btrim D.p w (w-u))).map Y = ⊥) :
    (v.bredArr d (D.btape.rev.put u w)).map
      ((v.bredArr d (D.btrim D.q w u)).map Y) = Y := by
  have hp : D.btape.pre w u ⊚ D.btape.put (w-u) w =
      (D.btape.obj (w-u)).zero (D.btape.obj u) := by
    simpa using h.btape.pre_put (sub_nonneg.mpr hw) (sub_le_self w hu)
  have eq : (D.T w).back.id = D.btape.rev.put u w ⊚ D.btape.pre w u +
      D.btape.put (w-u) w ⊚ D.btape.suf w (w-u) := by
    refine h.btape.ext hu (sub_nonneg.mpr hw) (add_sub_cancel ..) ?_ ?_
    · have ha : D.btape.pre w u ⊚ D.btape.rev.put u w = (D.btape.obj u).id :=
        h.btape.rev.suf_put hu hw
      rwₒ [comp_id, comp_add, ← comp_assoc, ← comp_assoc, hp, ha, id_comp, zero_comp,
        add_zero_arr]
    · have ha : D.btape.suf w (w-u) ⊚ D.btape.rev.put u w =
          (D.btape.obj u).zero (D.btape.obj (w-u)) := h.btape.rev.pre_put hu hw
      rwₒ [comp_id, comp_add, ← comp_assoc, ← comp_assoc, ha,
        h.btape.suf_put (sub_nonneg.mpr hw) (sub_le_self w hu),
        zero_comp, id_comp, add_comm_of, add_zero_arr]
  change _ = _ ⊚ D.btrim D.q w u + _ ⊚ D.btrim D.p w (w-u) at eq
  replace eq := congrArg (v.bredArr d) eq
  rwₒ [Place.bredArr_id, Place.bredArr_add, Place.bredArr_comp, Place.bredArr_comp] at eq
  rw [← Arr.map_comp]
  calc
    _ = (v.bred d (D.T w)).id.map Y := by
      refine (show ∀ {f g : W.C.Back.Arr}, (∀ x ∈ Y, f x = g x) → f.map Y = g.map Y from by
        intro f g hfg
        ext x
        rw [mem_map, mem_map]
        exact exists_congr fun y => and_congr_right fun hy => by rw [hfg y hy]) ?_
      intro x hx
      have z : v.bredArr d (D.btrim D.p w (w-u)) x = 0 := by
        apply mem_bot.mp
        rw [← hy']
        exact mem_map_of_mem _ hx
      rwₒ [eq, Arr.add_apply, Arr.comp_apply (f := v.bredArr d (D.btrim D.p ..)), z,
        map_zero, add_zero]
    _ = Y := by rw [map_id, inf_eq_left.mpr hy]

end Good

variable {D} [W.Here] [BackAPI] {B : Box} {U : Strip W}

theorem Stable.slice (x : D.Stable B U) (h : D.Good)
    {a u w} (ha : 0 ≤ a) (hw : a+u ≤ w) :
    (D.slice B w a u).map (U w) = U u := by
  rw [h.slice_eq, map_comp, x.q hw, x.p (le_add_of_nonneg_left ha)]

theorem Stable.read_ev (x : D.Stable B U) (h : D.Good)
    {a u w} (ha : 0 ≤ a) (hw : a+u ≤ w) :
    (D.tape.read w a u).map ((D.ev B w).map (U w)) = (D.ev B u).map (U u) := by
  rw [← map_comp, h.read_ev, map_comp, x.slice h ha hw]

end OAI.NumberTheory.BSD.RADCOM.C14.Drum
