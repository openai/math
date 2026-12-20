module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Wt
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Abstract tape algebra

A `Reel` gives tape objects and prefix/suffix read maps on a sheet.
Nonnegative widths suffice in tape arguments; drum radices make sense
at all widths so we simplify some of the axioms by imposing them in
that generality.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C14
open Sheet

structure Reel (C : Sheet) where
  ρ : ℝ
  obj : ℝ → C.Ob
  pre : ℝ → ℝ → C.Arr
  suf : ℝ → ℝ → C.Arr

namespace Reel
variable {C : Sheet} (R : Reel C)

/-- Cut of the whole tape. -/
def full (w : ℝ) : C.Cut := (R.obj w).full

@[wt] theorem full_eq (w) : R.full w = (R.obj w).full := rfl

def rev : Reel C := ⟨R.ρ, R.obj, R.suf, R.pre⟩

@[wt] theorem obj_rev (w) : R.rev.obj w = R.obj w := rfl

/-- Read substring of width `u` starting at `a`, in width `w`. -/
def read (w a u : ℝ) : C.Arr :=
  R.suf (a+u) u ⊚ R.pre w (a+u)

/-- Pad on the left by zeros to put a block at the end. -/
def put (u w : ℝ) : C.Arr :=
  ((R.pre w (w-u)).pair (R.suf w u)).inv ⊚ (R.obj (w-u)).inr (R.obj u)

/-- Last freedom of a cut in width w, with last block of width d. -/
def last (d w : ℝ) (U : C.Cut) : C.Cut := (R.put d w).comap U

structure Good : Prop where
  pre (w u) : R.pre w u :ₒ R.obj w ⟶ R.obj u
  suf (w u) : R.suf w u :ₒ R.obj w ⟶ R.obj u
  pre_self (w) : R.pre w w = (R.obj w).id
  suf_self (w) : R.suf w w = (R.obj w).id
  pre_pre {s u w} : s ≤ u → u ≤ w → R.pre u s ⊚ R.pre w u = R.pre w s
  suf_suf {s u w} : s ≤ u → u ≤ w → R.suf u s ⊚ R.suf w u = R.suf w s
  comm {s u v w} : u-s = w-v →
    R.pre u s ⊚ R.suf w u = R.suf v s ⊚ R.pre w v
  iso {u v w} : 0 ≤ u → 0 ≤ v → u+v = w → ((R.pre w u).pair (R.suf w v)).Iso
  iso' {u v w} : 0 ≤ u → 0 ≤ v → u+v = w → ((R.suf w u).pair (R.pre w v)).Iso

namespace Good
variable {R} (h : R.Good) {a b d s u v w : ℝ}
include h

@[wt] theorem rev : R.rev.Good where
  pre := h.suf
  suf := h.pre
  pre_self := h.suf_self
  suf_self := h.pre_self
  pre_pre := h.suf_suf
  suf_suf := h.pre_pre
  comm e := (h.comm (by linarith)).symm
  iso := h.iso'
  iso' := h.iso

@[wt] theorem src_pre (w u) : (R.pre w u).src = R.obj w :=
  (h.pre w u).src

@[wt] theorem tgt_pre (w u) : (R.pre w u).tgt = R.obj u :=
  (h.pre w u).tgt

@[wt] theorem src_suf (w u) : (R.suf w u).src = R.obj w :=
  (h.suf w u).src

@[wt] theorem tgt_suf (w u) : (R.suf w u).tgt = R.obj u :=
  (h.suf w u).tgt

theorem read_on (w a u) : R.read w a u :ₒ R.obj w ⟶ R.obj u :=
  by unfold Reel.read; wt

@[wt] theorem src_read (w a u) : (R.read w a u).src = R.obj w :=
  (h.read_on w a u).src

@[wt] theorem tgt_read (w a u) : (R.read w a u).tgt = R.obj u :=
  (h.read_on w a u).tgt

theorem put_on (u w) : R.put u w :ₒ R.obj u ⟶ R.obj w :=
  by unfold Reel.put; wt

@[wt] theorem src_put (u w) : (R.put u w).src = R.obj u :=
  (h.put_on u w).src

@[wt] theorem tgt_put (u w) : (R.put u w).tgt = R.obj w :=
  (h.put_on u w).tgt

@[wt] theorem last_le (d w U) : R.last d w U ≤ R.full d :=
  by unfold last; wt

/-! Substring identities. We do not require the resulting width to be
nonnegative here. -/

theorem read_zero (w u) : R.read w 0 u = R.pre w u := by
  rwₒ [Reel.read, zero_add, h.suf_self, Arr.id_comp]

theorem read_end (w u) : R.read w (w-u) u = R.suf w u := by
  rwₒ [Reel.read, sub_add_cancel, h.pre_self, Arr.comp_id]

theorem read_alt (w a u) :
    R.read w a u = R.pre (w-a) u ⊚ R.suf w (w-a) :=
  (h.comm (by linarith)).symm

theorem read_pre (h₁ : a+s ≤ u) (h₂ : u ≤ w) :
    R.read u a s ⊚ R.pre w u = R.read w a s := by
  rw [Reel.read, Arr.comp_assoc, h.pre_pre h₁ h₂, Reel.read]

theorem read_suf (w s) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    R.read (w-a) b s ⊚ R.suf w (w-a) = R.read w (a+b) s := by
  rw [h.read_alt, h.read_alt, Arr.comp_assoc,
    h.suf_suf (sub_le_self _ hb) (sub_le_self _ ha), sub_sub]

theorem read_read (ha : 0 ≤ a) (h₁ : a+u ≤ w) (hb : 0 ≤ b) (h₂ : b+s ≤ u) :
    R.read u b s ⊚ R.read w a u = R.read w (a+b) s := by
  rw [h.read_alt w a, ← Arr.comp_assoc,
    h.read_pre h₂ (by linarith), h.read_suf _ _ ha hb]

theorem pre_read (ha : 0 ≤ a) (h₁ : a+u ≤ w) (h₂ : s ≤ u) :
    R.pre u s ⊚ R.read w a u = R.read w a s := by
  rw [← h.read_zero, h.read_read ha h₁ le_rfl (by simpa using h₂), add_zero]

theorem suf_read (ha : 0 ≤ a) (h₁ : a+u ≤ w) (h₂ : s ≤ u) :
    R.suf u s ⊚ R.read w a u = R.read w (a+(u-s)) s := by
  rw [← h.read_end, h.read_read ha h₁ (sub_nonneg.mpr h₂) (sub_add_cancel ..).le]

/-! Splitting. -/

theorem ext {f g : C.Arr} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : u+v = w)
    (hl : R.pre w u ⊚ f = R.pre w u ⊚ g) (hr : R.suf w v ⊚ f = R.suf w v ⊚ g)
    (hf : f.tgt = R.obj w := by wt) (hg : g.tgt = R.obj w := by wt) : f = g := by
  refine (h.iso hu hv hw).mono.cancel (by wt) (by wt) ?_
  rwₒ [Arr.pair_comp, Arr.pair_comp, hl, hr]

theorem inj {x y : C.El} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : u+v = w)
    (hl : R.pre w u x = R.pre w u y) (hr : R.suf w v x = R.suf w v y)
    (hx : x ∈ R.full w := by wt) (hy : y ∈ R.full w := by wt) : x = y := by
  refine (h.iso hu hv hw).mono.inj (by wt) (by wt) ?_
  rwₒ [Arr.pair_apply, Arr.pair_apply, hl, hr]

theorem pair_put (hu : 0 ≤ u) (huw : u ≤ w) :
    (R.pre w (w-u)).pair (R.suf w u) ⊚ R.put u w = (R.obj (w-u)).inr (R.obj u) := by
  rwₒ [put, ← Arr.comp_assoc,
    (h.iso (sub_nonneg.mpr huw) hu (sub_add_cancel ..)).comp_inv, Arr.id_comp]

theorem pre_put (hu : 0 ≤ u) (huw : u ≤ w) :
    R.pre w (w-u) ⊚ R.put u w = (R.obj u).zero (R.obj (w-u)) := by
  rw [← Arr.fst_comp_pair (h.tgt_pre ..) (h.tgt_suf w u), Arr.comp_assoc,
    h.pair_put hu huw, Ob.fst_inr]

theorem suf_put (hu : 0 ≤ u) (huw : u ≤ w) :
    R.suf w u ⊚ R.put u w = (R.obj u).id := by
  rwₒ [← Arr.snd_comp_pair (h.tgt_pre w (w-u)) (h.tgt_suf ..), Arr.comp_assoc,
    h.pair_put hu huw, Ob.snd_inr]

theorem put_mono (hu : 0 ≤ u) (huw : u ≤ w) : (R.put u w).Mono := by
  apply Arr.Mono.of_comp (g := R.suf w u)
  rw [h.suf_put hu huw]; wt

theorem put_self (hu : 0 ≤ u) : R.put u u = (R.obj u).id := by
  have e := h.suf_put hu le_rfl
  rwa [h.suf_self, Arr.id_comp (by wt)] at e

theorem suf_epi (hu : 0 ≤ u) (huw : u ≤ w) : (R.suf w u).Epi := by
  apply Arr.Epi.of_comp (f := R.put u w)
  rw [h.suf_put hu huw]; wt

theorem pre_epi (hu : 0 ≤ u) (huw : u ≤ w) : (R.pre w u).Epi :=
  h.rev.suf_epi hu huw

theorem read_epi (ha : 0 ≤ a) (hu : 0 ≤ u) (haw : a+u ≤ w) : (R.read w a u).Epi :=
  (h.suf_epi hu (le_add_of_nonneg_left ha)).comp
    (h.pre_epi (add_nonneg ha hu) haw) (by wt)

theorem put_im (hu : 0 ≤ u) (huw : u ≤ w) :
    (R.put u w).im = (R.pre w (w-u)).ker := by
  apply le_antisymm
  · intro x hx
    obtain ⟨y,-,rfl⟩ := Arr.mem_im.mp hx
    refine Arr.mem_ker.mpr ⟨by wt, ?_⟩
    rw [← Arr.comp_apply, h.pre_put hu huw]; rfl
  · intro x hx
    obtain ⟨hx,e⟩ := Arr.mem_ker.mp hx
    refine Arr.mem_im.mpr ⟨R.suf w u x, by wt, ?_⟩
    refine h.inj (sub_nonneg.mpr huw) hu (sub_add_cancel ..) ?_ ?_
    · rw [← Arr.comp_apply, h.pre_put hu huw, e]; rfl
    · rw [← Arr.comp_apply, h.suf_put hu huw, ← Arr.comp_apply, Arr.id_comp (by wt)]

theorem pre_put_zero (hu : 0 ≤ u) (huw : u ≤ w) (hv : v ≤ w-u) :
    R.pre w v ⊚ R.put u w = (R.obj u).zero (R.obj v) := by
  rw [← h.pre_pre hv (sub_le_self _ hu), Arr.comp_assoc, h.pre_put hu huw,
    Arr.comp_zero, h.tgt_pre]

theorem suf_put_short (hu : 0 ≤ u) (huw : u ≤ w) (hv : v ≤ u) :
    R.suf w v ⊚ R.put u w = R.suf u v := by
  rwₒ [← h.suf_suf hv huw, Arr.comp_assoc, h.suf_put hu huw, Arr.comp_id]

theorem suf_put_long (hu : 0 ≤ u) (huv : u ≤ v) (hvw : v ≤ w) :
    R.suf w v ⊚ R.put u w = R.put u v := by
  refine h.ext (sub_nonneg.mpr huv) hu (sub_add_cancel ..) ?_ ?_
  · rw [← Arr.comp_assoc, h.comm (v := w-u) (by linarith), Arr.comp_assoc,
      h.pre_put hu (huv.trans hvw), Arr.comp_zero, h.tgt_suf, h.pre_put hu huv]
  · rw [← Arr.comp_assoc, h.suf_suf huv hvw,
      h.suf_put hu (huv.trans hvw), h.suf_put hu huv]

theorem put_put (hu : 0 ≤ u) (huv : u ≤ v) (hvw : v ≤ w) :
    R.put v w ⊚ R.put u v = R.put u w := by
  refine h.ext (sub_nonneg.mpr hvw) (hu.trans huv) (sub_add_cancel ..) ?_ ?_
  · rw [← Arr.comp_assoc, h.pre_put (hu.trans huv) hvw, Arr.zero_comp, h.src_put,
      h.pre_put_zero hu (huv.trans hvw) (sub_le_sub_left huv w)]
  · rwₒ [← Arr.comp_assoc, h.suf_put (hu.trans huv) hvw,
      Arr.id_comp, h.suf_put_long hu huv hvw]

/-! Last freedom identities. -/

theorem put_map_last (hd : 0 ≤ d) (hdw : d ≤ w) (U : C.Cut) :
    (R.put d w).map (R.last d w U) = U ⊓ (R.pre w (w-d)).ker := by
  rw [last, Arr.map_comap, h.put_im hd hdw, inf_comm]

theorem last_shorter (hd : 0 ≤ d) (hdu : d ≤ u) (huw : u ≤ w) {U V : C.Cut}
    (hle : (R.suf w u).map U ≤ V) :
    R.last d w U ≤ R.last d u V := by
  intro x hx
  obtain ⟨hx,e⟩ := Arr.mem_comap.mp hx
  refine Arr.mem_comap.mpr ⟨by wt, hle ?_⟩
  rw [← h.suf_put_long hd hdu huw, Arr.comp_apply]
  exact Arr.mem_map.mpr ⟨_,e,rfl⟩

theorem last_suf_comap (hd : 0 ≤ d) (hdu : d ≤ u) (huw : u ≤ w) (U : C.Cut) :
    R.last d w ((R.suf w u).comap U) = R.last d u U := by
  unfold last
  rwₒ [← Arr.comap_comp, h.suf_put_long hd hdu huw]

theorem last_last (hd : 0 ≤ d) (hdu : d ≤ u) (huw : u ≤ w) (U : C.Cut) :
    R.last d u (R.last u w U) = R.last d w U := by
  unfold last
  rwₒ [← Arr.comap_comp, h.put_put hd hdu huw]

theorem last_self (hw : 0 ≤ w) {U} (hU : U ≤ R.full w) :
    R.last w w U = U := by
  rw [last, h.put_self hw, Ob.comap_id, inf_eq_left.mpr (show U ≤ (R.obj w).full from hU)]

theorem last_full (d w) : R.last d w (R.full w) = R.full d := by
  unfold last full
  rwₒ [Arr.comap_full, h.src_put]

theorem last_bot (hd : 0 ≤ d) (hdw : d ≤ w) : R.last d w ⊥ = ⊥ :=
  h.put_mono hd hdw

theorem pre_put_overlap (huw : u ≤ w) (hvw : v ≤ w) (hd : 0 ≤ d) (he : v-d = w-u) :
    R.pre w v ⊚ R.put u w = R.put d v ⊚ R.pre u d := by
  have hdv : d ≤ v := by linarith
  have hu : 0 ≤ u := by linarith
  refine h.ext (sub_nonneg.mpr hdv) hd (sub_add_cancel ..) ?_ ?_
  · rw [← Arr.comp_assoc, h.pre_pre (sub_le_self _ hd) hvw,
      h.pre_put_zero hu huw he.le, ← Arr.comp_assoc, h.pre_put hd hdv, Arr.zero_comp, h.src_pre]
  · rwₒ [← Arr.comp_assoc (R.suf v d) (R.put d v), h.suf_put hd hdv, Arr.id_comp,
      ← Arr.comp_assoc, ← h.comm (u := u) (by linarith), Arr.comp_assoc,
      h.suf_put hu huw, Arr.comp_id]

end Good

theorem last_mono {U V : C.Cut} (d w) (h : U ≤ V) :
    R.last d w U ≤ R.last d w V :=
  Arr.comap_mono _ h

end Reel
end OAI.NumberTheory.BSD.RADCOM.C14
