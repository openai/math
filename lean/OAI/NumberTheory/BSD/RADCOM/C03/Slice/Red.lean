module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slice.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.TensorDefs
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Defs
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Spec.Basic
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.RedPlus

/-!
# Reduction of a saturated slice
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet

variable {W : Coh}
namespace Place
variable (v : W.Place) (h : ℝ) (s : W.C.Slice)

/-- Reduction of a slice: valid for saturated slices. -/
def redSlice : W.C.Slice := (v.tape h).whole * s

@[simp] theorem redSlice_host : (v.redSlice h s).host = v.red h s.host := rfl
@[simp] theorem redSlice_mid : (v.redSlice h s).mid = v.red h s.mid := rfl
@[simp] theorem redSlice_obj : (v.redSlice h s).obj = v.red h s.obj := rfl
@[simp] theorem redSlice_i : (v.redSlice h s).i = v.redArr h s.i := rfl
@[simp] theorem redSlice_p : (v.redSlice h s).p = v.redArr h s.p := rfl

end Place
namespace Sat
variable {s t : W.C.Slice}

variable [W.Strict] (hs : W.Sat s)
include hs

section
variable (v : W.Place) (h : ℝ)

@[wt] theorem red : (v.redSlice h s).Valid := by
  refine ⟨v.redArr_on h hs.valid.i, v.redArr_on h hs.valid.p, ?_, v.epi_redArr h hs.valid.epi⟩
  have e : ShortExact s.i (s.host.proj s.hi) :=
    ⟨⟨by rw [hs.valid.i.tgt, Ob.src_proj], (Ob.ker_proj hs.hi.le).symm⟩, hs.valid.mono, Ob.epi_proj ..⟩
  exact (v.shortExact_redArr h e (by rw [Ob.tgt_proj]; exact hs.hi.bundle)).mono

theorem over_reduce : s.Over (v.redSlice h s) (v.reduce h s.host) (v.reduce h s.obj) :=
  ⟨hs.valid, hs.red v h, v.reduce_on .., v.reduce_on ..,
   _, v.reduce_on .., (v.redArr_reduce h hs.valid.i).symm, (v.redArr_reduce h hs.valid.p).symm⟩

theorem red_over (ht : W.Sat t) {f g} (k : s.Over t f g) :
    (v.redSlice h s).Over (v.redSlice h t) (v.redArr h f) (v.redArr h g) := by
  rcases k.sq with ⟨r,o,i,p⟩
  refine ⟨hs.red v h, ht.red v h, v.redArr_on h k.arr, v.redArr_on h k.obj, _, v.redArr_on h o, ?_, ?_⟩
  · rwₒ [Place.redSlice_i, Place.redSlice_i, ← v.redArr_comp, i, v.redArr_comp]
  · rwₒ [Place.redSlice_p, Place.redSlice_p, ← v.redArr_comp, p, v.redArr_comp]


theorem red_plus (ht : W.Sat t) :
    v.redSlice h (s ⊞ t) = v.redSlice h s ⊞ v.redSlice h t := by
  apply Slice.ext
  · exact v.red_plus h (hs.host.live v) (ht.host.live v)
  · exact v.red_plus h (hs.mid.live v) (ht.mid.live v)
  · exact v.red_plus h (hs.obj.live v) (ht.obj.live v)
  · change v.redArr h (s.i ⊞ t.i) = v.redArr h s.i ⊞ v.redArr h t.i
    rwₒ [v.redArr_plus]
  · change v.redArr h (s.p ⊞ t.p) = v.redArr h s.p ⊞ v.redArr h t.p
    rwₒ [v.redArr_plus]

end

variable {v : W.Place} {X : W.G.Cut}

theorem dom_pull (x : v.Dom s.obj X) :
    v.Dom s.host ((W.η.slice s).pull X) :=
  (x.comap hs.mid hs.valid.p).map hs.host hs.valid.i

theorem dom_push (x : v.Dom s.host X) :
    v.Dom s.obj ((W.η.slice s).push X) :=
  (x.comap hs.mid hs.valid.i).map hs.obj hs.valid.p

variable {h : ℝ} (hh : 0 ≤ h)
include hh

theorem spec_pull (x : v.Dom s.obj X) :
    v.spec h s.host ((W.η.slice s).pull X) =
      (v.redSlice h s).pull (v.spec h s.obj X) := by
  change v.spec h _ ((W.η.arr s.i).map ((W.η.arr s.p).comap X)) = _
  rw [(x.comap hs.mid hs.valid.p).spec_map_of_mono hh hs.host hs.valid.i (hs.red v h).mono,
    x.spec_comap_of_epi hh hs.mid hs.valid.p (hs.red v h).epi]; rfl

theorem spec_lo (v : W.Place) :
    v.spec h s.host (W.η.slice s).lo = (v.redSlice h s).lo := by
  rw [Slice.lo, hs.spec_pull hh (hs.obj.dom_bot v), v.spec_bot hh hs.obj]
  rfl

theorem spec_hi (v : W.Place) :
    v.spec h s.host (W.η.slice s).hi = (v.redSlice h s).hi := by
  rw [← hs.eta.pull_full, ← (hs.red v h).pull_full]
  change v.spec h _ ((W.η.slice s).pull (W.η.ob s.obj).full) = _
  rw [hs.spec_pull hh (hs.obj.dom_full v), v.spec_full hh hs.obj]
  rfl

theorem spec_push (x : v.Dom s.host X)
    (le : (W.η.slice s).lo ≤ X) (le' : X ≤ (W.η.slice s).hi) :
    v.spec h s.obj ((W.η.slice s).push X) =
      (v.redSlice h s).push (v.spec h s.host X) := by
  rw [← hs.eta.pull_push le le', hs.eta.push_pull (hs.eta.push_le _),
    hs.spec_pull hh (hs.dom_push x),
    (hs.red v h).push_pull ((hs.dom_push x).spec_le hh)]

end Sat
end OAI.NumberTheory.BSD.RADCOM.Coh
