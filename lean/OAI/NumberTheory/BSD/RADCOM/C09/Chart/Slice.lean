module
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Shapes
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Tight
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Flatten
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Plus
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Changing
public import OAI.NumberTheory.BSD.RADCOM.Pressure.SlicedDefs
import OAI.NumberTheory.BSD.RADCOM.Cat.FactorIso
import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Chart

open Sheet Sheet.Arr Sheet.Ob

variable {G : Sheet} {S : Shell G} {c : Chart S ℝ} {A B C D : S.F}
  {s t u : G.Slice} {f g : G.Arr} {X : G.Cut}

namespace Sliced
variable (hs : c.Sliced A s B)
include hs

theorem host : s.host = S.η A :=
  let ⟨_, hi, _⟩ := hs.tight
  hs.valid.i.tgt.symm.trans hi.on.tgt

theorem obj : s.obj = S.η B :=
  let ⟨_, _, hp⟩ := hs.tight
  hs.valid.p.tgt.symm.trans hp.on.tgt

theorem ok_src : S.Ok A :=
  let ⟨_, hi, _⟩ := hs.tight
  hi.ok_tgt

theorem ok_tgt : S.Ok B :=
  let ⟨_, _, hp⟩ := hs.tight
  hp.ok_tgt

variable (hc : c.Law)
include hc

theorem hi : c.Reg A s.hi :=
  let ⟨_, hi, _⟩ := hs.tight
  hi.im hc

theorem pull (hx : c.Reg B X) : c.Reg A (s.pull X) :=
  let ⟨_, hi, hp⟩ := hs.tight
  hi.map hc (hp.comap hc hx)

theorem push (hx : c.Reg A X) : c.Reg B (s.push X) :=
  let ⟨_, hi, hp⟩ := hs.tight
  hp.map hc (hi.comap hc hx)

theorem lo : c.Reg A s.lo :=
  hs.pull hc (hc.bot hs.ok_tgt)

theorem ok : c.SliceOK A s :=
  ⟨hs.valid, hs.host, hs.lo hc, hs.hi hc⟩

theorem pull_iff (le : X ≤ s.obj.full) :
    c.Reg A (s.pull X) ↔ c.Reg B X :=
  ⟨fun h => hs.valid.push_pull le ▸ hs.push hc h, hs.pull hc⟩

theorem push_iff (lo : s.lo ≤ X) (hi : X ≤ s.hi) :
    c.Reg B (s.push X) ↔ c.Reg A X :=
  ⟨fun h => hs.valid.pull_push lo hi ▸ hs.pull hc h, hs.push hc⟩

theorem deg_pull (hx : c.Reg B X) :
    c.deg A (s.pull X) = c.deg A s.lo + c.deg B X := by
  obtain ⟨_, hi, hp⟩ := hs.tight
  rw [Slice.pull, s.lo_eq, hi.deg_map_mono hc hs.valid.mono (hp.comap hc hx),
    hi.deg_map_mono hc hs.valid.mono (hp.ker hc)]
  exact hp.deg_comap_epi hc hs.valid.epi hx

theorem deg (hx : c.Reg B X) :
    c.deg B X = c.deg A (s.pull X) - c.deg A s.lo := by
  rw [hs.deg_pull hc hx, add_sub_cancel_left]

theorem deg_push (hx : c.Reg A X) (lo : s.lo ≤ X) (hi : X ≤ s.hi) :
    c.deg B (s.push X) = c.deg A X - c.deg A s.lo := by
  rw [hs.deg hc (hs.push hc hx), hs.valid.pull_push lo hi]

theorem d_eq :
    c.d B = c.deg A s.hi - c.deg A s.lo := by
  rw [d, hs.deg hc (hc.full hs.ok_tgt), ← hs.obj, hs.valid.pull_full]

/-- Forget the presentation, retaining the degree relationship only. -/
theorem sliced : (c.D A).Sliced s (c.D B) where
  valid := hs.valid
  lo := hs.lo hc
  hi := hs.hi hc
  reg X := ⟨fun h => ⟨by rw [hs.obj]; exact hc.le h, hs.pull hc h⟩,
    fun h => (hs.pull_iff hc h.1).mp h.2⟩
  deg := hs.deg hc

theorem change_tgt {Z : G.Ob} (e : c.Isom B D Z.id) :
    c.Sliced A s D :=
  let ⟨_, hi, hp⟩ := hs.tight
  ⟨hs.valid, _, hi, hp.change_tgt hc e⟩

theorem change_src {Z : G.Ob} (e : c.Isom A C Z.id) :
    c.Sliced C s B :=
  let ⟨_, hi, hp⟩ := hs.tight
  ⟨hs.valid, _, hi.change_tgt hc e, hp⟩

theorem plus (ht : c.Sliced C t D) :
    c.Sliced (S.plus A C) (s ⊞ t) (S.plus B D) :=
  let ⟨_, hi, hp⟩ := hs.tight
  let ⟨_, hi', hp'⟩ := ht.tight
  ⟨hs.valid.plus ht.valid, _, hi.plus hc hi', hp.plus hc hp'⟩

theorem tight_p {M : S.F} (hi : c.Tight M A s.i) :
    c.Tight M B s.p := by
  obtain ⟨_, hi', hp'⟩ := hs.tight
  exact hp'.change_src hc (hi'.isom_src hc hi hs.valid.mono rfl)

section
variable (ht : c.Sliced C t D)
include ht

private theorem over_aux (w : s.Over t f g) (hf : c.Rational A C f) :
    c.Rational B D g ∧ c.pole B D g ≤ c.pole A C f := by
  obtain ⟨M, hi, hp⟩ := hs.tight
  obtain ⟨N, hj, hq⟩ := ht.tight
  obtain ⟨k, on, wi, wp⟩ := w.sq
  have hk : c.Rational M N k := by
    have tgt := on.tgt.trans (ht.valid.i.src.symm.trans hj.on.src)
    rw [← hj.rational_post hc ht.valid.mono tgt, ← wi]
    exact hf.comp hc hi.toRational
  have hg : c.Rational B D g := by
    rw [← hp.rational_pre hc hs.valid.epi (w.obj.src.trans hs.obj), wp]
    exact hq.toRational.comp hc hk
  refine ⟨hg, ?_⟩
  rw [← hp.pole_pre_eq hc hs.valid.epi hg, wp]
  apply (hk.pole_post hc hq.toIntegral).trans
  rw [← hj.pole_post_eq hc ht.valid.mono hk, ← wi]
  exact hf.pole_pre hc hi.toIntegral

theorem rational (w : s.Over t f g) (hf : c.Rational A C f) :
    c.Rational B D g :=
  (hs.over_aux hc ht w hf).1

theorem pole_le (w : s.Over t f g) (hf : c.Rational A C f) :
    c.pole B D g ≤ c.pole A C f :=
  (hs.over_aux hc ht w hf).2

theorem integral (w : s.Over t f g) (hf : c.Integral A C f) :
    c.Integral B D g :=
  let ⟨r,le⟩ := hs.over_aux hc ht w hf.toRational
  r.integral_of_nonpos hc (le.trans_eq hf.pole_eq)

/-- Criterion for tightness after slicing: equality in the fundamental
degree inequality `Integral.deg_le` at the source upper endpoint and
target lower endpoint. -/
theorem tight_iff (w : s.Over t f g) (hf : c.Integral A C f) :
    c.Tight B D g ↔
      c.deg A s.hi + c.deg C t.lo =
        c.deg A (s.hi ⊓ f.comap t.lo) + c.deg C (f.map s.hi ⊔ t.lo) := by
  have hg := hs.integral hc ht w hf
  rw [show c.Tight B D g ↔ _ from ⟨Tight.deg_ker_im, (⟨hg, ·⟩)⟩,
    hs.deg hc (hg.ker hc), ht.deg hc (hg.im hc), hs.d_eq hc,
    w.pull_ker, w.pull_im, inf_comm]
  constructor <;> intro h <;> linear_combination -h

/-- A common sufficient condition: f tight, the source upper
endpoint contains the kernel and its image contains the target lower
endpoint. -/
theorem tight_of_le (w : s.Over t f g) (hf : c.Tight A C f)
    (ker : f.ker ≤ s.hi) (lo : t.lo ≤ f.map s.hi) :
    c.Tight B D g := by
  have le : f.comap t.lo ≤ s.hi := (f.comap_mono lo).trans_eq
    (comap_map_of_le ker (w.arr.src.symm ▸ hs.valid.hi_le))
  rw [hs.tight_iff hc ht w hf.toIntegral, sup_eq_left.mpr lo, inf_eq_right.mpr le,
    hf.deg_map hc (hs.hi hc) ker, hf.deg_comap hc (ht.lo hc) (lo.trans (map_le_im ..))]
  abel

theorem isom (w : s.Over t f g) (hf : c.Isom A C f)
    (lo : f.map s.lo = t.lo) (hi : f.map s.hi = t.hi) :
    c.Isom B D g :=
  ⟨hs.tight_of_le hc ht w hf.toTight (by rw [hf.iso.mono.ker]; exact bot_le)
    (by rw [hi]; exact t.lo_le_hi), w.iso hf.iso.mono lo hi⟩

end

section
variable (ht : c.Sliced A t D) {Z : G.Ob}
include ht

theorem integral_id (w : s.Over t Z.id g) : c.Integral B D g := by
  apply hs.integral hc ht w
  rw [w.host_src, hs.host]
  exact hc.integral_id hs.ok_src

theorem tight_id (w : s.Over t Z.id g) (le : t.lo ≤ s.hi) :
    c.Tight B D g := by
  apply hs.tight_of_le hc ht w
  · rw [w.host_src, hs.host]
    exact (hc.isom_id hs.ok_src).toTight
  · rw [ker_id]; exact bot_le
  · rwa [map_id, w.host_src, inf_eq_left.mpr hs.valid.hi_le]

theorem isom_id (w : s.Over t Z.id g) (lo : s.lo = t.lo) (hi : s.hi = t.hi) :
    c.Isom B D g :=
  ⟨hs.tight_id hc ht w (lo ▸ s.lo_le_hi), w.iso_id lo hi⟩

theorem isom_same (e : s.Same t) :
    c.Isom B D s.obj.id :=
  hs.isom_id hc ht e.over e.lo e.hi

end

theorem unique (ht : c.Sliced A s D) :
    c.Isom B D s.obj.id :=
  hs.isom_same hc ht hs.valid.same

end Sliced

namespace Law
variable (hc : c.Law)
include hc

theorem sliced_whole (oa : S.Ok A) :
    c.Sliced A (S.η A).whole A :=
  ⟨valid_whole _, A, (hc.isom_id oa).toTight, (hc.isom_id oa).toTight⟩

theorem sliced_iff (v : s.Valid) {M} (hi : c.Tight M A s.i) :
    c.Sliced A s B ↔ c.Tight M B s.p :=
  ⟨fun hs => hs.tight_p hc hi, fun hp => ⟨v, M, hi, hp⟩⟩

/-- To certify a slice once the middle is framed, it suffices to check
the projection integral and the overall degree equation. -/
theorem sliced (v : s.Valid) {M} (hi : c.Tight M A s.i)
    (hp : c.Integral M B s.p) (d : c.d B = c.deg A s.hi - c.deg A s.lo) :
    c.Sliced A s B := by
  rw [hc.sliced_iff v hi]
  apply hp.tight_epi hc v.epi
  rw [d, s.hi_eq, hi.deg_im_mono hc v.mono,
    s.lo_eq, hi.deg_map_mono hc v.mono (hp.ker hc), add_sub_cancel]

end Law

namespace Full
variable [G.Ab] {q : S.Shapes} (hf : c.Full q) (hc : c.Law)
include hf hc

theorem domain (m : f.Mono) (t : f.tgt = S.η A) (r : c.Reg A f.im) :
    c.Tight (q.domain A f) A f := by
  let j := (S.η A).incl f.im
  have mj : j.Mono := mono_incl ..
  have e : j.im = f.im := im_incl (hc.le r)
  have tj : j.tgt = f.tgt := (tgt_incl ..).trans t.symm
  have iso := iso_into mj m tj e
  have tj' := hf.incl r
  have mv := hf.move (f := j.into f) tj'.ok_src ((src_into ..).trans tj'.on.src) iso
  unfold Shell.Shapes.domain
  rw [← mv.tight_pre hc iso.epi ((tgt_into ..).symm.trans mv.on.tgt),
    comp_into m tj e.le]
  exact tj'

theorem range (ep : f.Epi) (src : f.src = S.η A) (r : c.Reg A f.ker) :
    c.Tight A (q.range A f) f := by
  let p := (S.η A).proj f.ker
  have ej : p.Epi := epi_proj ..
  have e : p.ker = f.ker := ker_proj (hc.le r)
  have sep : f.src = p.src := src.trans (src_proj ..).symm
  have iso := iso_outOf ep ej sep e.symm
  have tj := hf.proj r
  have mv := hf.move (f := f.outOf p) tj.ok_tgt ((src_outOf ..).trans tj.on.tgt) iso
  unfold Shell.Shapes.range
  have h := mv.toTight.comp_epi hc tj ej
  rwa [outOf_comp ej sep e.le] at h

theorem slice_i (hs : c.SliceOK A s) :
    c.Tight (q.domain A s.i) A s.i :=
  hf.domain hc hs.valid.mono (hs.valid.i.tgt.trans hs.host) hs.hi

theorem slice_p (hs : c.SliceOK A s) :
    c.Tight (q.domain A s.i) (q.slice A s) s.p := by
  have ti := hf.slice_i hc hs
  unfold Shell.Shapes.slice
  rw [id_comp hs.valid.p.tgt]
  exact hf.range hc hs.valid.epi (hs.valid.p_src.trans ti.on.src)
    (hs.valid.comap_lo ▸ ti.comap hc hs.lo)

theorem slice (hs : c.SliceOK A s) :
    c.Sliced A s (q.slice A s) :=
  ⟨hs.valid, _, hf.slice_i hc hs, hf.slice_p hc hs⟩

theorem sub (hx : c.Reg A X) :
    c.Sliced A ((S.η A).subSlice X) (q.sub A X) := by
  have h := hf.incl hx
  refine ⟨valid_subSlice .., _, h, ?_⟩
  rw [p_subSlice, ← src_incl, h.on.src]
  exact (hc.isom_id h.ok_src).toTight

theorem quot (hx : c.Reg A X) :
    c.Sliced A ((S.η A).quotSlice X) (q.quot A X) :=
  ⟨valid_quotSlice .., _, (hc.isom_id (hc.ok hx)).toTight, hf.proj hx⟩

end Full

theorem Law.sliceOK [G.Ab] (hc : c.Law) {Y : G.Cut}
    (hx : c.Reg A X) (hy : c.Reg A Y) (le : X ≤ Y) :
    c.SliceOK A ((S.η A).slice X Y) where
  valid := valid_slice ..
  host := rfl
  lo := by rw [lo_slice le (hc.le hy)]; exact hx
  hi := by rw [hi_slice (hc.le hy)]; exact hy

namespace Sliced
variable (hs : c.Sliced A s B) (hc : c.Law)
include hs hc

theorem ok_flatten_iff (w : s.Flatten t u) :
    c.SliceOK A u ↔ c.SliceOK B t := by
  have lo : c.Reg A u.lo ↔ c.Reg B t.lo := by
    rw [w.lo, hs.pull_iff hc (w.mid.symm ▸ w.snd.lo_le)]
  have hi : c.Reg A u.hi ↔ c.Reg B t.hi := by
    rw [w.hi, hs.pull_iff hc (w.mid.symm ▸ w.snd.hi_le)]
  exact ⟨fun h => ⟨w.snd, w.mid.symm.trans hs.obj, lo.mp h.lo, hi.mp h.hi⟩,
    fun h => ⟨w.tot, w.host.trans hs.host, lo.mpr h.lo, hi.mpr h.hi⟩⟩

/-- Flattening slices. No fullness needed if supplied a tight domain. -/
theorem flatten_p (ht : c.Sliced B t C) (w : s.Flatten t u) {M}
    (hi : c.Tight M A u.i) : c.Tight M C u.p := by
  have m : c.Sliced M u.mid.whole M := by
    rw [← w.tot.i.src, hi.on.src]
    exact hc.sliced_whole hi.ok_src
  obtain ⟨g, wg, wp⟩ := w.sub.witness
  have hp := m.integral hc ht wp (m.integral hc hs wg hi.toIntegral)
  refine (hc.sliced w.tot hi hp ?_).tight_p hc hi
  rw [ht.d_eq hc, w.hi, w.lo, hs.deg_pull hc (ht.hi hc), hs.deg_pull hc (ht.lo hc)]
  abel

variable [G.Ab] {q : S.Shapes} (hf : c.Full q)
include hf

theorem flatten (ht : c.Sliced B t C) (w : s.Flatten t u) :
    c.Sliced A u C := by
  have hi := hf.slice_i hc ((hs.ok_flatten_iff hc w).mpr (ht.ok hc))
  exact ⟨w.tot, _, hi, hs.flatten_p hc ht w hi⟩

theorem flatten_iff (w : s.Flatten t u) :
    c.Sliced A u C ↔ c.Sliced B t C := by
  refine ⟨fun hu => ?_, fun ht => hs.flatten hc hf ht w⟩
  have ht := hf.slice hc ((hs.ok_flatten_iff hc w).mp (hu.ok hc))
  exact ht.change_tgt hc ((hs.flatten hc hf ht w).unique hc hu)

theorem thenDo (ht : c.Sliced B t C) :
    c.Sliced A (s.thenDo t) C :=
  hs.flatten hc hf ht (hs.valid.flatten ht.valid (hs.obj.trans ht.host.symm))

theorem same (e : s.Same t) :
    c.Sliced A t B := by
  have ok : c.SliceOK A t :=
    ⟨e.tgt, e.host.symm.trans hs.host, e.lo ▸ hs.lo hc, e.hi ▸ hs.hi hc⟩
  have ht := hf.slice hc ok
  exact ht.change_tgt hc (ht.isom_same hc hs e.symm)

theorem isom_slice :
    c.Isom (q.slice A s) B s.obj.id :=
  (hf.slice hc (hs.ok hc)).unique hc hs

end Sliced

namespace Sliced
variable (hs : c.Sliced A s B) (hc : c.Law)
include hs hc

theorem postHost (h : c.Tight A C f) (m : f.Mono) :
    c.Sliced C (s.postHost f) B :=
  let ⟨_, hi, hp⟩ := hs.tight
  ⟨hs.valid.postHost (h.on.src.trans hs.host.symm) m, _, h.comp_mono hc m hi, hp⟩

theorem postObj (h : c.Tight B D f) (e : f.Epi) :
    c.Sliced A (s.postObj f) D :=
  let ⟨_, hi, hp⟩ := hs.tight
  ⟨hs.valid.postObj (h.on.src.trans hs.obj.symm) e, _, hi, h.comp_epi hc hp hs.valid.epi⟩

theorem transfer [G.Ab] {q : S.Shapes} (full : c.Full q)
    (w : s.Over t f g) (hf : c.Isom A C f)
    (lo : f.map s.lo = t.lo) (hi : f.map s.hi = t.hi) :
    c.Sliced C t D ↔ c.Isom B D g := by
  refine ⟨fun ht => hs.isom hc ht w hf lo hi, fun e => ?_⟩
  have ht := full.slice hc
    (show c.SliceOK C t from ⟨w.tgt, w.arr.tgt.symm.trans hf.on.tgt,
      lo ▸ hf.map hc (hs.lo hc), hi ▸ hf.map hc (hs.hi hc)⟩)
  have eg := hs.isom hc ht w hf lo hi
  exact ht.change_tgt hc (eg.isom_tgt hc e.toTight e.iso.epi rfl)

end Sliced
end OAI.NumberTheory.BSD.RADCOM.Chart
