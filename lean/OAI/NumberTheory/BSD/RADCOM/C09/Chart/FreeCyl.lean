module
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.PressureDefs
public import OAI.NumberTheory.BSD.RADCOM.Pressure.SlicedDefs
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.FreeDefs
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Box
import OAI.NumberTheory.BSD.RADCOM.Pressure.Sliced

/-!
# Cylinders and the free extension of charts

* `Cyl.free`: no extra analytic hypotheses (feasibility, closure, etc.).
* `Boxed.cyl_iff`: with full charts reduce cylinder law to whole frames.
* `Weak.free`: weak USC on the regular domain passes to intervals.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR Set

variable {G : Sheet} [G.Length]

theorem Deg.Sliced.H_interval {D E : Deg G.Cut ℝ} {s : G.Slice} (h : D.Sliced s E)
    (t : ℝ) :
    E.H t = (D.interval s.lo s.hi).H t := by
  let f (x : G.Cut) : Icc s.lo s.hi := ⟨s.pull x,s.lo_le_pull _,s.pull_le_hi _⟩
  have e {x} (hx : E.Reg x) :
      E.score t x = (D.interval s.lo s.hi).score t (f x) := by
    change E.deg x - t * len x =
      (D.deg (s.pull x) - D.deg s.lo) - t * (len (s.pull x) - len s.lo)
    rw [h.deg hx,h.valid.len_pull (h.le hx),add_sub_cancel_right]
  refine Deg.H_eq_of_scores ?_ ?_
  · exact fun x hx => ⟨f x,h.pull hx,e hx⟩
  · intro y hy
    have hr := h.push (show D.Reg y from hy) y.2.1 y.2.2
    have eq : f (s.push y) = y := Subtype.ext (h.valid.pull_push y.2.1 y.2.2)
    exact ⟨_,hr,by rw [e hr,eq]⟩

namespace Chart

variable {S T R : Shell G} {c : Chart S ℝ} {d : Chart T ℝ} {e : Chart R ℝ}

omit [G.Length] in
theorem Law.sliced_free [G.Ab] [FreeTheory] (hc : c.Law) {A}
    (oa : (S.free c.Reg).Ok A) :
    (c.D A.base).Sliced A.slice (c.free.D A) :=
  let h := (FreeTheory.ok_iff hc A).mp oa
  ⟨h.valid,h.lo,h.hi,fun _ => and_iff_right oa,fun _ => rfl⟩

theorem Weak.free [G.Ab] [FreeTheory] (w : c.Weak) (hc : c.Law) : c.free.Weak :=
  fun _ oa => (hc.sliced_free oa).weak (w (hc.ok (hc.sliced_free oa).lo)).relativeLaw

variable [G.Tensor] [G.Rectangle] {P : S.Box T R}

theorem Cyl.sliced [G.Reg] [G.RightExact] (h : c.Cyl d e P) {A B}
    {s t} {C D E : Deg G.Cut ℝ}
    (hs : (c.D A).Sliced s C) (ht : (d.D B).Sliced t D)
    (hu : (e.D (P.box A B)).Sliced (s*t) E)
    (r : ℝ) :
    E.H r = C.H r * t.obj.rk := by
  rw [hu.H_interval, hs.H_interval, ht.valid.rk_obj, Slice.hi_mul, hs.valid.lo_mul ht.valid]
  exact h hs.lo hs.hi s.lo_le_hi ht.lo ht.hi t.lo_le_hi r

theorem Cyl.whole [G.Reg] [G.RightExact] (h : c.Cyl d e P) (hc : c.Law) (hd : d.Law)
    (he : e.Law) {A B} (oa : S.Ok A) (ob : T.Ok B) (r : ℝ) :
    (e.D (P.box A B)).H r = (c.D A).H r * (T.η B).rk := by
  refine h.sliced ((hc.sliced_whole oa).sliced hc) ((hd.sliced_whole ob).sliced hd) ?_ r
  rw [← Slice.whole_mul, ← P.eta_box]
  exact (he.sliced_whole (P.ok oa ob)).sliced he

variable [G.Ab] [G.Biexact]

theorem Boxed.cyl_iff {q : S.Shapes} {q' : T.Shapes}
    (hb : c.Boxed d e P) (hc : c.Law) (hd : d.Law) (he : e.Law)
    (f : c.Full q) (f' : d.Full q') :
    c.Cyl d e P ↔ ∀ {A B}, S.Ok A → T.Ok B → ∀ r,
      (e.D (P.box A B)).H r = (c.D A).H r * (T.η B).rk := by
  refine ⟨fun h => h.whole hc hd he, ?_⟩
  intro w A B a a' b b' ha ha' la hb₀ hb' lb r
  have hs := f.slice hc (hc.sliceOK ha ha' la)
  have ht := f'.slice hd (hd.sliceOK hb₀ hb' lb)
  have hu := hb.sliced hc hd he hs ht
  have h := w hs.ok_tgt ht.ok_tgt r
  rw [(hu.sliced he).H_interval, (hs.sliced hc).H_interval, ← ht.obj, ht.valid.rk_obj,
    Slice.hi_mul, hs.valid.lo_mul ht.valid,
    Ob.lo_slice la (hc.le ha'),Ob.lo_slice lb (hd.le hb'),
    Ob.hi_slice (hc.le ha'),Ob.hi_slice (hd.le hb')] at h
  exact h

theorem Cyl.free [G.Ranked] [G.ProductLength] [FreeTheory]
    (h : c.Cyl d e P) (hc : c.Law) (hd : d.Law) (he : e.Law) (hb : c.Boxed d e P) {ok} :
    c.free.Cyl d.free e.free (P.free ok) := by
  apply ((FreeTheory.boxed hc hd he hb ok).cyl_iff
    (FreeTheory.law hc) (FreeTheory.law hd) (FreeTheory.law he)
    (FreeTheory.full hc) (FreeTheory.full hd)).mpr
  intro A B oa ob
  exact h.sliced (hc.sliced_free oa) (hd.sliced_free ob) (he.sliced_free (ok oa ob))

end Chart
end OAI.NumberTheory.BSD.RADCOM
