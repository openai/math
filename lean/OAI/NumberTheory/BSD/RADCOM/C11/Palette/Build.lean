module
public import OAI.NumberTheory.BSD.RADCOM.C11.Palette.Defs
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Theory
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.FreeDefs
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg
import OAI.NumberTheory.BSD.RADCOM.C03.Stack.Chart
import OAI.NumberTheory.BSD.RADCOM.C12.GraphMul
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Slice
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Box
import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Tensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Weave.Interchange

/-!
# Building displays, and extending to the free chart

For `Display`, it suffices to give the properties on cuts and sums.
Likewise for packs. See `Display.build`, `Packed.build`.

`Display.extend`: On a new frame, slice the displayed bundle by
the padded slice. The result again satisfies the criterion.
Also for packs; and pairing compatibility passes to this extension.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Ferry
open Sheet Coh Diag
open Arr Ob
universe u

section Criterion

variable {D : Coh}
  {S : Shell D.G} {Q : D.G.Ob} {c : Chart S ℝ} {d : S.F → D.C.Ob}

theorem Display.build [ChartTheory] [D.Strict] (hc : c.Law) (rk : Q.rk = 1)
    (form : ∀ {A}, S.Ok A → D.Form (d A) (Q * S.η A))
    (reg : ∀ {A x}, c.Reg A x → D.Reg (d A) (Q.full * x))
    (deg : ∀ {A x}, c.Reg A x → D.deg (d A) (Q.full * x) = c.deg A x)
    (plus : ∀ {A B}, S.Ok A → S.Ok B →
      D.Isom (d (S.plus A B)) (d A ⊞ d B) (Q.mulPlus (S.η A) (S.η B))) :
    Display Q c d := by
  have total {A} (a : S.Ok A) : D.chart.d (d A) = c.d A := by
    change D.deg (d A) (D.η.ob (d A)).full = _
    rw [(form a).eta, full_mul, deg (hc.full a)]
    rfl
  have integ {A B f} (hf : c.Integral A B f) :
      D.chart.Integral (d A) (d B) (Q.id * f) := by
    have a := hf.ok_src
    have b := hf.ok_tgt
    have i := (D.chart_isom).mpr (plus a b)
    refine ⟨⟨(form a).bundle, (form b).bundle, ?_, ?_⟩, ?_⟩
    · change _ :ₒ D.η.ob (d A) ⟶ D.η.ob (d B)
      rw [(form a).eta, (form b).eta]
      exact (show Q.id :ₒ Q ⟶ Q from ⟨rfl, rfl⟩).mul hf.on
    · rw [← map_mulPlus_graph Q hf.on]
      exact i.map (chart_law D) (reg hf.reg)
    · rw [Chart.pole, total a, ← map_mulPlus_graph Q hf.on]
      apply sub_eq_zero.mpr
      symm
      exact (i.deg_map (chart_law D) (reg hf.reg)).trans
        ((deg hf.reg).trans hf.deg_graph)
  have tight {A B f} (hf : c.Tight A B f) :
      D.chart.Tight (d A) (d B) (Q.id * f) := by
    refine ⟨integ hf.toIntegral, ?_⟩
    rw [ker_id_mul, im_mul, im_id, total hf.ok_src]
    exact (congrArg₂ (· + ·) (deg (hf.ker hc)) (deg (hf.im hc))).trans hf.deg_ker_im
  exact ⟨rk, form, reg, deg, plus,
    fun h => (chart_integral D).mp (integ h), tight,
    fun h => D.chart_isom.mp ⟨tight h.toTight, (iso_id Q).mul h.iso⟩⟩

variable [UPTheory] {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι} [FreeUl U]
  {W V : Coh} [W.Here] [V.Here] [D.Here] {F : W.Strong V} {L : Joint U V D}
  {p : S.F → Pack F L}

theorem Packed.build [Pack.Theory.{u}]
    (hd : Display Q c d) (tgt : ∀ {A}, S.Ok A → (p A).tgt = d A)
    (wit : ∀ {A x}, c.Reg A x → (p A).Wit (Q.full * x))
    (plus : ∀ {A B}, S.Ok A → S.Ok B →
      (p (S.plus A B)).Isom (p A + p B) (Q.mulPlus (S.η A) (S.η B))) :
    Packed Q c d p := by
  have graph {A B f} (hf : c.Integral A B f) : (p A).Graph (p B) (Q.id * f) := by
    constructor
    · rw [tgt hf.ok_src, tgt hf.ok_tgt]
      exact hd.integral hf
    · rw [← map_mulPlus_graph Q hf.on]
      exact (plus hf.ok_src hf.ok_tgt).map_wit (wit hf.reg)
  refine ⟨tgt, wit, plus, graph, fun hf => ⟨⟨graph hf.toIntegral, ?_⟩, (iso_id Q).mul hf.iso⟩⟩
  rw [tgt hf.ok_src, tgt hf.ok_tgt]
  exact hd.tight hf.toTight

end Criterion

/-! ## Extension to the free chart

First prepare a generic slice comparison and two applications
(sums and products).
-/

section Comparisons

/-- Comparison of padded slices.
`f` will be an isometry on hosts. -/
structure CompareSlices {G : Sheet} (s t : G.Slice) (f g : G.Arr) : Prop where
  over : s.Over t f g
  hi : f.map s.hi = t.hi
  iso : g.Iso

namespace CompareSlices

theorem chart {G : Sheet} {S : Shell G} {c : Chart S ℝ}
    {s t : G.Slice} {f g : G.Arr} {A B A' B'}
    (w : CompareSlices s t f g) (hc : c.Law)
    (hs : c.Sliced A s A') (ht : c.Sliced B t B') (hf : c.Isom A B f) :
    c.Isom A' B' g :=
  ⟨hs.tight_of_le hc ht w.over hf.toTight
    (by rw [hf.iso.mono.ker]; exact bot_le)
    (by rw [w.hi]; exact t.lo_le_hi), w.iso⟩

section
variable {D : Coh} {s t : D.G.Slice} {f g : D.G.Arr}

theorem isom [ChartTheory] [D.Strict] {A B A' B'}
    (w : CompareSlices s t f g)
    (hs : D.chart.Sliced A s A') (ht : D.chart.Sliced B t B') (hf : D.Isom A B f) :
    D.Isom A' B' g :=
  D.chart_isom.mp (w.chart (chart_law D) hs ht (D.chart_isom.mpr hf))

theorem pack [ChartTheory] [Pack.Theory.{u}]
    [UPTheory] {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι} [FreeUl U]
    {W V : Coh} [W.Here] [V.Here] [D.Here] {F : W.Strong V} {L : Joint U V D}
    {A B A' B' : Pack F L}
    (w : CompareSlices s t f g)
    (hs : A.Sliced s A') (ht : B.Sliced t B') (hf : A.Isom B f) :
    A'.Isom B' g :=
  ⟨⟨hs.over ht w.over hf.graph,
    (w.chart (chart_law D) hs.sliced ht.sliced hf.isom).toTight⟩, w.iso⟩

end

variable {G : Sheet} [G.Tensor] [G.Biexact]
variable {r s t u : G.Slice}

theorem mulPlus (hr : r.Valid) (hs : s.Valid) (ht : t.Valid) :
    CompareSlices (r * (s ⊞ t)) (r*s ⊞ r*t)
      (r.host.mulPlus s.host t.host) (r.obj.mulPlus s.obj t.obj) :=
  let ⟨w, h⟩ := hs.over_mulPlus_of_valid ht hr (hr.mul (hs.plus ht))
    ((hr.mul hs).plus (hr.mul ht))
  ⟨w, h,iso_mulPlus ..⟩

theorem interchange (hr : r.Valid) (hs : s.Valid) (ht : t.Valid) (hu : u.Valid) :
    CompareSlices ((r*s)*(t*u)) ((r*t)*(s*u))
      (r.host.interchange s.host t.host u.host)
      (r.obj.interchange s.obj t.obj u.obj) := by
  have src := (hr.mul hs).mul (ht.mul hu)
  have tgt := (hr.mul ht).mul (hs.mul hu)
  have e : _ ⊚ ((r*s)*(t*u)).i =
      ((r*t)*(s*u)).i ⊚ _ :=
    interchange_nat_on hr.i hs.i ht.i hu.i
  refine ⟨⟨src, tgt, interchange_on .., interchange_on ..,
    _, interchange_on .., e, interchange_nat_on hr.p hs.p ht.p hu.p⟩,
    ?_, iso_interchange ..⟩
  rwₒ [Slice.hi, ← im_comp, e, (iso_interchange ..).epi.im_comp]
  rfl

/-- Compare slices after adding and after padding. -/
theorem pad_plus (Q : G.Ob) {X Y} (hs : s.Valid) (ht : t.Valid)
    (x : s.host = X) (y : t.host = Y) :
    CompareSlices (Q.whole * (s ⊞ t)) (Q.whole*s ⊞ Q.whole*t)
      (Q.mulPlus X Y) (Q.mulPlus s.obj t.obj) := by
  subst X Y
  exact mulPlus Q.valid_whole hs ht

theorem pad_mul (Q Q' : G.Ob) {X Y} (hs : s.Valid) (ht : t.Valid)
    (x : s.host = X) (y : t.host = Y) :
    CompareSlices ((Q*Q').whole * (s*t)) ((Q.whole*s)*(Q'.whole*t))
      (Q.interchange Q' X Y) (Q.interchange Q' s.obj t.obj) := by
  subst X Y
  rw [Slice.whole_mul]
  exact interchange Q.valid_whole Q'.valid_whole hs ht

end CompareSlices
end Comparisons

variable {D : Coh} {S T R : Shell D.G} {Q Q' : D.G.Ob}
  {c : Chart S ℝ} {c' : Chart T ℝ} {c'' : Chart R ℝ} {b : S.Box T R}
  {d : S.F → D.C.Ob} {d' : T.F → D.C.Ob} {m : R.F → D.C.Ob}

@[expose] def extendObj [D.Strict] (S : Shell D.G) (Q : D.G.Ob)
    (d : S.F → D.C.Ob) (A : S.Free) : D.C.Ob :=
  D.shapes.slice (d A.base) (Q.whole * A.slice)

section Display

variable [D.Strict] [Chart.FreeTheory] [ChartTheory]

namespace Display

variable (hd : Display Q c d) (hc : c.Law) {A : S.Free}
include hd hc

omit [ChartTheory] in
theorem sliceOk (ha : (S.free c.Reg).Ok A) :
    D.chart.SliceOK (d A.base) (Q.whole * A.slice) := by
  have a := (Chart.FreeTheory.ok_iff hc _).mp ha
  refine ⟨Q.valid_whole.mul a.valid, ?_, ?_, ?_⟩
  · rw [Slice.host_mul, a.host]
    exact (hd.form (hc.ok a.hi)).eta.symm
  · rw [a.valid.lo_whole_mul]
    exact hd.reg a.lo
  · rw [Slice.hi_mul, hi_whole]
    exact hd.reg a.hi

theorem sliced (ha : (S.free c.Reg).Ok A) :
    D.chart.Sliced (d A.base) (Q.whole * A.slice) (extendObj S Q d A) :=
  (chart_full D).slice (chart_law D) (hd.sliceOk hc ha)

theorem extend_embed {A : S.F} (ha : S.Ok A) :
    extendObj S Q d (S.embed A) = d A := by
  have s := hd.sliced hc ((Chart.FreeTheory.embed_ok hc).mp ha)
  change D.chart.Sliced (d A) (Q.whole * (S.η A).whole) _ at s
  have f := hd.form ha
  rw [← Slice.whole_mul, ← f.eta] at s
  symm
  exact chart_isom_eq D (((chart_law D).sliced_whole f.bundle).unique (chart_law D) s)

theorem extend :
    Display Q c.free (extendObj S Q d) := by
  have law := chart_law D
  have reg {A x} (h : c.free.Reg A x) :
      D.chart.Reg (extendObj S Q d A) (Q.full * x) := by
    obtain ⟨ha, le, h⟩ := (c.free_reg ..).mp h
    have a := (Chart.FreeTheory.ok_iff hc _).mp ha
    have le' : Q.full * x ≤ (Q.whole * A.slice).obj.full := by
      rw [Slice.obj_mul, full_mul]
      exact mul_le_mul' le_rfl le
    rw [← (hd.sliced hc ha).pull_iff law le', a.valid.pull_whole_mul (by wt) le]
    exact hd.reg h
  refine build (Chart.FreeTheory.law hc) hd.rk ?_ reg ?_ ?_
  · intro A ha
    have s := hd.sliced hc ha
    exact ⟨s.ok_tgt, s.obj.symm⟩
  · intro A x h
    obtain ⟨ha, le, hx⟩ := (c.free_reg ..).mp h
    have a := (Chart.FreeTheory.ok_iff hc _).mp ha
    apply ((hd.sliced hc ha).deg law (reg h)).trans
    rw [a.valid.pull_whole_mul (by wt) le, a.valid.lo_whole_mul, c.free_deg]
    exact congrArg₂ (· - ·) (hd.deg hx) (hd.deg a.lo)
  · intro A B hA hB
    have a := (Chart.FreeTheory.ok_iff hc _).mp hA
    have b := (Chart.FreeTheory.ok_iff hc _).mp hB
    exact (CompareSlices.pad_plus Q a.valid b.valid a.host b.host).isom
      (hd.sliced hc ((S.free c.Reg).ok_plus hA hB))
      ((hd.sliced hc hA).plus law (hd.sliced hc hB))
      (hd.plus (hc.ok a.hi) (hc.ok b.hi))

end Display

theorem Pairs.extend (h : Pairs Q Q' b d d' m)
    (hc : c.Law) (hc' : c'.Law) (hc'' : c''.Law)
    (hd : Display Q c d) (hd' : Display Q' c' d') (hm : Display (Q * Q') c'' m)
    (hb : b.FreeOK c.Reg c'.Reg c''.Reg) :
    Pairs Q Q' (b.free hb)
      (extendObj S Q d) (extendObj T Q' d') (extendObj R (Q * Q') m) := by
  intro A B hA hB
  have a := (Chart.FreeTheory.ok_iff hc _).mp hA
  have t := (Chart.FreeTheory.ok_iff hc' _).mp hB
  have law := chart_law D
  exact (CompareSlices.pad_mul Q Q' a.valid t.valid a.host t.host).isom
    (hm.sliced hc'' ((b.free hb).ok hA hB))
    ((chart_monoidal D).sliced law law law (hd.sliced hc hA) (hd'.sliced hc' hB))
    (h (hc.ok a.hi) (hc'.ok t.hi))

end Display

variable [UPTheory] {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι} [FreeUl U]
  {W V : Coh} [W.Here] [V.Here] [D.Here] {F : W.Strong V} {L : Joint U V D}
  {p : S.F → Pack F L} {p' : T.F → Pack F L} {n : R.F → Pack F L}

@[expose] def extendPack (S : Shell D.G) (Q : D.G.Ob)
    (p : S.F → Pack F L) (A : S.Free) : Pack F L :=
  (p A.base).slice (Q.whole * A.slice)

variable [Chart.FreeTheory] [Pack.Theory.{u}]

namespace Packed

variable (hp : Packed Q c d p) (hc : c.Law) (hd : Display Q c d) {A : S.Free}
include hp hc hd

omit [Pack.Theory.{u}] [FreeUl U] in
theorem sliceOk (ha : (S.free c.Reg).Ok A) :
    (p A.base).SliceOK (Q.whole * A.slice) := by
  have a := (Chart.FreeTheory.ok_iff hc _).mp ha
  have ok := hd.sliceOk hc ha
  refine ⟨ok.valid, ?_, ?_, ?_⟩
  · unfold Pack.base
    rw [hp.tgt (hc.ok a.hi)]
    exact ok.host
  · rw [a.valid.lo_whole_mul]
    exact hp.wit a.lo
  · rw [Slice.hi_mul, hi_whole]
    exact hp.wit a.hi

theorem sliced (ha : (S.free c.Reg).Ok A) :
    (p A.base).Sliced (Q.whole * A.slice) (extendPack S Q p A) :=
  (hp.sliceOk hc hd ha).sliced

theorem extend_nl (hn : ∀ {A}, S.Ok A → (p A).NL)
    (ha : (S.free c.Reg).Ok A) :
    (extendPack S Q p A).NL :=
  (hp.sliceOk hc hd ha).nl
    (hn (hc.ok ((Chart.FreeTheory.ok_iff hc _).mp ha).hi))

theorem extend [ChartTheory] :
    Packed Q c.free (extendObj S Q d) (extendPack S Q p) := by
  refine build (hd.extend hc) ?_ ?_ ?_
  · intro A ha
    rw [(hp.sliced hc hd ha).tgt,
      hp.tgt (hc.ok ((Chart.FreeTheory.ok_iff hc _).mp ha).hi)]
    rfl
  · intro A x h
    obtain ⟨ha, le, hx⟩ := (c.free_reg ..).mp h
    have a := (Chart.FreeTheory.ok_iff hc _).mp ha
    have le' : Q.full * x ≤ (Q.whole * A.slice).obj.full := by
      rw [Slice.obj_mul, full_mul]
      exact mul_le_mul' le_rfl le
    rw [← (hp.sliced hc hd ha).pull_iff le', a.valid.pull_whole_mul (by wt) le]
    exact hp.wit hx
  · intro A B hA hB
    have a := (Chart.FreeTheory.ok_iff hc _).mp hA
    have b := (Chart.FreeTheory.ok_iff hc _).mp hB
    exact (CompareSlices.pad_plus Q a.valid b.valid a.host b.host).pack
      (hp.sliced hc hd ((S.free c.Reg).ok_plus hA hB))
      ((hp.sliced hc hd hA).plus (hp.sliced hc hd hB))
      (hp.plus (hc.ok a.hi) (hc.ok b.hi))

end Packed

theorem PackPairs.extend [ChartTheory] (h : PackPairs Q Q' b p p' n)
    (hc : c.Law) (hc' : c'.Law) (hc'' : c''.Law)
    (hd : Display Q c d) (hd' : Display Q' c' d') (hm : Display (Q * Q') c'' m)
    (hp : Packed Q c d p) (hp' : Packed Q' c' d' p') (hn : Packed (Q * Q') c'' m n)
    (hb : b.FreeOK c.Reg c'.Reg c''.Reg) :
    PackPairs Q Q' (b.free hb)
      (extendPack S Q p) (extendPack T Q' p') (extendPack R (Q * Q') n) := by
  intro A B hA hB
  have a := (Chart.FreeTheory.ok_iff hc _).mp hA
  have t := (Chart.FreeTheory.ok_iff hc' _).mp hB
  exact (CompareSlices.pad_mul Q Q' a.valid t.valid a.host t.host).pack
    (hn.sliced hc'' hm ((b.free hb).ok hA hB))
    ((hp.sliced hc hd hA).mul (hp'.sliced hc' hd' hB))
    (h (hc.ok a.hi) (hc'.ok t.hi))

end OAI.NumberTheory.BSD.RADCOM.C11.Ferry
