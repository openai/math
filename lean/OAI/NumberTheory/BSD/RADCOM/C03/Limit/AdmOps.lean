module
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Admissible
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleSplit
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawUI
import OAI.NumberTheory.BSD.RADCOM.Cat.ImageAdd
import OAI.NumberTheory.BSD.RADCOM.Cat.FactorIso
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Interval

/-!
# Admissible operations and short exact sequences
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Filter Topology

/-! ### Exact bundles -/

section
variable {W : Coh} {A B C : W.C.Ob} {f g : W.C.Arr}
  (hf : f :ₒ A ⟶ B) (hg : g :ₒ B ⟶ C) (ex : ShortExact f g)
  (a : W.Bundle A) (c : W.Bundle C)

include hf hg a c

/-- Generic exactness plus additivity and the expected prefix degree. -/
theorem shortExact_of_deg
    (e : ShortExact (W.η.arr f) (W.η.arr g))
    (add : W.d B = W.d A + W.d C)
    (deg : W.deg B (W.η.arr f).im = W.d A) :
    ShortExact f g := by
  have m := (a.mono_iff hf.src).mp e.mono
  have eq : f.im = g.ker := by
    rw [← c.sat_ker hg, ← e.eq]
    exact (W.sat_eq_of_le (by wt) (W.η.cut_imT f)
      (deg.trans (W.d_im hf.src m).symm).le).symm
  refine ⟨⟨by wt, eq⟩, m, W.eq_of_charge_le g.im_le_full le_rfl ?_ ?_⟩
  · rw [W.η.cut_imT, W.η.cut_fullT, e.epi.im, W.η.tgt_arr]
  · have h : W.charge g.im + W.charge g.ker = W.d g.src := W.charge.arr_add_ker g
    rw [← eq, W.d_im hf.src m, hg.src, add, add_comm (W.d A), add_left_inj] at h
    rw [h, hg.tgt, charge_full]

include ex

theorem reg_shortExact : W.Reg B (W.η.arr f).im := by
  have b := W.bundle_shortExact ex (hf.src.symm ▸ a) (hg.tgt.symm ▸ c)
  exact (show W.Bundle B from hf.tgt ▸ b).reg_im hf.tgt

omit hf a in
theorem sat_shortExact :
    W.sat B (W.η.arr f).im = f.im := by
  rw [← W.η.cut_imT, ex.eq, W.η.cut_kerT, c.sat_ker hg]

omit a in
theorem deg_shortExact :
    W.deg B (W.η.arr f).im = W.d A := by
  rw [← charge_sat, sat_shortExact hg ex c, W.d_im hf.src ex.mono]

theorem pre_shortExact :
    ∃ i, (i :ₒ A ⟶ W.pre B (W.η.arr f).im) ∧ i.Iso := by
  have x := reg_shortExact hf hg ex a c
  exact ⟨f.into (W.inc B (W.η.arr f).im), by wt,
    Arr.iso_into ex.mono (W.mono_inc ..) (by wt)
      (by rw [x.im_inc, sat_shortExact hg ex c])⟩

theorem post_shortExact :
    ∃ i, (i :ₒ C ⟶ W.post B (W.η.arr f).im) ∧ i.Iso := by
  have x := reg_shortExact hf hg ex a c
  exact ⟨(W.proj B (W.η.arr f).im).outOf g, by wt,
    Arr.iso_outOf (W.epi_proj ..) ex.epi (by wt)
      (by rw [x.ker_proj, sat_shortExact hg ex c, ex.eq])⟩

end

section
variable {W : Coh} [W.Metric] {A B : W.C.Ob}

theorem Below.callLE (h : W.Below A B) : (W.slope A).CallLE (W.slope B) :=
  h.tailLE.callLE

theorem Below.putLE (h : W.Below A B) : (W.slope B).PutLE (W.slope A) :=
  h.tailLE.putLE (by rw [h.left.slope_mass, h.right.slope_mass, h.r])

end

variable {ι : Type*} {U : Ultrafilter ι} {W : ι → Coh} [∀ i, (W i).Metric]
variable {A B C : ∀ i, (W i).C.Ob} {X : ∀ i, (W i).G.Cut}

namespace Adm

theorem of_iso (a : Adm U W A)
    (h : ∀ᶠ i in U, ∃ f, (f :ₒ A i ⟶ B i) ∧ f.Iso) : Adm U W B where
  bundle := (a.bundle.and h).mono fun _ ⟨b,_,on,m⟩ => b.of_iso on m
  ui := a.ui.congr <| (a.bundle.and h).mono fun i ⟨b,_,on,m⟩ => (W i).slope_iso b on m

theorem of_between (a : Adm U W A) (c : Adm U W C)
    (lo : ∀ᶠ i in U, (W i).Below (A i) (B i))
    (hi : ∀ᶠ i in U, (W i).Below (B i) (C i)) : Adm U W B where
  bundle := lo.mono fun _ h => h.right
  ui := c.ui.of_bounds a.ui ((lo.and hi).mono fun _ h => ⟨h.2.callLE,h.1.putLE⟩)

theorem plus [∀ i, (W i).Strict] (a : Adm U W A) (b : Adm U W B) :
    Adm U W (fun i => A i ⊞ B i) where
  bundle := (a.bundle.and b.bundle).mono fun _ h => h.1.plus h.2
  ui := (a.ui.add b.ui).congr <|
    (a.bundle.and b.bundle).mono fun i h => ((W i).slope_plus h.1 h.2).symm

omit [∀ i, (W i).Metric] in
/-- Family of regular cuts with both pieces admissible. -/
structure Pieces (U : Ultrafilter ι) (W : ι → Coh)
    (A : ∀ i, (W i).C.Ob) (X : ∀ i, (W i).G.Cut) : Prop where
  reg : ∀ᶠ i in U, (W i).Reg (A i) (X i)
  pre : Adm U W (fun i => (W i).pre (A i) (X i))
  post : Adm U W (fun i => (W i).post (A i) (X i))

omit [∀ i, (W i).Metric] in
theorem Pieces.congr {Y} (h : Pieces U W A X) (e : ∀ᶠ i in U, X i = Y i) :
    Pieces U W A Y where
  reg := (h.reg.and e).mono fun _ j => j.2 ▸ j.1
  pre := h.pre.congr (e.mono fun _ hi => congrArg _ hi)
  post := h.post.congr (e.mono fun _ hi => congrArg _ hi)

theorem Pieces.adm (h : Pieces U W A X) : Adm U W A where
  bundle := h.reg.mono fun _ k => k.bundle
  ui := (h.pre.ui.add h.post.ui).of_dom <| h.reg.mono fun _ k =>
    ⟨fun t => by rw [SLaw.call_add]; exact k.call_subadd t,
     fun t => by rw [SLaw.put_add]; exact k.put_subadd t⟩

section
variable {f g : ∀ i, (W i).C.Arr}
  (a : Adm U W A) (c : Adm U W C)
  (hf : ∀ᶠ i in U, f i :ₒ A i ⟶ B i)
  (hg : ∀ᶠ i in U, g i :ₒ B i ⟶ C i)
  (ex : ∀ᶠ i in U, ShortExact (f i) (g i))
include a c hf hg ex

theorem pieces_shortExact : Pieces U W B (fun i => ((W i).η.arr (f i)).im) where
  reg := by
    filter_upwards [hf,hg,ex,a.bundle,c.bundle] using fun _ => reg_shortExact
  pre := a.of_iso (by
    filter_upwards [hf,hg,ex,a.bundle,c.bundle] using fun _ => pre_shortExact)
  post := c.of_iso (by
    filter_upwards [hf,hg,ex,a.bundle,c.bundle] using fun _ => post_shortExact)

theorem of_shortExact : Adm U W B := (a.pieces_shortExact c hf hg ex).adm

end

private theorem graph_short {S : Sheet} [S.Ab] (f : S.Arr) :
    ShortExact (f.src.id.pair f) (f.copair (-f.tgt.id)) := by
  refine ⟨⟨by wt, f.graph_eq_ker⟩, ?_, ?_⟩
  · rwₒ [Arr.Mono, Arr.ker_pair]
    simp
  · rwₒ [Arr.Epi, Arr.im_copair]
    simp [Arr.im_neg, sup_eq_right.mpr f.im_le_full]

theorem pieces_graph [∀ i, (W i).Strict] (a : Adm U W A) (b : Adm U W B)
    {f : ∀ i, (W i).C.Arr} (hf : ∀ᶠ i in U, f i :ₒ A i ⟶ B i) :
    Pieces U W (fun i => A i ⊞ B i) (fun i => ((W i).η.arr (f i)).graph) := by
  refine (a.pieces_shortExact b ?_ ?_ (.of_forall fun i => graph_short (f i))).congr ?_
  · exact hf.mono (fun _ h => by wt)
  · exact hf.mono (fun _ h => by wt)
  · refine .of_forall fun i => ?_
    rw [← (W i).η.cut_imT, ← (W i).η.cut_graphT]
    rfl

end Adm

end OAI.NumberTheory.BSD.RADCOM.Coh
