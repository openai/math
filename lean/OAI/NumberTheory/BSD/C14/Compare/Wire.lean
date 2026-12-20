module

public import OAI.NumberTheory.BSD.C14.DCut
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import OAI.NumberTheory.RankCircuits.Cash

@[expose] public section

noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.BSD.C14

structure Wire (C : Stage) where
  tape : ℝ → C.Obj
  rho : ℝ
  pref (w d : ℝ) (h : d ≤ w) : tape d ⟶ₒ tape w
  suf (w d : ℝ) (h : d ≤ w) : tape d ⟶ₒ tape w

namespace Wire

variable {C : Stage} (W : Wire C)

structure OK : Prop where
  rho_nn : 0 ≤ W.rho
  vol (w : ℝ) : (W.tape w).vol = (max w 0) * W.rho
  pref_self (w : ℝ) : W.pref w w le_rfl = (W.tape w).id
  suf_self (w : ℝ) : W.suf w w le_rfl = (W.tape w).id
  pref_comp {w v d} (h₁ : v ≤ w) (h₂ : d ≤ v) :
    (W.pref w v h₁).comp (W.pref v d h₂) = W.pref w d (h₂.trans h₁)
  suf_comp {w v d} (h₁ : v ≤ w) (h₂ : d ≤ v) :
    (W.suf w v h₁).comp (W.suf v d h₂) = W.suf w d (h₂.trans h₁)
  comm {w a b d} (ha : a ≤ w) (hb : b ≤ w)
      (h₁ : d ≤ a) (h₂ : d ≤ b) (he : a + b = w + d) :
    (W.pref w a ha).comp (W.suf a d h₁) =
      (W.suf w b hb).comp (W.pref b d h₂)
  joint {w a b} (ha : a ≤ w) (hb : b ≤ w) (he : a + b = w) :
    (W.pref w a ha).dker ⊓ (W.suf w b hb).dker = ⊥

abbrev Fam := (w : ℝ) → (W.tape w).DCut

structure IsSong (H : W.Fam) : Prop where
  pref {w d} (h : d ≤ w) : (W.pref w d h).dmap (H w) = H d
  suf {w d} (h : d ≤ w) : (W.suf w d h).dmap (H w) ≤ H d

structure Antenna where
  obj : C.Obj
  m : ℝ
  eval (w : ℝ) : W.tape w ⟶ₒ obj

variable {W}

structure Antenna.OK (A : W.Antenna) : Prop where
  m_nn : 0 ≤ A.m
  vol : A.obj.vol = A.m * W.rho
  pref {w d} (h : d ≤ w) : (A.eval w).comp (W.pref w d h) = A.eval d
  suf {w d} (h : d ≤ w) :
    (W.suf w d h).dmap (A.eval w).drange ≤ (A.eval d).drange
  full : (A.eval A.m).drange = ⊤

def Antenna.plus (A : W.Antenna) (H : W.Fam) : W.Fam :=
  fun w => H w ⊔ (A.eval w).drange

variable (W)

/-- Last `d` of first `e`. -/
def clip (w e d : ℝ) (h : e ≤ w) (k : d ≤ e) : W.tape d ⟶ₒ W.tape w :=
  (W.pref w e h).comp (W.suf e d k)

/-! ## Schedule interface -/

/-- Test time index = width (minus antenna mass, in the plus case).
    Test the substring of width `width` ending at `e`. -/
structure Test (m N w : ℝ) where
  time : ℝ
  plus : Bool
  width : ℝ
  e : ℝ
  time_nn : 0 ≤ time
  time_le : time ≤ N
  width_eq : width = if plus then time + m else time
  width_le : width ≤ e
  e_le : e ≤ w

def Test.map {m N w : ℝ} (i : Test m N w) : W.tape i.width ⟶ₒ W.tape w :=
  W.clip w i.e i.width i.e_le i.width_le

variable {W}

def Test.target (H : W.Fam) (A : W.Antenna) {N w : ℝ} (i : Test A.m N w) :
    (W.tape i.width).DCut :=
  if i.plus then A.plus H i.width else H i.width

def Test.cond (H : W.Fam) (A : W.Antenna) {N w : ℝ} (i : Test A.m N w) :
    (W.tape w).DCut :=
  (i.map W).dcomap (i.target H A)

/-- Joint survivors through time `t`, including tests at `t`. -/
def survivor (H : W.Fam) (A : W.Antenna) {N w : ℝ} (S : Finset (Test A.m N w))
    (t : ℝ) : (W.tape w).DCut :=
  (S.filter fun i => i.time ≤ t).inf (fun i => i.cond H A)

/-- Schedule lower bound at cutoff `N`. -/
def Sched (H : W.Fam) (A : W.Antenna) (N f : ℝ) : Prop :=
  ∀ (w : ℝ), N + A.m < w → ∀ S : Finset (Test A.m N w),
    w * f ≤ ∫ t in (0:ℝ)..N, len (survivor H A S t)

/-- The sharp scenario. -/
structure Sharp (H : W.Fam) (A : W.Antenna) (f : ℝ) : Prop where
  ok : W.OK
  antenna : A.OK
  song : W.IsSong H
  sched (t : ℝ) : ∃ N ≥ t, Sched H A N f
  bound (w : ℝ) : len (H w) ≤ f

/-! ## Zero width and length consequences -/

variable {w v d : ℝ} {H : W.Fam} {A : W.Antenna}

namespace OK

variable (ok : W.OK)
include ok

lemma vol_of_nonneg (hw : 0 ≤ w) : (W.tape w).vol = w * W.rho := by
  rw [ok.vol, max_eq_left hw]

lemma len_le (hw : 0 ≤ w) (U : (W.tape w).DCut) :
    len U ≤ w * W.rho := (DCut.len_le_vol U).trans_eq (ok.vol_of_nonneg hw)

lemma len_zero (hw : w ≤ 0) (U : (W.tape w).DCut) : len U = 0 := by
  apply le_antisymm _ (DCut.len_nonneg _)
  apply (DCut.len_le_vol _).trans
  rw [ok.vol, max_eq_right hw, zero_mul]

lemma top_of_nonpos [C.Strict] (hw : w ≤ 0) (U : (W.tape w).DCut) :
    U = ⊤ :=
  eq_of_len_eq le_top (by rw [ok.len_zero hw, ok.len_zero hw])

end OK

/-! ## Tail freedom -/

/-- Freedom on the last `d` of `U` if `0 ≤ d ≤ w`, bottom otherwise. -/
def tail (W : Wire C) (d : ℝ) {w : ℝ} (U : (W.tape w).DCut) :
    (W.tape d).DCut :=
  if h : 0 ≤ d ∧ d ≤ w then
    (W.suf w d h.2).dmap (U ⊓ (W.pref w (w-d) (sub_le_self w h.1)).dker)
  else ⊥

lemma tail_def (W : Wire C) {w d} (hd : 0 ≤ d) (h : d ≤ w)
    (U : (W.tape w).DCut) :
    W.tail d U =
      (W.suf w d h).dmap (U ⊓ (W.pref w (w-d) (sub_le_self w hd)).dker) :=
  dite_eq_left ⟨hd,h⟩

lemma tail_eq (W : Wire C) {w a d} (ha : a ≤ w) (hd : d ≤ w)
    (he : a + d = w) (U : (W.tape w).DCut) :
    W.tail d U =
      (W.suf w d hd).dmap (U ⊓ (W.pref w a ha).dker) := by
  obtain rfl : a = w - d := by cash
  exact W.tail_def (by cash) hd _

@[gcongr] lemma tail_mono (W : Wire C) (d : ℝ) {w : ℝ} {U V : (W.tape w).DCut}
    (h : U ≤ V) : W.tail d U ≤ W.tail d V := by
  unfold tail
  split
  · exact Hom.dmap_mono _ (inf_le_inf_right _ h)
  · exact le_rfl

namespace OK

variable (ok : W.OK)
include ok

lemma len_tail {a : ℝ} (ha : a ≤ w) (hd : d ≤ w) (he : a + d = w)
    (U : (W.tape w).DCut) :
    len (W.tail d U) = len U - len ((W.pref w a ha).dmap U) := by
  rw [W.tail_eq ha hd he, Hom.len_dmap, Hom.len_dmap,
    gap_eq, gap_eq, inf_assoc, ok.joint ha hd he, inf_bot_eq, DCut.len_bot]
  ring

lemma le_of_tail {a : ℝ} (ha : a ≤ w) (hd : d ≤ w) (he : a + d = w)
    {U V : (W.tape w).DCut}
    (hp : (W.pref w a ha).dmap U ≤ (W.pref w a ha).dmap (U ⊓ V))
    (ht : W.tail d U ≤ W.tail d V) :
    U ≤ V := by
  rw [W.tail_eq ha hd he, W.tail_eq ha hd he, Hom.dmap_le] at ht
  rw [Hom.dmap_le] at hp
  rw [DCut.le_def]
  intro x hx
  obtain ⟨y,hy,hyp⟩ := Hom.mem_dmap.mp (hp hx)
  obtain ⟨hyU,hyV⟩ := DCut.mem_inf.mp hy
  have hxy : x-y ∈ (W.pref w a ha).dker := by
    rw [Hom.mem_dker, map_sub, hyp, sub_self]
  obtain ⟨z,hz,hzs⟩ := Hom.mem_dmap.mp (ht (DCut.mem_inf.mpr ⟨DCut.sub_mem _ hx hyU, hxy⟩))
  obtain ⟨hzV,hzp⟩ := DCut.mem_inf.mp hz
  have h : z = x-y := by
    rw [← sub_eq_zero, ← DCut.mem_bot, ← ok.joint ha hd he]
    exact DCut.mem_inf.mpr ⟨DCut.sub_mem _ hzp hxy, by rw [Hom.mem_dker, map_sub, hzs, sub_self]⟩
  rw [h] at hzV
  simpa using DCut.add_mem _ hzV hyV

lemma tail_le_suf (hd : 0 ≤ d) (hdv : d ≤ v) (hvw : v ≤ w)
    (U : (W.tape w).DCut) :
    W.tail d U ≤ W.tail d ((W.suf w v hvw).dmap U) := by
  rw [W.tail_def hd hdv, W.tail_def hd (hdv.trans hvw), Hom.dmap_le]
  intro x hx
  obtain ⟨hxU,hxp⟩ := DCut.mem_inf.mp hx
  refine Hom.mem_dmap.mpr ⟨(W.suf w v hvw).dapply x,
    DCut.mem_inf.mpr ⟨Hom.dmap_mem _ hxU, ?_⟩,
    by rw [← Hom.comp_dapply, ok.suf_comp]⟩
  rw [Hom.mem_dker, ← Hom.comp_dapply, ← ok.comm (sub_le_self w hd) hvw
      (show v-d ≤ w-d by cash) (sub_le_self v hd) (by cash),
    Hom.comp_dapply, Hom.mem_dker.mp hxp, map_zero]

lemma len_pref_ge (hv : 0 ≤ v) (hvw : v ≤ w)
    (U : (W.tape w).DCut) :
    len U - (w-v) * W.rho ≤ len ((W.pref w v hvw).dmap U) := by
  have h := ok.len_le (sub_nonneg.mpr hvw) (W.tail (w-v) U)
  rw [ok.len_tail hvw (sub_le_self w hv) (by cash)] at h
  cash

lemma pref_drange [C.Strict] (h : d ≤ w) :
    (W.pref w d h).drange = ⊤ := by
  rcases le_total d 0 with hd|hd
  · exact ok.top_of_nonpos hd _
  apply eq_of_len le_top
  rw [DCut.len_top, ok.vol_of_nonneg hd]
  have h' := ok.len_pref_ge hd h ⊤
  rw [DCut.len_top, ok.vol_of_nonneg (hd.trans h), Hom.dmap_top] at h'
  cash

lemma tail_top [C.Strict] (hd : 0 ≤ d) (h : d ≤ w) :
    W.tail d (⊤ : (W.tape w).DCut) = ⊤ := by
  apply eq_of_len_eq le_top
  rw [ok.len_tail (sub_le_self w hd) h (sub_add_cancel ..),
    Hom.dmap_top, ok.pref_drange, DCut.len_top, DCut.len_top, DCut.len_top,
    ok.vol_of_nonneg (hd.trans h), ok.vol_of_nonneg (sub_nonneg.mpr h),
    ok.vol_of_nonneg hd]
  ring

lemma suf_drange [C.Strict] (h : d ≤ w) :
    (W.suf w d h).drange = ⊤ := by
  rcases le_total d 0 with hd|hd
  · exact ok.top_of_nonpos hd _
  refine top_unique ?_
  rw [← ok.tail_top hd h, W.tail_def hd h]
  exact Hom.dmap_le_drange ..

end OK

namespace Antenna.OK

lemma pref_drange (hA : A.OK) (h : d ≤ w) :
    (W.pref w d h).dmap (A.eval w).drange = (A.eval d).drange := by
  rw [← Hom.dmap_top, ← Hom.comp_dmap, hA.pref, Hom.dmap_top]

lemma song (hA : A.OK) : W.IsSong fun w => (A.eval w).drange :=
  ⟨fun h => hA.pref_drange h, fun h => hA.suf h⟩

end Antenna.OK

namespace IsSong

lemma sup {K : W.Fam} (hH : W.IsSong H) (hK : W.IsSong K) :
    W.IsSong fun w => H w ⊔ K w :=
  ⟨fun h => by rw [Hom.dmap_sup, hH.pref, hK.pref],
    fun h => by rw [Hom.dmap_sup]; exact sup_le_sup (hH.suf h) (hK.suf h)⟩

lemma plus (hH : W.IsSong H) (hA : A.OK) : W.IsSong (A.plus H) :=
  hH.sup hA.song

lemma monotone_len (hH : W.IsSong H) : Monotone fun w => len (H w) :=
  fun {d w} h => by dsimp; rw [← hH.pref h]; exact Hom.len_dmap_le ..

lemma clip (hH : W.IsSong H) (h : v ≤ w) (g : d ≤ v) :
    (W.clip w v d h g).dmap (H w) ≤ H d := by
  rw [Wire.clip, Hom.comp_dmap, hH.pref]; exact hH.suf g

variable (hH : W.IsSong H) (ok : W.OK)
include hH ok

lemma len_tail {a : ℝ} (ha : a ≤ w) (hd : d ≤ w) (he : a + d = w) :
    len (W.tail d (H w)) = len (H w) - len (H a) := by
  rw [ok.len_tail ha hd he, hH.pref]

lemma tail_anti (hd : 0 ≤ d) (hdv : d ≤ v) (hvw : v ≤ w) :
    W.tail d (H w) ≤ W.tail d (H v) :=
  (ok.tail_le_suf hd hdv hvw _).trans (W.tail_mono _ (hH.suf hvw))

lemma midpoint {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (he : b + b = a + c) :
    len (H a) + len (H c) ≤ 2 * len (H b) := by
  have hbc : b ≤ c := by cash
  have h := HeckeWeil.AR.len_mono (hH.tail_anti ok (sub_nonneg.mpr hab) (sub_le_self _ ha) hbc)
  rw [hH.len_tail ok hbc (by cash) (by cash), hH.len_tail ok hab (by cash) (by cash)] at h
  cash

lemma ratio (hv : 0 ≤ v) (hvw : v ≤ w) :
    v * len (H w) ≤ w * len (H v) := by
  have hw := hv.trans hvw
  let e := fun x => x * len (H w) - w * len (H x)
  let E := sSup (e '' Set.Icc 0 w)
  have bd : BddAbove (e '' Set.Icc 0 w) := by
    refine ⟨w * len (H w), ?_⟩
    rintro _ ⟨x, ⟨hx,hxw⟩, rfl⟩
    change x * len (H w) - w * len (H x) ≤ _
    cash only [hw, hxw, DCut.len_nonneg (H x), DCut.len_nonneg (H w)]
  have leE (x : ℝ) (hx : 0 ≤ x) (h : x ≤ w) :
      x * len (H w) - w * len (H x) ≤ E :=
    le_csSup bd ⟨x, ⟨hx,h⟩, rfl⟩
  have hh : E ≤ E / 2 := by
    refine csSup_le ((Set.nonempty_Icc.mpr hw).image e) ?_
    rintro _ ⟨x, ⟨hx,hxw⟩, rfl⟩
    change x * len (H w) - w * len (H x) ≤ _
    rcases le_total (x+x) w with h|h
    · have hp := mul_le_mul_of_nonneg_left
        (hH.midpoint ok (a:=0) (b:=x) (c:=x+x) le_rfl hx (by ring)) hw
      cash only [hp, leE (x+x) (by cash) h, hw, DCut.len_nonneg (H 0)]
    · have hp := mul_le_mul_of_nonneg_left
        (hH.midpoint ok (a:=x+x-w) (b:=x) (c:=w) (by cash) (by cash) (by ring)) hw
      cash only [hp, leE (x+x-w) (by cash) (by cash)]
  cash only [hh, leE v hv hvw]

end IsSong

end Wire
end OAI.NumberTheory.BSD.C14
