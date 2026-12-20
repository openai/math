module
public import OAI.NumberTheory.BSD.RADCOM.C04.Raster.MaskFlag
import OAI.NumberTheory.BSD.RADCOM.C04.First.Paint
import OAI.NumberTheory.BSD.RADCOM.C04.First.ThenDig

/-!
# Rasterizing the query tests

Portrait certificates for score cuts. The certificates map through
temporary drops and hatch matrices; comparison of certificates lets
us turn row-space sandwich bounds directly into tape inclusions.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Raster

open Filter First Tape Jet OAI.NumberTheory.ShaFiniteness

variable {T : First} {E : Curve} {g : ℕ}
variable {d : Dim T.M} {w v β : ℝ} {A B : Box} {C : Set T.Color}
variable {p : Page T E (Fin g)}

/-- A cut represented by one common portrait across the colors. -/
structure Stencil (T : First) {d : Dim T.M} {w : ℝ} (B : Box)
    (C : Set T.Color) (x : T.L d w) (P : ℝ → Row d) : Prop where
  portrait : Portrait T.K B.h P
  eq_paint : x = ⨆ c ∈ C, T.paint w B c P

namespace Stencil

variable [Drawing T] {x y : T.L d w} {P Q : ℝ → Row d}

lemma le (hx : Stencil T A C x P) (hy : Stencil T B C y Q)
    (hAB : A ≤ B) (hw : B.mass ≤ w)
    (h : ∀ u ∈ Set.Ioc 0 A.h, ∀ᶠ j in limFilter, P u j ≤ Q u j) :
    x ≤ y := by
  rw [hx.eq_paint, hy.eq_paint]
  exact iSup₂_mono fun c _ =>
    T.paint_mono hAB hw c hx.portrait hy.portrait h

lemma bot (d : Dim T.M) (hw : B.mass ≤ w) (C : Set T.Color) :
    Stencil T B C (⊥ : T.L d w) ⊥ where
  portrait := portrait_bot
  eq_paint := by simp [paint_bot _ _ hw]

lemma drop (hx : Stencil T B C x P)
    {z : T.L d v} (hz : Stencil T B C z P)
    (hv : B.mass ≤ v) (hw : v ≤ w) :
    (T.drop d w v).map x = z := by
  rw [hx.eq_paint, hz.eq_paint]
  simp only [Pull.map_iSup, drop_paint _ hv hw _ hx.portrait]

lemma map_thenDig (hx : Stencil T B C x P)
    {e : Dim T.M} {M : IMat d e} {δ} (hM : M.Small T.K δ)
    {d' : DI} (hd : 0 ≤ d') (hδ : δ + DI.wt d' = w - v)
    (hv : B.mass ≤ v) (hw : v ≤ w) :
    Stencil T B C ((T.mat (M.thenDig d') w v).map x)
      (fun u => (P u).image M) where
  portrait := hx.portrait.image hM
  eq_paint := by
    have hm : (M.thenDig d').Small T.K (w - v) := hδ ▸ hM.thenDig hd
    rw [hx.eq_paint]
    simp only [Pull.map_iSup, map_paint hm hv hw _ hx.portrait]
    exact iSup_congr fun _ => iSup_congr fun _ =>
      T.paint_congr _ _ (fun u _ => (P u).image_thenDig M d')

lemma join (hw : B.mass ≤ w) {ι : Type*} [Finite ι]
    {x : ι → T.L d w} {P : ι → ℝ → Row d}
    (h : ∀ i, Stencil T B C (x i) (P i)) :
    Stencil T B C (⨆ i, x i) (⨆ i, P i) where
  portrait := portrait_iSup fun i => (h i).portrait
  eq_paint := by
    simp_rw [paint_iSup _ hw _ (fun i => (h i).portrait), (h _).eq_paint, iSup_subtype']
    exact iSup_comm

end Stencil

namespace Mask
variable {a : Mask g (E.Point KB)}

lemma mono_rows (a : Mask g (E.Point KB)) (J : AdjRows E) (s) :
    Monotone (a.rows J s) := fun _ _ h =>
  Submodule.span_mono (Set.image_mono (fun _ hj => lt_of_lt_of_le hj h))

/-- Profile of row tests across box ages. -/
abbrev stencil (a : Mask g (E.Point KB)) (p : Page T E (Fin g))
    (f : ℝ → ℝ) (u : ℝ) : Row p.dim :=
  fun j => a.rows E.adapt (p.slot j) (f u)

lemma stencil_pure (hp : p.Geometry)
    (ha : a.All (· ∈ E.rational T.K)) (w B C t) :
    Stencil T B C (a.pure p w B C t) (a.stencil p (fun _ => t)) := by
  have he : a.stencil p (fun _ => t) = p.rows a.label (pureTest (a.coef 1) t) := by
    funext u j
    simp [stencil, rows, Page.rows, mem_pureTest, coef_sum]
  rw [he]
  exact ⟨hp.portrait ha (lower_pureTest (a.coef_nonneg zero_le_one) t) B.h, rfl⟩

lemma stencil_level (hp : p.Geometry)
    (ha : a.All (· ∈ E.rational T.K)) (hb : 0 < β) (w B C t) :
    Stencil T B C (a.level p w B C β t) (a.stencil p (fun u => (t - u) / β)) := by
  have he : a.stencil p (fun u => (t - u) / β) =
      p.rows a.label (levelTest (a.coef β) t) := by
    funext u j
    simp [stencil, rows, Page.rows, mem_levelTest, coef_sum, lt_div_iff₀' hb, lt_sub_iff_add_lt']
  rw [he]
  exact ⟨hp.portrait ha (lower_levelTest (a.coef_nonneg hb.le) t) B.h, rfl⟩

end Mask

namespace Spray
variable {sp : Spray E g} {q : Query g (E.Point KB)}

lemma mono_rows (sp : Spray E g) (J : AdjRows E) (s q) :
    Monotone (sp.rows J s q) := fun _ _ h =>
  iSup₂_mono fun a _ => a.mono_rows J s h

abbrev stencil (sp : Spray E g) (p : Page T E (Fin g))
    (q : Query g (E.Point KB)) (f : ℝ → ℝ) (u : ℝ) : Row p.dim :=
  fun j => sp.rows E.adapt (p.slot j) q (f u)

lemma stencil_eq (sp : Spray E g) (p : Page T E (Fin g)) (q f) :
    sp.stencil p q f = ⨆ a ∈ sp.emit q, a.stencil p f := by
  funext u j
  simp only [stencil, rows, iSup_apply, Mask.stencil]

lemma stencil_plate [Drawing T] (hp : p.Geometry) (hw : B.mass ≤ w)
    (C : Set T.Color) (hs : sp.Safe T q) (hb : 0 < β) {t : ℝ} (ht : 0 ≤ t) :
    Stencil T B C (strictCut (sp.plate p w B C q β) t)
      (sp.stencil p q (fun u => (B.h - t - u) / β)) := by
  rw [strict_plate C hp hw hs hb.le ht, stencil_eq, iSup_subtype', iSup_subtype']
  exact .join hw fun a => Mask.stencil_level hp (hs _ a.property) hb ..

lemma drop_plate [Drawing T] (hp : p.Geometry) (hv : B.mass ≤ v) (hw : v ≤ w)
    (C : Set T.Color) (hs : sp.Safe T q) (hb : 0 < β) {t : ℝ} (ht : 0 ≤ t) :
    (T.drop p.dim w v).map (strictCut (sp.plate p w B C q β) t) =
      strictCut (sp.plate p v B C q β) t :=
  (stencil_plate hp (hv.trans hw) C hs hb ht).drop
    (stencil_plate hp hv C hs hb ht) hv hw

end Spray

namespace Study

variable (s : Study)

/-- Component stencil for the source spray query. -/
abbrev traceRows (i : s.Ω) (q : s.Addr) (f : ℝ → ℝ) :=
  (s.spray (s.k i)).stencil (s.sourceAt i) q f

abbrev IsSafe (i : s.Ω) (q : s.Addr) :=
  (s.spray (s.k i)).Safe (s.tape i) q

abbrev IsNamed (i : s.Ω) (a : s.Patch) :=
  a.All (· ∈ s.E.rational (s.tape i).K)

abbrev panel (i : s.Ω) (w : ℝ) (B : Box)
    (C : Set (s.tape i).Color) (q : s.Addr) (β : ℝ) : (s.sourceAt i).X w :=
  (s.spray (s.k i)).plate (s.sourceAt i) w B C q β

abbrev traceStencil (i : s.Ω) (B : Box) (C : Set (s.tape i).Color)
    (y : (s.sourceAt i).L w) (q : s.Addr) (f : ℝ → ℝ) :=
  Stencil (s.tape i) B C y (s.traceRows i q f)

lemma stencil_panel [GeometryAPI] (hw : B.mass ≤ w)
    {i} (C : Set (s.tape i).Color) {q} (hs : s.IsSafe i q)
    (hb : 0 < β) {t : ℝ} (ht : 0 ≤ t) :
    s.traceStencil i B C (strictCut (s.panel i w B C q β) t)
      q (fun u => (B.h - t - u) / β) :=
  Spray.stencil_plate (s.source_valid _).geo hw C hs hb ht

/-- Count of cloud thicknesses hit, and corresponding projected offset. -/
abbrev bill (w : WI) (k : ℕ) (q : s.Addr) :=
  through (spread k) (badge s.E k) q w

abbrev delay (x : TI) (i : s.Ω) (q : s.Addr) :=
  offset (s.Lk i) (badge s.E (s.k i)) x.1 q

lemma delay_eq (x : TI) (i : s.Ω) (q : s.Addr) :
    s.delay x i q = s.bill x.1 (s.k i) q / (s.Lk i : ℝ)^2 := rfl

end Study

namespace Hatch

variable {s : Study} {x : TI} (h : Hatch s x) {i : s.Ω}

abbrev Tight (i) := (h.M i).Small (s.tape i).K (h.ε i)

abbrev stencil (i : s.Ω) (B : Box) (C : Set (s.tape i).Color)
    (y : (h.page i).L (s.p.w x)) (a : s.Patch) (f : ℝ → ℝ) :=
  Stencil (s.tape i) B C y (a.stencil (h.page i) f)

lemma w_le_wide (i) : s.p.w x ≤ h.wide i :=
  h.width_le.trans (h.le_wide i)

lemma drop_panel [GeometryAPI] (hw : B.mass ≤ s.p.W)
    (C : Set (s.tape i).Color) {q} (hs : s.IsSafe i q)
    (hb : 0 < β) {t : ℝ} (ht : 0 ≤ t) :
    (h.drop i).map (strictCut (s.panel i (h.wide i) B C q β) t) =
      strictCut (s.panel i s.p.W B C q β) t :=
  Spray.drop_plate (s.source_valid _).geo hw (h.le_wide i) C hs hb ht

variable {q : s.Addr} {a : s.Patch} {f f' : ℝ → ℝ} {C : Set (s.tape i).Color}
variable {y : (s.sourceAt i).L (h.wide i)} {z : (h.page i).L (s.p.w x)}

lemma stencil_down (hw : B.mass ≤ s.p.w x) (hm : h.Tight i)
    (hy : s.traceStencil i B C y q f) :
    Stencil (s.tape i) B C ((h.down i).map y)
      (fun u => (s.traceRows i q f u).image (h.M i)) := by
  have hd : h.ε i + DI.wt x.2 = h.wide i - s.p.w x := by
    rw [wide, ← budget_eq (x := x)]
    ring
  exact hy.map_thenDig hm h.digit_nonneg hd hw (h.w_le_wide i)

lemma kill (hw : B.mass ≤ s.p.w x) (hm : h.Tight i) (hq : q.Valid)
    (hy : s.traceStencil i B C y q f)
    (hh : ∀ u ∈ Set.Ioc 0 B.h, f u ≤ s.delay x i q - slack (s.Lk i)) :
    (h.down i).map y = ⊥ := by
  apply le_bot_iff.mp
  apply (h.stencil_down hw hm hy).le (.bot _ hw C) le_rfl hw
  intro u hu
  exact (h.stable i).mono fun _ hs => (hs.kill q hq (f u) (hh u hu)).le

lemma lower (hw : B.mass ≤ s.p.w x) (hAB : A ≤ B)
    (hm : h.Tight i) (hq : q.Valid) (ha : q.Attached h.r a)
    (hy : s.traceStencil i B C y q f) (hz : h.stencil i A C z a f')
    (hh : ∀ u ∈ Set.Ioc 0 A.h, f' u ≤ f u - s.delay x i q - slack (s.Lk i)) :
    z ≤ (h.down i).map y := by
  apply hz.le (h.stencil_down hw hm hy) hAB hw
  intro u hu
  exact (h.stable i).mono fun _ hs =>
    (a.mono_rows _ _ (hh u hu)).trans (hs.lower q hq (f u) a ha)

lemma upper (hw : B.mass ≤ s.p.w x)
    (hm : h.Tight i) (hq : q.Valid) (ha : q.Attached h.r a)
    (hy : s.traceStencil i B C y q f) (hz : h.stencil i B C z a f')
    (hh : ∀ u ∈ Set.Ioc 0 B.h, f u - s.delay x i q + slack (s.Lk i) ≤ f' u) :
    (h.down i).map y ≤ z := by
  apply (h.stencil_down hw hm hy).le hz le_rfl hw
  intro u hu
  exact (h.stable i).mono fun _ hs =>
    (hs.upper q hq (f u) a ha).trans (a.mono_rows _ _ (hh u hu))

end Hatch
end OAI.NumberTheory.BSD.RADCOM.C04.Raster
