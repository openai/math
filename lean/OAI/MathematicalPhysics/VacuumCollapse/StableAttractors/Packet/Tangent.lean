module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Tester
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Action
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds

/-!
# Variation in tester construction

Variation of the tester symbol in an infinitesimal convention change,
through all orders. Used in `Back`.

* `Reads`: maps sending arcs to plots respect linear relations on tangent
  vectors, with estimates. Use tiny-scale midpoints!
* Convention change direction as curve in geometry (`Scope.vary`).
* Thus even though using limits etc. in constructing symbols,
  can differentiate and preserve rig estimates (`Pen.tangent_law`).
* `Pen.delta_deriv` for using classical derivatives where available
  — in particular for principal terms.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet

set_option autoImplicit false
open scoped Accelerate FastAdditive FastComplex

@[expose] public section
noncomputable section

open scoped Dominance Price

open ER PS Pad
open scoped Matrix Matrix.Norms.Elementwise

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {m d b w : ℝ} {S : Scope} {P : Patch S}

/-! ## A three-arc comparison via midpoints -/

namespace Pad
variable {K : Scale} {X ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [Axes X ι] [Fintype ι] {R : Pad K X ι}
  {f : ℋ (X → E)}

lemma OK.close (h : ∀ a, m < a → R.OK a f) : R.OK m f := by
  refine ok_of_bd (fun x hx => (h (m + 1) (by price) x hx).uc) ?_
  intro x hx w
  apply Scale.Bd.close
  intro c hc
  exact ((h (c - (w.map R.cap).sum) (by price)).bd hx w).mono (by price)

lemma OK.scale {c : ℋ ℝ} (hf : R.OK m f) (hc : K.Bd d c) :
    R.OK (d + m) (c • f) := (OK.const hc).smul hf

lemma OK.cscale (hf : R.OK m f) (c : ℝ) : R.OK m (c • f) := by
  simpa using hf.scale (K.const_bd c)

variable {A B C : ℋ (ℝ → X → E)}
  {v x y z : ℋ ℝ} {r : ℝ}

lemma Line.mid (h : R.Line m A) (hv : K.Bd d v) (hd : d ≤ 0) :
    R.OK (m + 2 * d) ((1 / 2 : ℝ) • (A 0 + A v) - A (v / 2)) := by
  have h' : K.Bd d (v / 2) := by dominance
  apply (((h.linear hv hd).cscale (1 / 2)).sub (h.linear h' hd)).congr
  intro _ _; evt []; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; module

lemma OK.scale_pow_iff :
    R.OK (r + m) ((K.val ^ r) • f) ↔ R.OK m f := by
  refine ⟨fun h => ?_, fun h => h.scale (by dominance)⟩
  have e : ∀ [Cur], K.val ^ (-r) * K.val ^ r = 1 := by
    intro; rw [← Real.rpow_add K.pos, neg_add_cancel, Real.rpow_zero]
  simpa only [smul_smul, e,
    one_smul, neg_add_cancel_left] using h.scale (K.pow_mag (-r)).1

lemma ok_shift {g : ℋ (X → E)} (h : R.OK m (g - f)) : R.OK m f ↔ R.OK m g :=
  ⟨fun hf => by simpa only [Pi.sub_apply, sub_add_cancel] using h.add hf,
   fun hg => by simpa only [Pi.sub_apply, sub_sub_cancel] using hg.sub h⟩

/-- Convert a test on three tangent vectors into a midpoint test
(at a sufficiently small finite scale). -/
lemma mid_iff
    (hx : K.Bd b x) (hy : K.Bd b y) (hz : K.Bd b z)
    (hr : b + r ≤ 0) (hs : 2 * (b + r) ≤ r + d)
    (ha : R.Line m A) (hb : R.Line m B) (hc : R.Line m C)
    (hab : ∀ [Cur], A 0 = C 0) (hbc : ∀ [Cur], B 0 = C 0) :
    R.OK (m + d) (x • K.pcoeff .arc A 1 + y • K.pcoeff .arc B 1 - z • K.pcoeff .arc C 1) ↔
      R.OK (m + (r + d))
        ((1 / 2 : ℝ) • (A (2 * x * K.val ^ r) + B (2 * y * K.val ^ r)) - C (z * K.val ^ r)) := by
  rw [← OK.scale_pow_iff (r := r), add_left_comm r m]
  apply ok_shift

  have hx' : K.Bd (b + r) (2 * x * K.val ^ r) := by dominance
  have hy' : K.Bd (b + r) (2 * y * K.val ^ r) := by dominance
  have hz' : K.Bd (b + r) (z * K.val ^ r) := by dominance
  have h := (((ha.linear hx' hr).add (hb.linear hy' hr)).cscale (1 / 2)).sub (hc.linear hz' hr)
  apply (h.mono (by price)).congr
  intro _ _; evt []
  simp only [hab, hbc, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
  module

end Pad

/-! ## Small geometry variations -/

abbrev PanelDir := X 4 → Glass.Film

def Glass.vary (G : Glass) (v : PanelDir) : Glass := ofFilm (G.film + v)

@[simp] lemma Glass.vary_film (G : Glass) (v : PanelDir) :
    (G.vary v).film = G.film + v := rfl
@[simp] lemma Glass.vary_zero (G : Glass) : G.vary 0 = G := by unfold vary; rw [add_zero]; rfl

namespace Patch

variable {g : ℋ (ℝ → Glass)} {v : ℋ (ℝ → PanelDir)}

lemma Arc.film (hg : P.Arc g) : P.mat.Line 0 (fun t => (g t).film) :=
  ⟨fun t ht => (hg.fits t ht).field, hg.plot⟩

lemma Arc.vary (hg : P.Arc g) (hv : P.mat.Line d v) (hd : d < 0)
    (htime : ∀ t : ℋ ℝ, S.K.Bd 0 t → ∀ x : ℋ (X 4), P.near x →
      Ev ((v t x).1.2.1 0 = 0)) :
    P.Arc (fun t => (g t).vary (v t)) := by
  have l := hg.film.add (hv.mono hd.le)
  have hp (t : ℋ ℝ) (ht : S.K.Bd 0 t) :
      S.K.Bd d (((g t).vary (v t)).optic P.z.1 - (g t).optic P.z.1) := by
    change S.K.Bd d (((g t).optic P.z.1 + (v t P.z.1).1) - _)
    simpa using ((hv.ok t ht).cost P.z.1 P.near_self).fst
  refine ⟨fun t ht => ⟨?_, l.ok t ht, fun x hx => ?_⟩, l.plot, ?_⟩
  · obtain ⟨s, hc, hs⟩ := (hg.fits t ht).valid
    refine ⟨s, hc.perturb_bd (K := S.K) ?_ hd, hs⟩
    simp only [Glass.view, Prod.mk_sub_mk, sub_self]
    exact (hp t ht).prodMk .zero
  · evt [(hg.fits t ht).time x hx, htime t ht x hx] with hg hv
    change (g t).j x 0 + (v t x).1.2.1 0 = _
    rw [hg, hv, add_zero]
  · obtain ⟨a, ha, h⟩ := hg.close
    refine ⟨min a (-d), by price, fun t ht => ?_⟩
    have h₁ := (h t ht).mono (show _ ≤ -min a (-d) by price)
    have h₂ := ((hp t ht).sub (hp 0 .zero)).mono (show _ ≤ -min a (-d) by price)
    apply (h₁.add h₂).congr
    evt []; abel

lemma Fits.segment {G : ℋ Glass} (hg : P.Fits G) {v : ℋ PanelDir}
    (hv : P.mat.OK d v) (hd : d < 0)
    (htime : ∀ x : ℋ (X 4), P.near x → Ev ((v x).1.2.1 0 = 0)) :
    P.Arc (fun t => G.vary (t • v)) := by
  refine hg.arc.vary (Line.param.smul hv.line) (by price) ?_
  intro t _ x hx; evt [htime x hx] with h
  change t • (v x).1.2.1 0 = _
  rw [h, smul_zero]

end Patch

/-- Map of geometries sending arcs to symbols. -/
def Reads (P : Patch S) (m : ℝ) (Y : ℋ (Glass → Z4 → E)) : Prop :=
  ∀ ⦃g : ℋ (ℝ → Glass)⦄, P.Arc g → P.pad.Line m (fun t => Y (g t))

def Glass.half (A B : Glass) : Glass :=
  ofFilm ((1 / 2 : ℝ) • (A.film + B.film))

namespace Reads

variable {Y : ℋ (Glass → Z4 → E)} (h : Reads P m Y)
include h

-- Take any d < r ≤ 0; magnify the chord by -r to get a geometry arc,
-- thus Taylor estimates to powers r and 2r. Close to d and 2d.

lemma chord {A B : ℋ Glass} (ha : P.Fits A) (hb : P.Fits B)
    (hf : P.mat.OK d (B.film - A.film)) (hd : d < 0) :
    P.Fits (A.half B) ∧ P.pad.OK (m + d) (Y B - Y A) ∧
    P.pad.OK (m + 2 * d) ((1 / 2 : ℝ) • (Y A + Y B) - Y (A.half B)) := by
  suffices hh : ∀ r, d < r → r ≤ 0 →
      P.Fits (A.half B) ∧ P.pad.OK (m + r) (Y B - Y A) ∧
      P.pad.OK (m + 2 * r) ((1 / 2 : ℝ) • (Y A + Y B) - Y (A.half B)) by
    refine ⟨(hh 0 hd le_rfl).1, .close fun a h' => ?_, .close fun a h' => ?_⟩
    · exact (hh (min 0 (a - m)) (by price) (by price)).2.1.mono (by price)
    · exact (hh (min 0 ((a - m) / 2)) (by price) (by price)).2.2.mono (by price)
  intro r hr hr'
  let v : ℋ PanelDir := S.K.val ^ (-r) • (B.film - A.film)
  have harc : P.Arc (fun t => A.vary (t • v)) := by
    refine ha.segment (hf.scale (S.K.pow_mag (-r)).1) (by price) ?_
    intro x hx; evt [ha.time x hx, hb.time x hx] with ha hb
    change S.K.val ^ (-r) • (B.j x 0 - A.j x 0) = _
    rw [ha, hb, sub_self, smul_zero]
  let u : ℋ ℝ := S.K.val ^ r
  have hu : S.K.Bd r u := by unfold u; dominance

  have e : ∀ [Cur], u • v = B.film - A.film := by
    intro; unfold u v
    rw [smul_smul, ← Real.rpow_add S.K.pos, add_neg_cancel, Real.rpow_zero, one_smul]
  have e₁ : ∀ [Cur], A.vary (u • v) = B := by
    intro; rw [e, Glass.vary, add_sub_cancel]; rfl
  have e₂ : ∀ [Cur], A.vary ((u / 2) • v) = A.half B := by
    intro; unfold Glass.vary Glass.half
    rw [show u / 2 = 1 / 2 * u by ring, mul_smul, e]
    congr 1; module
  have hm := harc.fits (u / 2) (by dominance)
  have h₁ := (h harc).lip_zero hu hr'
  have h₂ := (h harc).mid hu hr'
  simp only [zero_smul, Glass.vary_zero, e₁, e₂] at hm h₁ h₂
  exact ⟨hm, h₁, h₂⟩

lemma mid {A B C : ℋ Glass} (ha : P.Fits A) (hb : P.Fits B) (hc : P.Fits C)
    (hf : P.mat.OK b (B.film - A.film))
    (hg : P.mat.OK d ((1 / 2 : ℝ) • (A.film + B.film) - C.film))
    (hs : 2 * b ≤ d) (hd : d < 0) :
    P.pad.OK (m + d) ((1 / 2 : ℝ) • (Y A + Y B) - Y C) := by
  obtain ⟨hm, -, h₁⟩ := h.chord ha hb hf (by price)
  have h₂ := (h.chord hc hm hg hd).2.1
  simpa only [Pi.sub_apply, sub_add_sub_cancel] using! (h₁.mono (by price)).add h₂

/-- A differential estimate. Three curves suffices for both additivity
and Lipschitz comparisons of first jets. -/
lemma compare₃ {A B C : ℋ (ℝ → Glass)}
    (ha : P.Arc A) (hb : P.Arc B) (hc : P.Arc C)
    (h₁ : ∀ [Cur], A 0 = C 0) (h₂ : ∀ [Cur], B 0 = C 0)
    {x y z : ℋ ℝ} (hx : S.K.Modt x) (hy : S.K.Modt y) (hz : S.K.Modt z)
    (hf : P.mat.OK d
      (x • S.K.pcoeff .arc (fun t => (A t).film) 1 +
       y • S.K.pcoeff .arc (fun t => (B t).film) 1 -
       z • S.K.pcoeff .arc (fun t => (C t).film) 1)) :
    P.pad.OK (m + d)
      (x • S.K.pcoeff .arc (fun t => Y (A t)) 1 +
       y • S.K.pcoeff .arc (fun t => Y (B t)) 1 -
       z • S.K.pcoeff .arc (fun t => Y (C t)) 1) := by
  obtain ⟨b, hx, hy, hz⟩ : ∃ b, S.K.Bd b x ∧ S.K.Bd b y ∧ S.K.Bd b z := by
    obtain ⟨u, hu⟩ := hx; obtain ⟨v, hv⟩ := hy; obtain ⟨w, hw⟩ := hz
    exact ⟨max u (max v w), hu.mono (by price), hv.mono (by price), hw.mono (by price)⟩
  obtain ⟨r, hs, hd⟩ : ∃ r, 2 * (b + r) ≤ r + d ∧ r + d < 0 :=
    ⟨min (d - 2 * b) (-d - 1), by price, by price⟩

  have hr : b + r ≤ 0 := by price
  rw [mid_iff hx hy hz hr hs (h ha) (h hb) (h hc) (by intro; rw [h₁]) (by intro; rw [h₂])]
  have hx' : S.K.Bd (b + r) (2 * x * S.K.val ^ r) := by dominance
  have hy' : S.K.Bd (b + r) (2 * y * S.K.val ^ r) := by dominance
  refine h.mid (ha.fits _ (hx'.mono hr)) (hb.fits _ (hy'.mono hr))
    (hc.fits _ (by dominance)) ?_ ?_ hs hd
  · have ht := (hb.film.lip_zero hy' hr).sub (ha.film.lip_zero hx' hr)
    simpa only [h₁, h₂, zero_add, sub_sub_sub_cancel_right] using! ht
  · have ht := mid_iff hx hy hz hr hs ha.film hb.film hc.film
      (by intro; rw [h₁]) (by intro; rw [h₂])
    simp only [zero_add] at ht
    exact ht.mp hf

lemma compare {A B : ℋ (ℝ → Glass)}
    (ha : P.Arc A) (hb : P.Arc B) (h₁ : ∀ [Cur], A 0 = B 0)
    {x y : ℋ ℝ} (hx : S.K.Modt x) (hy : S.K.Modt y)
    (hf : P.mat.OK d
      (x • S.K.pcoeff .arc (fun t => (A t).film) 1 -
       y • S.K.pcoeff .arc (fun t => (B t).film) 1)) :
    P.pad.OK (m + d)
      (x • S.K.pcoeff .arc (fun t => Y (A t)) 1 -
       y • S.K.pcoeff .arc (fun t => Y (B t)) 1) := by
  simpa using h.compare₃ (d := d) ha ha hb h₁ h₁ hx
    (by dominance : S.K.Modt (0 : ℋ ℝ)) hy (by simpa)

lemma tangent {A : ℋ (ℝ → Glass)}
    (ha : P.Arc A) {x : ℋ ℝ} (hx : S.K.Modt x)
    (hf : P.mat.OK d (x • S.K.pcoeff .arc (fun t => (A t).film) 1)) :
    P.pad.OK (m + d) (x • S.K.pcoeff .arc (fun t => Y (A t)) 1) := by
  simpa using h.compare (d := d) ha ha (by intro; rfl) hx
    (by dominance : S.K.Modt (0 : ℋ ℝ)) (by simpa)

end Reads

/-! ## Change-induced geometric variation -/

def Change.dl (W : Change) (x : X 4) : X 4 :=
  (1 / 2 : ℝ) • grad4 W.l x

/-- Direction to vary detector when pulling back: metric variation −act,
scale-form variation `dl/2`, other fields fixed. -/
def Glass.changeDir (G : Glass) (W : Change) : PanelDir :=
  fun x => ((-G.act W G.g x, 0), zAuxL (W.dl x), 0)

namespace Rig

variable {R : Rig P} {u : ℋ (ℝ → X 4 → E)} {g : ℋ (ℝ → Glass)} {W : ℋ (ℝ → Change)}

lemma Field.mulVec {ι κ : Type} [Fintype ι] [Fintype κ]
    {u : ℋ (ℝ → X 4 → Matrix ι κ ℝ)} {v : ℋ (ℝ → X 4 → Col κ)}
    (hu : R.Field m u) (hv : R.Field d v) :
    R.Field (m + d) (fun t x => u t x *ᵥ v t x) :=
  Field.pi fun i => Field.sum Finset.univ fun j =>
    ((Field.eval (u := fun t x => Matrix.of.symm (u t x)) hu i).eval j).smul (hv.eval j)

lemma Field.grad (hu : R.Field m u) : R.Field (m + P.d) (fun t => grad4 (u t)) :=
  Field.pi hu.pd

lemma Geo.z (hg : R.Geo g) : R.Field 0 (fun t => (g t).z) := hg.film.clm Glass.zL

lemma Geo.actionScale (hg : R.Geo g) (hw : R.Field m W) :
    R.Field m (fun t => (g t).actionScale (W t)) := by
  refine Field.add (Field.sum Finset.univ fun i => ?_) hw.snd
  exact ((hw.fst.eval i).smul ((hg.z.eval i).cscale 2)).mono (by price)

lemma Geo.action0 (hg : R.Geo g) (hw : R.Field m W) :
    R.Field (m + P.d) (fun t => (g t).action0 (W t)) := by
  change R.Field _ (fun t x => (g t).action0 (W t) x)
  simp only [Glass.action0_eq]
  exact (((hg.actionScale hw).mono (by price [P.nonneg])).prod hw.fst.grad).clm _

lemma Geo.act (hg : R.Geo g) (hw : R.Field m W)
    {u : ℋ (ℝ → TenF)} (hu : R.Field d u) :
    R.Field (m + d + P.d) (fun t => (g t).act (W t) (u t)) := by
  change R.Field _ (fun t x => (g t).act (W t) (u t) x)
  simp only [Glass.act_eq]
  exact (((hg.action0 hw).mulVec hu).mono (by price)).add (Field.sum Finset.univ fun i =>
    ((hw.fst.eval i).smul (hu.pd i)).mono (by price))

lemma Geo.changeDir (hg : R.Geo g) (hw : R.Field m W) :
    R.Field (m + P.d) (fun t => (g t).changeDir (W t)) :=
  (((hg.act hw hg.metric).mono (by price)).neg.prod .zero).prod
    (((hw.snd.grad.cscale (1 / 2)).clm Glass.zAuxL).prod .zero)

end Rig

/-- Change in this patch, within an upper size limit (ample in applications). -/
structure Drift (P : Patch S) (m : ℝ) where
  val : ℋ Change
  field : P.mat.OK m val
  small : m < S.maxChange

def Scope.fan (S : Scope) [Cur] : ℝ := S.K.val ^ (S.maxChange + S.r)

/-- Curve realizing the change, at scale `fan` inverse. -/
def Scope.vary (S : Scope) [Cur] (G : Glass) (W : Change) (t : ℝ) : Glass :=
  G.vary (t • (S.fan⁻¹ • G.changeDir W))

lemma Scope.vary_zero [Cur] (G : Glass) (W : Change) : S.vary G W 0 = G := by simp [vary]

lemma Scope.fan_modt : S.K.Modt S.fan := by unfold fan; dominance

lemma Scope.fan_ne [Cur] : S.fan ≠ 0 := (Real.rpow_pos_of_pos S.K.pos _).ne'

lemma Scope.fan_small : S.K.Bd (-(S.maxChange + S.r)) S.fan⁻¹ := by unfold fan; dominance

lemma Scope.vary_film (S : Scope) [Cur] (G : Glass) (W : Change) :
    S.fan • S.K.pcoeff .arc (fun t => (S.vary G W t).film) 1 = G.changeDir W := by
  simp only [vary, Glass.vary_film, Scale.pcoeff_add, Scale.pcoeff_const,
    Scale.pcoeff_arc_smul]
  simp [S.fan_ne]

namespace Drift

variable (W : Drift P m) (N : Node P)

lemma field_id : (Rig.id P).Field m (fun _ => W.val) := Rig.Field.id_iff.mpr W.field.line

lemma changeDir : P.mat.OK (m + P.d) (N.g.changeDir W.val) :=
  (N.geo.changeDir W.field_id).okMat

lemma arc : P.Arc (S.vary N.g W.val) := by
  refine N.fits.segment ((W.changeDir N).scale S.fan_small) (by price [W.small, P.pos, P.small]) ?_
  intro x _; evt []
  change S.fan⁻¹ • 0 = (0 : X 4)
  exact smul_zero _

lemma action0 : P.mat.OK (m + P.d) (N.g.action0 W.val) :=
  (N.geo.action0 W.field_id).okMat

end Drift

lemma Rig.Geo.vary {R : Rig P} {g : ℋ (ℝ → Glass)} {W : ℋ (ℝ → Change)}
    (hg : R.Geo g) (hw : R.Field m W) (hm : m < S.maxChange) {s : ℋ ℝ} (hs : S.K.Bd 0 s) :
    R.Geo (fun t => S.vary (g t) (W t) s) := by
  refine hg.arc.vary (((hg.changeDir hw).scale S.fan_small).scale hs).line
    (by price [P.pos, P.small]) ?_
  intro _ _ _ _; evt []
  change s • S.fan⁻¹ • 0 = (0 : X 4)
  simp

/-! ### Linearity in the change -/

namespace Drift

variable {U : Drift P b} {V : Drift P d} {W : Drift P m} {u v : ℋ ℝ}

lemma smooth_v (W : Drift P m) {x : ℋ (X 4)} (hx : P.near x) (k : ℕ) :
    Ev (CAt k W.val.v x) :=
  ((W.field x hx).uc k le_top).mono fun h => h.fst

lemma smooth_l (W : Drift P m) {x : ℋ (X 4)} (hx : P.near x) (k : ℕ) :
    Ev (CAt k W.val.l x) :=
  ((W.field x hx).uc k le_top).mono fun h => h.snd

/-- The last change is a moderate linear combination of the first two. -/
structure Mix (u v : ℋ ℝ) (U : Drift P b) (V : Drift P d) (W : Drift P m) where
  i : ℝ
  left : S.K.Bd i u
  right : S.K.Bd i v
  eq : ∀ [Cur], W.val = u • U.val + v • V.val

variable (h : Mix u v U V W)
include h

lemma Mix.action0 (N : Node P) {x : ℋ (X 4)} (hx : P.near x) :
    Ev (N.g.action0 W.val x = u • N.g.action0 U.val x + v • N.g.action0 V.val x) := by
  evt [U.smooth_v hx 1, V.smooth_v hx 1] with ha hb
  rw [h.eq]
  exact N.g.action0_mix ha hb u v

lemma Mix.changeDir (N : Node P) {x : ℋ (X 4)} (hx : P.near x) :
    Ev (N.g.changeDir W.val x = u • N.g.changeDir U.val x + v • N.g.changeDir V.val x) := by
  evt [U.smooth_v hx 1, V.smooth_v hx 1, U.smooth_l hx 1, V.smooth_l hx 1] with ha hb hc hd
  rw [h.eq]
  simp only [Glass.changeDir, N.g.act_mix ha hb, Change.dl, Change.l_mix, grad_mix hc hd]
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
    simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd]
  · rw [neg_add, smul_neg, smul_neg]
  · simp
  · rw [← map_smul, ← map_smul, ← map_add]; congr 1; module
  · simp

end Drift

/-! ## Tangents of natural symbols -/

namespace Pen
open scoped Pad.Q

variable (a : Pen S w E)

/-- Derivative by coefficient extraction and amplification. -/
def tangent [Cur] (G : Glass) (W : Change) (h : ℝ) : Z4 → E :=
  S.fan • S.K.pcoeff .arc (fun t => a.fn (S.vary G W t) h) 1

lemma reads (c : Coin P) : Reads P (w * P.ℓ) (fun G => a.fn G c.val) :=
  fun _ hg => Rig.id_iff.mp (a.bold (Rig.Geo.id_iff.mpr hg) (.const c.ok))

lemma tangent_ok (N : Node P) (W : Drift P m) (c : Coin P) :
    P.pad.OK (w * P.ℓ + (m + P.d)) (a.tangent N.g W.val c.val) := by
  refine (a.reads c).tangent (W.arc N) S.fan_modt ?_
  simp only [Scope.vary_film]
  exact W.changeDir N

lemma tangent_law {R : Rig P} {g : ℋ (ℝ → Glass)} {h : ℋ (ℝ → ℝ)} {W : ℋ (ℝ → Change)}
    (hg : R.Geo g) (hh : R.Step S.radius h)
    (hw : R.Field m W) (hm : m < S.maxChange) :
    R.Bold w (w * P.ℓ + (m + P.d)) (fun t => a.tangent (g t) (W t) (h t)) := by
  constructor
  · exact fun t ht => (R.nice t ht).ok
      (a.tangent_ok ⟨g t, hg.fits t ht⟩ ⟨W t, hw.field t ht, hm⟩ ⟨_, hh.bd t ht⟩)
  · intro z hz
    have hp : S.K.Plot .arc (fun t => S.K.pcoeff .arc
        (fun s => (R.pose t).pull w (a.fn (S.vary (g t) (W t) s) (h t)) z) 1) :=
      Scale.Plot.pcoeff_right
        (fun _ hs => (a.bold (hg.vary hw hm hs.bd) hh).line.plot z hz) _
    have hp' := (Scale.Plot.const S.fan_modt).smul hp
    simpa only [Pose.pull, tangent, Scale.pcoeff_smul, Pi.smul_apply,
      smul_smul, mul_comm, Scale.pcoeff_apply] using hp'

/-- Derivative as a symbol. -/
def delta (N : Node P) (W : Drift P m) : Mark P (w * P.ℓ + (m + P.d)) E where
  rep := a.tangent N.g W.val
  disk _ ht := Rig.id_iff.mp (a.tangent_law N.geo (.linear ht) W.field_id W.small)

lemma delta_mix {U : Drift P b} {V : Drift P d} {W : Drift P m} {u v : ℋ ℝ}
    (N : Node P) (c : Coin P) (h : Drift.Mix u v U V W) :
    a.delta N W c = push h.left (a.delta N U c) + push h.right (a.delta N V c) := by
  have ht (e : ℝ) : P.pad.OK (w * P.ℓ + e) (u • a.tangent N.g U.val c.val +
      v • a.tangent N.g V.val c.val - a.tangent N.g W.val c.val) := by
    simp only [tangent, smul_smul]
    refine (a.reads c).compare₃ (U.arc N) (V.arc N) (W.arc N)
      (by simp [Scope.vary_zero]) (by simp [Scope.vary_zero])
      (by dominance [S.fan_modt, h.left]) (by dominance [S.fan_modt, h.right]) S.fan_modt ?_
    simp only [mul_smul, Scope.vary_film]
    apply OK.zero.congr
    intro x hx; evt [h.changeDir N hx] with he
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, he, sub_self]
  symm
  pages
  intro z hz e
  exact ((ht (e - w * P.ℓ)).cost z hz).mono (by price)

end Pen

/-! ## Principal term of tester variation -/

-- Bridge to classical differentiation when the derivative itself plots.

lemma plot_deriv {K : Scale} {f f' : ℋ (ℝ → E)}
    (hf : K.Plot .arc f) (hf' : K.Plot .arc f')
    (h : ∀ t : ℋ ℝ, K.Bd 0 t → Ev (HasDerivAt f (f' t) t)) :
    K.Negl (K.pcoeff .arc f 1 - f' 0) := by
  obtain ⟨b, hb⟩ := hf'.bound
  refine hf.pcoeff_one_of_linear 0 b (fun r hr => ?_)
  let g : ℋ (ℝ → E) := fun t => f t - t • f' 0
  suffices K.Bd _ (g (K.val ^ r) - g 0) by
    simpa only [g, zero_smul, sub_zero, sub_right_comm] using this
  refine .of_dom (Gauge.dom_segment' fun t ht => ?_)
  have ht' : K.Bd r (t - 0) := .of_le (by
    evt [ht]
    simpa [dist_eq_norm, Real.norm_of_nonneg (Real.rpow_nonneg K.pos.le r)]
      using Metric.mem_closedBall.mp (segment_subset_closedBall_left _ _ ht))
  have ht₀ : K.Bd 0 t := by simpa only [sub_zero] using ht'.mono hr
  have hl := hf'.lip hb (Scale.plotDom_arc.mpr ht₀) (.arc 0) ht'
  have hd : Ev (HasDerivAt g (f' t - f' 0) t) := (h t ht₀).mono fun h => by
    simpa only [one_smul] using h.fun_sub ((hasDerivAt_id' t).smul_const (f' 0))
  exact ⟨hd.mono fun h => h.differentiableAt, (((K.pow_mag r).1.smul hl).mono (by price)).dom.congr
    (hd.mono fun h => by rw [h.hasFDerivAt.fderiv, sub_zero]; rfl)⟩

namespace Glass

open Filter Topology

def metricIn : Ten ℝ →L[ℝ] View := .prod (.prod (.id ..) 0) 0

def metricDiff (f : Glass → Z4 → E) (G : Glass) (z : Z4) : Ten ℝ →L[ℝ] E :=
  (fderiv ℝ (pointFn f) (G.view z)).comp metricIn

variable {f : Glass → Z4 → E} {G : Glass} {z : Z4} {u : PanelDir} {v : Ten ℝ}

lemma deriv_view (hu : (u z.1).1 = (v, 0)) (t : ℝ) :
    HasDerivAt (fun s => (G.vary (s • u)).view z) (metricIn v) t := by
  change HasDerivAt (fun s => (G.optic z.1 + s • (u z.1).1, z.2)) ((v, 0), 0) t
  rw [hu]
  refine .prodMk ?_ (hasDerivAt_const ..)
  simpa using ((hasDerivAt_id' t).smul_const ((v, 0) : Optic)).const_add (G.optic z.1)

lemma OfPoint.deriv (hf : OfPoint w f) {t : ℝ} (hu : (u z.1).1 = (v, 0))
    (hg : (G.vary (t • u)).Good z) :
    HasDerivAt (fun s => f (G.vary (s • u)) z) (metricDiff f (G.vary (t • u)) z v) t := by
  have hd := (hf.reg (good_view.mpr hg)).differentiableAt (by simp)
  conv => arg 1; intro s; rw [hf.raw]
  exact hd.hasFDerivAt.comp_hasDerivAt t (deriv_view hu t)

lemma OfPoint.metricDiff (hf : OfPoint w f) :
    OfPoint w (Glass.metricDiff f) := by
  refine ⟨rfl, fun {s} hs => ?_, ?_⟩
  · exact ((hf.reg hs).fderiv_right (by simp)).clm_comp contDiffAt_const
  · intro G z hg r hr
    ext1 v
    let u : PanelDir := fun _ => ((v, 0), 0)
    let g (s : ℝ) := G.vary (s • u)
    have e : g 0 = G := by simp [g]
    rw [← e] at hg ⊢
    apply (hf.deriv rfl (hg.dil hr)).unique
    refine ((hf.deriv rfl hg).const_smul (r ^ w)).congr_of_eventuallyEq ?_
    have hc : ContinuousAt (fun s => (g s).view z) 0 :=
      (deriv_view (u := u) (v := v) rfl 0).continuousAt
    filter_upwards [hc (good_near (good_view.mpr hg))] with s hs
    apply hf.dil (good_view.mp (hs ?_)) hr
    rw [e] at hg
    change G.j z.1 0 + s • 0 = _
    rw [smul_zero, add_zero, hg.time]

end Glass

variable (N : Node P) (W : Drift P m)

/-- Take any representative along the variation curve; if classically
differentiable with a symbol line for a derivative, can use that derivative. -/
theorem Pen.delta_deriv (a : Pen S w E) (c : Coin P) (f : ℋ (ℝ → Z4 → E))
    {f' : ℋ (ℝ → Z4 → E)} (hf' : P.pad.Line d f')
    (hf : ∀ (t : ℋ ℝ) (ht : S.K.Bd 0 t),
      (a.q ⟨_, (W.arc N).fits t ht⟩ c).Has (f t))
    (hd : ∀ t : ℋ ℝ, S.K.Bd 0 t → ∀ z : ℋ Z4, P.box z →
      Ev (HasDerivAt (fun s => f s z) (f' t z) t)) :
    (a.delta N W c).Has (fun z => S.fan • f' 0 z) := by
  obtain ⟨_, hb⟩ := S.fan_modt
  apply ((a.delta N W).has c).switch ((hf'.ok 0 .zero).scale hb).modt
  intro z hz
  let u := fun [Cur] t => a.fn (S.vary N.g W.val t) c.val z
  have he (t : ℋ ℝ) (ht : S.K.PlotDom .arc t) : S.K.Negl (u t - f t z) :=
    (a.has_q _ _).like (hf t ht.bd) rfl z hz
  have hp := (((a.reads c) (W.arc N)).plot z hz).congr_negl
    (g := fun t => f t z) he
  have h := plot_deriv hp (hf'.plot z hz) (fun t ht => hd t ht z hz)
  have h₁ : S.K.Negl (S.K.pcoeff .arc u 1 - f' 0 z) := by
    intro r
    simpa only [sub_add_sub_cancel] using
      (Scale.pcoeff_sub_bd (f := u) (g := fun t => f t z) (fun t ht => he t ht r) 1).add (h r)
  change S.K.Negl (a.tangent _ _ _ z - S.fan • f' 0 z)
  simp only [Pen.tangent, Pi.smul_apply, Scale.pcoeff_apply, ← smul_sub]
  change S.K.Negl (S.fan • (S.K.pcoeff .arc u 1 - f' 0 z))
  dominance

open Glass

theorem delta0_zero :
    (test0.delta N W 0).Has (fun z => -cx (N.g.varTT W.val z)) := by
  let g : ℋ (ℝ → Glass) := S.vary N.g W.val
  let v : ℋ (Z4 → Ten ℝ) := fun z => S.fan⁻¹ • -N.g.act W.val N.g.g z.1
  have hv := (N.geo.act W.field_id N.geo.metric).okPad.neg.scale S.fan_small
  change P.pad.OK _ v at hv
  have ha : P.Arc g := W.arc N
  have hl := (Pen.point tt_ofPoint.metricDiff).reads 0 ha
  have hd (t : ℋ ℝ) (ht : S.K.Bd 0 t) (z : ℋ Z4) (hz : P.box z) :
      Ev (HasDerivAt (fun s => cxL ((g s).tt z)) (cxL (metricDiff tt (g t) z (v z))) t) := by
    evt [((ha.fits t ht).atBox hz).reg] with h
    refine cxL.hasFDerivAt.comp_hasDerivAt _ (tt_ofPoint.deriv ?_ h.toGood)
    simp [changeDir, v]
  apply (test0.delta_deriv N W 0 (fun s z => cxL ((g s).tt z))
    ((hl.bilinear hv.line (.id ..)).clm cxL) (fun _ _ => test0_zero _) hd).congr
  intro z _
  evt []
  change S.fan • cxL (metricDiff tt (g 0) z (v z)) = _
  rw [show g 0 = N.g from Scope.vary_zero ..]
  simp only [v, map_smul, map_neg, smul_inv_smul₀ S.fan_ne]
  rfl

theorem delta1_zero :
    test1.delta N W 0 = 0 := by
  have h := test1.delta_deriv N W 0 (fun _ _ => 0) (d := 0) Line.zero
    (fun _ _ => by rw [test1_zero]; exact Q.Has.zero)
    (fun _ _ _ _ => Ev.all (hasDerivAt_const ..))
  simp only [smul_zero] at h
  exact h.eq Q.Has.zero .refl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet
