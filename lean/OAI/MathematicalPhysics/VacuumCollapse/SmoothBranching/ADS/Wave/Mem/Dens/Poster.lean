module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Dens.Marginal.Wedge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow

/-!
# Poster of principal stresses

Reflecting proof, ADS hcell. Metes and bounds and transverse response
of the picture at principal level; with `Wedge` this gives our
principal stress formulas.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Dens

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped ZoomCalc.KGrow KArith

/-!
## Trail of the tilt response

Reflecting proof, ADS hcell. To identify the transverse stress,
strip off the modulation in the density and flux responses and
change variables back to the Hartree coordinates. Here we prepare
comparison lemmas.
-/

section
open ZoomCalc Ultra

open Tone Pack Finset
open scoped ComplexConjugate
variable [Request] [Design] [Block]

def afterL (m w : Wire) (u v : Pattern KC) : Sheet :=
  let c := pluck (collect (duet u v)) (streak m w u u)
  streak m w v u + streak m w u v - c - c

structure Glaze (u : Pattern KC) : Prop where
  lifts : Lifts (Function.uncurry u)
  band (φ) : Band 0 (u φ)

/-- Still picture. -/
abbrev FrameOK := Still

namespace FrameOK
variable {f g : Sheet}

theorem off (h : FrameOK f) {y} (n : ¬Price 0 y) (φ) : f y φ = 0 :=
  by_contra fun a => n (h.support a)

theorem add (h : FrameOK f) (k : FrameOK g) : FrameOK (f+g) :=
  ⟨h.lifts.add k.lifts, fun {y φ} a => by_contra fun n => a (by simp [h.off n, k.off n])⟩

theorem sub (h : FrameOK f) (k : FrameOK g) : FrameOK (f-g) :=
  ⟨h.lifts.sub k.lifts, fun {y φ} a => by_contra fun n => a (by simp [h.off n, k.off n])⟩

theorem mul {r : Sheet} (h : FrameOK f) (l : Lifts (Function.uncurry r)) :
    FrameOK (f*r) :=
  ⟨h.lifts.mul l, fun _ => h.support (left_ne_zero_of_mul ‹_›)⟩

theorem mul_left {r : Sheet} (h : FrameOK f) (l : Lifts (Function.uncurry r)) :
    FrameOK (r*f) := by rw [mul_comm]; exact h.mul l

theorem scale (h : FrameOK f) (c : K) : FrameOK (c • f) :=
  h.mul_left (r := fun _ _ => c) (.const c)

theorem sum {ι : Type*} {s : Finset ι} {b : ι → Sheet}
    (h : ∀ i ∈ s, FrameOK (b i)) : FrameOK (∑ i ∈ s, b i) := by
  have Z : FrameOK 0 := ⟨.const 0, fun n => (n rfl).elim⟩
  exact sum_induction b FrameOK (fun _ _ => add) Z h

theorem strip (h : FrameOK f) (φ) : Lifts (fun y => f y φ) :=
  (LiftsOn.id.pair (.const _)).post h.lifts

variable [GenericTheory] [IntegrationTheory]
theorem viaRail {A R : Type} [Reps A R] {f : A → K → K}
    (l : Lifts (Function.uncurry f)) (s : ∀ a x, f a x ≠ 0 → Price 0 x) :
    Lifts (fun a => ∫ᶻ x, f a x) :=
  (LiftsOn.integralZ_finite (μ := rail) (l.restrict _)).congr
    (fun a _ => (toRail (((LiftsOn.const a).pair .id).post l) (s a)).symm)

theorem collected (h : FrameOK f) : Lifts (collect f) :=
  viaRail ((LiftsOn.id.snd.pair LiftsOn.id.fst).post h.lifts) (fun _ _ => h.support)

end FrameOK

variable {u v : Pattern KC} {p : ℝ} {m w : Wire}

variable [GenericTheory] [IntegrationTheory]

omit [GenericTheory] [IntegrationTheory] in
theorem Glaze.spin (h : Glaze u) : Glaze (spinPlane u) :=
  ⟨(LiftsOn.const KC.I).smul h.lifts, fun φ => (h.band φ).const_smul KC.I⟩

theorem Glaze.slit' (h : Glaze u) (k : Glaze v) :
    FrameOK (duet u v) := by
  have s φ x y (a : pairZ (u φ (arr2 x y)) (v φ (arr2 x y)) ≠ 0) :
      Price 0 x ∧ Price 0 y := by
    have b := (h.band φ).support (arr2 x y) (fun z => a (by simp [z]))
    rw [neg_zero] at b
    exact ⟨b.apply 0, b.apply 1⟩
  refine ⟨FrameOK.viaRail ?_ (fun _ _ e => (s _ _ _ e).1), ?_⟩
  · have d : Lifts (fun z : (K×K)×K => (z.1.2, arr2 z.2 z.1.1)) :=
      LiftsOn.id.fst.snd.pair (deck LiftsOn.id.snd LiftsOn.id.fst.fst)
    exact (d.post h.lifts).pairZ (d.post k.lifts)
  · intro y φ a
    by_contra n
    exact a ((integralZ_congr' (fun _ _ => by_contra fun e => n (s _ _ _ e).2)).trans (integralZ_zero _))

variable [ArcTheory] [TransferTheory] [FilterTheory]

theorem Glaze.up' (h : Glaze u) : Glaze (upPlane u) :=
  ⟨up_lift h.lifts h.band 1, fun φ => (h.band φ).difZ _⟩

omit [GenericTheory] [IntegrationTheory] [ArcTheory] [TransferTheory] [FilterTheory] in
theorem FrameOK.wind' {f} (h : FrameOK f) (s : Spool p haze 2 w) :
    FrameOK (wind w f) :=
  ⟨(((LiftsOn.id.snd.post s.ribbon.lifts).mul LiftsOn.id.fst).pair LiftsOn.id.snd).post h.lifts,
    fun {y φ} n => by
      have b : Price 0 (w φ*y) := h.support n
      kgrow [b, s.exact' φ]⟩

omit [GenericTheory] [IntegrationTheory] [ArcTheory] [TransferTheory] [FilterTheory] in
theorem FrameOK.pluck' {f} (h : FrameOK f) (l : Lifts m) :
    FrameOK (pluck m f) :=
  h.mul_left (r := fun _ => m) (LiftsOn.id.snd.post l)

theorem glaze_traces (h : Glaze u) (k : Glaze v)
    (l : Lifts m) (s : Spool p haze 2 w) :
    FrameOK (gleamQ m w u v) ∧ FrameOK (afterL m w u v) :=
  let a := (h.slit' k).collected
  let q := l.mul s.ribbon.lifts
  let d := (((h.spin.slit' h.up').wind' s).pluck' l).pluck' a
  ⟨(((h.slit' k).wind' s).pluck' q).sub ((((h.slit' h).wind' s).pluck' q).pluck' a),
   (((((k.spin.slit' h.up').wind' s).pluck' l).add
     (((h.spin.slit' k.up').wind' s).pluck' l)).sub d).sub d⟩

omit [GenericTheory] [TransferTheory] [FilterTheory] in
theorem after_exact (h : Glaze u) (k : Glaze v) :
    streak m w (cross u v) u + streak m w u (cross u v) = afterL m w u v := by
  funext y φ
  have d : up (cross u v φ) = up (v φ) - kip2 (u φ) (v φ) • up (u φ) := by
    funext z
    have t := ((((k.band φ).holAt z).hasDifZ (arr2 0 1)).sub
      ((((h.band φ).holAt z).hasDifZ _).linear (kip2 (u φ) (v φ) • LinearMap.id))).difZ
    exact t
  simp only [Pi.add_apply, afterL, Pi.sub_apply, pluck, collect, streak, ray, wind, duet,
    slit_sum (h.band φ) (k.band φ), upPlane, d, spinPlane]
  simp only [slit, ← integralZ_const_mul, ← integralZ_add, ← integralZ_sub]
  refine integralZ_congr' fun x _ => ?_
  simp only [pairZ_kc, cross, across, alongside, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    KC.mul_re, KC.mul_im, KC.sub_re, KC.sub_im, KC.I_re, KC.I_im]
  karith

omit [GenericTheory] [IntegrationTheory] [ArcTheory] [TransferTheory] [FilterTheory] in
theorem slit_smul (a:K) (u v y) :
    slit u (a • v) y = a * slit u v y ∧ slit (a • u) v y = a * slit u v y := by
  simp only [slit, Pi.smul_apply, pairZ_smul_left, pairZ_smul_right, integralZ_const_mul, true_and]

omit [GenericTheory] [IntegrationTheory] [TransferTheory] [FilterTheory] in
theorem trail_smul {a φ : K} {b : Pattern KC} (e : v φ = a • b φ)
    (h : Band 0 (b φ)) (y) :
    gleamQ m w u v y φ = a * gleamQ m w u b y φ ∧
    afterL m w u v y φ = a * afterL m w u b y φ := by
  have d : up (a • b φ) = a • up (b φ) := by
    funext z
    exact (((h.holAt z).hasDifZ _).const_smul a).difZ
  simp only [gleamQ, flash, afterL, streak, ray, Pi.sub_apply, Pi.add_apply, pluck, collect,
    wind, duet, spinPlane, upPlane, e, d, smul_comm KC.I a, slit_smul, integralZ_const_mul]
  constructor <;> karith

omit [GenericTheory] [IntegrationTheory] [ArcTheory] [TransferTheory] [FilterTheory] in
theorem trail_here {φ : K} {b : Pattern KC} (e : v φ = b φ) (y) :
    gleamQ m w u v y φ = gleamQ m w u b y φ ∧
    afterL m w u v y φ = afterL m w u b y φ := by
  simp [gleamQ, flash, afterL, streak, ray, pluck, collect, wind, duet, spinPlane, upPlane, e]

theorem Twin.add {n M f f' g g'} (h : Twin p haze n M f f') (k : Twin p haze n M g g') :
    Twin p haze n M (f+g) (f'+g') :=
  ⟨h.left.add k.left, h.right.add k.right, by rw [add_sub_add_comm]; exact h.diff.add k.diff⟩

variable {M : K}

omit [GenericTheory] [IntegrationTheory] [ArcTheory] [TransferTheory] [FilterTheory] in
theorem Run.value {f} (h : Run p haze 2 M f) (y φ) :
    f y φ ≲ₖ[haze] M := by simpa [bag] using (Run.tap h y 0).val φ

omit [TransferTheory] [FilterTheory] in
theorem thaw {u v : Plane} {a c : K}
    (b : LowTame v) (e : SchwartzCap haze (c*M) (u-a • v))
    (d : c ≲ₖ[haze] a) (s : M ≲ₖ[haze] 1) :
    ∃ x, u = a • x ∧ TwinB p haze 2 M (fun _ => x) (fun _ => v) := by
  let w := a⁻¹ • (u - a • v)
  have we : Brook p haze 2 M (fun _ => w) :=
    ((Brook.flat e).smul (.const a⁻¹) (.const .rfl)).mono (by kgrow [d])
  refine ⟨v+w, ?_, (Brook.flat b).add (we.mono s), Brook.flat b, ?_⟩
  · rw [smul_add]
    by_cases n : a = 0
    · subst a
      simp only [zero_smul, sub_zero, add_zero] at e ⊢
      funext z
      obtain ⟨r, i⟩ := valve e z 0 0
      change (u z).re ≲ₖ[haze] _ at r
      change (u z).im ≲ₖ[haze] _ at i
      exact KC.ext (by rw [Pi.zero_apply, KC.zero_re]; kgrow [d, r])
        (by rw [Pi.zero_apply, KC.zero_im]; kgrow [d, i])
    unfold w; rw [smul_inv_smul₀ n, add_sub_cancel]
  · change Brook _ _ _ _ (fun _ => v+w-v)
    simpa

variable [RibbonTheory] {m' w' : Wire} {u' v' : Pattern KC}

theorem after_twin (h : TwinW p haze 2 M m m') (k : TwinS p haze 2 M w w')
    (j : TwinB p haze 2 M u u') (l : TwinB p haze 2 M v v') (pos : 0 ≤ p) :
    Twin p haze 2 M (afterL m w u v) (afterL m' w' u' v') :=
  let a : 1 ≤ 2 := by decide
  let z := (streak_twin h k j j pos a).pluck' (duet_twin j l pos).collect'
  (((streak_twin h k l j pos a).add (streak_twin h k j l pos a)).sub z).sub z

/-- Compare both optical responses, freezing the response at a longitude.
In particular no longitude regularity of the tilt approximation is needed. -/
theorem trail_bound (h : TwinW p haze 2 M m m') (k : TwinS p haze 2 M w w')
    (j : TwinB p haze 2 M u u') (pos : 0 ≤ p)
    {φ a c : K} (b : LowTame (v' φ))
    (e : SchwartzCap haze (c*M) (v φ-a • v' φ))
    (d : c ≲ₖ[haze] a) (s : M ≲ₖ[haze] 1) (y) :
    gleamQ m w u v y φ - a*gleamQ m' w' u' v' y φ ≲ₖ[haze] a*M ∧
    afterL m w u v y φ - a*afterL m' w' u' v' y φ ≲ₖ[haze] a*M := by
  obtain ⟨x, z, l⟩ := thaw (p := p) b e d s
  obtain ⟨q₁, l₁⟩ := trail_smul (m := m) (w := w) (u := u)
    (b := fun _ => x) z (l.left.web.band φ) y
  obtain ⟨q₂, l₂⟩ := trail_here (m := m') (w := w') (u := u')
    (φ := φ) (v := v') (b := fun _ => v' φ) rfl y
  rw [q₁, q₂, l₁, l₂, ← mul_sub, ← mul_sub]
  exact ⟨.mul .rfl (Run.value (gleam_twin h k j l pos (by decide)).diff y φ),
    .mul .rfl (Run.value (after_twin h k j l pos).diff y φ)⟩

end

section
open ZoomCalc Ultra Tone Pack Finset
open scoped ComplexConjugate

variable [Request] [Design] [Block]

/-- Static density. -/
structure Dusk (q : K → K) : Prop where
  lifts : Lifts q
  price (y) : Price 0 (q y)

def dim (q : K → K) (y : K) := ∫ᶻ t in 0..y, q t

def colors (q : K → K) (u l : Sheet) : Sheet := fun y φ =>
    K.cos φ * u y φ * (2 * dim q y) + 2*K.sin φ * l y φ * q y

theorem accent_fin {ι : Type*} (s : Finset ι) (q) (u l : ι → Sheet) :
    accent q (∑ i ∈ s, u i) (∑ i ∈ s, l i) = ∑ i ∈ s, accent q (u i) (l i) := by
  simp only [accent, Finset.sum_apply, mul_sum, sum_mul, ← sum_add_distrib, integralZ_sum]

variable {q : K → K} {u v l m f : Sheet}

theorem accent_smul (q u l) (c:K) :
    accent q (c • u) (c • l) = c * accent q u l := by
  unfold accent
  simp only [Pi.smul_apply, smul_eq_mul, ← integralZ_const_mul]
  refine integralZ_congr' fun _ _ => integralZ_congr' fun _ _ => ?_
  simp only [integralZ_const_mul]
  karith

theorem accent_sub (q u l v m) :
    accent q (u-v) (l-m) = accent q u l - accent q v m := by
  unfold accent
  simp only [Pi.sub_apply, ← integralZ_sub]
  exact integralZ_congr' fun _ _ => integralZ_congr' fun _ _ => by karith

variable [IntegrationTheory]

theorem Dusk.dim_eq (h : Dusk q) (y) :
    dim q y = y * ∫ᶻ x, q (y*x) ∂unitZ := by
  rw [dim, boxZ_eq_unitZ (h.lifts.restrict _)]
  have e (t) : Cart.boxMap 0 y t = 0+(y-0)*t := Cart.coord_boxMap 0 y t ()
  simp only [Cart.content_k, e, zero_add, sub_zero, smul_eq_mul]

variable [GenericTheory]

theorem Dusk.dim_lifts (h : Dusk q) : Lifts (dim q) := by
  rw [funext h.dim_eq]
  exact LiftsOn.id.mul (.integralZ_finite
    (((LiftsOn.id.fst.mul LiftsOn.id.snd).post h.lifts).restrict _))

theorem Dusk.dim_price (h : Dusk q) {y} (b : Price 0 y) :
    Price 0 (dim q y) := by
  rw [h.dim_eq]
  have d := gleam (b := thin) (μ := unitZ)
    ((((LiftsOn.const y).mul .id).post h.lifts).restrict _).integrableZ
    (LiftsOn.const (1:K)).integrableZ (fun _ _ => zero_le_one)
    (fun x _ => by kgrow [h.price (y*x)])
  rw [unitZ_const] at d
  kgrow [b, d]

theorem FrameOK.swap (h : FrameOK f) :
    (∫ᶻ y, ∫ᶻ φ, f y φ ∂circleZ) = ∫ᶻ φ, collect f φ ∂circleZ := by
  rw [toRail (.integralZ_finite (h.lifts.restrict _)) ?_,
    integralZ_swap_finite (h.lifts.restrict _)]
  · exact integralZ_congr' fun φ _ => (toRail (h.strip φ) (fun _ => h.support)).symm
  · intro y a
    exact by_contra fun n => a (by simp only [h.off n, integralZ_zero])

theorem FrameOK.bulk (h : FrameOK f) {M} (b : ∀ y φ, f y φ ≲ₖ[thin] M) :
    (∫ᶻ y, ∫ᶻ φ, f y φ ∂circleZ) ≲ₖ[thin] M := by
  rw [h.swap]
  have k : Fret thin 0 M (collect f) := by
    refine fret_line h.lifts (fun _ _ => h.support) (fun y =>
      .ofVal (((LiftsOn.const y).pair .id).post h.lifts) fun φ => ?_)
    by_cases t : Price 0 y
    · unfold bag; kgrow [t, b y φ]
    rw [h.off t]
    exact .zero
  exact (Toll.ofVal k.lifts k.val).avg

theorem Dusk.color (h : Dusk q) (a : FrameOK u) (b : FrameOK l) :
    FrameOK (colors q u l) :=
  ((a.mul_left (r := fun _ φ => K.cos φ) LiftsOn.id.snd.cos).mul
    (r := fun y _ => 2*dim q y) ((LiftsOn.const _).mul (LiftsOn.id.fst.post h.dim_lifts))).add
    ((b.mul_left (r := fun _ φ => 2*K.sin φ) ((LiftsOn.const _).mul LiftsOn.id.snd.sin)).mul
      (r := fun y _ => q y) (LiftsOn.id.fst.post h.lifts))

theorem Dusk.accent_price (h : Dusk q) (a : FrameOK u) (b : FrameOK l)
    {M} (t : ∀ y φ, u y φ ≲ₖ[thin] M ∧ l y φ ≲ₖ[thin] M) :
    accent q u l ≲ₖ[thin] M := by
  have k := h.color a b
  refine k.bulk fun y φ => ?_
  by_cases s : Price 0 y
  · obtain ⟨e, r⟩ := t y φ
    unfold colors
    kgrow [h.price y, h.dim_price s, e, r, K.abs_cos_le_one φ, K.abs_sin_le_one φ]
  rw [k.off s]; exact .zero

omit [IntegrationTheory] [GenericTheory] in
theorem conj_test (x y : KC) : (conj x * y).re = pairZ x y := by
  simp [pairZ_kc, KC.mul_re]

omit [IntegrationTheory] [GenericTheory] in
theorem pop_test (u v : Orbital) (y) :
    (conj (u y) * pOp 1 v y).re = pairZ ((KC.I • u) y) (up v y) := by
  rw [conj_test, pOp, show Pi.single (1:Fin 2) (1:K) = arr2 0 1 by
    funext i; fin_cases i <;>rfl]
  simp [pairZ_kc, KC.mul_re, KC.mul_im, up]

omit [GenericTheory] in
theorem slit_test {u v : Plane} {g : K → K} (h : Band 0 u) (k : Band 0 v)
    (l : Lifts g) :
    (∫ᶻ y, g y * slit u v y) =
    ∫ᶻ z : Y, g (z 1) * pairZ (u z) (v z) := by
  have s (z : Y) (a : g (z 1) * pairZ (u z) (v z) ≠ 0) : Price (-0) z :=
    h.support z (fun e => a (by simp [e]))
  have m := ((LiftsOn.id.apply (1:Fin 2)).post l).mul (h.lifts.pairZ k.lifts)
  simp only [slit, ← integralZ_const_mul]
  rw [← volumeZ_reindex reindex (integrableZ_volumeZ.mpr ⟨m, _, s⟩)]
  exact (volumeZ_prod (integrableZ_volumeZ.mpr
    ⟨(deck LiftsOn.id.snd LiftsOn.id.fst).post m, _,
    fun z a => ⟨(s _ a).apply 1, (s _ a).apply 0⟩⟩)).symm

def score (q : K → K) (s t φ : K) (a b : Plane) : K :=
  ∫ᶻ y:Y, s*K.cos φ * dim q (t*y 1) * (2*(conj (a y)*b y).re) +
    K.sin φ * q (t*y 1) * t * (conj (a y)*pOp 1 b y+conj (b y)*pOp 1 a y).re

omit [IntegrationTheory] [GenericTheory] in
theorem score_scale (q) (c s t φ:K) (a b) :
    score (c • q) s t φ a b = c * score q s t φ a b := by
  unfold score; rw [← integralZ_const_mul]
  refine integralZ_congr' fun _ _ => ?_
  simp only [dim, Pi.smul_apply, smul_eq_mul, integralZ_const_mul]; karith

variable [ArcTheory]

theorem score_line (h : Dusk q) {a b : Plane} (x : Band 0 a) (z : Band 0 b) (s t φ) :
    score q s t φ a b = ∫ᶻ y,
      let g := K.sin φ * q (t*y) * t
      s*K.cos φ * dim q (t*y) * 2 * slit a b y +
      g * slit (KC.I • a) (up b) y +
      g * slit (KC.I • b) (up a) y := by
  have w : Lifts (fun y => t*y) := (LiftsOn.const t).mul LiftsOn.id
  dsimp only
  rw [integralZ_add, integralZ_add, slit_test x z,
    slit_test (u := KC.I • a) (v := up b) (x.const_smul KC.I) (z.difZ _),
    slit_test (u := KC.I • b) (v := up a) (z.const_smul KC.I) (x.difZ _),
    ← integralZ_add, ← integralZ_add]
  · refine integralZ_congr' fun _ _ => ?_
    rw [conj_test, KC.add_re, pop_test, pop_test]; karith
  · exact ((LiftsOn.const _).mul (w.post h.lifts)).mul (.const _)
  · exact ((LiftsOn.const _).mul (w.post h.lifts)).mul (.const _)
  · exact ((LiftsOn.const _).mul (w.post h.dim_lifts)).mul (.const _)

omit [GenericTheory] [ArcTheory] in
theorem FrameOK.cut (h : FrameOK f) {t} (pos : 0 < t) (φ) :
    collect f φ = t * ∫ᶻ y, f (t*y) φ :=
  (line_scale (integrableZ_volumeZ.mpr ⟨h.strip φ, 0, fun _ => h.support⟩) pos).symm

theorem accent_score [TransferTheory] [FilterTheory] (h : Dusk q)
    {m w : Wire} {p} {a b : Pattern KC}
    (l : Lifts m) (k : Spool p haze 2 w)
    (u : Glaze a) (v : Glaze b) (z : ∀φ, kip2 (a φ) (b φ) = 0) (s : K) :
    accent q ((2*s) • gleamQ m w a b) (afterL m w a b) =
      ∫ᶻ φ, 2*m φ * score q s (w φ)⁻¹ φ (a φ) (b φ) ∂circleZ := by
  obtain ⟨f, g⟩ := glaze_traces u v l k
  have d := h.color (f.scale (2*s)) g
  refine d.swap.trans (integralZ_congr' fun φ _ => ?_)
  rw [d.cut (inv_pos.mpr (k.pos φ)), score_line h (u.band φ) (v.band φ),
    ← integralZ_const_mul, ← integralZ_const_mul]
  refine integralZ_congr' fun y _ => ?_
  simp only [colors, Pi.smul_apply, smul_eq_mul, gleamQ, afterL, Pi.sub_apply, Pi.add_apply,
    flash, streak, ray, pluck, collect, wind, duet, spinPlane, upPlane,
    slit_sum (u.band φ) (v.band φ), z, KC.zero_re, zero_mul, sub_zero,
    mul_inv_cancel_left₀ (k.pos φ).ne', Pi.mul_apply]
  have e := inv_mul_cancel₀ (k.pos φ).ne'
  karith [e * (4*m φ*s*K.cos φ*dim q ((w φ)⁻¹*y)*slit (a φ) (b φ) y)]

end

/-! ## Calibration by the Hartree response -/

section
open ZoomCalc Ultra

open Reel Tone Hart Pack Finset WGeo

variable [Request] [Design] [Block]

variable [Selection] {p : Reel} {i : Species}

theorem inverse_width (p : Reel) (e : i ∈ active false) (φ) :
    (p.pair 0).width i φ = (width i 0 φ)⁻¹ := by
  simp [Pairing.width, Pairing.D, Reel.pair, freq, active_ns e, width_zero]

theorem ratio (p : Reel) (e : i ∈ active false) (φ) :
    token (quiet p) i 0 φ = p.σ/4 * (p.pair 0).m i φ := by
  rw [token0, mass_eq e]
  simp [piece, part, quiet, bare, Reel.pair]; karith

variable [Loom] [Limit] [Hart.Theory] [Stages]

def center (p : Reel) (y : K) := broad (quiet p) 0 y 0

omit [Loom] [Stages] in
theorem center_eq (p : Reel) :
    center p = (p.σ/2) • (p.pair 0).column (p.U 0) := by
  funext y
  rw [Pi.smul_apply, smul_eq_mul, Pairing.column, mul_sum, center, broad,
    Finset.sum_apply, Finset.sum_apply]
  refine sum_congr rfl fun i e => ?_
  rw [Finset.sum_apply, Finset.sum_apply, Fin.sum_univ_two, shine,
    U_eq (p := quiet p) (q := p) rfl rfl, flash, ray, pluck, Pi.mul_apply, ratio p e]
  simp only [inverse_width p e, div_inv_eq_mul, conj_test, mul_comm y (width _ _ _), wind, duet, slit]
  karith

theorem hart (p : Reel) :
    (p.pair 0).stress (p.U 0) p.tipped = Hart.Theory.stress p.freq p.z := by
  simp only [tipped, U, Stages.pair_zero]; rfl

namespace Good
variable (h : Good p)
include h

variable [GenericTheory] [ArcTheory] [IntegrationTheory]

theorem odd_wave : ActiveWave false 0 ((p.pair 0).oddForce (p.U 0)) := by
  have x i := (h.flat i).band 0
  have y i : Band 0 (yOp 1 (p.U 0 i 0)) :=
    ((Web.const (p := 0) (x i)).smul_coord 1).band 0
  have z i : Band 0 (pOp 1 (p.U 0 i 0)) :=
    ((x i).difZ _).const_smul (-KC.I)
  constructor
  · intro i e
    change Lifts (fun t : K×Y => (p.pair 0).oddForce (p.U 0) i t.1 t.2)
    simp only [Pairing.oddForce, h.state_flat, inverse_width p e, width_zero,
      Pi.smul_apply, Pi.sub_apply]
    exact (LiftsOn.const _).smul
      ((((LiftsOn.const _).mul LiftsOn.id.fst.cos).smul (LiftsOn.id.snd.post (y i).lifts)).sub
      (LiftsOn.id.fst.sin.smul (LiftsOn.id.snd.post (z i).lifts)))
  · intro i e φ
    rw [Pairing.oddForce, h.state_flat]
    exact (((y i).const_smul (i.σ*K.cos φ)).sub ((z i).const_smul (K.sin φ))).const_smul
      ((p.pair 0).width i φ)
  · intro i e φ n a
    simp only [Pairing.oddForce, h.state_flat, inverse_width p e, width_zero,
      PeriodicAngle.cos φ a, PeriodicAngle.sin φ a]
  intro i e φ s
  have c := (h.branch valid0).centered i (present_false i) 0
  rw [← axis1, ← mirror_apply _ ((p.pair 0).oddForce (p.U 0) i φ), ← Pi.smul_apply]
  refine congrFun ?_ s
  simp only [Pairing.oddForce, h.state_flat, inverse_width p e, width_zero,
    K.cos_add_pi, K.sin_add_pi, mirror_smul, mirror_sub, mirror_yOp, mirror_pOp _ _ ⟨_, x i⟩,
    c.mirror1, yOp_smul, pOp_smul _ ⟨_, x i⟩, smul_sub, smul_smul, axisSign]
  have d (t:K) : i.parity*(t*(-1*i.parity)) = -t := by
    have z := parity_sq i
    karith [z*t]
  simp only [ite_true, d, mul_neg]

theorem tipped_ok (e : i ∈ active false) :
    Glaze (p.tipped i) ∧ (∀φ, kip2 (p.U 0 i φ) (p.tipped i φ) = 0) :=
  let t := (h.regular valid0).trans 0 ⟨le_rfl, zero_le_one⟩ h.odd_wave
  ⟨⟨t.wave.lifts i e, t.wave.band i e⟩, t.solves.tangent i e⟩

variable [RibbonTheory] [ElemTheory] [FilterTheory] [TransferTheory]

theorem centered : Dusk (center p) :=
  let k := h.quiet_twin.right
  ⟨(Run.reg k.broad_static).strip 0, fun y => haze_price (Run.value k.broad_static y 0)⟩

end Good

/-! ## Images and their scores -/

def rq (p : Reel) (x : Modulation) (i : Species) (v : Pattern KC) :=
  (2*i.σ) • gleamQ (token p i x) (width i x) (p.U x i) v

def rl (p : Reel) (x : Modulation) (i : Species) :=
  afterL (token p i x) (width i x) (p.U x i)

def line (p : Reel) (i : Species) :=
  ∫ᶻ φ, (p.pair 0).m i φ *
    score ((p.pair 0).column (p.U 0)) i.σ ((p.pair 0).width i φ) φ (p.U 0 i φ) (p.tipped i φ)
    ∂circleZ

theorem line_total (p : Reel) : ∑ i ∈ active false, line p i = Hart.Theory.stress p.freq p.z :=
  hart p

omit [Loom] [Stages] in
theorem Upright.glaze {x} (h : Upright p x i) : Glaze (p.U x i) :=
  ⟨h.orb.web.lifts, h.band⟩

variable [GenericTheory] [ArcTheory] [IntegrationTheory]
  [RibbonTheory] [ElemTheory] [FilterTheory] [TransferTheory]

omit [RibbonTheory] [Loom] [Stages] in
theorem Upright.rays {x v} (h : Upright p x i) (a : Glaze v) :
    FrameOK (rq p x i v) ∧ FrameOK (rl p x i v) :=
  let b := glaze_traces h.glaze a h.m.ribbon.lifts h.width'
  ⟨b.1.scale _, b.2⟩

theorem Good.quiet_line (h : Good p) (e : i ∈ active false) :
    accent (center p) (rq (quiet p) 0 i (p.tipped i)) (rl (quiet p) 0 i (p.tipped i)) =
      (p.σ^2/4) * line p i := by
  rw [rq, rl, U_eq (p := quiet p) (q := p) rfl rfl]
  obtain ⟨v, z⟩ := h.tipped_ok e
  have b := h.flat i
  rw [accent_score h.centered (h.quiet_twin.right.flat i).m.ribbon.lifts
    b.width' b.glaze v z, line, ← integralZ_const_mul]
  refine integralZ_congr' fun φ _ => ?_
  rw [center_eq, score_scale, inverse_width p e, ratio p e]; karith

end

section
open ZoomCalc Ultra Reel Tone Hart Pack Finset WGeo

variable [Request] [Design] [Block] [Selection]

def fuzz (p : Reel) := |p.j| + |p.k|⁻¹
def skew (p : Reel) := 2*p.ell*p.w*p.s
def fee (p : Reel) := p.ell*p.w*p.s * fuzz p
def portion (p : Reel) := p.σ^2*p.ell*p.w*p.s

theorem Good.fuzzy {p} (h : Good p) : fuzz p ≲ₖ[haze] 1 := by
  unfold fuzz; kgrow [h.j_cost, h.inv_cost, h.cost_small]

variable [Loom] [Book] [Limit] [Hart.Theory] [Prime] [Through]

def negQ (p : Reel) (i : Species) (j : Fin 2) :=
  rq p (film p) i (parts (kick p 0) i j)
def negL (p : Reel) (i : Species) (j : Fin 2) :=
  rl p (film p) i (parts (kick p 0) i j)

namespace Good
variable [Deck] {p : Reel} (h : Good p) {i : Species}
include h

theorem kick_glaze (e : i ∈ active false) (j) : Glaze (parts (kick p 0) i j) := by
  refine ⟨(((h.kick_fit 0).u _).web j).lifts, fun φ => ?_⟩
  rw [← sub_add_cancel (parts (kick p 0) i j φ) (skew p • p.tipped i φ)]
  exact ((h.tip 0).error i e j φ).band.add
    (((h.tip 0).bound i e φ).band.const_smul (skew p))

variable [Cusp] [GenericTheory] [ArcTheory] [IntegrationTheory] [Stages]
  [RibbonTheory] [ElemTheory] [FilterTheory] [TransferTheory]

theorem trailQ :
    (p.front 0).traceU 0 (kick p 0) = ∑ i ∈ active false, ∑ j, negQ p i j := by
  rw [(h.cast _).traceU (h.cast_fit (h.kick_fit _))]
  refine sum_congr rfl fun i e => sum_congr rfl fun j _ => ?_
  rw [wink, fb (used p e), fm i (used p e), fs e, fu i (used p e), shimmer]
  funext y φ
  simp [glint, pluck, flash, ray, droop, (h.tip 0).m, (h.tip 0).f, negQ, rq]
  karith

theorem trailL :
    (p.front 0).traceL 0 (kick p 0) = ∑ i ∈ active false, ∑ j, negL p i j := by
  rw [(h.cast _).traceL (h.cast_fit (h.kick_fit _)) (h.tip 0).m (h.tip 0).f]
  refine sum_congr rfl fun i e => sum_congr rfl fun j _ => ?_
  rw [blinking, fm i (used p e), fs e, fu i (used p e)]
  exact after_exact (h.leaf e).glaze (h.kick_glaze e j)

theorem traces (e : i ∈ active false) (j) :
    FrameOK (negQ p i j) ∧ FrameOK (negL p i j) :=
  (h.leaf e).rays (h.kick_glaze e j)

theorem against (e : i ∈ active false) :
    Kin (fuzz p) p (film p) (quiet p) 0 i := by
  have k : p.k⁻¹ ≲ₖ[haze] fuzz p := by unfold fuzz; kgrow []
  have j : p.j ≲ₖ[haze] fuzz p := by unfold fuzz; kgrow []
  have a := h.reel_kin (used p e)
  have b := h.quiet_twin.flat i
  refine ⟨a.left, b.right, ?_, a.df.mono k, ?_⟩
  · rw [← sub_add_sub_cancel _ (token p i 0)]
    exact (a.dm.mono k).add (b.dm.mono j)
  · rw [U_eq (p := quiet p) (q := p) rfl rfl]
    exact a.du.mono k

theorem accent_piece (e : i ∈ active false) (j) :
    accent (center p) (negQ p i j) (negL p i j) - portion p/2 * line p i
      ≲ₖ[thin] fee p := by
  have z : portion p/2 * line p i = skew p * ((p.σ^2/4)*line p i) := by
    unfold portion skew; karith
  rw [z, ← h.quiet_line e, ← accent_smul, ← accent_sub]
  have k := h.against e
  obtain ⟨a, b⟩ := h.traces e j
  obtain ⟨x, z'⟩ := k.right.rays (h.tipped_ok e).1
  refine h.centered.accent_price (a.sub (x.scale _)) (b.sub (z'.scale _)) ?_
  intro y φ
  obtain ⟨q, l⟩ := trail_bound k.money k.width' k.body mar_valid
    (v := parts (kick p 0) i j) (a := skew p) ((h.tip 0).bound i e φ) ((h.tip 0).error i e j φ)
    (by unfold skew; kgrow []) h.fuzzy y
  have t : skew p * fuzz p ≲ₖ[haze] fee p := by unfold skew fee; kgrow []
  refine ⟨?_, (l.trans t).mono haze_le_thin⟩
  simp only [Pi.sub_apply, negQ, rq, Pi.smul_apply, smul_eq_mul]
  rw [mul_left_comm (skew p), ← mul_sub]
  kgrow [sign_abs i, t, q]

theorem accent_total :
    accent (center p) ((p.front 0).traceU 0 (kick p 0)) ((p.front 0).traceL 0 (kick p 0)) -
      portion p * Hart.Theory.stress p.freq p.z ≲ₖ[thin] fee p := by
  rw [h.trailQ, h.trailL, accent_fin, ← line_total, mul_sum, ← sum_sub_distrib]
  refine .sum fun i e => ?_
  rw [accent_fin, Fin.sum_univ_two]
  exact Air.asK ((h.accent_piece e 0).add (h.accent_piece e 1)) (by karith)

end Good
end

/-! ## Lines of the picture -/

open ZoomCalc Ultra Reel Tone Hart Pack Finset WGeo

variable [Request] [Design] [Block] {p:Reel}

/-- Actual half-periodic image, compared with a zonal one. -/
structure FilmPair (p : Reel) (f g : Sheet) : Prop extends Twin mar haze 2 p.k⁻¹ f g where
  half (y φ) : f y (φ + K.pi) = f y φ
  plain : Plain g

variable [GenericTheory] [ArcTheory] [IntegrationTheory]
  [RibbonTheory] [FilterTheory] [TransferTheory]

namespace FilmPair
variable {f g : Sheet}

omit [RibbonTheory] in
theorem sum {ι : Type*} {F G : ι → Sheet} {I : Finset ι}
    (h : ∀ i ∈ I, FilmPair p (F i) (G i)) :
    FilmPair p (∑ i ∈ I, F i) (∑ i ∈ I, G i) where
  left := .total fun i e => (h i e).left
  right := .total fun i e => (h i e).right
  diff := by rw [← sum_sub_distrib]; exact Pour.total fun i e => (h i e).diff
  half y φ := by
    simp only [Finset.sum_apply]
    exact sum_congr rfl fun i e => (h i e).half y φ
  plain := .sum fun i e => (h i e).plain

omit [RibbonTheory] in
theorem sign (h : FilmPair p f g) (i : Species) : FilmPair p (i.σ • f) (i.σ • g) where
  left := (h.left.scale _).mono (by kgrow [sign_abs i])
  right := (h.right.scale _).mono (by kgrow [sign_abs i])
  diff := by rw [← smul_sub]; exact (h.diff.scale _).mono (by kgrow [sign_abs i])
  half y φ := by simp only [Pi.smul_apply, h.half]
  plain := h.plain.smul _

omit [GenericTheory] [FilterTheory] [TransferTheory] in
theorem tune (h : FilmPair p f g) : TuneLine p f := by
  have r := Run.reg h.left
  refine ⟨⟨r.lifts, fun a => by_contra fun n => a (r.off n _)⟩, ?_, r.periodic, h.half,
    fun y φ => haze_price (Run.value h.left y φ), ?_⟩
  · exact ⟨mar, r.lifts.restrict _, fun x _ => r.hol x⟩
  · intro y φ
    have e : slope ((f-g) y) φ = slope (f y) φ := by
      rw [show (f-g) y = (fun ψ => f y ψ - g y 0) from
        funext fun ψ => congrArg _ (h.plain y ψ)]
      exact ((rhas (r.ribbon y) φ).sub (.const _)).difZ.trans (sub_zero _)
    have t := (Run.tap h.diff y 0).speed' ((Run.reg h.diff).ribbon y) (by decide) φ
    rw [e] at t
    simp only [bag, pow_zero, inv_one, one_mul] at t
    exact t.mono haze_le_thin

omit [GenericTheory] [ArcTheory] [IntegrationTheory] [RibbonTheory] [FilterTheory] [TransferTheory] in
theorem rise (h : FilmPair p f 0) (y φ) : f y φ ≲ₖ[thin] p.k⁻¹ := by
  simpa using (Run.value h.diff y φ).mono haze_le_thin

omit [RibbonTheory] in
theorem zeros {ι : Type*} {F : ι → Sheet} {I : Finset ι}
    (h : ∀ i ∈ I, FilmPair p (F i) 0) : FilmPair p (∑ i ∈ I, F i) 0 := by
  simpa using sum h

end FilmPair

variable [Selection] [ElemTheory] [Loom] [Book] [Limit] [Hart.Theory] [Prime] [Through]
  [Stages] [Deck] [Cusp]

namespace Good
variable (h : Good p) {i : Species}
include h

omit [GenericTheory] [ArcTheory] [IntegrationTheory] [RibbonTheory] [FilterTheory] [TransferTheory] [ElemTheory] [Cusp] in
theorem half_turn (i φ) :
    let x := film p
    token p i x (φ+K.pi) = token p i x φ ∧ width i x (φ+K.pi) = width i x φ ∧
      p.U x i (φ+K.pi) = p.U x i φ := by
  have t : (film p).Valid := (Stages.roll h (h.here 0).canvas).valid
  exact ⟨by simp only [token, (t.mass i).half],
    by simp only [width, bell, (t.freq i).half],
    (h.branch t).half i (present_false i) φ⟩

theorem shine_film (e : i ∈ active false) :
    FilmPair p (shine p (film p) i) (shine p 0 i) :=
  ⟨(h.reel_kin (used p e)).twin,
    fun y φ => by obtain ⟨a, b, c⟩ := h.half_turn i φ; exact flash_here a b c c y,
    h.shine_plain i⟩

omit [IntegrationTheory] [RibbonTheory] [FilterTheory] [TransferTheory] [ElemTheory] [Book] [WGeo.Prime] [Through] [Deck] [Cusp] in
theorem streak_flat (i) :
    streak (token p i 0) (width i 0) (p.U 0 i) (p.U 0 i) = 0 := by
  obtain ⟨_, u⟩ := h.uniform
  funext y φ
  refine streak_zero ((h.flat i).band φ) ?_ y
  rw [h.state_flat]
  exact u.real i

theorem dazzle_film (e : i ∈ active false) (j) :
    FilmPair p (dazzle (p.front 0).base (col i) j) 0 := by
  rw [dazzle, fm i (used p e), fs e, fu i (used p e)]
  refine ⟨?_, ?_, fun _ _ => rfl⟩
  · have k := h.reel_kin (used p e)
    rw [← h.streak_flat i]
    exact streak_twin k.money k.width' k.body k.body mar_valid (by decide)
  · intro y φ
    obtain ⟨a, b, c⟩ := h.half_turn i φ
    exact streak_here a b c c y

theorem q_film :
    FilmPair p ((p.front 0).paint 0 0) (broad p 0) := by
  rw [h.painted]
  exact .sum fun _ e => .sum fun _ _ => h.shine_film e

theorem signed_film :
    FilmPair p ((p.front 0).paintU 0 0)
      (∑i ∈ active false, ∑ _j:Fin 2, i.σ • shine p 0 i) := by
  rw [(h.cast 0).paintU]
  refine .sum fun i e => .sum fun j _ => ?_
  rw [fb (used p e), shine_eq e]
  exact (h.shine_film e).sign i

theorem l_film :
    FilmPair p ((p.front 0).paintL 0 0) 0 := by
  rw [(h.cast 0).paintL]
  exact .zeros fun _ e => .zeros fun j _ => h.dazzle_film e j

theorem poster : Picture p (p.front 0) (kick p 0) (center p) where
  paint := h.q_film.tune
  u := h.signed_film.tune
  l := h.l_film.tune
  rise := h.l_film.rise
  center := h.centered.lifts
  support a := by_contra fun n => a ((Run.reg h.quiet_twin.right.broad_static).off n _)
  even y := h.quiet_twin.right.broad_even y 0
  value y φ := by
    rw [h.painted, center, ← h.quiet_twin.right.broad_plain y φ]
    exact (Run.value (broad_sub fun _ e => h.against e) y φ).mono haze_le_thin
  traceU := by
    rw [h.trailQ]
    exact FrameOK.sum fun _ e => FrameOK.sum fun j _ => (h.traces e j).1
  traceL := by
    rw [h.trailL]
    exact FrameOK.sum fun _ e => FrameOK.sum fun j _ => (h.traces e j).2
  accent := h.accent_total

end Good

/-! ## Assembly -/

theorem poster [KCartDiff] [FourierTheory] [QuadTheory]
    [KIPTheory] [SobTheory] [ForceTheory] [Point.Spectral] [Point.Kernel] [CLogTheory] :
    Poster where
  picture h := ⟨_, Good.poster h⟩
  sonata := Marginal.sonata

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Mem.Dens.poster

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Dens
