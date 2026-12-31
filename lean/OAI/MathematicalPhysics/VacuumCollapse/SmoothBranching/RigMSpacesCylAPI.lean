module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RigMSpacesMetric
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Integrals

/-!
# Spacetime estimates on cylinders — Mf

Downstream contract `CylAPI`; use `(spaces hb).lemma ...`,
where `hb : Zoom.subp ≤ B`. The torus packet API is in
`Base`, trace/Strichartz in `WaveAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace Rig.Spaces
open scoped VacuumCollapse.Extensions.Matrix

open MeasureTheory Set Micro Cyl Gauge Ultra Zoom
open scoped ContDiff Matrix Matrix.Norms.Elementwise

sb_fix_matrix

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Second-order part up to sign. -/
def traceBox (a : Coeff) (u : V 4 → E) (x : V 4) : E :=
  ∑ i, ∑ j, a x i j • pd i (pd j u) x

/-- Jet size at scale δ. -/
def zoomJet (δ : ℝ) (n : ℕ) (u : V 4 → E) (x : V 4) : ℝ :=
  jnorm n (fun y => u (x + δ • y)) 0

abbrev ringVol := volume.restrict ringSet

section

variable [Zoom] [Depth]

/-- Jet sizes pay for atom tests on a patch. -/
def Pays (B : Budget) (n : ℕ) (a : Hy Coeff) (u : Hy (V 4 → E)) (P : Hy ℝ) : Prop :=
  ∀ ⦃k m : Hy ℝ⦄ ⦃z : Hy (V 4 → ℝ)⦄, Ev (Atom a 4 k m z) →
    (∫ x, |z x| * zoomJet r n u x ∂ringVol) ≲[B] P

/-- Jet sup bound P and gain √r in mixed norm L²(time) L∞(space)
on one patch. -/
structure Boost (B : Budget) (n : ℕ) (u : Hy (V 4 → E)) (P : Hy ℝ) : Prop where
  sup {x : Hy (V 4)} (hx : Ev (x ∈ ringSet)) : zoomJet r n u x ≲[B] P
  str : ∃ f : Hy (ℝ → ℝ), Ev (Continuous f) ∧ f ≲g[B, L2 volume] P * √r ∧
    Ev (∀ x ∈ ringSet, zoomJet r n u x ≤ f (x 0))

end

local notation "Fld(" E ")" => Hy (V 4 → E)
local notation "GG(" E ")" => Gauge (V 4 → E)
local notation "Met" => Hy Coeff
local notation "Wgt" => Hy (ℝ → ℝ)

/-- Localization both ways. -/
structure Bridge (B : Budget) (G : Hy GG(E)) (T : Hy (ℤ → GG(E))) : Prop where
  look {η} (hη : TestMask η) {u : Fld(E)} {A : Hy ℝ} (h : u ≲g[B, G] A) (j : Hy ℤ) :
    look j η u ≲g[B, T j] A
  patch {η} (hη : TestMask η) {j : Hy ℤ} {u : Fld(E)} {A : Hy ℝ} (h : u ≲g[B, T j] A) :
    patch j η u ≲g[B, G] A
  patchSum {η} (hη : TestMask η) {v : Hy (ℤ → V 4 → E)} {A : Hy ℝ}
      (h : ∀ j : Hy ℤ, v j ≲g[B, T j] A) :
    patchSum η v ≲g[B, G] A

/-- Cost for low pass: it suffices to compare weights at low frequencies.
Similarly high. -/
structure SmoothPair [FiniteDimensional ℝ E] (B : Budget)
    (w v : Wgt) (G H : Hy GG(E)) : Prop where
  low {u : Fld(E)} {A C L : Hy ℝ} (hu : u ≲g[B, G] A) (hl : Ev (1 ≤ L))
      (h : ∀ k : Hy ℝ, Ev (1 ≤ k) → Ev (k ≤ L) → v k ≲[B] C * w k) :
    cylLow L u ≲g[B, H] C * A
  high {u : Fld(E)} {A C L : Hy ℝ} (hu : u ≲g[B, G] A) (hl : Ev (1 ≤ L))
      (h : ∀ k : Hy ℝ, Ev (L ≤ k) → v k ≲[B] C * w k) :
    u - cylLow L u ≲g[B, H] C * A

/-- Upper semicontinuity with varying metric. -/
def Upper (G : Coeff → GG(E)) (g : Coeff) (n : ℕ) : Prop :=
  ∀ u, (cdGauge n).mem u → ∀ R, G g u R → ∀ ε > 0, ∃ δ > 0, ∀ g' u',
    cdGauge n (g' - g) δ → cdGauge n (u' - u) δ → G g' u' (R+ε)

/-- Pair price weights. A little spare tau decay covers all log losses. -/
def DualWeight [Zoom] [Depth] (B : Budget) (w v : Wgt) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ k : Hy ℝ, Ev (1 ≤ k) → tw r ε k ≲[B] w k * v k

/-- Localization and calculus. -/
structure LocalKit [Zoom] [Depth]
    (B : Budget) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : Prop where
  y_bridge {g : Met} {w : Wgt} (hg : GoodMetric g) (hw : Moderate w) :
    Bridge (E := E) B (Y g w) (fun j => Yt (torInv g j) w)
  x_bridge {g : Met} {w : Wgt} (hg : GoodMetric g) (hw : Moderate w) :
    Bridge (E := E) B (X g w) (fun j => Xt (torInv g j) w)
  h_bridge {s : ℝ} {w : Wgt} (hw : Moderate w) :
    Bridge (E := E) B (H s w) (fun _ => Ht s w)

  yt_mul {a : Met} {w : Wgt} (ha : Macro a) (hw : Moderate w)
      {u : Fld(E)} {A : Hy ℝ} (h : u ≲g[B, Yt a w] A)
      {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      {L : Fld(E →L[ℝ] F)} (hL : MacField L) :
    (fun x => L x (u x)) ≲g[B, Yt a w] A
  xt_mul {a : Met} {w : Wgt} (ha : Macro a) (hw : Moderate w)
      {u : Fld(E)} {A : Hy ℝ} (h : u ≲g[B, Xt a w] A)
      {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      {L : Fld(E →L[ℝ] F)} (hL : MacField L) :
    (fun x => L x (u x)) ≲g[B, Xt a w] A
  y_mul {g : Met} {w : Wgt} (hg : GoodMetric g) (hw : Moderate w)
      {u : Fld(E)} {A : Hy ℝ} (h : u ≲g[B, Y g w] A)
      {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      {L : Fld(E →L[ℝ] F)} (hL : Mac L) :
    (fun x => L x (u x)) ≲g[B, Y g w] A
  x_mul {g : Met} {w : Wgt} (hg : GoodMetric g) (hw : Moderate w)
      {u : Fld(E)} {A : Hy ℝ} (h : u ≲g[B, X g w] A)
      {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      {L : Fld(E →L[ℝ] F)} (hL : Mac L) :
    (fun x => L x (u x)) ≲g[B, X g w] A
  h_mul {s : ℝ} {w : Wgt} (hw : Moderate w)
      {u : Fld(E)} {A : Hy ℝ} (h : u ≲g[B, H s w] A)
      {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      {L : Fld(E →L[ℝ] F)} (hL : Mac L) :
    (fun x => L x (u x)) ≲g[B, H s w] A

  yt_pd {a : Met} {w : Wgt} (ha : Macro a) (hw : Moderate w)
      {u : Fld(E)} {A : Hy ℝ} (h : u ≲g[B, Yt a w] A)
      (hc : Ev (ContDiff ℝ 1 u)) (i : Fin 4) :
    pd i u ≲g[B, Yt a (fun k => w k / k)] A
  xt_pd {a : Met} {w : Wgt} (ha : Macro a) (hw : Moderate w)
      {u : Fld(E)} {A : Hy ℝ} (h : u ≲g[B, Xt a w] A)
      (hc : Ev (ContDiff ℝ 3 u)) (i : Fin 4) :
    pd i u ≲g[B, Xt a (fun k => w k / k)] A
  y_rpd {g : Met} {w : Wgt} (hg : GoodMetric g) (hw : Moderate w)
      {u : Fld(E)} {A : Hy ℝ} (h : u ≲g[B, Y g w] A)
      (hc : Ev (IsCd 1 u)) (i : Fin 4) :
    rpd i u ≲g[B, Y g (fun k => w k / k)] A
  x_rpd {g : Met} {w : Wgt} (hg : GoodMetric g) (hw : Moderate w)
      {u : Fld(E)} {A : Hy ℝ} (h : u ≲g[B, X g w] A)
      (hc : Ev (IsCd 3 u)) (i : Fin 4) :
    rpd i u ≲g[B, X g (fun k => w k / k)] A
  h_rpd {s : ℝ} {w : Wgt} (hw : Moderate w)
      {u : Fld(E)} {A : Hy ℝ} (h : u ≲g[B, H s w] A)
      (hc : Ev (IsCd 1 u)) (i : Fin 4) :
    rpd i u ≲g[B, H (s-1) w] A

  y_smooth {g : Met} {w v : Wgt} (hg : GoodMetric g) (hw : Moderate w) (hv : Moderate v) :
    SmoothPair (E := E) B w v (Y g w) (Y g v)
  x_smooth {g : Met} {w v : Wgt} (hg : GoodMetric g) (hw : Moderate w) (hv : Moderate v) :
    SmoothPair (E := E) B w v (X g w) (X g v)
  h_smooth {s : ℝ} {w v : Wgt} (hw : Moderate w) (hv : Moderate v) :
    SmoothPair (E := E) B w v (H s w) (H s v)

  h_raise {s : ℝ} {w : Wgt} (hw : Moderate w)
      {u : Fld(E)} {A : Hy ℝ} (h : u ≲g[B, H s w] A) (hc : Ev (IsCd 1 u))
      (hd : ∀ i : Fin 4, rpd i u ≲g[B, H s w] A) :
    u ≲g[B, H (s+1) w] A

  yt_ht {a : Met} {w : Wgt} (ha : Macro a) (hw : Moderate w)
      {u : Fld(E)} {A : Hy ℝ} (h : u ≲g[B, Yt a w] A) :
    u ≲g[B, Ht (-1) w] A
  y_h {g : Met} {w : Wgt} (hg : GoodMetric g) (hw : Moderate w)
      {u : Fld(E)} {A : Hy ℝ} (h : u ≲g[B, Y g w] A) :
    u ≲g[B, H (-1) w] A
  ht_xt {a : Met} {w : Wgt} (ha : Macro a) (hw : Moderate w)
      {u : Fld(E)} {A : Hy ℝ} (h : u ≲g[B, Ht 1 w] A)
      (hc : Ev (ContDiff ℝ 2 u)) :
    u ≲g[B, Xt a w] A
  h_x {g : Met} {w : Wgt} (hg : GoodMetric g) (hw : Moderate w)
      {u : Fld(E)} {A : Hy ℝ} (h : u ≲g[B, H 1 w] A)
      (hc : Ev (IsCd 2 u)) :
    u ≲g[B, X g w] A

/-- Sobolev comparisons, interpolation, and regularity. -/
structure RegularKit [Zoom] [Depth]
    (B : Budget) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : Prop where
  loc_h {s : ℝ} {u : Fld(E)} {A : Hy ℝ} (h : u ≲g[B, loc (sob s)] A) :
    u ≲g[B, H s 1] A
  h_loc {s t : ℝ} {u : Fld(E)} {A : Hy ℝ} (h : u ≲g[B, H s 1] A) (hst : t < s) :
    u ≲g[B, loc (sob t)] A
  cd_h {n : ℕ} {u : Fld(E)} {A : Hy ℝ} (h : u ≲g[B, cdGauge n] A) :
    u ≲g[B, H n 1] A
  h_cd {s : ℝ} {n : ℕ} {u : Fld(E)} {A : Hy ℝ} (h : u ≲g[B, H s 1] A)
      (hs : n + 2 < s) :
    u ≲g[B, cdGauge n] A
  interpolate {w : Wgt} (hw : Moderate w)
      {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      {s t : ℝ} {A : Hy ℝ}
      (L : Hy ((V 4 → E) →ₗ[ℝ] (V 4 → F)))
      (h : ∀ d : ℝ, ⇑L ≲g[B, (loc (sob (s+d))).op (loc (sob (t+d)))] A) :
    ⇑L ≲g[B, (H s w).op (H t w)] A
  x_upper {g : Met} {w : Wgt} (hg : GoodMetric g) (hw : Moderate w)
      (n : ℕ) {A : Hy ℝ} (ha : ∀ k : Hy ℝ, Ev (1 ≤ k) → w k ≲[B] A * k^n) :
    Ev (Upper (E := E) (fun g' => X g' w) g (n+10))
  y_upper {g : Met} {w : Wgt} (hg : GoodMetric g) (hw : Moderate w)
      (n : ℕ) {A : Hy ℝ} (ha : ∀ k : Hy ℝ, Ev (1 ≤ k) → w k ≲[B] A * k^n) :
    Ev (Upper (E := E) (fun g' => Y g' w) g (n+10))

/-- Two-field pairing estimates; no echo needed. -/
structure PairKit [Zoom] [Depth]
    (B : Budget) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : Prop where
  xy {g : Met} {w v : Wgt} (hg : GoodMetric g) (hw : Moderate w) (hv : Moderate v)
      {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      {u : Fld(E)} {f : Fld(F)} {A D : Hy ℝ}
      (hu : u ≲g[B, X g w] A) (hf : f ≲g[B, Y g v] D)
      (hd : DualWeight B w v)
      (L : E →L[ℝ] F →L[ℝ] ℝ) (p : Hy ℕ) :
    pInt p (fun x => L (u x) (f x)) ≲[B] p * A * D
  hh {s : ℝ} {w v : Wgt} (hw : Moderate w) (hv : Moderate v)
      {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      {u : Fld(E)} {f : Fld(F)} {A D : Hy ℝ}
      (hu : u ≲g[B, H s w] A) (hf : f ≲g[B, H (-s) v] D)
      (hd : DualWeight B w v)
      (L : E →L[ℝ] F →L[ℝ] ℝ) (p : Hy ℕ) :
    pInt p (fun x => L (u x) (f x)) ≲[B] p * A * D

/-- Patch criteria and sharper embeddings using packet bounds.
Here r is Zoom.r throughout. -/
structure SharpKit [Zoom] [Depth]
    (B : Budget) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : Prop where
  y_criterion {g : Met} (hg : GoodMetric g)
      (n : ℕ) {u : Fld(E)} (hc : Ev (IsCd n u)) {P : Hy ℝ}
      (h : ∀ j : Hy ℤ, Pays B n (torInv g j) (recenter j u) P) :
    u ≲g[B, Y g (tw r n)] P
  h_criterion (n : ℕ) {u : Fld(E)} (hc : Ev (IsCd n u)) {P : Hy ℝ}
      (h : ∀ j : Hy ℤ, Pays B n 0 (recenter j u) P) :
    u ≲g[B, H (-(1/2)) (tw r n)] P
  x_criterion {g : Met} (hg : GoodMetric g)
      (n : ℕ) {u : Fld(E)} (hc : Ev (IsCd (n+2 : ℕ) u)) {P : Hy ℝ}
      (h : ∀ j : Hy ℤ, Pays B n 0 (recenter j u) P)
      (hd : ∀ (j : Hy ℤ) (i : Fin 4), Pays B n 0 (pd i (recenter j u)) P)
      (hb : ∀ j : Hy ℤ, Pays B n (torInv g j)
        (traceBox (recenter j g)⁻¹ (recenter j u)) P) :
    u ≲g[B, X g (tw r n)] P
  x_focus {g : Met} (hg : GoodMetric g)
      (n : ℕ) {u : Fld(E)} (hc : Ev (IsCd (n+2 : ℕ) u)) {P : Hy ℝ}
      (h : ∀ j : Hy ℤ, zoomJet r (n+1) (recenter j u) ≲g[B, L2 ringVol] P)
      (hb : ∀ j : Hy ℤ,
        zoomJet r n (traceBox (recenter j g)⁻¹ (recenter j u)) ≲g[B, L2 ringVol] P/r) :
    u ≲g[B, X g (tw r n)] P / √r
  x_boost {g : Met} (hg : GoodMetric g)
      (n : ℕ) {u : Fld(E)} (hc : Ev (IsCd (n+2 : ℕ) u)) {P : Hy ℝ}
      (h : u ≲g[B, X g (tw r (n+2))] P) (j : Hy ℤ) :
    Boost B n (recenter j u) (P/r)
  h_boost (n : ℕ) {u : Fld(E)} (hc : Ev (IsCd n u)) {P : Hy ℝ}
      (h : u ≲g[B, H (3/2) (tw r (n+2))] P) (j : Hy ℤ) :
    Boost B n (recenter j u) (P / √r)
  x_critical {g : Met} (hg : GoodMetric g)
      {u : Fld(E)} (hc : Ev (IsCd 3 u)) {P : Hy ℝ}
      (h : u ≲g[B, X g (tw r 3)] P) (j : Hy ℤ) :
    (∫ x in ringSet, ‖fderiv ℝ (recenter j u) x‖ ^ 4) ≲[B] (P/r)^4

structure SpaceKit [Zoom] [Depth]
    (B : Budget) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : Prop
    extends LocalKit B E, RegularKit B E, PairKit B E, SharpKit B E

class CylAPI : Prop where
  spaces [Zoom] [Depth] [Early] [Slow]
      {B : Budget} (hb : subp ≤ B)
      {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    SpaceKit B E
  cylLow_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E]
      {L : ℝ} (hl : 1 ≤ L) {u : V 4 → E} (hc : IsCd 0 u) :
    IsCd ∞ (cylLow L u)

export CylAPI (spaces cylLow_smooth)

/-! ## Periodizing localized inputs -/

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.EvValid.sumByCard
    {F ι : Hy (Type*)} [∀ [UIdx], AddCommGroup F] [∀ [UIdx], Module ℝ F]
    [∀ [UIdx], Nonempty ι] {p : [UIdx] → Gauge F} (hp : EvValid p)
    {R : Hy ℝ → Hy ℝ → Prop} {B : Budget} [GRel R B]
    {s : [UIdx] → Finset ι} {x : [UIdx] → ι → F} {A : Hy ℝ}
    (h : ∀ i : ([UIdx] → ι), Ev (i ∈ s) → GBound R p (x i) A) :
    GBound R p (∑ i ∈ s, x i) ((s.card : ℝ) * A) := by
  obtain ⟨t, ht, _, h⟩ := hp.uniform_const _ _ _ h
  refine ⟨(s.card : ℝ)*t, ?_, GRel.mul_right (.refl _) ht⟩
  filter_upwards [h, hp] with i hi hp
  simpa only [Finset.sum_const, nsmul_eq_mul] using hp.sum hi

lemma cyl_twist_ball {K : Set (V 4)} (hc : IsCompact K) (hz : 0 ∉ K) :
    ∃ C : ℝ, ∀ (p : ℕ), 0 < p → ∀ (z : Circle) (k : ℤ)
      (G : ℤ → GG(E)), (∀ j, (G j).Valid) → (∀ j m : ℤ, G (j - m*p) = G j) →
      ∀ (u : Fin 2 → V 4 → E), (∀ i, Function.support (recenter k (u i)) ⊆ K) →
        ∀ A, (∀ i, cyl G (u i) A) → ∀ i, cyl G (twistSum p z u i) (C*A) := by
  obtain ⟨N, hN⟩ := look_twistSum (E := E) hc hz TestMask.spot_in.toMask.annular
  refine ⟨N*2, fun p hp z k G gv gp u us A hu i => ?_⟩
  refine ⟨twistSum_at_zero p z (fun i => (hu i).1) i, fun j => ?_⟩
  obtain ⟨t, ht, he⟩ := hN p hp (j-k)
  specialize he z _ us i
  simp only [twistSum_recenter, look_recenter, look_twShift, sub_add_cancel,
    show ∀ m : ℤ, j-k-m+k=j-m from fun _ => by omega] at he
  have hA := (cyl_valid gv).nonneg (hu i)
  unfold spot
  rw [he]
  refine (gv j).mono ((gv j).sum (b := fun _ => 2*A) (fun m _ => ?_)) ?_
  · simpa [spot] using cscale_ball (gv j) (r := A)
      (u := fun i => spot (j - m*p) (u i)) (fun i => by rw [← gp j m]; exact (hu i).2 _)
      (z^m : Circle) i
  · simp
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (by positivity)

lemma ev_std_finite {ι : Type*} [Finite ι] (i : Hy ι) : ∃ j : ι, Ev (i = j) :=
  std_zero_iff.mp <| (Std.const univ).of_mem_finite
    (.of_forall (finite_univ)) (.of_forall trivial)

section

variable {u : Hy (Fin 2 → V 4 → E)}
  {R : Hy ℝ → Hy ℝ → Prop} {B : Budget} [hr : GRel R B]
  {A : Hy ℝ} {K : Set (V 4)} (hc : IsCompact K) (hz : 0 ∉ K) (k : Hy ℤ)
  (hs : Ev (∀ i, Function.support (recenter k (u i)) ⊆ K))
  {p : Hy ℕ} (hp : Ev (0 < p)) (z : Hy Circle)

include hr hc hz hs hp

lemma cyl_twist {G : Hy (ℤ → GG(E))}
    (gv : Ev (∀ j, (G j).Valid)) (gp : Ev (∀ j m : ℤ, G (j - m*p) = G j))
    (h : ∀ i : Fin 2, GBound R (cyl G) (u i) A) (i : Fin 2) :
    GBound R (cyl G) (twistSum p z u i) A := by
  obtain ⟨C, hC⟩ := cyl_twist_ball (E := E) hc hz
  have v : EvValid (cyl G) := gv.mono fun g => cyl_valid g
  obtain ⟨t, ht, _, h⟩ := v.uniform_const (fun _ => True) u A (fun j _ => by
    obtain ⟨l, he⟩ := ev_std_finite j
    exact (h l).congr (he.mono fun e => congrArg u e.symm))
  refine ⟨C*t, ?_, ?_⟩
  · filter_upwards [hp, gv, gp, hs, h] with _ hp gv gp hs h
    exact hC p hp z k G gv gp u hs t (fun l => h l trivial) i
  · simpa only [one_mul] using GRel.mul_right (.const C) ht

variable {s : Hy ℝ} {w : Hy (ℝ → ℝ)} {g : Hy Coeff}

lemma h_twist (h : ∀ i : Fin 2, GBound R (H s w) (u i) A) (i : Fin 2) :
    GBound R (H s w) (twistSum p z u i) A :=
  cyl_twist hc hz k hs hp z (G := fun _ => Ht s w)
    (.of_forall fun _ => ht_valid) (.of_forall fun _ _ => rfl) h i

omit hr hc hz hs hp in
lemma torInv_echo {p' : ℕ} {g' : Coeff} (he : Echo p' g') (j m : ℤ) :
    torInv g' (j - m*p') = torInv g' j := by
  have eq : recenter (-m*p') g' = g' := funext (he.int_mul _)
  rw [sub_eq_add_neg, ← neg_mul, ← torInv_recenter, eq]

lemma x_twist (he : Ev (Echo p g)) (h : ∀ i : Fin 2, GBound R (X g w) (u i) A) (i : Fin 2) :
    GBound R (X g w) (twistSum p z u i) A := by
  refine cyl_twist hc hz k hs hp z (G := fun j => Xt (torInv g j) w)
    (.of_forall fun _ => xt_valid) ?_ h i
  filter_upwards [he] with _ he j m using congrArg (fun a => Xt a w) (torInv_echo he j m)

lemma y_twist (he : Ev (Echo p g)) (h : ∀ i : Fin 2, GBound R (Y g w) (u i) A) (i : Fin 2) :
    GBound R (Y g w) (twistSum p z u i) A := by
  refine cyl_twist hc hz k hs hp z (G := fun j => Yt (torInv g j) w)
    (.of_forall fun _ => yt_valid) ?_ h i
  filter_upwards [he] with _ he j m using congrArg (fun a => Yt a w) (torInv_echo he j m)

end

/-! ## Corollaries -/

namespace SpaceKit

variable [Zoom] [Depth] [FiniteDimensional ℝ E]
  {B : Budget} (S : SpaceKit B E) {w : Hy (ℝ → ℝ)} {g : Hy Coeff}
  {u : Hy (V 4 → E)} {A D : Hy ℝ} {n : ℕ}

include S

lemma cd_to_h {s : ℝ} (h : u ≲g[B, cdGauge n] A)
    (hw : ∀ k : Hy ℝ, Ev (1 ≤ k) → k^s * w k ≲[B] D * k^(n : ℝ)) :
    u ≲g[B, H s w] D * A :=
  (S.cd_h h).hCompare fun k hk => by simpa using hw k hk

lemma h_to_cd {s : ℝ} (h : u ≲g[B, H s w] A)
    (hw : ∀ k : Hy ℝ, Ev (1 ≤ k) → k^((n:ℝ)+5/2) ≲[B] D * k^s * w k) :
    u ≲g[B, cdGauge n] D * A :=
  S.h_cd (h.hCompare fun k hk => by simpa using hw k hk)
    (s := (n:ℝ)+5/2) (by linarith)

lemma cd_to_y (h : u ≲g[B, cdGauge n] A)
    (hw : ∀ k : Hy ℝ, Ev (1 ≤ k) → k^(-(1/2):ℝ) * w k ≲[B] D * k^(n:ℝ)) :
    u ≲g[B, Y g w] D * A :=
  (S.cd_to_h h hw).hToY

lemma cd_to_x (hg : GoodMetric g) (mw : Moderate w)
    (h : u ≲g[B, cdGauge n] A) (hn : 2 ≤ n)
    (hw : ∀ k : Hy ℝ, Ev (1 ≤ k) → k * w k ≲[B] D * k^(n:ℝ)) :
    u ≲g[B, X g w] D * A := by
  refine S.h_x hg mw (S.cd_to_h h fun k hk => by simpa using hw k hk) ?_
  filter_upwards [h.mem] with _ h
  obtain ⟨_, h⟩ := h
  exact h.isCd.of_le (by exact_mod_cast hn)

lemma x_to_cd (h : u ≲g[B, X g w] A)
    (hw : ∀ k : Hy ℝ, Ev (1 ≤ k) → k^((n:ℝ)+5/2) ≲[B] D * k^(1/2:ℝ) * w k) :
    u ≲g[B, cdGauge n] D * A :=
  S.h_to_cd h.xH hw

lemma y_to_cd (hg : GoodMetric g) (mw : Moderate w) (h : u ≲g[B, Y g w] A)
    (hw : ∀ k : Hy ℝ, Ev (1 ≤ k) → k^((n:ℝ)+5/2) ≲[B] D * k^(-1:ℝ) * w k) :
    u ≲g[B, cdGauge n] D * A :=
  S.h_to_cd (S.y_h hg mw h) hw

end SpaceKit

section
open scoped Ultra.Grow

variable [Zoom] {w : Hy (ℝ → ℝ)}

lemma Moderate.polynomial (hw : Moderate w) :
    ∃ n : ℕ, ∀ k : Hy ℝ, Ev (1 ≤ k) → w k ≲[subp] w 1 * k^(n:ℝ) := by
  obtain ⟨t, ht, h⟩ := hw.order
  obtain ⟨n, hn⟩ := exists_nat_ge t
  refine ⟨n, fun k hk => (h hk (.of_forall le_rfl)).trans ?_⟩
  have e : k/1 + 1/k ≲[subp] k := by ugrow [hk]
  have f := e.rpow (powers0 _) (.const t) (.of_forall ht) (by ugrow [hk])
  have g : k ^ t ≲[subp] k ^ (n:ℝ) := by
    refine subp.of_bound (.of_abs_le ?_)
    filter_upwards [hk] with i h
    simp only [abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans h) _)]
    exact Real.rpow_le_rpow_of_exponent_le h hn
  ugrow [f, g]

variable [Depth] [Early] [Slow] [FiniteDimensional ℝ E]
  {u : Hy (V 4 → E)} {g : Hy Coeff}

omit [Early] [Slow] in
private lemma fine_hgeb (S : SpaceKit subp E) (hu : Fine u) (hw : Moderate w) (s : ℝ) :
    ∃ A : Hy ℝ, u ≲g[subp, H s w] A := by
  obtain ⟨n, hn⟩ := ((Moderate.id.rpow s).mul hw).polynomial
  obtain ⟨A, h⟩ := ev_exists.mp (hu n)
  exact ⟨_, S.cd_to_h (.of_ball h) hn⟩

lemma Fine.h_mem [CylAPI] (hu : Fine u) (hw : Moderate w) (s : ℝ) :
    Ev ((H s w).mem u) :=
  (fine_hgeb (spaces le_rfl) hu hw s).choose_spec.mem

lemma Fine.y_mem [CylAPI] (hu : Fine u) (hw : Moderate w) : Ev ((Y g w).mem u) := by
  obtain ⟨_, h⟩ := fine_hgeb (spaces le_rfl) hu hw (-(1/2))
  exact h.hToY.mem

lemma Fine.x_mem [CylAPI] (hu : Fine u) (hw : Moderate w) (hg : GoodMetric g) :
    Ev ((X g w).mem u) := by
  obtain ⟨_, h⟩ := fine_hgeb (spaces le_rfl) hu hw 1
  exact ((spaces le_rfl).h_x hg hw h (hu.isCd 2)).mem

end

section

variable [Zoom] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : Hy (V 4 → E)}

lemma Mac.clm (h : Mac f) (L : E →L[ℝ] F) : Mac (L ∘ f) := by
  intro n
  obtain ⟨a, ha, b⟩ := h n
  exact ⟨‖L‖ * a, ha.mono (fun ha => CdBall.clm_comp ha L),
    by simpa only [one_mul] using (Budget.Bound.const ‖L‖).mul b⟩

lemma MacField.clm (h : MacField f) (L : E →L[ℝ] F) : MacField (L ∘ f) :=
  ⟨h.per.mono (fun hp x y => congrArg L (hp x y)), fun x => (h.jet x).map L⟩

end

namespace SpaceKit

variable [Zoom] [Depth] [FiniteDimensional ℝ E]
  {B : Budget} (S : SpaceKit B E)
  {u : Hy (V 4 → E)} {A : Hy ℝ} {f : Hy (V 4 → ℝ)}

include S

lemma yt_smul {a : Met} {w : Wgt} (ha : Macro a) (hw : Moderate w) (h : u ≲g[B, Yt a w] A)
    (hf : MacField f) : f • u ≲g[B, Yt a w] A :=
  S.yt_mul ha hw h (hf.clm (ContinuousLinearMap.lsmul ℝ ℝ))

lemma xt_smul {a : Met} {w : Wgt} (ha : Macro a) (hw : Moderate w) (h : u ≲g[B, Xt a w] A)
    (hf : MacField f) : f • u ≲g[B, Xt a w] A :=
  S.xt_mul ha hw h (hf.clm (ContinuousLinearMap.lsmul ℝ ℝ))

lemma y_smul {g : Met} {w : Wgt} (hg : GoodMetric g) (hw : Moderate w) (h : u ≲g[B, Y g w] A)
    (hf : Mac f) : f • u ≲g[B, Y g w] A :=
  S.y_mul hg hw h (hf.clm (ContinuousLinearMap.lsmul ℝ ℝ))

lemma x_smul {g : Met} {w : Wgt} (hg : GoodMetric g) (hw : Moderate w) (h : u ≲g[B, X g w] A)
    (hf : Mac f) : f • u ≲g[B, X g w] A :=
  S.x_mul hg hw h (hf.clm (ContinuousLinearMap.lsmul ℝ ℝ))

lemma h_smul {s : ℝ} {w : Wgt} (hw : Moderate w) (h : u ≲g[B, H s w] A)
    (hf : Mac f) : f • u ≲g[B, H s w] A :=
  S.h_mul hw h (hf.clm (ContinuousLinearMap.lsmul ℝ ℝ))

end SpaceKit

end Rig.Spaces

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
