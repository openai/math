module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.HearTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Tone
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab.WBaseDetuneAPI

/-!
# Equations on fields with radial weights

For ADS qscreen. Between

* the outer face problem (singular, mass parameter zero), and
* the matched (two-ended) problem (mass parameter positive).

Calculus correct also in this form with mass parameter exactly zero. We
track tensor symmetries, gauge constraints in the collar, wall-jet conditions,
and also families including orbit agreement. In the Jacobi problem
we can use a regular solution on the whole cylinder as base (`Master`);
but the base can also be a general metric of the class `Song`.

Equations refer to **unweighted** fields: weights track allowed singularities,
and naturally also derivative losses. Estimates include those in the outer
band `X ≥ 1` (X the scaled radius `xRat`), which don't pay derivative width
losses of the body-scale profile.

In this file: interface `ToneTheory`. Use `hs.tones hm` given a valid scope
for this calculus (`hs : S.Strike j`) and an allowed mass (`hm : Mass m`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Lab Echo Hear

variable [Request] [Design] [Block] [Loom]
variable {X R : Type}

/-- We use the detuned equations on shells with inner radius r:
at positive mass just take the gate; for the outer face use any positive radius. -/
def ToneSpan (m r : K) : Prop :=
  (m = ftn ∧ r = gate) ∨ (m = 0 ∧ r ∈ Set.Ioo 0 1)

namespace Scope

variable (S : Scope X)

/-- Outer-band price for a field (typically unweighted). -/
def Margin {A : Type} [Prices A] (m : K) (j : ℝ) (t : K) (v : ℝ)
    (f : X → TField A) : Prop :=
  ∀ a ∈ S.F.dom, ∀ θ x, x ∈ fieldSet m →
    t ≤ xRat (S.F.strip a) j x → Price v (f a θ x)

/-- Paint onto the regular cylinder with a slightly stronger cutoff than crop. -/
def paint {A : Type} [SMul K A] (j : ℝ) (f : X → TField A) : X → TField A :=
  fun a θ x => mask (S.F.strip a) j x ^ 8 • f a θ x

abbrev bg : X → LabTen := Family.bg S.σ

abbrev snap : (X → LabTen) → X → LabTen := S.F.snap S.σ

abbrev dsnap : (X → LabTen) → (X → LabTen) → X → LabTen := S.F.dsnap S.σ

def drive (g : X → LabTen) : X → WallTen :=
  fun a => Lab.drive (S.σ a) (g a)

def mom (g : X → LabTen) : X → WallTen :=
  fun a => Lab.mom (S.σ a) (g a)

def res (g : X → LabTen) : X → LabTen :=
  fun a => Lab.res (S.σ a).ν (g a)

/-- Family cleaning condition, used together with `Song`. -/
def OnTune (g : X → LabTen) : Prop :=
  ∀ a ∈ S.F.dom, Clean (S.σ a).ν (g a)

/-- Timelike inner boundary. -/
def OnKey (m : K) (g : X → LabTen) : Prop :=
  ∀ r, ToneSpan m r → ∀ a ∈ S.F.dom, timelike r (g a)

/-- Loss budget (per operation); doesn't include losses of body-scale width. -/
abbrev bend : ℝ := 10 ^ 28 * S.F.k

variable [Reps X R]

/-- Our metric class. Difference from background is a `Line`;
determinant is close to that of empty space; the difference is
controlled more strongly on an outer band. -/
structure Song (m : K) (j w : ℝ) (g : X → LabTen) : Prop where
  line : S.Line m j 0 0 (g - S.bg)
  det : ∃ p : ℝ, 0 < p ∧ ∀ a ∈ S.F.dom, ∀ θ x, x ∈ fieldSet m →
    Price p ((g a θ x).det - (kBg x).det)
  outer : S.Margin m j (1 / 2) w (g - S.bg)

/-! ## Basic properties -/

section
variable {S} {m : K} {j v w : ℝ}
variable {g h : X → LabTen}

theorem Strike.run (h : S.Strike j) : S.F.Run S.σ :=
  ⟨h.family, { h.speed with price := h.fast }⟩

theorem Master.onTune (hg : S.Master w g) : S.OnTune g :=
  fun a ha => (hg.vac a ha).clean

theorem Master.mono (hg : S.Master w g) (hw : v ≤ w) : S.Master v g :=
  { hg with metric := hg.metric.mono hw }

theorem Song.mono (hg : S.Song m j w g) (hw : v ≤ w) : S.Song m j v g :=
  { hg with outer := fun a ha θ x hx hX => (hg.outer a ha θ x hx hX).mono hw }

theorem Lyric.field_zero (hh : S.Lyric m j 0 v h) : S.FieldOK m j v h := by
  simpa only [pitch_zero] using hh.field

/-! ### Face heat invariance -/

section
open Echo.Rays

theorem reset_atom (P : Plan) (j j' : Option ℝ) {x r ξ}
    (h : Atom { P with heat := j } x r ξ) :
    Atom { P with heat := j' } x r ξ := by
  obtain ⟨⟨p, s, e⟩, n, t, φ, x', y, z⟩ := h
  exact ⟨⟨p, s, e⟩, n, t, φ, x', y, z⟩

private theorem reset_brush (P : Plan) (j j' : Option ℝ) {ν u}
    (h : Plan.Brush { P with heat := j } ν u) :
    Plan.Brush { P with heat := j' } ν u := by
  intro x hx η hη
  obtain ⟨ι, s, r, ξ, ha, hν, hv⟩ := h x hx η hη
  exact ⟨ι, s, r, ξ, fun a ha' => reset_atom P j j' (ha a ha'), hν, hv⟩

theorem face_hot {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {f : X → WField A} :
    (S.hot j).Face v f ↔ S.F.Face v f := by
  constructor
  · intro hf i
    refine { hf i with face := fun a ha => ?_ }
    let g := (hf i).face a ha
    exact { g with
      brush := fun ν hν => reset_brush (S.F.plan a) (some j) (S.F.plan a).heat (g.brush ν hν) }
  · intro hf i
    refine { hf i with face := fun a ha => ?_ }
    let g := (hf i).face a ha
    exact { g with
      brush := fun ν hν => reset_brush (S.F.plan a) (S.F.plan a).heat (some j) (g.brush ν hν) }

end

theorem Hymn.signal_hot {p : X → WallTen} (hp : S.Hymn v p) (j : ℝ) :
    (S.hot j).Signal v p :=
  ⟨hp.signal, face_hot.mpr hp.face⟩

theorem Hymn.mono {p : X → WallTen} (hp : S.Hymn w p) (hw : v ≤ w) :
    S.Hymn v p :=
  { hp with face := hp.face.mono hw }

/-! ### Changing parameters -/

section
variable [HearTheory] {n : ℕ} {j' : ℝ}

theorem Strike.run_hot (h : S.Strike j) : (S.hot j).Run S.σ :=
  ⟨h.toValid.hot, ⟨h.fast, h.speed.lifts, h.speed.arc⟩⟩

theorem Strike.reheat (h : S.Strike j) (hj : Heat j') : S.Strike j' :=
  ⟨h.toValid.valid_heat hj, h.fast⟩

theorem Lyric.mono (h : S.Lyric m j n w g) (hw : v ≤ w) :
    S.Lyric m j n v g := { h with field := h.field.mono hw }

theorem Line.mono (h : S.Line m j n w g) (hw : v ≤ w) :
    S.Line m j n v g := { h with field := h.field.mono hw }

theorem Hold.mono (hh : S.Hold m j n w g h) (hw : v ≤ w) :
    S.Hold m j n v g h := { hh with field := hh.field.mono hw }

theorem Lyric.reheat (h : S.Lyric m j n v g) (hs : S.Valid j) (hm : Mass m)
    (hj : Heat j') (le : j ≤ j') : S.Lyric m j' n v g where
  field := h.field.adapt hs (hs.valid_heat hj) hm Adapt.reflect le
  symm := h.symm
  invt := h.invt

theorem Line.reheat (h : S.Line m j n v g) (hs : S.Valid j) (hm : Mass m)
    (hj : Heat j') (le : j ≤ j') : S.Line m j' n v g :=
  { h with toLyric := h.toLyric.reheat hs hm hj le }

theorem Hold.reheat (hh : S.Hold m j n v g h) (hs : S.Valid j) (hm : Mass m)
    (hj : Heat j') (le : j ≤ j') : S.Hold m j' n v g h :=
  { hh with toLine := hh.toLine.reheat hs hm hj le }

omit [Loom] [HearTheory] in
theorem fieldSet_subset_zero : fieldSet m ⊆ fieldSet 0 :=
  fun _ hx => ⟨hx.1, by rw [mul_zero]; exact hx.1.le, hx.2.2⟩

theorem Lyric.full (h : S.Lyric 0 j n v g) (hs : S.Valid j) :
    S.Lyric ftn j n v g where
  field := h.field.full hs
  symm a ha θ x hx := h.symm a ha θ x (fieldSet_subset_zero hx)
  invt a ha θ t x hx := h.invt a ha θ t x (fieldSet_subset_zero hx)

theorem Line.full (h : S.Line 0 j n v g) (hs : S.Valid j) :
    S.Line ftn j n v g :=
  { h with
    toLyric := h.toLyric.full hs
    radial := fun a ha θ x hx => h.radial a ha θ x (fieldSet_subset_zero hx) }

theorem Hold.full (hh : S.Hold 0 j n v g h) (hs : S.Valid j) :
    S.Hold ftn j n v g h :=
  { hh with toLine := hh.toLine.full hs }

theorem Lyric.raise (hg : S.Lyric m j n v g) (hs : S.Valid j) (hm : Mass m)
    {n'} (le : n ≤ n') : S.Lyric m j n' v g := by
  induction le with
  | refl => exact hg
  | @step i _ hi =>
    refine { hi with field := ?_ }
    have eq : pitch (i + 1) g = fun a θ x => rhoDisk x • pitch i g a θ x := by
      funext a θ x
      rw [pitch, pow_succ', pitch, mul_smul]
    rw [eq]
    simpa only [zero_add] using (FieldOK.rho hs hm).smul hi.field hs hm

theorem Line.raise (hg : S.Line m j n v g) (hs : S.Valid j) (hm : Mass m)
    {n'} (le : n ≤ n') : S.Line m j n' v g :=
  { hg with toLyric := hg.toLyric.raise hs hm le }

theorem Hold.raise (hh : S.Hold m j n v g h) (hs : S.Valid j) (hm : Mass m)
    {n'} (le : n ≤ n') : S.Hold m j n' v g h :=
  { hh with toLine := hh.toLine.raise hs hm le }

end

end

/-! ## Equation calculus -/

/--
The laws for a valid scope (`Strike`) and one of the two allowed masses.
-/
structure Tones (S : Scope X) (m : K) (j : ℝ) : Prop where
  /- Basic settings and regular solutions -/
  span {x} : x ∈ fieldSet m → ∃ r, ToneSpan m r ∧ x ∈ shell r 1
  det_field {g : X → LabTen} :
    S.FieldOK m j 0 g → S.FieldOK m j 0 (fun a θ x => (g a θ x).det)
  kBg_field : S.FieldOK m j 0 (fun _ _ => kBg)
  bg_close : ∀ a ∈ S.F.dom, ∀ θ x, x ∈ kTube →
    Price (reserve S.F.k) (S.bg a θ x - kBg x)
  bg_master (w) : S.Master w S.bg
  master_hot {w g} : S.Master w g → (S.hot j).Metric S.σ w g
  master_song {w g} : S.Master w g → 0 < w → S.Song m j w g
  master_key {w g} : S.Master w g → 0 < w → S.OnKey m g

  /- Fit on shells -/
  output {n v h r} :
    S.Lyric m j n v h → ToneSpan m r →
    ∀ a ∈ S.F.dom, Output r (h a)
  fit_line {n v h r} :
    S.Line m j n v h → ToneSpan m r →
    ∀ a ∈ S.F.dom, FitH (S.σ a) r (h a)
  fit_song {w g r} :
    S.Song m j w g → S.OnKey m g → ToneSpan m r →
    ∀ a ∈ S.F.dom, FitG (S.σ a) r (g a)

  /- Algebra -/
  add_lyric {n v f h} :
    S.Lyric m j n v f → S.Lyric m j n v h → S.Lyric m j n v (f + h)
  add_line {n v f h} :
    S.Line m j n v f → S.Line m j n v h → S.Line m j n v (f + h)
  add_hold {n v g f h} :
    S.Hold m j n v g f → S.Hold m j n v g h → S.Hold m j n v g (f + h)
  smul_lyric {n v f e} {c : K} :
    S.Lyric m j n v f → Price e c → S.Lyric m j n (e + v) (c • f)
  smul_line {n v f e} {c : K} :
    S.Line m j n v f → Price e c → S.Line m j n (e + v) (c • f)
  smul_hold {n v g f e} {c : K} :
    S.Hold m j n v g f → Price e c → S.Hold m j n (e + v) g (c • f)
  song_lyric {w g} : S.Song m j w g → S.Lyric m j 0 0 g
  zero_lyric {n v} : S.Lyric m j n v 0
  /-- For fields vanishing toward the wall. -/
  child {n v h} :
    S.Lyric m j n v h →
    (∀ a ∈ S.F.dom, ∀ θ x, x ∈ fieldSet m → 1 ≤ rhoDisk x → h a θ x = 0) →
    ∀ g, S.Hold m j n v g h ∧ ∀ a ∈ S.F.dom, S.dmom g h a = 0 ∧ S.dDrive h a = 0

  /- To and from the regular problem -/
  line_of_variation {v h} :
    (S.hot j).Variation S.σ v h →
    (∀ {a b r}, S.sync a b r → AgreeT r (h a) (h b) kTube) →
    S.Line m j 0 v h
  paint_lyric {n v f} :
    S.Lyric m j n v f → n ≤ 4 →
    S.Bulk j (v - S.bend) (S.paint j f) ∧
    (S.hot j).Source (v - S.bend) (S.paint j f)
  paint_line {n v f} :
    S.Line m j n v f → n ≤ 4 →
    (S.hot j).Variation S.σ (v - S.bend) (S.paint j f)
  paint_price {f : X → LabTen} {e} :
    S.Margin m j (1 / 2) e f → ∀ a ∈ S.F.dom, PriceT e (S.paint j f a)
  coef_paint (f : X → LabTen) :
    ∀ a ∈ S.F.dom, ∀ n, coef n (S.paint j f a) = coef n (f a)

  /- Wall operations -/
  drive {w g} :
    S.Song m j w g → toll S.F.k ≤ w → S.Hymn w (S.drive g)
  mom {w g} :
    S.Song m j w g → toll S.F.k ≤ w →
    S.Hymn (w - toll S.F.k) (S.mom g)
  dDrive {n v h} :
    S.Line m j n v h → n ≤ 4 → S.Hymn (v - S.bend) (S.dDrive h)
  dmom {n v h g} :
    S.Line m j n v h → n ≤ 4 →
    S.Song m j (toll S.F.k) g → S.Hymn (v - S.bend) (S.dmom g h)

  snap {w g} :
    S.Song m j w g → toll S.F.k ≤ w →
    S.Song m j (w - toll S.F.k / 10) (S.snap g) ∧
    S.OnTune (S.snap g) ∧
    ∀ a ∈ S.F.dom, S.drive (S.snap g) a = S.drive g a

  dsnap {n v h g} :
    S.Line m j n v h → n ≤ 4 →
    S.Song m j (toll S.F.k) g → S.OnTune g →
    S.Hold m j n (v - S.bend) g (S.dsnap g h) ∧
    ∀ a ∈ S.F.dom, S.dDrive (S.dsnap g h) a = S.dDrive h a

  /- Equations. For positive mass, pay the width loss (`q`) too.
  Can take q zero for zero mass. -/
  res {g q} :
    S.Song m j (toll S.F.k) g → S.OnKey m g → S.OnTune g →
    0 ≤ q → (m ≠ 0 → S.w ≤ q) →
    S.Lyric m j 2 (-S.bend - 2 * q) (S.res g)

  linRes {g n v h q} :
    S.Hold m j n v g h → n ≤ 4 →
    S.Song m j (toll S.F.k) g → S.OnKey m g → S.OnTune g →
    0 ≤ q → (m ≠ 0 → S.w ≤ q) →
    S.Lyric m j (n + 2) (v - S.bend - 2 * q) (S.linRes g h)

  divB {n v f w g q} :
    S.Lyric m j n v f → S.Song m j w g →
    0 ≤ q → (m ≠ 0 → S.w ≤ q) →
    S.FieldOK m j (v - S.bend - q) (pitch (n + 1) (S.divB g f))

  /-- Price for compatibility of a painted right-hand side, in terms
  of compatibility of the original and cost on the transition region.
  The metric needn't change; e.g., use a master metric. -/
  divB_paint (g) {n v f a e} :
    S.Lyric m j n v f → n ≤ 4 → a ∈ S.F.dom →
    (∀ θ x, x ∈ fieldSet m →
      xRat (S.F.strip a) j x ≤ 2 → Price e (pitch n f a θ x)) →
    (∀ θ x, x ∈ fieldSet m → Price e (pitch (n + 1) (S.divB g f) a θ x)) →
    PriceT (e - S.bend) (S.divB g (S.paint j f) a)

  /- Taylor on outer bands -/
  divB_compare {g g₀ f f₀ w n n₀ e e₀ v} :
    S.Song m j (toll S.F.k) g → S.Song m j (toll S.F.k) g₀ →
    S.Lyric m j n e f → n ≤ 4 →
    S.Lyric m j n₀ e₀ f₀ → n₀ ≤ 4 →
    S.Margin m j (1 / 2) w (g - g₀) →
    S.Margin m j (1 / 2) v f₀ →
    S.Margin m j (1 / 2) (v + w) (f - f₀) →
    S.Margin m j 1 (v + w - S.bend) (S.divB g f - S.divB g₀ f₀)

  snap_lip {g g₀ w} :
    S.Song m j (toll S.F.k) g → S.Song m j (toll S.F.k) g₀ →
    S.Margin m j (1 / 2) w (g - g₀) →
    S.Margin m j 1 (w - S.bend) (S.snap g - S.snap g₀) ∧
    S.Margin m j 1 (w - S.bend) (S.res (S.snap g) - S.res (S.snap g₀)) ∧
    ∀ a ∈ S.F.dom, Price (w - S.bend) (S.mom (S.snap g) a - S.mom (S.snap g₀) a)

  dsnap_compare {g g₀ h h₀ w n n₀ e e₀ v} :
    S.Song m j (toll S.F.k) g → S.Song m j (toll S.F.k) g₀ →
    S.OnTune g → S.OnTune g₀ →
    S.Line m j n e h → n ≤ 4 →
    S.Line m j n₀ e₀ h₀ → n₀ ≤ 4 →
    S.Margin m j (1 / 2) w (g - g₀) →
    S.Margin m j (1 / 2) v h₀ →
    S.Margin m j (1 / 2) (v + w) (h - h₀) →
    let k := S.dsnap g h
    let k₀ := S.dsnap g₀ h₀
    S.Margin m j 1 (v + w - S.bend) (k - k₀) ∧
    S.Margin m j 1 (v + w - S.bend) (S.linRes g k - S.linRes g₀ k₀) ∧
    ∀ a ∈ S.F.dom, Price (v + w - S.bend) (S.dmom g k a - S.dmom g₀ k₀ a)

  snap_sec {g g₀ h w n e v} :
    S.Song m j (toll S.F.k) g → S.Song m j (toll S.F.k) g₀ →
    S.OnTune g → S.OnTune g₀ →
    S.Line m j n e h → n ≤ 4 →
    S.Margin m j (1 / 2) w (g - g₀) →
    S.Margin m j (1 / 2) v h →
    toll S.F.k ≤ v → w ≤ v →
    let k := S.dsnap g₀ h
    let p := S.snap (g + h)
    (∀ a ∈ S.F.dom, PriceT (v + w - S.bend) (p a - g a - k a)) ∧
    S.Margin m j 1 (v + w - S.bend) (S.res p - S.res g - S.linRes g₀ k) ∧
    ∀ a ∈ S.F.dom, Price (v + w - S.bend) (S.mom p a - S.mom g a - S.dmom g₀ k a)

end Scope

class ToneTheory : Prop where
  tones {X R : Type} [Reps X R] {S : Scope X} {j m} :
    S.Strike j → Mass m → S.Tones m j

namespace Scope.Strike
export ToneTheory (tones)
end Scope.Strike

/-! ## Conveniences -/

namespace Scope

variable {S : Scope X} {j v w : ℝ} {m : K} {a : X} {x : KV 4}

theorem paint_eq {A : Type} [MulAction K A] (f : X → TField A) (θ)
    (hX : 1 ≤ xRat (S.F.strip a) j x) :
    S.paint j f a θ x = f a θ x := by
  rw [paint, mask, K.smoothTransition.one_of_one_le (by linarith only [hX]), one_pow, one_smul]

variable [Reps X R]

section
variable [HearTheory]

theorem Valid.b_le_two_rho (hs : S.Valid j) (ha : a ∈ S.F.dom)
    (hX : 1 / 2 ≤ xRat (S.F.strip a) j x) :
    b (S.F.strip a) j (x 0) ≤ 2 * rhoDisk x := by
  have hb : 0 < b (S.F.strip a) j (x 0) := (hs.range a ha).b_pos (x 0)
  unfold xRat at hX
  linarith only [(le_div_iff₀ hb).mp hX]

theorem Valid.rho_pos (hs : S.Valid j) (ha : a ∈ S.F.dom)
    (hX : 1 / 2 ≤ xRat (S.F.strip a) j x) : 0 < rhoDisk x := by
  have hb : 0 < b (S.F.strip a) j (x 0) := (hs.range a ha).b_pos (x 0)
  linarith only [hb, hs.b_le_two_rho ha hX]

theorem Valid.price_inv_rho (hs : S.Valid j) (ha : a ∈ S.F.dom)
    (hX : 1 / 2 ≤ xRat (S.F.strip a) j x) :
    Price (-j - S.F.k) (rhoDisk x)⁻¹ := by
  have hb : 0 < b (S.F.strip a) j (x 0) := (hs.range a ha).b_pos (x 0)
  have p : Price (-j - S.F.k) (b (S.F.strip a) j (x 0))⁻¹ := (hs.range a ha).inv_b (x 0)
  have t := (Price.ofNat 2).mul p
  rw [zero_add] at t
  have hp := hs.rho_pos ha hX
  apply t.of_le (inv_pos.mpr hp).le
  rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ hp hb, one_mul]
  exact hs.b_le_two_rho ha hX

theorem Valid.price_of_pitch {A : Type} [MulAction K A] [Prices A] [PriceSMul K A]
    {u : A} {n : ℕ}
    (hs : S.Valid j) (ha : a ∈ S.F.dom) (hX : 1 / 2 ≤ xRat (S.F.strip a) j x)
    (h : Price v (rhoDisk x ^ n • u)) :
    Price (v - n * (j + S.F.k)) u := by
  have t := ((hs.price_inv_rho ha hX).pow n).smul h
  rw [inv_pow, inv_smul_smul₀ (pow_ne_zero _ (hs.rho_pos ha hX).ne')] at t
  exact t.mono (by linarith only)

end

namespace Tones
variable (T : S.Tones m j) {g f h : X → LabTen} {n : ℕ}
include T

theorem zero_hold : S.Hold m j n v g 0 :=
  (T.child T.zero_lyric (fun _ _ _ _ _ _ => rfl) _).1

theorem zero_line : S.Line m j n v 0 :=
  (T.zero_hold (g := 0)).toLine

theorem neg_lyric (hf : S.Lyric m j n v f) : S.Lyric m j n v (-f) := by
  simpa only [neg_one_smul, zero_add] using T.smul_lyric hf Price.one.neg

theorem neg_line (hf : S.Line m j n v f) : S.Line m j n v (-f) := by
  simpa only [neg_one_smul, zero_add] using T.smul_line hf Price.one.neg

theorem neg_hold (hf : S.Hold m j n v g f) : S.Hold m j n v g (-f) := by
  simpa only [neg_one_smul, zero_add] using T.smul_hold hf Price.one.neg

theorem sub_lyric (hf : S.Lyric m j n v f) (hh : S.Lyric m j n v h) :
    S.Lyric m j n v (f - h) := by
  rw [sub_eq_add_neg]
  exact T.add_lyric hf (T.neg_lyric hh)

theorem sub_line (hf : S.Line m j n v f) (hh : S.Line m j n v h) :
    S.Line m j n v (f - h) := by
  rw [sub_eq_add_neg]
  exact T.add_line hf (T.neg_line hh)

theorem sub_hold (hf : S.Hold m j n v g f) (hh : S.Hold m j n v g h) :
    S.Hold m j n v g (f - h) := by
  rw [sub_eq_add_neg]
  exact T.add_hold hf (T.neg_hold hh)

end Tones

/-! A factor of the small mass can pay for one radial weight. -/

section
variable [ToneTheory] [HearTheory] {f g : X → LabTen} {n : ℕ}

theorem Lyric.lower_mass (hf : S.Lyric m j (n + 1) v f)
    (hs : S.Strike j) (hm : Mass m) :
    S.Lyric m j n v (m • f) := by
  obtain ⟨_, hp⟩ := exists_price m
  let hs' := hs.toValid
  refine { (hs.tones hm).smul_lyric hf hp with field := ?_ }
  have hr := (FieldOK.mass_ratio hs' hm).smul hf.field hs' hm
  rw [zero_add] at hr
  refine hr.congr hs' hm ?_
  intro a _ θ x hx
  simp only [pitch, Pi.smul_apply, pow_succ', mul_smul]
  rw [← mul_smul, div_mul_cancel₀ _ hx.1.1.ne', smul_comm]

theorem Line.lower_mass (hf : S.Line m j (n + 1) v f)
    (hs : S.Strike j) (hm : Mass m) :
    S.Line m j n v (m • f) := by
  obtain ⟨_, hp⟩ := exists_price m
  exact { (hs.tones hm).smul_line hf hp with toLyric := hf.toLyric.lower_mass hs hm }

theorem Hold.lower_mass (hf : S.Hold m j (n + 1) v g f)
    (hs : S.Strike j) (hm : Mass m) :
    S.Hold m j n v g (m • f) := by
  obtain ⟨_, hp⟩ := exists_price m
  exact { (hs.tones hm).smul_hold hf hp with toLine := hf.toLine.lower_mass hs hm }

end
end Scope

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen
