module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Fit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotBall
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamSafeOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPowerComplete
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotUniform -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScatterSplitOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price

/-!
# Split profile balls: operations

`Fit`, `FitTrace`, `FitTape` estimates algebra: similar API for
each type of data (profiles, traces, tapes). API names; `.neg'` (prime due to `Split.neg`).
`.mono` for weakening cap/cost together; `.shift` for reducing δ;
`.mono_shift` combined. `.renew` (profiles, traces) improves through
better split estimates; `.renew_pays` through better unsplit cost
(allowing a shift loss).

Also operations on `fundamental` (real trace from positive-frequency
profile) and `Socket.liftPos` (lift scalar into positive helicity).

Packaged as power balls `.ball` using size exponent (= minus cost). For traces:

* `FitTrace.negl_sub_iff`: on bounded sets, equivalent in ball iff pointwise value
  agreement. `.ball_negl`: negligible in one such ball implies in all, even
  other sockets and caps. `.ball_coarsen`: degrade by a fixed loss of 2
  to work in a common ball, e.g. socket default, δ=0, largest cap.
* `.plots`, `.plot`: within the ball, plots correspond to pointwise plots.
* Also `.piBall`, family version with varying sockets, and some
  re-exports for tapes.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

noncomputable section
open scoped Price

set_option autoImplicit false

/-! ## Fundamental -/

namespace Fifth

@[simp]
theorem fundamental_one (x : Profile) : fundamental x 1 = x := by
  simp [fundamental, HTrace.flip, pulse]

@[simp]
theorem fundamental_neg_one (x : Profile) : fundamental x (-1) = star x := by
  simp [fundamental, HTrace.flip, pulse]

theorem fundamental_of_ne (x : Profile) {n : ℤ} (hp : n ≠ 1) (hm : n ≠ -1) :
    fundamental x n = 0 := by
  simp only [fundamental, Pi.add_apply, HTrace.flip, pulse, ite_eq_right hp,
    ite_eq_right (neg_eq_iff_eq_neg.not.mpr hm), star_zero, add_zero]

theorem fundamental_flip (x : Profile) : (fundamental x).flip = fundamental x := by
  rw [fundamental, HTrace.flip_add, HTrace.flip_flip, add_comm]

/-- Real-linear map to the fundamental. -/
def fundamentalLin : Profile →ₗ[ℝ] HTrace where
  toFun := fundamental
  map_add' x y := by
    have : pulse 1 (x + y) = pulse 1 x + pulse 1 y := by
      funext n
      simp only [pulse, Pi.add_apply, ite_add_ite, add_zero]
    unfold fundamental
    rw [this, HTrace.flip_add]
    exact add_add_add_comm ..
  map_smul' c x := by
    have : pulse 1 (c • x) = c • pulse 1 x := by
      funext n
      simp only [pulse, Pi.smul_apply, smul_ite, smul_zero]
    unfold fundamental
    rw [this, HTrace.flip_smul, smul_add]
    rfl

@[simp]
theorem fundamental_zero : fundamental 0 = 0 :=
  map_zero fundamentalLin

theorem fundamental_add (x y : Profile) :
    fundamental (x + y) = fundamental x + fundamental y :=
  fundamentalLin.map_add x y

theorem fundamental_sub (x y : Profile) :
    fundamental (x - y) = fundamental x - fundamental y :=
  fundamentalLin.map_sub x y

theorem fundamental_neg (x : Profile) :
    fundamental (-x) = -fundamental x :=
  map_neg fundamentalLin x

theorem fundamental_smul (c : ℝ) (x : Profile) :
    fundamental (c • x) = c • fundamental x :=
  fundamentalLin.map_smul c x

theorem fundamental_sum {ι : Type*} (s : Finset ι) (x : ι → Profile) :
    fundamental (∑ i ∈ s, x i) = ∑ i ∈ s, fundamental (x i) :=
  map_sum fundamentalLin x s

end Fifth

section
namespace Scale

open Fifth

variable {K : Scale} {c : ℝ} {x y : ℋ Profile}

theorem Pays.fundamental (h : K.Pays c x) : K.TrPays c (fundamental x) :=
  (h.pulse 1).add (h.pulse 1).flip

theorem Vanish.fundamental (h : K.Vanish x) : K.TrVanish (fundamental x) :=
  (h.pulse 1).add (h.pulse 1).flip

theorem Similar.fundamental (h : K.Similar x y) :
    K.TrSimilar (fundamental x) (fundamental y) :=
  (h.pulse 1).add (h.pulse 1).flip

theorem trReal_fundamental (K : Scale) (x : ℋ Profile) : K.TrReal (fundamental x) :=
  .of_eq (Ev.all (fundamental_flip _).symm)

theorem Plots.fundamental {m : PlotKind} {f : ℋ (ℝ → Profile)} (h : K.Plots m f) :
    K.TrPlots m (fun t => fundamental (f t)) :=
  (h.pulse 1).add (h.pulse 1).flip

end Scale
end

section
namespace Fifth

open Ep (K)

variable [Epoch]
variable {s : ℋ Socket} {δ d c : ℝ} {x : ℋ Profile}

theorem safe_fundamental (h : K.Rapid d c x) : Ep.Safe d c (fundamental x) :=
  let hp := Ep.safe_pulse .one h
  hp.add hp.flip

theorem Split.fundamental (h : Split s δ c x) :
    SplitTrace s δ c (fundamental x) where
  plus := by simpa only [fundamental_one] using h
  minus := by simpa only [fundamental_neg_one, star_star] using h
  high n hn := Scale.Pays.zero.congr (hn.mono fun h => (fundamental_of_ne _ h.1 h.2).symm)

theorem Fit.fundamental (h : Fit s δ d c x) : FitTrace s δ d c (fundamental x) :=
  ⟨h.toSplit.fundamental, safe_fundamental h.rapid, K.trReal_fundamental x⟩

theorem FitTrace.one {f : ℋ HTrace} (h : FitTrace s δ d c f) : Fit s δ d c (f 1) :=
  ⟨h.plus, h.safe.rapid 1⟩

variable {p : ℝ} {u : ℋ HTrace} {v : ℋ Profile}

omit [Epoch] in
theorem pays_high (near : K.TrPays p (u - fundamental v))
    {n : ℋ ℤ} (hp : Ev (n ≠ 1)) (hm : Ev (n ≠ -1)) :
    K.Pays p (u n) := by
  apply (near n).congr
  evt [hp, hm]
  rw [Pi.sub_apply, fundamental_of_ne _ hp hm, sub_zero]

omit [Epoch] in
theorem pays_fund (near : K.TrPays p (u - fundamental v)) :
    K.Pays p (u 1 - v) := by
  simpa only [Pi.sub_apply, fundamental_one] using near 1

/-- Test proximity to a fundamental on the first and high tones. -/
theorem near_fund (hu : Ep.Safe d c u) (hr : K.TrReal u)
    (h : K.Pays p (u 1 - v))
    (hh : ∀ n : ℋ ℤ, Ep.Tone n → Ev (n ≠ 1) → Ev (n ≠ -1) → K.Pays p (u n)) :
    K.TrPays p (u - fundamental v) := by
  intro n
  by_cases hp : Ev (n = 1)
  · apply h.congr
    evt [hp]
    rw [hp, Pi.sub_apply, fundamental_one]
  by_cases hm : Ev (n = -1)
  · apply Scale.Pays.of_similar _ ((hr.sub (K.trReal_fundamental v)).similar.similar n).symm
    apply h.star.congr
    evt [hm]
    rw [hm, HTrace.flip, neg_neg, Pi.sub_apply, fundamental_one]
  have hp := Ev.not_iff.mpr hp
  have hm := Ev.not_iff.mpr hm
  have : K.Pays p (u n) := by
    by_cases ht : Ep.Tone n
    · exact hh n ht hp hm
    · exact (hu.tight n ht).pays p
  apply this.congr
  evt [hp, hm]
  rw [Pi.sub_apply, fundamental_of_ne _ hp hm, sub_zero]

end Fifth
end

/-! ## Lift of positive helicity -/

section

/-- Scalar into positive helicity. -/
def Amp.positive : ℂ →L[ℂ] Amp where
  toFun z h := if h = .pos then z else 0
  map_add' x y := by
    funext h
    simp only [Pi.add_apply, ite_add_ite, add_zero]
  map_smul' c x := by
    funext h
    simp only [Pi.smul_apply, smul_ite, smul_zero, RingHom.id_apply]
  cont := continuous_pi fun h => by
    split
    · exact continuous_id
    · exact continuous_const

namespace Fifth.Socket

variable [Epoch] [Cur] (s : Socket) (f g : X 3 → ℂ)

theorem liftPos_eq : s.liftPos f = s.mount (fun y => Amp.positive (f y)) := rfl

theorem read_liftPos :
    s.read (s.liftPos f) = fun y => Amp.positive (f y) :=
  s.read_mount _

@[simp]
theorem pos_liftPos : s.pos (s.liftPos f) = f := by
  rw [liftPos_eq, pos_mount]
  rfl

@[simp]
theorem neg_liftPos : s.neg (s.liftPos f) = 0 := by
  rw [liftPos_eq, neg_mount]
  rfl

@[simp]
theorem debris_liftPos : s.debris (s.liftPos f) = 0 := by
  rw [liftPos_eq, debris_mount]

/-- Linear lift of positive helicity. -/
def liftPosLin : (X 3 → ℂ) →ₗ[ℂ] Profile :=
  s.mount.comp (multiplier (fun _ => Amp.positive))

@[simp] theorem liftPos_zero : s.liftPos 0 = 0 := map_zero s.liftPosLin

theorem liftPos_add : s.liftPos (f + g) = s.liftPos f + s.liftPos g := s.liftPosLin.map_add ..

theorem liftPos_sub : s.liftPos (f - g) = s.liftPos f - s.liftPos g := s.liftPosLin.map_sub ..

theorem liftPos_neg : s.liftPos (-f) = -s.liftPos f := map_neg s.liftPosLin f

theorem liftPos_smul {R : Type*} [Monoid R] [MulAction R ℂ] [IsScalarTower R ℂ ℂ] (c : R) :
    s.liftPos (c • f) = c • s.liftPos f :=
  s.liftPosLin.map_smul_of_tower c f

theorem liftPos_sum {ι : Type*} (t : Finset ι) (f : ι → X 3 → ℂ) :
    s.liftPos (∑ i ∈ t, f i) = ∑ i ∈ t, s.liftPos (f i) :=
  map_sum s.liftPosLin f t

end Fifth.Socket
end

section
namespace Fifth

open Ep (K)

variable [Epoch]
variable {s s' : ℋ Socket} {δ δ' d d' c c' a : ℝ} {m : PlotKind}

theorem split_liftPos {f : ℋ (X 3 → ℂ)} (h : K.Pays c f) : Split s δ c (s.liftPos f) where
  pos := by simpa only [Socket.pos_liftPos] using h
  neg := by simp only [Socket.neg_liftPos]; exact .zero
  debris := by simp only [Socket.debris_liftPos]; exact .zero

/-! ## Profiles -/

namespace Fit

variable {x y : ℋ Profile}

theorem zero : Fit s δ d c 0 :=
  ⟨.zero, .zero⟩

theorem add (hx : Fit s δ d c x) (hy : Fit s δ d c y) :
    Fit s δ d c (x + y) :=
  ⟨hx.toSplit.add hy.toSplit, hx.rapid.add hy.rapid⟩

theorem sub (hx : Fit s δ d c x) (hy : Fit s δ d c y) :
    Fit s δ d c (x - y) :=
  ⟨hx.toSplit.sub hy.toSplit, hx.rapid.sub hy.rapid⟩

theorem congr (hx : Fit s δ d c x) (h : Ev (x = y)) : Fit s δ d c y :=
  ⟨hx.toSplit.congr h, hx.rapid.congr h⟩

theorem neg' (hx : Fit s δ d c x) : Fit s δ d c (-x) :=
  ⟨hx.toSplit.neg', hx.rapid.neg⟩

theorem congr_socket (hx : Fit s δ d c x) (h : Ev (s = s')) : Fit s' δ d c x :=
  ⟨hx.toSplit.congr_socket h, hx.rapid⟩

theorem mono_shift (hx : Fit s δ d c x) (hd : d ≤ d') (hc : c' ≤ c)
    (hδ : c' + δ' ≤ c + δ) : Fit s δ' d' c' x :=
  ⟨hx.toSplit.mono hc hδ, hx.rapid.mono hd (sub_le_sub_right hc _)⟩

theorem mono (hx : Fit s δ d c x) (hd : d ≤ d') (hc : c' ≤ c) : Fit s δ d' c' x :=
  hx.mono_shift hd hc (add_le_add_left hc _)

theorem shift (hx : Fit s δ d c x) (h : δ' ≤ δ) : Fit s δ' d c x :=
  hx.mono_shift le_rfl le_rfl (add_le_add_right h _)

variable {𝕜 : Type} [NormedField 𝕜] [NormedSpace 𝕜 ℂ] [SMulCommClass ℝ 𝕜 ℂ]
  [IsScalarTower 𝕜 ℂ ℂ] {r : ℋ 𝕜}

theorem smul (hx : Fit s δ d c x) (hr : K.Bd a r) : Fit s δ d (c - a) (r • x) := by
  refine ⟨hx.toSplit.smul hr, ?_⟩
  rw [sub_right_comm]
  exact hx.rapid.smul hr

theorem smul_zero (hx : Fit s δ d c x) (hr : K.Bd 0 r) : Fit s δ d c (r • x) :=
  (hx.smul hr).mono le_rfl (sub_zero _).ge

/-- Package as a power ball; `Bd a` means cost `-a`. -/
def ball (s : ℋ Socket) (δ d : ℝ) : PowerBall K Profile where
  Bd a x := Fit s δ d (-a) x
  zero := zero
  add := add
  smul hr hx := by rw [neg_add_rev, ← sub_eq_add_neg]; exact hx.smul hr
  congr := congr
  mono hx h := hx.mono le_rfl (neg_le_neg h)

theorem bd (hx : Fit s δ d c x) : (ball s δ d).Bd (-c) x :=
  hx.mono le_rfl (neg_neg _).le

theorem of_bd (hx : (ball s δ d).Bd (-c) x) : Fit s δ d c x :=
  mono hx le_rfl (neg_neg _).ge

@[simp]
theorem bd_zero : (ball s δ d).Bd 0 x ↔ Fit s δ d 0 x := by
  simp only [ball, neg_zero]

variable {I : Type*} {t : ℋ (Finset I)} {u : ℋ (I → Profile)}

theorem sum (t : Finset I) (h : ∀ i ∈ t, Fit s δ d c (u i)) :
    Fit s δ d c (∑ i ∈ t, u i) :=
  of_bd (.sum _ fun i hi => (h i hi).bd)

theorem hsum (ht : K.Bd a (t.card : ℋ ℝ))
    (h : ∀ i : ℋ I, Ev (i ∈ t) → Fit s δ d c (u i)) :
    Fit s δ d (c - a) (∑ i ∈ t, u i) := by
  constructor
  · exact .hsum ht fun i hi => (h i hi).toSplit
  · rw [sub_right_comm]
    exact .hsum ht fun i hi => (h i hi).rapid

theorem hsum_zero (ht : K.Bd 0 (t.card : ℋ ℝ))
    (h : ∀ i : ℋ I, Ev (i ∈ t) → Fit s δ d c (u i)) :
    Fit s δ d c (∑ i ∈ t, u i) :=
  (hsum ht h).mono le_rfl (sub_zero _).ge

theorem pays (hx : Fit s δ d c x) : K.Pays (c - 1) x :=
  hx.rapid.pays

variable [Ep.SplitGood]

/-- It's enough to know some rapid bound (any cost). -/
theorem of_split (hx : Split s δ c x) (hδ : 0 ≤ δ) (h : K.Rapid d c' x) :
    Fit s δ d c x :=
  ⟨hx, h.renew ((hx.pays hδ).mono (by price only))⟩

theorem renew (hx : Fit s δ d c x) (hδ : 0 ≤ δ) (h : Split s δ c' x) :
    Fit s δ d c' x :=
  of_split h hδ hx.rapid

/-- Without a split estimate; allows a fixed shift loss. -/
theorem of_rapid (hx : K.Rapid d c x)
    (hc : c' ≤ c - 1) (hc' : c' + δ ≤ c - 1) : Fit s δ d c' x :=
  ⟨.of_pays hx.pays (by price only [hc]) (by price only [hc']),
    hx.mono le_rfl (by price only [hc])⟩

/-- Renew from unsplit cost. -/
theorem renew_pays (hx : Fit s δ d c x) (h : K.Pays a x)
    (hc : c' ≤ a - 1) (hc' : c' + δ ≤ a - 1) : Fit s δ d c' x :=
  of_rapid (hx.rapid.renew h) hc hc'

end Fit

/-! ## Traces -/

namespace FitTrace

variable {x y : ℋ HTrace}

theorem zero : FitTrace s δ d c 0 :=
  ⟨.zero, .zero, .zero⟩

theorem add (hx : FitTrace s δ d c x) (hy : FitTrace s δ d c y) :
    FitTrace s δ d c (x + y) :=
  ⟨hx.toSplitTrace.add hy.toSplitTrace, hx.safe.add hy.safe, hx.real.add hy.real⟩

theorem sub (hx : FitTrace s δ d c x) (hy : FitTrace s δ d c y) :
    FitTrace s δ d c (x - y) :=
  ⟨hx.toSplitTrace.sub hy.toSplitTrace, hx.safe.sub hy.safe, hx.real.sub hy.real⟩

theorem congr (hx : FitTrace s δ d c x) (h : Ev (x = y)) : FitTrace s δ d c y :=
  ⟨hx.toSplitTrace.congr h, hx.safe.congr h, hx.real.congr h⟩

theorem neg' (hx : FitTrace s δ d c x) : FitTrace s δ d c (-x) :=
  ⟨hx.toSplitTrace.neg', hx.safe.neg, hx.real.neg⟩

theorem congr_socket (hx : FitTrace s δ d c x) (h : Ev (s = s')) : FitTrace s' δ d c x :=
  ⟨hx.toSplitTrace.congr_socket h, hx.safe, hx.real⟩

theorem mono_shift (hx : FitTrace s δ d c x) (hd : d ≤ d') (hc : c' ≤ c)
    (hδ : c' + δ' ≤ c + δ) : FitTrace s δ' d' c' x :=
  ⟨hx.toSplitTrace.mono hc hδ, hx.safe.mono hd (sub_le_sub_right hc _), hx.real⟩

theorem mono (hx : FitTrace s δ d c x) (hd : d ≤ d') (hc : c' ≤ c) : FitTrace s δ d' c' x :=
  hx.mono_shift hd hc (add_le_add_left hc _)

theorem shift (hx : FitTrace s δ d c x) (h : δ' ≤ δ) : FitTrace s δ' d c x :=
  hx.mono_shift le_rfl le_rfl (add_le_add_right h _)

variable {r : ℋ ℝ}

theorem smul (hx : FitTrace s δ d c x) (hr : K.Bd a r) : FitTrace s δ d (c - a) (r • x) := by
  refine ⟨hx.toSplitTrace.smul hr, ?_, hx.real.smul hr.modt⟩
  rw [sub_right_comm]
  exact hx.safe.smul hr

theorem smul_zero (hx : FitTrace s δ d c x) (hr : K.Bd 0 r) : FitTrace s δ d c (r • x) :=
  (hx.smul hr).mono le_rfl (sub_zero _).ge

/-- Package as a power ball; `Bd a` means cost `-a`. -/
def ball (s : ℋ Socket) (δ d : ℝ) : PowerBall K HTrace where
  Bd a x := FitTrace s δ d (-a) x
  zero := zero
  add := add
  smul hr hx := by rw [neg_add_rev, ← sub_eq_add_neg]; exact hx.smul hr
  congr := congr
  mono hx h := hx.mono le_rfl (neg_le_neg h)

theorem bd (hx : FitTrace s δ d c x) : (ball s δ d).Bd (-c) x :=
  hx.mono le_rfl (neg_neg _).le

theorem of_bd (hx : (ball s δ d).Bd (-c) x) : FitTrace s δ d c x :=
  mono hx le_rfl (neg_neg _).ge

@[simp]
theorem bd_zero : (ball s δ d).Bd 0 x ↔ FitTrace s δ d 0 x := by
  simp only [ball, neg_zero]

theorem sat_joint (δ d c : ℝ) :
    Sat (fun p : ℋ (Socket × HTrace) => FitTrace p.1 δ d c p.2) := by
  have h₂ : Sat (fun p : ℋ (Socket × HTrace) => Ep.Safe d (c - 1) p.2 ∧ K.TrReal p.2) :=
    ((Ep.sat_safe d (c - 1)).and K.sat_trReal).comp (fun p : Socket × HTrace => p.2)
  exact ((sat_splitTrace_joint δ c).and h₂).iff fun _ =>
    ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.toSplitTrace, h.safe, h.real⟩⟩

theorem sat (s : ℋ Socket) (δ d c : ℝ) : Sat (FitTrace s δ d c) :=
  (sat_joint ..).comp fun x => (s, x)

theorem isSat : (ball s δ d).IsSat :=
  fun _ => sat ..

theorem close (h : ∀ b < c, FitTrace s δ d b x) : FitTrace s δ d c x :=
  of_bd (isSat.close fun b hb => h (-b) (neg_lt.mp hb))

theorem pays (hx : FitTrace s δ d c x) : K.TrPays (c - 1) x :=
  hx.safe.pays

variable [Ep.SplitGood]

/-- It's enough to know some safe bound (any cost). -/
theorem of_split (hx : SplitTrace s δ c x) (hδ : 0 ≤ δ) (h : Ep.Safe d c' x)
    (hr : K.TrReal x) :
    FitTrace s δ d c x :=
  ⟨hx, h.renew ((hx.pays hδ).mono (by price only)), hr⟩

theorem renew (hx : FitTrace s δ d c x) (hδ : 0 ≤ δ) (h : SplitTrace s δ c' x) :
    FitTrace s δ d c' x :=
  of_split h hδ hx.safe hx.real

/-- Without a split estimate; allows a fixed shift loss. -/
theorem of_safe (hx : Ep.Safe d c x) (hr : K.TrReal x)
    (hc : c' ≤ c - 1) (hc' : c' + δ ≤ c - 1) : FitTrace s δ d c' x :=
  ⟨.of_pays hx.pays (by price only [hc]) (by price only [hc']),
    hx.mono le_rfl (by price only [hc]), hr⟩

/-- Renew from unsplit cost. -/
theorem renew_pays (hx : FitTrace s δ d c x) (h : K.TrPays a x)
    (hc : c' ≤ a - 1) (hc' : c' + δ ≤ a - 1) : FitTrace s δ d c' x :=
  of_safe (hx.safe.renew h) hx.real hc hc'

theorem coarsen (hx : FitTrace s δ d c x) (hd : d ≤ d') :
    FitTrace s' 0 d' (c - 2) x :=
  of_safe (hx.safe.mono hd le_rfl) hx.real (by price only) (by price only)

theorem ball_coarsen (hd : d ≤ d') (hx : (ball s δ d).Bd a x) :
    (ball s' 0 d').Bd (2 + a) x :=
  mono (coarsen hx hd) le_rfl (by price only)

theorem negl_iff (hx : FitTrace s δ d c x) :
    (ball s δ d).Negl x ↔ K.TrVanish x := by
  constructor
  · intro h
    exact .of_pays fun a => (pays (h (-(a + 1)))).mono (by price only)
  · intro h a
    exact hx.renew_pays (h.pays (-a + 1 + |δ|)) (by price only) (by price only)

/-- Negligible elements don't depend on socket, shift or cap. -/
theorem ball_negl (hx : (ball s δ d).Negl x) : (ball s' δ' d').Negl x := by
  have base := (show FitTrace s δ d _ x from hx 0)
  have van := base.negl_iff.mp hx
  have sim : K.TrSimilar x 0 := by simpa only [Scale.TrSimilar, sub_zero] using van
  intro a
  exact of_safe (c := -a + 1 + |δ'|)
    (Ep.Safe.zero.of_similar base.safe sim.symm) base.real (by price only) (by price only)

theorem negl_sub_iff (hx : FitTrace s δ d c x) (hy : FitTrace s δ d c y) :
    (ball s δ d).Negl (x - y) ↔ K.TrSimilar x y :=
  (hx.sub hy).negl_iff

variable {f : ℋ (ℝ → HTrace)}

omit [Ep.SplitGood] in
theorem plots (hf : (ball s δ d).Plot m f) : K.TrPlots m f := /-impl-/ by
  intro j p
  let L : ℋ (HTrace →ₗ[ℝ] ER.Ten ℂ) := ⟨⟨fun x => x j p, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  exact (hf.map (b := -(-0 - 1)) (B' := K.ball _) L
    (fun _ hx => pays hx j p)).normed

end FitTrace

namespace FitTrace

variable {J : ℋ (Type*)} {S : ℋ (J → Socket)}

/-- Family version, with sockets allowed to vary. -/
def piBall {J : ℋ (Type*)} (S : ℋ (J → Socket)) (δ d : ℝ) : PowerBall K (J → HTrace) where
  Bd a x := ∀ i : ℋ J, FitTrace (S i) δ d (-a) (x i)
  zero _ := .zero
  add hx hy i := (hx i).add (hy i)
  smul hr hx i := by
    rw [neg_add_rev, ← sub_eq_add_neg]
    simp only [Pi.smul_apply]
    exact (hx i).smul hr
  mono hx h i := (hx i).mono le_rfl (neg_le_neg h)
  congr hx h i := (hx i).congr (h.mono fun he => congrFun he _)

theorem pi_sat : (piBall S δ d).IsSat := by
  intro a
  let R (z : ℋ (J → HTrace)) (i : ℋ J) := FitTrace (S i) δ d (-a) (z i)
  exact Sat.all_seq (R := R) ((sat_joint ..).comp fun p : (J → HTrace) × J => (S p.2, p.1 p.2))

variable {g : ℋ (ℝ → J → HTrace)}

private theorem pi_eval (h : (piBall S δ d).Plot m g) (i : ℋ J) :
    (ball (S i) δ d).Plot m (fun t => g t i) := /-impl-/
  h.map (b := 0) (LinearMap.proj i) (fun _ hx => hx i)

theorem pi_plots (h : (piBall S δ d).Plot m g) (i : ℋ J) :
    K.TrPlots m (fun t => g t i) := /-impl-/
  plots (pi_eval h i)

/-- Conversely on a disk: pointwise plots give a ball plot.
Here the cap disk allows cost renewal so it suffices to observe by
value (not derivatives). -/
theorem pi_plot [Ep.SplitGood] (hb : ∀ t : ℋ ℝ, K.PlotDom m t → (piBall S δ d).Bd a (g t))
    (h : ∀ i : ℋ J, K.TrPlots m (fun t => g t i)) :
    (piBall S δ d).Plot m g := /-impl-/ by
  let L : ℋ (J × ℤ × X 3 → (J → HTrace) →ₗ[ℝ] ER.Ten ℂ) :=
    fun p => ⟨⟨fun x => x p.1 p.2.1 p.2.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  refine PowerBall.plot_of_observer (Sat.const True) L ?_
    (fun t ht => (hb t ht).modt) (fun p _ => h p.1 p.2.1 p.2.2)
  intro b
  refine ⟨-(-b + 1 + |δ|), ?_⟩
  rintro z ⟨_, hz⟩ h i
  exact renew_pays (hz i) (a := -b + 1 + |δ|) (fun j p => h (i, j, p) trivial)
    (by price only) (by price only)

theorem plot [Ep.SplitGood] {f : ℋ (ℝ → HTrace)}
    (hf : ∀ t : ℋ ℝ, K.PlotDom m t → FitTrace s δ d c (f t))
    (h : K.TrPlots m f) :
    (ball s δ d).Plot m f := /-impl-/
  pi_eval (pi_plot (S := fun _ => s) (g := fun t _ => f t)
    (fun t ht _ => (hf t ht).bd) (fun _ => h)) ()

end FitTrace

/-! ## Tapes -/

namespace FitTape

variable {x y : ℋ Tape}

theorem zero : FitTape s δ d c 0 :=
  fun _ => FitTrace.zero

theorem add (hx : FitTape s δ d c x) (hy : FitTape s δ d c y) :
    FitTape s δ d c (x + y) :=
  fun n => (hx n).add (hy n)

theorem sub (hx : FitTape s δ d c x) (hy : FitTape s δ d c y) :
    FitTape s δ d c (x - y) :=
  fun n => (hx n).sub (hy n)

theorem congr (hx : FitTape s δ d c x) (h : Ev (x = y)) : FitTape s δ d c y :=
  fun n => (hx n).congr (h.mono fun he => congrFun he _)

theorem neg' (hx : FitTape s δ d c x) : FitTape s δ d c (-x) :=
  fun n => (hx n).neg'

theorem congr_socket (hx : FitTape s δ d c x) (h : Ev (s = s')) : FitTape s' δ d c x :=
  fun n => (hx n).congr_socket h

theorem mono_shift (hx : FitTape s δ d c x) (hd : d ≤ d') (hc : c' ≤ c)
    (hδ : c' + δ' ≤ c + δ) : FitTape s δ' d' c' x :=
  fun n => (hx n).mono_shift hd hc hδ

theorem mono (hx : FitTape s δ d c x) (hd : d ≤ d') (hc : c' ≤ c) : FitTape s δ d' c' x :=
  fun n => (hx n).mono hd hc

theorem shift (hx : FitTape s δ d c x) (h : δ' ≤ δ) : FitTape s δ' d c x :=
  fun n => (hx n).shift h

variable {r : ℋ ℝ}

theorem smul (hx : FitTape s δ d c x) (hr : K.Bd a r) : FitTape s δ d (c - a) (r • x) :=
  fun n => (hx n).smul hr

theorem smul_zero (hx : FitTape s δ d c x) (hr : K.Bd 0 r) : FitTape s δ d c (r • x) :=
  fun n => (hx n).smul_zero hr

/-- Package as a power ball; `Bd a` means cost `-a`. -/
def ball (s : ℋ Socket) (δ d : ℝ) : PowerBall K Tape :=
  { FitTrace.piBall (fun _ : ℤ => s) δ d with
    Bd a x := FitTape s δ d (-a) x }

theorem bd (hx : FitTape s δ d c x) : (ball s δ d).Bd (-c) x :=
  fun n => (hx n).bd

theorem of_bd (hx : (ball s δ d).Bd (-c) x) : FitTape s δ d c x :=
  fun n => FitTrace.of_bd (hx n)

@[simp]
theorem bd_zero : (ball s δ d).Bd 0 x ↔ FitTape s δ d 0 x := by
  simp only [ball, neg_zero]

theorem pays (hx : FitTape s δ d c x) : K.TPays (c - 1) x :=
  fun n => (hx n).pays

variable [Ep.SplitGood]

/-- Renew from unsplit cost. -/
theorem renew_pays (hx : FitTape s δ d c x) (h : K.TPays a x)
    (hc : c' ≤ a - 1) (hc' : c' + δ ≤ a - 1) : FitTape s δ d c' x :=
  fun n => (hx n).renew_pays (h n) hc hc'

theorem negl_iff (hx : FitTape s δ d c x) :
    (ball s δ d).Negl x ↔ ∀ n : ℋ ℤ, K.TrVanish (x n) := by
  constructor
  · exact fun h n => (hx n).negl_iff.mp (fun a => h a n)
  · exact fun h a n => (hx n).negl_iff.mpr (h n) a

theorem negl_sub_iff (hx : FitTape s δ d c x) (hy : FitTape s δ d c y) :
    (ball s δ d).Negl (x - y) ↔ K.TSimilar x y :=
  (hx.sub hy).negl_iff

variable {f : ℋ (ℝ → Tape)}

omit [Ep.SplitGood] in
theorem plots (hf : (ball s δ d).Plot m f) : K.TPlots m f :=
  FitTrace.pi_plots (S := fun _ : ℤ => s) hf

theorem plot (hf : ∀ t : ℋ ℝ, K.PlotDom m t → FitTape s δ d c (f t))
    (h : K.TPlots m f) :
    (ball s δ d).Plot m f :=
  FitTrace.pi_plot (S := fun _ : ℤ => s) (a := -c) (fun t ht => (hf t ht).bd) h

end FitTape

/-! ## Split component estimates -/

variable [Ep.SplitGood] {f : ℋ Profile}

theorem Fit.rapid_pos (h : Fit s δ d c f) : K.Rapid d c (s.pos f) :=
  (h.rapid.pos s).renew h.pos

theorem Fit.rapid_neg (h : Fit s δ d c f) : K.Rapid d (c + δ) (s.neg f) :=
  (h.rapid.negRead s).renew h.neg

theorem Fit.rapid_debris (h : Fit s δ d c f) :
    K.Rapid d (c + δ + 0.01) (s.debris f) :=
  (h.rapid.debris s).renew h.debris

end Fifth
end

namespace Scale

open Fifth
open Ep (K)

variable [Epoch] [Ep.SplitGood] {c d δ : ℝ} {m : PlotKind}
variable {f g : ℋ (X 3 → ℂ)}

theorem Pays.liftPos (hf : K.Pays c f) (s : ℋ Socket) :
    K.Pays (c - 0.000001) (s.liftPos f) :=
  (hf.clm (Amp.positive.restrictScalars ℝ)).mount s

theorem Vanish.liftPos (hf : K.Vanish f) (s : ℋ Socket) :
    K.Vanish (s.liftPos f) :=
  .of_pays fun a => ((hf.pays (a + 0.000001)).liftPos s).mono (add_sub_cancel_right ..).ge

theorem Similar.liftPos (h : K.Similar f g) (s : ℋ Socket) :
    K.Similar (s.liftPos f) (s.liftPos g) :=
  (h.vanish.liftPos s).congr (Ev.all (Socket.liftPos_sub ..))

theorem Rapid.liftPos (hf : K.Rapid d c f) (s : ℋ Socket) :
    K.Rapid d (c - 0.000001) (s.liftPos f) :=
  (hf.clm (Amp.positive.restrictScalars ℝ)).mount s

theorem Rapid.fit_liftPos (hf : K.Rapid d c f) (s : ℋ Socket) :
    Fit s δ d c (s.liftPos f) :=
  ⟨split_liftPos hf.pays, (hf.liftPos s).mono le_rfl (by price only)⟩

theorem Plots.liftPos {u : ℋ (ℝ → X 3 → ℂ)} (hu : K.Plots m u) (s : ℋ Socket) :
    K.Plots m (fun t => s.liftPos (u t)) :=
  (hu.clm (Amp.positive.restrictScalars ℝ)).mount s

end Scale

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
