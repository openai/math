module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.WaveAngle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFLine

/-!
# Patches on a ruling

See ADS hmem ("small mixer" calculation).
A `Leaf` is data for oscillatory radiation on a ruling (`AF.Line`).
Here:
* `MildStamp`, `Leaf.Mild`: inputs for asymptotic formulae, at a
  `Pitch r m ℓ`.
* `Post`: the center for a local patch calculation on angular scales ℓ.
  `Post.ray` has prescribed helicity law; `Post.shot` extra
  localization in fiber angle.
* `Leaf.slot`: windowed piece of the full wave, a ray up to phase.
  `Leaf.slice` with fiber localization.

The purpose is to linearize the *geometry* but keep the patch states
unrestricted at patch scale: angular structure at this scale can matter,
including for the variational estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false

@[expose] public section

noncomputable section

open Pack ZoomCalc
open scoped ComplexConjugate

variable [Zoom]

/-! ## Scale conditions -/

/-- Packet width ℓ of valuation `r`, mild cost `m`.
Further headroom conditions C*m<r in estimates. -/
structure Pitch (r m : ℝ) (ℓ : K) : Prop where
  pos : 0 < ℓ
  price : ExactPrice r ℓ
  nonneg : 0 ≤ m
  small : 10*m < r

/-- Frequency `f` (with ℓ⁻² factored out) and inverse bounded at cost m. -/
structure Freq (m : ℝ) (f : K) : Prop where
  pos : 0 < f
  price : Price (-m) f
  low : Low m f

structure MildStamp (r m : ℝ) (ℓ : K) (L : Line) (g : K → K) : Prop where
  valid : L.Valid
  ribbon : Ribbon (r+m) g
  wind : Wind ℓ g
  lip (ψ : K) : Price (-m) (difZ g ψ 1)
  freq (ψ : K) : Freq m (g ψ / L.β)

/-- Envelope bandwidths: `r+m` in longitude, `m` in transverse variables.
No amplitude hypothesis here. -/
structure Leaf.Mild (x : Leaf) (r m : ℝ) (ℓ : K) : Prop where
  carrier : MildStamp r m ℓ x.L x.g
  web : Web (r+m) m m x.U

/-! ## Local waves -/

/-- Local patch specification. -/
@[ext] structure Post where
  L : Line
  α : K
  f : K

/-- Local variables: scaled sheared longitude `t` and transverse variables. -/
abbrev PatchDom := K × Y

/-- Patch amplitude. -/
abbrev Tile := PatchDom → KC

/-- A cutoff used for either localization. -/
abbrev Taper := K → KC

/-- A chosen phase-fiber angle for `z`. Use longitude within π of α.
Well-defined mod 2π in the region we will need. -/
def eyeAngle (r : KS3) (α : K) (z : Sp) : K :=
  Classical.epsilon fun χ =>
    ∃ p : Polar, 0 < p.1 ∧ |p.2.2| < 1 ∧ |p.2.1 - α| < K.pi ∧
      z = KSpin.phase χ (polarPt r p)

namespace Post

structure Mild (p : Post) (m : ℝ) : Prop where
  valid : p.L.Valid
  freq : Freq m p.f

variable (p : Post)

/-- Angular frequency with ℓ⁻² factored out. -/
def g : K := p.L.β * p.f

variable (ℓ : K)

def tick (ψ : K) : K := wrapAngle (ψ - p.α) / ℓ

def tone (t : K) : KC := KC.phase (p.g * t / ℓ)

def wave (u : Tile) : Pattern KC :=
  fun ψ y => p.tone ℓ (p.tick ℓ ψ) * u (p.tick ℓ ψ, y)

def shutter (θ : K) (v : Taper) (z : Sp) : KC :=
  v (wrapAngle (eyeAngle p.L.frm p.α z - θ) / ℓ)

variable (j : Fin 2)

/-- Local wave in oscillator representation, component `j`. -/
def ray (u : Tile) : Sp → KC :=
  fun z => p.L.packOne ℓ j 0 (p.wave ℓ u) z j

/-- Localized also in phase angle. -/
def shot (θ : K) (v : Taper) (u : Tile) : Sp → KC :=
  p.shutter ℓ θ v * p.ray ℓ j u

end Post

/-! ## Localization -/

/-- Packet in its one helicity component. -/
def Leaf.signal (x : Leaf) (ℓ : K) : Sp → KC := fun z => x.packet ℓ z x.hel

def Leaf.post (x : Leaf) (α : K) : Post := ⟨x.L, α, x.f α⟩

/-- Phase residual after removing constant and linear parts at patch center. -/
def chirp (ℓ : K) (g : K → K) (α t : K) : KC :=
  stamp ℓ g (α+ℓ*t) * conj (stamp ℓ g α) * KC.phase (-(g α * t / ℓ))

namespace Leaf

variable (x : Leaf) (ℓ α : K)

/-- Localize in sheared longitude and write in patch coordinates. -/
def tile (c : Taper) : Tile :=
  fun u => c u.1 * chirp ℓ x.g α u.1 * x.U (α + ℓ*u.1) u.2

/-- Signal windowed around `α`. -/
def slot (c : Taper) : Sp → KC :=
  stamp ℓ x.g α • (x.post α).ray ℓ x.hel (x.tile ℓ α c)

/-- With additional phase-angle window. -/
def slice (θ : K) (c v : Taper) : Sp → KC :=
  stamp ℓ x.g α • (x.post α).shot ℓ x.hel θ v (x.tile ℓ α c)

theorem slice_eq (θ : K) (c v : Taper) :
    x.slice ℓ α θ c v = (x.post α).shutter ℓ θ v * x.slot ℓ α c :=
  (mul_smul_comm ..).symm

end Leaf

/-- Broaden the cutoff by convolving with a uniform window. -/
def broaden (b : K) (c : Taper) : Taper :=
  fun t => ∫ᶻ u in (-b)..b, c (t-u)

/-! ## Basic properties -/

variable {r m m' : ℝ} {ℓ : K}

theorem Pitch.r_pos (h : Pitch r m ℓ) : 0 < r :=
  lt_of_le_of_lt (by have := h.nonneg; positivity) h.small

theorem Pitch.move (h : Pitch r m ℓ) (hm : 0 ≤ m') (hs : 10*m' < r) :
    Pitch r m' ℓ := ⟨h.pos,h.price,hm,hs⟩

theorem Freq.mono {f : K} (h : Freq m f) (hm : m ≤ m') : Freq m' f :=
  ⟨h.pos,h.price.mono (neg_le_neg hm),h.low.mono hm⟩

theorem MildStamp.mono {L : Line} {g : K → K} (h : MildStamp r m ℓ L g)
    (hm : m ≤ m') : MildStamp r m' ℓ L g :=
  ⟨h.valid,h.ribbon.mono (by gcongr),h.wind,
    fun _ => (h.lip _).mono (neg_le_neg hm),fun _ => (h.freq _).mono hm⟩

theorem Leaf.Mild.mono {x : Leaf} (h : x.Mild r m ℓ) (hm : m ≤ m') : x.Mild r m' ℓ :=
  ⟨h.carrier.mono hm,h.web.mono (by gcongr) hm hm⟩

theorem Post.Mild.mono {p : Post} (h : p.Mild m) (hm : m ≤ m') : p.Mild m' :=
  ⟨h.valid,h.freq.mono hm⟩

theorem Leaf.Mild.post {x : Leaf} (h : x.Mild r m ℓ) (α : K) : (x.post α).Mild m :=
  ⟨h.carrier.valid,h.carrier.freq α⟩

theorem Post.periodic_wave (p : Post) (ℓ : K) (u : Tile) :
    PeriodicAngle (p.wave ℓ u) := by
  intro ψ k hk
  funext y
  simp only [Post.wave,tick,add_sub_right_comm,periodicAngle_wrapAngle _ hk]

@[simp] theorem abs_chirp (ℓ : K) (g : K → K) (α t : K) :
    (chirp ℓ g α t).abs = 1 := by simp [chirp, stamp]

theorem Line.packOne_miss (L : Line) (ℓ : K) {j : Fin 2}
    (g : K → K) (u : Pattern KC) (z : Sp) {i : Fin 2} (h : i ≠ j) :
    L.packOne ℓ j g u z i = 0 := by
  unfold packOne pack unradiation unpolar
  split
  · rfl
  · simp only [Pi.smul_apply, integralZ_apply, exposeFilm,
      Pi.single_eq_of_ne h, smul_zero, integralZ_zero, mul_zero]

theorem Line.packOne_single (L : Line) (ℓ : K) (j : Fin 2)
    (g : K → K) (u : Pattern KC) (z : Sp) :
    L.packOne ℓ j g u z = Pi.single j (L.packOne ℓ j g u z j) := by
  funext i
  obtain rfl | h := eq_or_ne i j
  · rw [Pi.single_eq_same]
  · rw [packOne_miss _ _ _ _ _ h, Pi.single_eq_of_ne h]

theorem Leaf.packet_eq_single (x : Leaf) (ℓ : K) (z : Sp) :
    x.packet ℓ z = Pi.single x.hel (x.signal ℓ z) :=
  Line.packOne_single ..

theorem Post.packOne_wave (p : Post) (ℓ : K) (j : Fin 2) (u : Tile) (z : Sp) :
    p.L.packOne ℓ j 0 (p.wave ℓ u) z = Pi.single j (p.ray ℓ j u z) :=
  Line.packOne_single ..

namespace Leaf.Mild

variable {x : Leaf}

theorem post_g (h : x.Mild r m ℓ) (α : K) : (x.post α).g = x.g α :=
  mul_div_cancel₀ _ h.carrier.valid.radius.ne_zero

theorem periodic_stamp (h : x.Mild r m ℓ) : PeriodicAngle (stamp ℓ x.g) :=
  h.carrier.wind.periodic h.carrier.ribbon.periodic

/-- A slot is a windowed packet. -/
theorem slot_eq_signal (h : x.Mild r m ℓ) (hℓ : ℓ ≠ 0) (α : K) (c : Taper) :
    x.slot ℓ α c =
      ({ x with U := fun ψ => c (wrapAngle (ψ-α)/ℓ) • x.U ψ }).signal ℓ := by
  let u := fun ψ => c (wrapAngle (ψ-α)/ℓ) • x.U ψ
  let w := (x.post α).wave ℓ (x.tile ℓ α c)
  have e : stamp ℓ x.g α • w = fun ψ => stamp ℓ x.g ψ • u ψ := by
    funext ψ y
    let t := wrapAngle (ψ-α)/ℓ
    have hp {A : Type} {f : K → A} (hf : PeriodicAngle f) : f (α+ℓ*t) = f ψ := by
      rw [show ℓ*t = wrapAngle (ψ-α) from mul_div_cancel₀ _ hℓ]
      simpa only [add_sub_cancel] using (hf.translate' α).wrapAngle_eq (ψ-α)
    change stamp ℓ x.g α * ((x.post α).tone ℓ t * (c t * chirp ℓ x.g α t * x.U (α+ℓ*t) y))
      = stamp ℓ x.g ψ * (c t * x.U ψ y)
    rw [Post.tone, h.post_g, chirp, hp h.periodic_stamp, hp h.web.periodic]
    calc
      _ = (conj (stamp ℓ x.g α) * stamp ℓ x.g α) *
          (KC.phase (x.g α * t/ℓ) * KC.phase (-(x.g α * t/ℓ))) *
          (stamp ℓ x.g ψ * (c t * x.U ψ y)) := by ac_rfl
      _ = _ := by rw [conj_stamp_mul_self, ← KC.phase_add, add_neg_cancel,
                      KC.phase_zero, one_mul, one_mul]
  have b := x.L.packOne_stamp_add ℓ x.hel 0 x.g u
  rw [zero_add, ← e, Line.packOne_smul] at b
  funext z
  exact congrArg (fun f => f z x.hel) b.symm

theorem slot_one (h : x.Mild r m ℓ) (hℓ : ℓ ≠ 0) (α : K) :
    x.slot ℓ α 1 = x.signal ℓ := by
  rw [h.slot_eq_signal hℓ]
  simp only [Pi.one_apply, one_smul]

theorem periodic_slot (h : x.Mild r m ℓ) (hℓ : ℓ ≠ 0) :
    PeriodicAngle (x.slot ℓ) := by
  intro α k hk
  funext c
  rw [h.slot_eq_signal hℓ, h.slot_eq_signal hℓ]
  simp only [← sub_sub, periodicAngle_wrapAngle.sub_period _ hk]

end Leaf.Mild

/-! ## Linearity -/

namespace Post

variable (p : Post) (ℓ : K) (j : Fin 2)

theorem wave_add (u w : Tile) : p.wave ℓ (u+w) = p.wave ℓ u + p.wave ℓ w :=
  funext fun _ => funext fun _ => mul_add _ _ _

theorem wave_smul (k : KC) (u : Tile) : p.wave ℓ (k • u) = k • p.wave ℓ u :=
  funext fun _ => funext fun _ => mul_left_comm _ _ _

theorem ray_add (u w : Tile) : p.ray ℓ j (u+w) = p.ray ℓ j u + p.ray ℓ j w := by
  funext z
  rw [Pi.add_apply, ray, wave_add, Line.packOne_add]
  rfl

theorem ray_smul (k : KC) (u : Tile) : p.ray ℓ j (k • u) = k • p.ray ℓ j u := by
  funext z
  rw [Pi.smul_apply, ray, wave_smul, Line.packOne_smul]
  rfl

variable (θ : K) (v : Taper)

theorem shot_add (u w : Tile) :
    p.shot ℓ j θ v (u+w) = p.shot ℓ j θ v u + p.shot ℓ j θ v w := by
  rw [shot, ray_add, mul_add]
  rfl

theorem shot_smul (k : KC) (u : Tile) :
    p.shot ℓ j θ v (k • u) = k • p.shot ℓ j θ v u := by
  rw [shot, ray_smul, mul_smul_comm]
  rfl

def waveLinear : Tile →ₗ[KC] Pattern KC where
  toFun := wave p ℓ
  map_add' := wave_add p ℓ
  map_smul' := wave_smul p ℓ

@[simp] theorem wave_zero : wave p ℓ 0 = 0 :=
  (waveLinear p ℓ).map_zero

def rayLinear : Tile →ₗ[KC] (Sp → KC) where
  toFun := ray p ℓ j
  map_add' := ray_add p ℓ j
  map_smul' := ray_smul p ℓ j

@[simp] theorem ray_zero : ray p ℓ j 0 = 0 :=
  (rayLinear p ℓ j).map_zero

def shotLinear : Tile →ₗ[KC] (Sp → KC) where
  toFun := shot p ℓ j θ v
  map_add' := shot_add p ℓ j θ v
  map_smul' := shot_smul p ℓ j θ v

@[simp] theorem shot_zero : shot p ℓ j θ v 0 = 0 :=
  (shotLinear p ℓ j θ v).map_zero

end Post

/-! ## Post parameters -/

instance : Reps Post ((S3 × ℝ × ℝ) × ℝ × ℝ) :=
  .inject (fun p => (p.L, p.α, p.f)) fun _ _ e =>
    Post.ext (congrArg Prod.fst e) (congrArg (·.2.1) e) (congrArg (·.2.2) e)

theorem liftsOn_post_iff {A R : Type} [Reps A R] {s : Set A} {p : A → Post} :
    LiftsOn p s ↔
    LiftsOn (fun a => (p a).L) s ∧ LiftsOn (fun a => (p a).α) s ∧ LiftsOn (fun a => (p a).f) s :=
  show LiftsOn (fun a => ((p a).L, (p a).α, (p a).f)) s ↔ _ from
  ⟨fun h => ⟨h.fst,h.snd.fst,h.snd.snd⟩, fun h => h.1.pair (h.2.1.pair h.2.2)⟩

instance : Arcs Post where
  arc p := Arc (fun t => (p t).L) ∧ Arc (fun t => (p t).α) ∧ Arc (fun t => (p t).f)
  const _ := ⟨.const _, .const _, .const _⟩
  congr h e := ⟨h.1.congr (fun _ hx => congrArg _ (e hx)),
    h.2.1.congr (fun _ hx => congrArg _ (e hx)), h.2.2.congr (fun _ hx => congrArg _ (e hx))⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
