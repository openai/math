module

public import OAI.Analysis.AsymptoticField.Vector
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ChronologicalExpansion.Flue
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.SensingAperture.Cues
public import OAI.Analysis.AsymptoticField.SpatialIntegral.Definition
public import OAI.Analysis.AsymptoticField.CIWidth

/-!
# Aperture passenger records

IV, §§CA.3–5. The data (through their transport and calibration, and the
formula for the reference matrix and its variation) given to the
deterministic marker-resolution argument. Dual quantities: value and
first variation.

Passengers in local affine booking coordinates. Increment tickets relative
to aperture drifts replace cell PDE discretization and time differentiation.

See `Anchor` below; intended alongside valid `Lease` and capped `Cues`.

Then, calculus of linear readings, operator estimates for a change of transport.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SpatialIntegral
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade
open Analysis.AsymptoticField HarmonicTransfer
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale] [Params]

namespace Deletion
open TwoRegionControl ChronologicalExpansion SensingAperture Set Function

/-! ## Linear readers -/

abbrev Reader := Flame → (𝓡 × 𝓡)

/-- Linear on Wick and commutes with dual-scalar action. -/
structure Lens (L : Reader) : Prop where
  add : ∀ {X Y}, Lit X → Lit Y → L (X + Y) = L X + L Y
  smul : ∀ {X}, Lit X → ∀ c : 𝓡, L (c • X) = c • L X
  comm : ∀ {X}, Lit X → L (flick X) = (0, (L X).1)

/-- Operator bound. -/
def Fee (d : ℝ) (L : Reader) (A : ℝ) :=
  ∀ ⦃X B⦄, Lit X → Price d X B → dm d (L X) ≤ A * B

/-- Reader family preserving NI. -/
def Vista {α : Type} {α₀ : ℕ → Type} [Model α α₀] (L : α → Reader) (S : Set α) :=
  ∀ ⦃β : Type⦄ ⦃β₀ : ℕ → Type⦄ [Model β β₀] {X : β → Flame} {f : β → α} {T : Set β},
    NearlyInternalOn f T → MapsTo f T S → Lantern X T → NearlyInternalOn (fun i => L (f i) (X i)) T

/-- Evaluation on negative Lie derivative. -/
def play (L : Reader) (W B : Flame) := L (-burn B W)

/-! ## Field from an emitter at a receiver -/

section
variable {C : SimultaneousObservation.Params} (c : Cues C) (l : Lease)
variable (i : Ultra C.Row) (j : Ultra C.ColIx)

def emitDensity (t : 𝓡) (Z : Plume) (u v : AsymptoticVector3) :=
  (c.frame l (c.tx j) t *ᵥ Z v) ⨯₃ colForce
    (c.point l (c.rx i) t u - c.point l (c.tx j) t v)

/-- Biot–Savart from an emitting passenger at a receiving passenger.
In cell coordinates; after extracting scalar gain. -/
def emit (t : 𝓡) (Z : Plume) (u : AsymptoticVector3) :=
  c.H⁻¹ • ((c.frame l (c.rx i) t)⁻¹ *ᵥ spaceIntegral (emitDensity c l i j t Z u))

/-- Dual emission (includes clock-rate factor). -/
def beta (t : 𝓡) (W : Flame) : Flame :=
  let z := emit c l i j t (stem W)
  light z (emit c l i j t (tip W) + l.clock t • z)

/-! ## Short increments -/

/-- Junction of flight legs. -/
def seam : 𝓡 := 0.130

/-- Forward step on one leg during the aperture. -/
def Step (t t' : 𝓡) :=
  t ∈ times ∧ t' ∈ times ∧ t ≤ t' ∧ (t' ≤ seam ∨ seam ≤ t)

/-- Weight for first variation. -/
abbrev gauge := SensingAperture.V (-1.005)

/-- Drift increment. -/
def drift (z : AsymptoticVector3) (t t' : 𝓡) : Flame := fun u =>
  let d := l.drift z t t' (c.label z u)
  (c.lin⁻¹ *ᵥ d.1, c.lin⁻¹ *ᵥ d.2)

/-- Diffusion coefficient per unit time. -/
def noise (γ : 𝓡) (z : AsymptoticVector3) (t : 𝓡) : AsymptoticMatrix3 × AsymptoticMatrix3 :=
  let A := (c.frame l z t)⁻¹
  let M := γ • (A * Aᵀ)
  (M, l.clock t • M)

/-- Transport ticket for a passenger over the increment. -/
structure Ride (γ : 𝓡) (z : AsymptoticVector3) (t t' : 𝓡) (P : Flame → Flame) : Prop
    extends Torch P where
  error : Watt gauge (P - id - sear (drift c l z t t') ((t' - t) • noise c l γ z t))
    (SensingAperture.V 100 * ‖t' - t‖ ^ 2)

/-! ## Record -/

/-- Test cell impulse against a vector. -/
def dipole (Z : Plume) (v : AsymptoticVector3) :=
  spaceIntegral (fun u => ((2 : 𝓡)⁻¹ • (v ⨯₃ u)) ⬝ᵥ Z u)

/-- Data at receiving markers, sending markers, and diffusion scalar. -/
structure Reel (C : SimultaneousObservation.Params) where
  rx : Ultra C.Row → 𝓡 → Flame
  ell : Ultra C.Row → 𝓡 → Reader
  tx : Ultra C.ColIx → 𝓡 → Flame
  γ : 𝓡

/-- Read at a receiver on constant cell velocity, at dwell. -/
def rxProbe (W : 𝓡 → Flame) (L : 𝓡 → Reader) (v : AsymptoticVector3) :=
  (play (L tDwell) (W tDwell) (fun _ => (v, 0))).1

def txProbe (W : 𝓡 → Flame) (v : AsymptoticVector3) :=
  dipole (stem (W tDwell)) v

/-- The aperture passenger record. The `tx` data can be the half-difference
of passengers with two signs. `ell` reads *backwards in time* (conservation
law). `signal` uses a single insertion of velocity `beta`. -/
structure Anchor (r : Reel C) (K dK : C.Mat) : Prop where
  rx : Lantern (uncurry r.rx) (univ ×ˢ times)
  rx_price : ∀ i, ∀ t ∈ times, Price gauge (r.rx i t) (Q 1)
  lens : ∀ i, ∀ t ∈ times, Lens (r.ell i t)
  fee : ∀ i, ∀ t ∈ times, Fee gauge (r.ell i t) (Q 1)
  vista : Vista (uncurry r.ell) (univ ×ˢ times)
  tx : Lantern (uncurry r.tx) (univ ×ˢ times)
  tx_price : ∀ j, ∀ t ∈ times, Price gauge (r.tx j t) (Q 1)
  gamma : ‖r.γ‖ ≤ SensingAperture.V (-1.999)
  rx_step : ∀ i, ∀ t t', Step t t' →
    ∃ P, Ride c l r.γ (c.rx i) t t' P ∧ r.rx i t' = P (r.rx i t) ∧
      (∀ X, Lit X → r.ell i t' (P X) = r.ell i t X)
  tx_step : ∀ j, ∀ t t', Step t t' →
    ∃ P, Ride c l r.γ (c.tx j) t t' P ∧ r.tx j t' = P (r.tx j t)
  rx_rank : ∀ I, c.rx3 I → ∀ v, ‖v‖ ≤
    Q 1 * ‖fun k => rxProbe (r.rx (I k)) (r.ell (I k)) v‖
  tx_rank : ∀ J, c.tx3 J → ∀ v, ‖v‖ ≤
    Q 1 * ‖fun k => txProbe (r.tx (J k)) v‖
  signal : ∀ i j, HasCI tApproach tPack (fun t =>
      play (r.ell i t) (r.rx i t) (beta c l i j t (r.tx j t)))
    (C.entry K i j, C.entry dK i j)

end

/-! ## Operator calculus -/

variable {X Y V W : Flame} {L K : Reader} {T S : Flame → Flame}
variable {d A B C : ℝ}

lemma Lens.map_zero (h : Lens L) : L 0 = 0 := by
  simpa using h.smul Lit.zero 0

lemma Lens.neg (h : Lens L) (hx : Lit X) : L (-X) = -L X := by
  simpa using h.smul hx (-1)

lemma Lens.sub (h : Lens L) (hx : Lit X) (hy : Lit Y) :
    L (X - Y) = L X - L Y := by
  rw [sub_eq_add_neg, h.add hx hy.neg, h.neg hy, sub_eq_add_neg]

lemma Lens.comp (h : Lens L) (ht : Torch T) : Lens (L ∘ T) where
  add hx hy := (congrArg L (ht.add hx hy)).trans (h.add (ht.lit hx) (ht.lit hy))
  smul hx c := (congrArg L (ht.smul hx c)).trans (h.smul (ht.lit hx) c)
  comm hx := (congrArg L (ht.comm hx)).trans (h.comm (ht.lit hx))

lemma Lens.minus (h : Lens L) (g : Lens K) : Lens (L - K) where
  add hx hy := by simp only [Pi.sub_apply, h.add hx hy, g.add hx hy]; abel
  smul hx c := by rw [Pi.sub_apply, Pi.sub_apply, h.smul hx, g.smul hx, smul_sub]
  comm hx := by rw [Pi.sub_apply, h.comm hx, g.comm hx, Prod.mk_sub_mk, sub_self]; rfl

def Lens.linearMap (h : Lens L) : litSpace →ₗ[𝓡] (𝓡 × 𝓡) where
  toFun x := L x
  map_add' x y := h.add x.prop y.prop
  map_smul' c x := h.smul x.prop c

lemma Lens.fst_congr (h : Lens L) (hx : Lit X) (hy : Lit Y)
    (he : stem X = stem Y) : (L X).1 = (L Y).1 := by
  have hf : flick X = flick Y := congrArg (light 0) he
  exact (Prod.mk.inj ((h.comm hx).symm.trans
    ((congrArg L hf).trans (h.comm hy)))).2

lemma Fee.mono (h : Fee d L A) (hle : A ≤ B) : Fee d L B :=
  fun _ _ hx hb => (h hx hb).trans (mul_le_mul_of_nonneg_right hle hb.nonneg)

lemma Fee.comp (h : Fee d L A) (ht : Torch T) (hb : Watt d T B) :
    Fee d (L ∘ T) (A * B) :=
  fun _ _ hx hy => (h (ht.lit hx) (hb hx hy)).trans (mul_assoc ..).ge

lemma Fee.comp_one (h : Fee d L A) (ht : Torch T) (hb : Watt d T 1) :
    Fee d (L ∘ T) A :=
  (h.comp ht hb).mono (mul_one _).le

lemma fee_sub_trans {J : Reader} (h : Fee d (L - K) A) (g : Fee d (K - J) A) :
    Fee d (L - J) A := by
  rw [← sub_add_sub_cancel L K J]
  exact fun _ _ hx hb => dm_add_le (h hx hb) (g hx hb)

lemma fee_comp_close (hl : Lens L) (h : Fee d L A)
    (ht : Torch T) (hs : Torch S) (hb : Watt d (T - S) B) :
    Fee d (L ∘ T - L ∘ S) (A * B) := by
  intro X C hx hy
  rw [Pi.sub_apply, comp_apply, comp_apply, ← hl.sub (ht.lit hx) (hs.lit hx)]
  exact h.comp (ht.minus hs) hb hx hy

lemma fee_comp_sub (hl : Lens L) (h : Fee d L A) (h' : Fee d (L - K) (A * B))
    (ht : Torch T) (hs : Torch S) (hs' : Watt d S 1) (hb : Watt d (T - S) B) :
    Fee d (L ∘ T - K ∘ S) (A * B) :=
  fee_sub_trans (fee_comp_close hl h ht hs hb) (h'.comp_one hs hs')

lemma fee_sub_apply (hl : Lens L) (hx : Lit X) (hy : Lit Y)
    (h : dm d (L (X - Y)) ≤ A) (g : dm d ((L - K) Y) ≤ A) :
    dm d (L X - K Y) ≤ A := by
  rw [← sub_add_sub_cancel _ (L Y), ← hl.sub hx hy]
  exact dm_add_le h g

lemma Fee.fst (h : Fee d L A) (hd : 0 < d) (hl : Lens L) (hx : Lit X)
    (hb : WickBound (stem X) B) : ‖(L X).1‖ ≤ A * B := by
  let Y := light (stem X) 0
  have hy : Lit Y := ⟨hx.stem, Wick.zero⟩
  rw [hl.fst_congr hx hy rfl]
  exact (norm_fst_le_dm ..).trans (h hy ((price_pair_iff hd).mpr
    ⟨hb, WickBound.zero (div_nonneg hb.nonneg hd.le)⟩))

lemma Fee.lower (h : Fee d L A) (hl : Lens L) {d' : ℝ} (hd' : 0 < d') (hle : d' ≤ d) :
    Fee d' L A := by
  intro X B hx hb
  have hd := hd'.trans_le hle
  refine (dm_le_iff hd').mpr ⟨h.fst hd hl hx hb.stem, ?_⟩
  have hc : Price d X (d * (B / d')) := (hb.reweight hd' _).mono (by
    rw [abs_of_pos hd, max_le_iff, and_iff_left le_rfl]
    exact (mul_div_cancel₀ B hd'.ne').ge.trans
      (by gcongr ?_ * _; exact div_nonneg hb.nonneg hd'.le))
  refine ((dm_le_iff hd).mp (h hx hc)).2.trans ?_
  apply le_of_eq; field_simp

/-- Apply the reader on a burn. -/
lemma Fee.play (h : Fee d L A) (hd : 0 < d)
    (hx : Lit X) (hb : Price d X B) (hv : Gas V) (hc : Price d V C) :
    dm d (play L X V) ≤ A * (C * B) :=
  h ((Torch.burn hv).lit hx).neg (Watt.burn hd hv hc hx hb).neg

lemma Lens.play_add (hl : Lens L) (hx : Lit X) (hv : Gas V) (hw : Gas W) :
    play L X (V + W) = play L X V + play L X W := by
  rw [play, burn_add_left hv hw hx, neg_add]
  exact hl.add ((Torch.burn hv).lit hx).neg ((Torch.burn hw).lit hx).neg

lemma Lens.play_smul (hl : Lens L) (hx : Lit X) (hv : Gas V) (c : 𝓡) :
    play L X (c • V) = c • play L X V := by
  rw [play, burn_smul_left, ← smul_neg]
  exact hl.smul ((Torch.burn hv).lit hx).neg c

lemma lie_local {z v w : Plume} (hz : Wick z) (he : EqOn v w tight) :
    ChronologicalExpansion.lie v z = ChronologicalExpansion.lie w z := by
  unfold ChronologicalExpansion.lie
  refine congrArg (ccurl univ) (funext fun u => ?_)
  by_cases hu : u ∈ tight
  · rw [he hu]
  · simp only [hz.out hu, map_zero, LinearMap.zero_apply]

lemma burn_local (hx : Lit X) (he : EqOn V W tight) : burn V X = burn W X := by
  have he1 : EqOn (stem V) (stem W) tight := fun _ hu => congrArg Prod.fst (he hu)
  have he2 : EqOn (tip V) (tip W) tight := fun _ hu => congrArg Prod.snd (he hu)
  rw [burn, burn, lie_local hx.stem he1, lie_local hx.tip he1, lie_local hx.stem he2]

lemma play_local (hx : Lit X) (he : EqOn V W tight) : play L X V = play L X W :=
  congrArg (L ∘ Neg.neg) (burn_local hx he)

/-! ## Comparing nominal terms -/

/-- Compatibility of nominal terms. -/
def Match (L K : Reader) :=
  ∀ ⦃X Y⦄, Lit X → Lit Y → stem X = stem Y → (L X).1 = (K Y).1

lemma Match.play (h : Match L K) (hx : Lit X) (hy : Lit Y)
    (hv : Gas V) (hw : Gas W) (hz : stem X = stem Y) (he : stem V = stem W) :
    (play L X V).1 = (play K Y W).1 := by
  refine h ((Torch.burn hv).lit hx).neg ((Torch.burn hw).lit hy).neg ?_
  change -ChronologicalExpansion.lie (stem V) (stem X) = -ChronologicalExpansion.lie (stem W) (stem Y)
  rw [hz, he]

/-! ## Reader families -/

section
variable {α β : Type} {α₀ β₀ : ℕ → Type} [Model α α₀] [Model β β₀]
variable {L : α → Reader} {X V : α → Flame} {S : Set α} {T : Set β}

lemma Vista.apply (h : Vista L S) (hx : Lantern X S) :
    NearlyInternalOn (fun i => L i (X i)) S :=
  h NearlyInternalOn.id (mapsTo_id _) hx

lemma Vista.play (h : Vista L S) (hx : Lantern X S) (hv : Smoke V S) :
    NearlyInternalOn (fun i => play (L i) (X i) (V i)) S :=
  h.apply (hx.burn hv).neg

lemma Vista.comp (h : Vista L S) {f : β → α} (hf : NearlyInternalOn f T) (hf' : MapsTo f T S) :
    Vista (L ∘ f) T := by
  intro _ _ _ _ _ _ hg hg' hx
  exact h (hf.comp hg hg') (hf'.comp hg') hx

end

def Seen (L : Reader) :=
  ∀ ⦃α : Type⦄ ⦃α₀ : ℕ → Type⦄ [Model α α₀] {X : α → Flame} {S : Set α},
    Lantern X S → NearlyInternalOn (fun i => L (X i)) S

variable {α : Type} {α₀ : ℕ → Type} [Model α α₀] {S : Set α}

lemma Vista.seen {L : α → Reader} (h : Vista L S) {i : α} (hi : i ∈ S) :
    Seen (L i) := by
  intro _ _ _ _ _ hx
  exact h (NearlyInternalOn.const i) (fun _ _ => hi) hx

lemma Seen.vista (h : Seen L) : Vista (fun _ => L) S := by
  intro _ _ _ _ _ _ _ _ hx
  exact h hx

end Deletion

/-! ## More operator estimates -/

namespace ChronologicalExpansion

variable {X Y Z V W : Flame} {T S T' S' : Flame → Flame}
variable {d A B : ℝ}

lemma Price.add_sub (h : Price d (X - Y) A) (g : Price d (Y - Z) A) :
    Price d (X - Z) A := by
  rw [← sub_add_sub_cancel X Y]
  exact h.add g

lemma Watt.unit (h : Watt d T 1) (hx : Lit X) (ha : Price d X A) :
    Price d (T X) A :=
  (h hx ha).mono (one_mul _).le

lemma Watt.unit_comp (h : Watt d T 1) (hs : Watt d S A) (hts : Torch S) :
    Watt d (T ∘ S) A :=
  (h.comp hs hts).mono (one_mul _).le

lemma Watt.both (h : Watt d (T - S) A) (ht : Torch T) (ht1 : Watt d T 1)
    (hx : Lit X) (hy : Lit Y) (hb : Price d Y B) (he : Price d (X - Y) (A * B)) :
    Price d (T X - S Y) (A * B) := by
  refine Price.add_sub (Y := T Y) ?_ (h hy hb)
  rw [← ht.sub hx hy]
  exact ht1.unit (hx.sub hy) he

lemma Watt.comp_both (h : Watt d (T - T') A) (g : Watt d (S - S') A)
    (ht : Torch T) (hs : Torch S) (hs' : Torch S') (ht1 : Watt d T 1) (hs1 : Watt d S' 1) :
    Watt d (T ∘ S - T' ∘ S') A :=
  fun _ _ hx hb => h.both ht ht1 (hs.lit hx) (hs'.lit hx) (hs1.unit hx hb) (g hx hb)

lemma Watt.comp_close (h : Watt d (T - _root_.id) A) (g : Watt d (S - _root_.id) A)
    (ht : Torch T) (hs : Torch S) (ht1 : Watt d T 1) :
    Watt d (T ∘ S - _root_.id) A :=
  h.comp_both g ht hs Torch.id ht1 (Watt.id _)

lemma Watt.congr (h : Watt d T A) (he : ∀ X, Lit X → S X = T X) :
    Watt d S A := by
  intro X _ hx hb
  rw [he X hx]
  exact h hx hb

lemma Watt.same (h : Watt d (T - S) 0) (hd : 0 < d) (ht : Torch T) (hs : Torch S)
    (hx : Lit X) : T X = S X := by
  have hp := h hx (hx.best d)
  rw [zero_mul] at hp
  exact sub_eq_zero.mp (hp.eq_zero hd ((ht.lit hx).sub (hs.lit hx)))

lemma Watt.sear_sub (hd : 0 < d) (hv : Gas V) (hw : Gas W)
    (ha : Price d (V - W) A) {G H} (hb : dm d (G - H) ≤ A) :
    Watt d (ChronologicalExpansion.sear V G - ChronologicalExpansion.sear W H) A :=
  (Watt.sear hd (hv.sub hw) ha hb).congr fun _ hx =>
    (sear_sub_left hv hw _ _ hx).symm

/-- Compare transports sharing covariance; first order difference
from drift only. -/
lemma watt_compare (hd : 0 < d) (c : 𝓡) (hv : Gas V) (hw : Gas W) (hz : Gas Z)
    {G} (ht : Watt d (T - id - sear V G) A)
    (hs : Watt d (S - id - sear W G) A)
    (ha : Price d (V - W - c • Z) A) :
    Watt d (T - S + c • burn Z) A := by
  refine ((ht.sub hs).sub (Watt.burn hd ((hv.sub hw).sub (hz.smul c)) ha)).congr ?_
  intro X hx
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, sear]
  rw [burn_sub_left (hv.sub hw) (hz.smul c) hx, burn_sub_left hv hw hx, burn_smul_left]
  abel

end ChronologicalExpansion

/-! ## Comparing readings -/

namespace Deletion
open ChronologicalExpansion

variable {X Y V : Flame} {L K : Reader} {T S : Flame → Flame}
variable {d A B δ : ℝ}

/-- Stability in reader and passenger. -/
lemma play_change (hd : 0 < d)
    (hl : Lens L) (hf : Fee d L A) (hk : Fee d (L - K) (A * δ))
    (hx : Lit X) (hy : Lit Y) (he : Price d (X - Y) (δ * A)) (hb : Price d Y A)
    (hv : Gas V) (ha : Price d V B) :
    dm d (play L X V - play K Y V) ≤ δ * (A * (B * A)) := by
  have ht := Torch.burn hv
  unfold play
  refine fee_sub_apply hl (ht.lit hx).neg (ht.lit hy).neg ?_ ?_
  · rw [neg_sub_neg, ← neg_sub, ← ht.sub hx hy]
    exact (hf.play hd (hx.sub hy) he hv ha).trans (by apply le_of_eq; ring)
  · exact (hk.play hd hy hb hv ha).trans (by apply le_of_eq; ring)

/-- Short crossed increment compared to the reference play. -/
lemma play_cross (hd : 0 < d)
    (hl : Lens L) (hf : Fee d L A) (hk : Fee d (L - K) (A * δ))
    (hx : Lit X) (hy : Lit Y) (he : Price d (X - Y) (δ * A)) (hb : Price d Y A)
    (hp : Price d X A)
    (hv : Gas V) (ha : Price d V B)
    (c : 𝓡) (ht : Torch T) (hs : Torch S)
    (hw : Watt d (T - S + c • burn V) (‖c‖ * δ * B)) :
    dm d (L (T X) - L (S X) - c • play K Y V) ≤ ‖c‖ * (δ * (A * (B * A))) := by
  rw [← sub_add_sub_cancel _ (c • play L X V)]
  refine dm_add_le ?_ ?_
  · have hz := (Torch.burn hv).lit hx
    rw [play, hl.neg hz, smul_neg, sub_neg_eq_add, ← hl.smul hz,
      ← hl.sub (ht.lit hx) (hs.lit hx),
      ← hl.add ((ht.lit hx).sub (hs.lit hx)) (hz.smul c)]
    exact (hf (((ht.lit hx).sub (hs.lit hx)).add (hz.smul c)) (hw hx hp)).trans
      (by apply le_of_eq; ring)
  · rw [← smul_sub, dm_smul]
    exact mul_le_mul_of_nonneg_left (play_change hd hl hf hk hx hy he hb hv ha)
      (norm_nonneg _)

end Deletion
end StableCascade

end

end OAI.MathematicalPhysics.NavierStokes
