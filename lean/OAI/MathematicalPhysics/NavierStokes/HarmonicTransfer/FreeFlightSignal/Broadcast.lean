module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Symbols
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.RiffLaw
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PlayingChargingSolverWithReserves
public import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscMatrix

/-!
# Broadcasting the signal

Lift the meridian integrands to echo space and price them there.
From these broadcasts we get plain fields, with analytic dependence
on data. For edges we use angular average (no true angular variation
at the bank), for volumes the plain source of the through solver.
The quieting argument corresponds to Paper II A6.7.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.FreeFlightSignal
open Analysis.AsymptoticField Set

/-!
## Pricing the moment polynomials

Uniform polynomial estimates. We'll use on echoes (including
tracking oscillatory fractions, and discs), and for scalar comparisons.
-/

section
open scoped FastCol

/-! ### Graded costs for our two polynomials -/

section
variable [Scale]

variable {k : ℕ} {r s : ℝ}

section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra 𝓡 R] [Algebra 𝓡 S]
variable {x v T : R × R} {L : R}

theorem bulk_map (φ : R →ₐ[𝓡] S) :
    φ (bulk k x v L) = bulk k (φ x.1, φ x.2) (φ v.1, φ v.2) (φ L) := by
  simp only [bulk, map_sub, map_mul, ← grad_map, ← hess_map, map_zero, map_one]

theorem edge_map (φ : R →ₐ[𝓡] S) :
    φ (edge k x v T) = edge k (φ x.1, φ x.2) (φ v.1, φ v.2) (φ T.1, φ T.2) := by
  simp only [edge, map_sub, map_smul, map_mul, map_add, map_pow, map_neg, ← grad_map]

/-- Graded admissibility. Closure as below ensures our volume and
surface tests have the expected costs (two velocities and, on
the surface, one additional radius factor). -/
structure Tariff (P : R → ℝ → Prop) : Prop where
  cash {z : 𝓡} : ‖z‖ ≤ 1 → P (algebraMap 𝓡 R z) 1
  neg {a r} : P a r → P (-a) r
  add {a b r} : P a r → P b r → P (a + b) r
  mul {a b r s} : P a r → P b s → P (a * b) (r * s)

namespace Tariff

variable {P : R → ℝ → Prop} (d : Tariff P) {a b : R}

include d

lemma zero : P 0 1 := map_zero (algebraMap 𝓡 R) ▸ d.cash (by simp)

lemma one : P 1 1 := map_one (algebraMap 𝓡 R) ▸ d.cash (by simp)

lemma sub (h : P a r) (g : P b r) : P (a - b) r := by
  rw [sub_eq_add_neg]
  exact d.add h (d.neg g)

lemma left (h : P a 1) (g : P b r) : P (a * b) r := one_mul r ▸ d.mul h g

lemma right (h : P a r) (g : P b 1) : P (a * b) r := mul_one r ▸ d.mul h g

lemma pow (h : P a 1) (n : ℕ) : P (a ^ n) 1 := by
  induction n with
  | zero => rw [pow_zero]; exact d.one
  | succ n ih => rw [pow_succ]; exact d.left ih h

lemma price_moment (hx : P x.1 1 ∧ P x.2 1) {i j} : P (moment k i j x) 1 := by
  unfold moment
  refine Finset.sum_induction _ (fun z => P z 1) (fun _ _ => d.add) d.zero ?_
  exact fun _ _ => d.left (d.left (d.cash (norm_coef ..)) (d.pow hx.1 _)) (d.pow hx.2 _)

lemma price_grad (hx : P x.1 1 ∧ P x.2 1) (hv : P v.1 r ∧ P v.2 r) : P (grad k x v) r :=
  d.add (d.left (d.price_moment hx) hv.1) (d.left (d.price_moment hx) hv.2)

theorem volume (k) (hx : P x.1 1 ∧ P x.2 1) (hv : P v.1 s ∧ P v.2 s)
    (hL : P L (s ^ 2)) : P (bulk k x v L) (s ^ 2) := by
  refine d.sub ?_ (d.right hL (d.price_grad hx ⟨d.one, d.zero⟩))
  rw [pow_two]
  exact d.add (d.add
    (d.left (d.price_moment hx) (d.mul hv.1 hv.1))
    (d.left (d.price_moment hx) (d.mul hv.2 hv.2)))
    (d.left (d.price_moment hx) (d.add (d.mul hv.1 hv.2) (d.mul hv.2 hv.1)))

theorem surface (k) (hx : P x.1 1 ∧ P x.2 1) (hr : P x.1 r)
    (hv : P v.1 s ∧ P v.2 s) (ht : P T.1 1 ∧ P T.2 1) :
    P (edge k x v T) (s ^ 2 * r) := by
  simp only [edge, Algebra.smul_def, pow_two]
  have n := d.right hr ht.2
  have m := d.right (d.neg hr) ht.1
  refine d.sub (d.left (d.cash (by trop [])) (d.mul
    (d.add (d.mul hv.1 hv.1) (d.mul hv.2 hv.2))
    (d.price_grad hx ⟨n, m⟩))) ?_
  rw [mul_assoc s]
  exact d.mul (d.price_grad hx hv) (d.add (d.mul hv.1 n) (d.mul hv.2 m))

end Tariff

end

section
variable {R : Type} [NormedCommRing R] [NormedAlgebra 𝓡 R]

lemma discTariff : Tariff (fun (f : 𝓡 → R) _ => Disc f) where
  cash _ := Disc.const _
  add := Disc.add
  neg := Disc.neg
  mul := Disc.mul

variable {x v T : 𝓡 → R × R} {L : 𝓡 → R}

theorem disc_bulk (hx : Disc x) (hv : Disc v) (hL : Disc L) :
    Disc (fun z => bulk k (x z) (v z) (L z)) := by
  refine (discTariff.volume (s := 1) (x := (Prod.fst ∘ x, Prod.snd ∘ x))
    (v := (Prod.fst ∘ v, Prod.snd ∘ v))
    k ⟨hx.fst, hx.snd⟩ ⟨hv.fst, hv.snd⟩ hL).congr fun z _ => ?_
  exact bulk_map (Pi.evalAlgHom 𝓡 (fun _ => R) z)

theorem disc_edge (hx : Disc x) (hv : Disc v) (ht : Disc T) :
    Disc (fun z => edge k (x z) (v z) (T z)) := by
  refine (discTariff.surface (s := 1) (r := 1) (x := (Prod.fst ∘ x, Prod.snd ∘ x))
    (v := (Prod.fst ∘ v, Prod.snd ∘ v)) (T := (Prod.fst ∘ T, Prod.snd ∘ T))
    k ⟨hx.fst, hx.snd⟩ hx.fst
    ⟨hv.fst, hv.snd⟩ ⟨ht.fst, ht.snd⟩).congr fun z _ => ?_
  exact edge_map (Pi.evalAlgHom 𝓡 (fun _ => R) z)

end

end

/-! ### Passing a fractional error estimate through a formula -/

variable {δ r s : ℝ}

/-- Tight comparison with a fractional cost, on scalars or pairs. -/
structure Tight {E : Type} [NormedAddCommGroup E] (δ : ℝ) (x x' : E) (r : ℝ) : Prop where
  frac : 0 ≤ δ
  left : ‖x‖ ≤ r
  right : ‖x'‖ ≤ r
  gap : ‖x - x'‖ ≤ δ * r

namespace Tight

section
variable {E : Type} [NormedAddCommGroup E] {x y x' y' : E}

lemma mono (h : Tight δ x x' r) (hs : r ≤ s) : Tight δ x x' s :=
  ⟨h.frac, h.left.trans hs, h.right.trans hs,
    h.gap.trans (mul_le_mul_of_nonneg_left hs h.frac)⟩

lemma refl (hd : 0 ≤ δ) (h : ‖x‖ ≤ r) : Tight δ x x r :=
  ⟨hd, h, h, by rw [sub_self, norm_zero]; exact mul_nonneg hd ((norm_nonneg x).trans h)⟩

lemma neg (h : Tight δ x x' r) : Tight δ (-x) (-x') r :=
  ⟨h.frac, by simpa using h.left, by simpa using h.right,
    by rw [neg_sub_neg, norm_sub_rev]; exact h.gap⟩

variable [IsUltrametricDist E]

lemma add (h : Tight δ x x' r) (g : Tight δ y y' r) : Tight δ (x + y) (x' + y') r where
  frac := h.frac
  left := um_add h.left g.left
  right := um_add h.right g.right
  gap := by
    rw [add_sub_add_comm]
    exact um_add h.gap g.gap

lemma sub (h : Tight δ x x' r) (g : Tight δ y y' r) : Tight δ (x - y) (x' - y') r :=
  by simpa only [sub_eq_add_neg] using h.add g.neg

variable [Scale] {a a' : 𝓡}

lemma smul [NormedSpace 𝓡 E] (h : Tight δ a a' r) (g : Tight δ x x' s) :
    Tight δ (a • x) (a' • x') (r * s) := by
  refine ⟨h.frac, norm_smul_le_of_le h.left g.left, norm_smul_le_of_le h.right g.right, ?_⟩
  refine um_via (a' • x) ?_ ?_
  · rw [← sub_smul, ← mul_assoc]
    exact norm_smul_le_of_le h.gap g.left
  · rw [← smul_sub, mul_left_comm]
    exact norm_smul_le_of_le h.right g.gap

lemma mul {b b' : 𝓡} (h : Tight δ a a' r) (g : Tight δ b b' s) :
    Tight δ (a * b) (a' * b') (r * s) :=
  h.smul g
end

variable [Scale]

lemma tariff (hd : 0 ≤ δ) : Tariff (fun (p : 𝓡 × 𝓡) => Tight δ p.1 p.2) where
  cash := refl hd
  add := add
  neg := neg
  mul := mul

variable {x x' v v' T T' : 𝓡 × 𝓡} {L L' : 𝓡}

lemma split (h : Tight δ x x' r) : Tight δ x.1 x'.1 r ∧ Tight δ x.2 x'.2 r :=
  ⟨⟨h.frac, (le_max_left ..).trans h.left, (le_max_left ..).trans h.right,
    (le_max_left ..).trans h.gap⟩,
  ⟨h.frac, (le_max_right ..).trans h.left, (le_max_right ..).trans h.right,
    (le_max_right ..).trans h.gap⟩⟩

theorem bulk_cost (hx : Tight δ x x' 1) (hv : Tight δ v v' s)
    (hL : Tight δ L L' (s ^ 2)) (k) :
    Tight δ (bulk k x v L) (bulk k x' v' L') (s ^ 2) := by
  let z := bulk k ((x.1, x'.1), (x.2, x'.2)) ((v.1, v'.1), (v.2, v'.2)) (L, L')
  have h : Tight δ (AlgHom.fst 𝓡 _ _ z) (AlgHom.snd 𝓡 _ _ z) (s ^ 2) :=
    (tariff hx.frac).volume k hx.split hv.split hL
  unfold z at h
  rw [bulk_map, bulk_map] at h
  exact h

theorem edge_cost (hx : Tight δ x x' 1) (hr : Tight δ x.1 x'.1 r)
    (hv : Tight δ v v' s) (ht : Tight δ T T' 1) (k) :
    Tight δ (edge k x v T) (edge k x' v' T') (s ^ 2 * r) := by
  let z := edge k ((x.1, x'.1), (x.2, x'.2)) ((v.1, v'.1), (v.2, v'.2))
    ((T.1, T'.1), (T.2, T'.2))
  have h : Tight δ (AlgHom.fst 𝓡 _ _ z) (AlgHom.snd 𝓡 _ _ z) (s ^ 2 * r) :=
    (tariff hx.frac).surface k hx.split hr hv.split ht.split
  unfold z at h
  rw [edge_map, edge_map] at h
  exact h

end Tight

/-- Dependence on parameter speed. -/
theorem edge_smul [Scale] {k : ℕ} (x v T : 𝓡 × 𝓡) (c : 𝓡) :
    edge k x v (c • T) = c * edge k x v T := by
  have m : (x.1 * (c • T).2, -x.1 * (c • T).1) = c • (x.1 * T.2, -x.1 * T.1) :=
    Prod.ext (mul_left_comm ..) (mul_left_comm ..)
  rw [edge, edge, m]
  simp only [grad_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

end

/-! ## Broadcast -/

open LayerCharging
open scoped FastPack

-- Work in common ambient play contexts throughout the signal proof.

namespace Pricing

open MovingLoop Function Topology Filter

variable [Scale] [Params] [FarApart] [MovingLoop] [MovingLoop.Wind] [Choir] [Protocol] [Meter]

def location (w : Reel) : Echo × Echo :=
  (w.read fun q => (chartY (offY q)).1, w.read fun q => (chartY (offY q)).2)

def vector (w : Reel) : Echo × Echo :=
  (w.read fun q => (lHat q).1, w.read fun q => (lHat q).2)

def liftV (w : Reel) (f : Off → 𝓡) : Echo :=
  w.read f * sing invR * w.g

def velocity (w : Reel) : Echo × Echo :=
  (w.v * (vector w).1 + liftV w (fun q => (vectHat q).1),
   w.v * (vector w).2 + liftV w (fun q => (vectHat q).2))

def stress (b : Block) (i : Strip) (σ : 𝓡) : Echo :=
  σ • call (thread b i)

def surface (w : Reel) (k : ℕ) : Echo :=
  edge k (location w) (velocity w) (vector w)

def volume (b : Block) (i : Strip) (w : Reel) (σ : 𝓡) (k : ℕ) : Echo :=
  w.note.D * bulk k (location w) (velocity w) (stress b i σ)

variable [MovingLoop.Room] [MeterLaw] [Play] [Riff] [PlayPrice]

def rim (b : Block) (i : Strip) (w : Reel) (k : ℕ) : Plain :=
  (dial b i).avg (surface w k)

def interlude (b : Block) (i : Strip) (w : Reel) (σ : 𝓡) (k : ℕ) :=
  riff b i w.note.phase (volume b i w σ k)

abbrev chorusPart (b : Block) (i : Strip) (w : Reel) (σ : 𝓡) (k : ℕ) : Plain :=
  (interlude b i w σ k).2

variable {s : Bool} {l : Load} {u : Trace} {d : LayerCharging.Log} {b : Block} {i : Strip}
variable {w : Reel} {k : ℕ} {x : PlainPt}

omit [MovingLoop] [Wind] [Protocol] [Meter] [Room] [MeterLaw] [Play] [Riff] [PlayPrice] in
lemma token_tariff (hx : x ∈ plain.dom) {a} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    Tariff (fun f => Token (dial b i) x f a) where
  cash {z} hz := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact ((Token.one hx ha).smul z).mono (by simpa)
  neg := Token.neg
  add := Token.add
  mul hf hg := hf.mul hg ha'

omit [Protocol] [Meter] [MeterLaw] [Play] [Riff] [PlayPrice] in
lemma voice_tariff : Tariff (fun f _ => Voice s (dial b i) f) where
  cash _ := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Voice.one.smul _
  neg := Voice.neg
  add := Voice.add
  mul := Voice.mul

/-!
We pass the same two polynomial tests at different tariffs:

* `Voice` (regularity of broadcasts), then `Token` (local price and
  oscillatory fraction);
* also `Disc`, for analytic dependence;
* in the comparison, `Tight`, for a fractional error.
-/

section

variable (hw : Reel.Work s false l u d b i w)
include hw

section

omit [PlayPrice]

lemma locVoice :
    Voice s (dial b i) (location w).1 ∧ Voice s (dial b i) (location w).2 :=
  ⟨hw.read symbol_chartY.1, hw.read symbol_chartY.2⟩

lemma vectorVoice :
    Voice s (dial b i) (vector w).1 ∧ Voice s (dial b i) (vector w).2 :=
  ⟨hw.read symbol_lHat.1, hw.read symbol_lHat.2⟩

lemma liftVoice {f} (hf : Symbol f) : Voice s (dial b i) (liftV w f) :=
  ((hw.read hf).mul (.sing .invR)).mul hw.g

lemma velVoice :
    Voice s (dial b i) (velocity w).1 ∧ Voice s (dial b i) (velocity w).2 :=
  ⟨(hw.v.mul (vectorVoice hw).1).add (liftVoice hw symbol_vectHat.1),
   (hw.v.mul (vectorVoice hw).2).add (liftVoice hw symbol_vectHat.2)⟩

lemma surfaceVoice : Voice s (dial b i) (surface w k) :=
  voice_tariff.surface (r := 1) (s := 1) k (locVoice hw) (locVoice hw).1
    (velVoice hw) (vectorVoice hw)

end

lemma volumeVoice : Voice s (dial b i) (volume b i w l.1 k) :=
  hw.price.D.mul (voice_tariff.volume (s := 1) k (locVoice hw) (velVoice hw)
    ((Voice.call (PlayPrice.thread_clear ..)).smul _))

omit [PlayPrice] in
lemma rim_clear : Clear s (dial b i).qRate (rim b i w k) :=
  (surfaceVoice hw).toClearEcho.toClearAux.avg

abbrev edgeSpeed : ℝ := scalePowerNorm (-0.84)

variable {a v : ℝ}

section

omit [PlayPrice]

lemma loc_cost (hx : x ∈ plain.dom) (ha : sticker ≤ a) :
    Token (dial b i) x (location w).1 a 1 ∧ Token (dial b i) x (location w).2 a 1 :=
  ⟨(hw.read_cost symbol_chartY.1 hx).weaken ha le_rfl,
   (hw.read_cost symbol_chartY.2 hx).weaken ha le_rfl⟩

lemma vector_cost (hx : x ∈ plain.dom) (ha : sticker ≤ a) :
    Token (dial b i) x (vector w).1 a 1 ∧ Token (dial b i) x (vector w).2 a 1 :=
  ⟨(hw.read_cost symbol_lHat.1 hx).weaken ha le_rfl,
   (hw.read_cost symbol_lHat.2 hx).weaken ha le_rfl⟩

lemma vel_cost (hv : edgeSpeed ≤ v) (ha : sticker ≤ a) (ha' : a ≤ 1)
    (hu : Token (dial b i) x w.note.u a v) :
    Token (dial b i) x (velocity w).1 a v ∧ Token (dial b i) x (velocity w).2 a v := by
  have vel : Token (dial b i) x w.v a v :=
    hw.ticket.draft.velocity_cost (by trop [hv]) ha ha' hu
  obtain ⟨t₁, t₂⟩ := vector_cost hw hu.mem ha
  have g {f} (hf : Symbol f) : Token (dial b i) x (liftV w f) a v :=
    (hw.vertical_cost hf hu.mem).weaken ha (by trop [hv])
  exact ⟨((vel.mul t₁ ha').mono (mul_one _).le).add (g symbol_vectHat.1),
    ((vel.mul t₂ ha').mono (mul_one _).le).add (g symbol_vectHat.2)⟩

lemma max_vel (hx : x ∈ plain.dom) :
    Token (dial b i) x (velocity w).1 veer vmax ∧ Token (dial b i) x (velocity w).2 veer vmax :=
  vel_cost hw (by trop []) sticker_le_veer veer_small (hw.price.cost x hx).u

end

omit [Room] [MeterLaw] in
lemma stress_cost (hx : x ∈ plain.dom) :
    Token (dial b i) x (stress b i l.1) veer (vmax ^ 2) :=
  ((Token.call hx veer_nonneg
    ((TrigonometricField.norm_apply_le ..).trans (PlayPrice.thread_le ..))).smul l.1).mono
      (by trop [PlayPrice.stress hw.ticket.valid])

lemma volume_cost (hx : x ∈ plain.dom) :
    Token (dial b i) x (volume b i w l.1 k) (gain b) signalCost := by
  have bulkCost := (token_tariff hx veer_nonneg veer_small).volume k
    (loc_cost hw hx sticker_le_veer) (max_vel hw hx) (stress_cost hw hx)
  exact ((hw.price.cost x hx).D.mul_gain bulkCost).mono
    (by trop [weight_pos (point x), weight_le (point x)])

variable [RiffLaw]

lemma interlude_ok :
    Refrain s b i w.note.phase (volume b i w l.1 k) (interlude b i w l.1 k) :=
  refrain hw.price.tuned (volumeVoice hw).toClearEcho (volumeVoice hw).simple

/-- Extracting a plain source: on the front it's only the *average*
that we have bounded at `signalCost`. The pitch of oscillation will
not enter the final bound. -/
lemma chorus_cost : ‖chorusPart b i w l.1 k‖ ≤ signalCost := by
  refine TrigonometricField.norm_le_iff.mpr fun x hx => ?_
  by_cases hb : b < .reserve
  · rw [chorusPart, (interlude_ok hw).front hb]
    exact (volume_cost hw hx).avg
  · exact ((interlude_ok hw).bound hx (fun q hq =>
      (volume_cost (x := (x.1, q)) hw ⟨hx.1, hq⟩).at_small (by simp [gain, hb]))).2

end

variable {F : Face} {p : SkinPt}

omit [Params] [FarApart] [MovingLoop] [Wind] [Choir] [Protocol]
  [Meter] [Room] [MeterLaw] [Play] [Riff] [PlayPrice] in
lemma y_face (hF : F.End) : F.y ∈ yBand.dom := by
  rcases hF with rfl | rfl <;> exact zero_mem_yBand

omit [MovingLoop] [Wind] [Choir] [Protocol] [Meter] [Room] [MeterLaw] [Play] [Riff] [PlayPrice] in
lemma faceDom (hF : F.End) (hp : p ∈ skin.dom) : F.pt p 0 ∈ plain.dom :=
  Face.pad (y_face hF) hp Face.center_mem

section

variable (hw : Reel.Work s false l u d F.block F.strip w)
include hw

lemma bank_vel (hF : F.End) (hp : p ∈ skin.dom) :
    Token F.dial (F.pt p 0) (velocity w).1 1 edgeSpeed ∧
    Token F.dial (F.pt p 0) (velocity w).2 1 edgeSpeed := by
  refine vel_cost hw le_rfl sticker_small le_rfl
    ⟨zero_le_one, ?_, (hw.price.cost _ (faceDom hF hp)).u.osc.mono (by trop [])⟩
  rw [hw.note]
  exact (hw.ticket.bank_equation hF).tiny _ hp

lemma rim_cost (hF : F.End) (hp : p ∈ skin.dom) :
    ‖rim F.block F.strip w k (F.pt p 0)‖ ≤ signalCost := by
  have hx := faceDom hF hp
  have pos := loc_cost hw hx sticker_small
  exact ((token_tariff hx zero_le_one le_rfl).surface k pos pos.1 (bank_vel hw hF hp)
      (vector_cost hw hx sticker_small)).avg.trans (by trop [])

end

theorem analytic [RiffLaw] {l : 𝓡 → Load} {u : 𝓡 → Trace} {d : 𝓡 → LayerCharging.Log}
    {w : 𝓡 → Reel} (dl : Disc l) (dw : Reel.Disc w)
    (hw : ∀ z, ‖z‖ < 1 → Reel.Work s false (l z) (u z) (d z) b i (w z)) (k) :
    Disc (fun z => chorusPart b i (w z) (l z).1 k) ∧ Disc (fun z => rim b i (w z) k) := by
  have read {f} (hf : Symbol f) : Disc (fun z => (w z).read f) :=
    meter_disc hf dw.y dw.z (fun z h => (hw z h).spot)
  have lift {f} (hf : Symbol f) : Disc (fun z => liftV (w z) f) :=
    ((read hf).mul (.const _)).mul dw.g
  have loc : Disc (fun z => location (w z)) :=
    (read symbol_chartY.1).prodMk (read symbol_chartY.2)
  have vec : Disc (fun z => vector (w z)) :=
    (read symbol_lHat.1).prodMk (read symbol_lHat.2)
  have v : Disc (fun z => (w z).v) :=
    (((Disc.const 1).add dw.co.fst).mul dw.note.u).add dw.co.snd.fst
  have vel : Disc (fun z => velocity (w z)) :=
    ((v.mul vec.fst).add (lift symbol_vectHat.1)).prodMk
      ((v.mul vec.snd).add (lift symbol_vectHat.2))
  have vol : Disc (fun z => volume b i (w z) (l z).1 k) :=
    dw.note.D.mul (disc_bulk loc vel (dl.fst.smul (.const _)))
  exact ⟨(riff_disc dw.note.phase vol (fun z h => (hw z h).price.tuned)
    (fun z h => (volumeVoice (hw z h)).relax.toClearEcho)).snd,
    (disc_edge loc vel vec).map ((dial b i).avg.restrictScalars 𝓡)⟩

end Pricing
end HarmonicTransfer.FreeFlightSignal

end

end OAI.MathematicalPhysics.NavierStokes
