module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.ProbeTideDetail
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineDegreePair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Spectrum
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineFitLink
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeLedger
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKPolar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveMachineEngineAD

/-!
# Flat tide controls acting on a cell

Reflecting proof, fixed-price problem in ADS. Regularity and equivariance
of the AF tidal control columns.

At the single-packet level these are properties of the Tide operator, including
its action on tubes. Here we pass to rows, using the annular-impact property of
the canopy. We work on satellite-divided packets: the operator is linear,
preserves Fourier labels, and doesn't mix in opposite frequencies. We also
record the torque delivered by these controls, with population powers restored.

See `FloodLaw`. We prove it below from the more primitive packet and machine
laws. Key steps:

* Liftability of the result. On plain families we have a liftable scalar (a
  self-pairing) controlling the price of the entire input, so we can apply
  the packet result slice by slice.
* Preservation of bandwidth. Combine the `Impact` property (no ray through
  the center) with the single-packet tube control; this also works along
  the scale of spaces allowing delayed satellite activation (`Fits`).
* Torque is a pairing, so its Lipschitz control follows via a bounded arc
  in the solid subspace of plain data, holding the probe fixed (in which it's
  simply linear).
* These properties guarantee the basic vertex costs of all the frozen
  station controls (`Tuned`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

namespace Pr
open ZoomCalc Screen
open scoped Matrix

def yaw [Zoom] (θ : K) : Matrix (Fin 2) (Fin 2) K :=
  !![K.cos θ, -K.sin θ; K.sin θ, K.cos θ]

/-! ## Tests -/

section
variable [Zoom] {p q : ℝ} {χ ψ : Signal}

namespace Tide.Test

theorem mono (h : Tide.Test p χ) (hp : p ≤ q) : Tide.Test q χ :=
  ⟨h.cut, h.reg.weaken hp⟩

theorem priced [IntegrationTheory] [GenericTheory] (h : Tide.Test p χ) : ∃ q, Price q χ := by
  have hs : BoundSupportZ χ := ⟨0, fun _ => h.cut⟩
  obtain ⟨s, hs, _, hc⟩ := hs.hasCompactSupport
  obtain ⟨q, hq⟩ := hs.exists_price_image (h.reg.liftsOn.mono (Set.subset_univ _))
  refine ⟨q, fun t => ?_⟩
  by_cases ht : χ t = 0
  · rw [ht]; exact .zero
  exact hq t (hc _ (Set.mem_univ _) ht)

theorem zero : Tide.Test p 0 :=
  ⟨fun h => (h rfl).elim, .const 0⟩

theorem add (h : Tide.Test p χ) (k : Tide.Test p ψ) : Tide.Test p (χ + ψ) := by
  refine ⟨?_, h.reg.add k.reg⟩
  intro t ht
  by_cases e : χ t = 0
  · exact k.cut (fun g => ht (by rw [Pi.add_apply, e, g, zero_add]))
  · exact h.cut e

theorem linear (h : Tide.Test p χ) (L : Spectrum →ₗ[K] Spectrum) :
    Tide.Test p (fun t => L (χ t)) where
  cut g := h.cut (fun e => g (by rw [e, map_zero]))
  reg := h.reg.linear L

theorem smul (h : Tide.Test p χ) (a : K) : Tide.Test p (a • χ) :=
  h.linear (a • LinearMap.id)

theorem neg (h : Tide.Test p χ) : Tide.Test p (-χ) := by
  simpa only [neg_one_smul] using h.smul (-1)

theorem sub (h : Tide.Test p χ) (k : Tide.Test p ψ) : Tide.Test p (χ - ψ) :=
  sub_eq_add_neg χ ψ ▸ h.add k.neg

theorem sum {ι : Type*} {s : Finset ι} {f : ι → Signal}
    (h : ∀ i ∈ s, Tide.Test p (f i)) : Tide.Test p (∑ i ∈ s, f i) :=
  Finset.sum_induction f _ (fun _ _ => add) zero h

theorem observe (h : Tide.Test p χ) (Q) : Tide.Test p (fun t => Spectrum.observe Q (χ t)) :=
  h.linear (Spectrum.observeL Q)

theorem rot (h : Tide.Test p χ) (r) : Tide.Test p (Tide.rot r χ) :=
  h.observe _

theorem dTilt [ArcTheory] (h : Tide.Test p χ) (a) : Tide.Test p (Tide.dTilt a χ) :=
  h.linear (Spectrum.dObsB _)

end Tide.Test

theorem Tide.dTilt_apply (a χ t) :
    Tide.dTilt a χ t = Spectrum.dObs (Lab.skewAxle a) (χ t) := rfl

/-! ## Broad probes -/

namespace BroadAt

theorem test (h : BroadAt p χ) : Tide.Test p χ := ⟨h.cut, h.reg⟩

theorem of_test (h : Tide.Test p χ) (hp : Price (-100) χ) : BroadAt p χ :=
  ⟨h.cut, hp, h.reg⟩

theorem mono (h : BroadAt p χ) (hp : p ≤ q) : BroadAt q χ :=
  of_test (h.test.mono hp) h.price

theorem zero : BroadAt p 0 :=
  of_test .zero .zero

theorem add (h : BroadAt p χ) (k : BroadAt p ψ) : BroadAt p (χ + ψ) :=
  of_test (h.test.add k.test) (h.price.add k.price)

theorem smul₀ {t : K} (h : BroadAt p χ) (ht : Price 0 t) : BroadAt p (t • χ) :=
  of_test (h.test.smul _) (by simpa only [zero_add] using ht.smul h.price)

theorem neg (h : BroadAt p χ) : BroadAt p (-χ) := by
  simpa only [neg_one_smul] using h.smul₀ Price.one.neg

theorem sub (h : BroadAt p χ) (k : BroadAt p ψ) : BroadAt p (χ - ψ) :=
  sub_eq_add_neg χ ψ ▸ h.add k.neg

theorem sum {ι : Type*} {s : Finset ι} {f : ι → Signal}
    (h : ∀ i ∈ s, BroadAt p (f i)) : BroadAt p (∑ i ∈ s, f i) :=
  Finset.sum_induction f _ (fun _ _ => add) zero h

private theorem axes_price (r : KS3) : Price 0 (KS3.rotate r).transpose := by
  intro j
  have h := KS3.rotate_dot r (Pi.single j 1) (Pi.single j 1)
  rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul] at h
  exact KSph.price_zero (n := 2) ⟨r.rotate.col j, by simpa using h⟩

theorem rot (h : BroadAt p χ) (r : KS3) : BroadAt p (Tide.rot r χ) :=
  of_test (h.test.rot r) fun t => Spectrum.price_observe (axes_price r) (h.price t)

end BroadAt
end

/-! ## Action of the tides -/

variable [Request] [Design] [Block]

theorem rotate_lat (θ : K) (j) :
    (KS3.az θ).rotate *ᵥ ∑ k, yaw θ j k • lat k = lat j := by
  rw [Fin.sum_univ_two, KS3.az_mulVec]
  fin_cases j <;> apply ext3 <;> simp [lat, yaw, ← pow_two, mul_comm (K.sin θ) (K.cos θ)]
  rw [add_comm, K.sin_sq_add_cos_sq]

variable [Loom] [Tide]

class FloodLaw : Prop where
  testCol_add_left (χ ψ x) : testCol (χ + ψ) x = testCol χ x + testCol ψ x
  testCol_smul_left (a : K) (χ x) : testCol (a • χ) x = a • testCol χ x
  testCol_add_right (χ x y) : testCol χ (x + y) = testCol χ x + testCol χ y
  testCol_smul_right (χ) (a : K) (x) : testCol χ (a • x) = a • testCol χ x

  tight {p χ C ext x} :
    Tide.Test p χ → C.Ready ext p →
    Sheaf.Tight C ext p x → Sheaf.Tight C ext p (testCol χ x)
  fits {p χ C ext x} :
    Tide.Test p χ → C.Buffered ext p →
    Sheaf.Fits C ext p x → Sheaf.Fits C ext p (testCol χ x)

  plain {χ x} : Tide.Test 1.1 χ → Sheaf.Plain x → Sheaf.Plain (testCol χ x)
  testCol_price {p q χ x} : Tide.Test 1.1 χ → Sheaf.Plain x → Price p χ → Price q x →
    Price (p + q - c 15) (testCol χ x)
  pair_symm {χ x y} : Tide.Test 1.1 χ → Sheaf.Plain x → Sheaf.Plain y → ∀ lam,
    budPair lam (testCol χ x) y = budPair lam x (testCol χ y)
  tap {χ x} : Tide.Test 1.1 χ → Sheaf.Plain x → ∀ lam j, phaseTap lam (testCol χ x) x j = 0
  testCol_act {χ x} : Tide.Test 1.1 χ → Sheaf.Plain x → ∀ r α,
    testCol (Tide.rot r χ) (Sheaf.act r α x) = Sheaf.act r α (testCol χ x)

  torque_add (χ ψ lam x) :
    torque (χ + ψ) lam x = torque χ lam x + torque ψ lam x
  torque_smul (a : K) (χ lam x) :
    torque (a • χ) lam x = a • torque χ lam x
  torque_price {p q χ lam x} : Tide.Test 1.1 χ → Sheaf.Plain x →
    Price p χ → Price 0 lam → Price q x →
    Price (p + 2 * q - c 15) (torque χ lam x)
  torque_lip {q s χ ψ lam lam' x y} : BroadAt 1.1 χ → BroadAt 1.1 ψ →
    Sheaf.Plain x → Sheaf.Plain y →
    Price 0 lam → Price 0 lam' → Price q x → Price q y →
    Price s (χ - ψ) → Price s (lam - lam') → Price (q + s) (x - y) →
    Price (2 * q + s - c 15) (torque χ lam x - torque ψ lam' y)
  torque_az {χ x} : Tide.Test 1.1 χ → Sheaf.Plain x → ∀ θ α lam,
    torque (Tide.rot (KS3.az θ) χ) lam (Sheaf.act (KS3.az θ) α x) =
      yaw θ *ᵥ torque χ lam x

  testCol_arc {χ} {x : K → Sheaf} : Tide.Test 1.1 χ →
    (∀ t ∈ delta, Sheaf.Plain (x t)) → Arc x → Arc (fun t => testCol χ (x t))
  torque_arc {χ} {lam : K → K} {x : K → Sheaf} : Tide.Test 1.1 χ →
    (∀ t ∈ delta, Sheaf.Plain (x t)) → Arc lam → Arc x →
    Arc (fun t => torque χ (lam t) (x t))

  testCol_joint {U R : Type} [Reps U R] {χ : U → Signal} {x : U → Sheaf} {S}
      (q : ℝ) :
    (∀ u ∈ S, Tide.Test 1.1 (χ u)) → (∀ u ∈ S, Price q (χ u)) →
    (∀ u ∈ S, Sheaf.Plain (x u)) →
    LiftsOn (fun p : U × K => χ p.1 p.2) {p | p.1 ∈ S} → Sheaf.Joint x S →
    Sheaf.Joint (fun u => testCol (χ u) (x u)) S
  torque_joint {U R : Type} [Reps U R] {χ : U → Signal} {lam : U → K} {x : U → Sheaf} {S}
      (q : ℝ) :
    (∀ u ∈ S, Tide.Test 1.1 (χ u)) → (∀ u ∈ S, Price q (χ u)) →
    (∀ u ∈ S, Sheaf.Plain (x u)) →
    LiftsOn (fun p : U × K => χ p.1 p.2) {p | p.1 ∈ S} → LiftsOn lam S → Sheaf.Joint x S →
    LiftsOn (fun u => torque (χ u) (lam u) (x u)) S

section
variable [FloodLaw]

def testColB : Signal →ₗ[K] Sheaf →ₗ[K] Sheaf :=
  LinearMap.mk₂ K testCol FloodLaw.testCol_add_left FloodLaw.testCol_smul_left
    FloodLaw.testCol_add_right (fun c χ => FloodLaw.testCol_smul_right χ c)

theorem testColB_apply (χ x) : testColB χ x = testCol χ x := rfl

def torqueL (lam : K) (x : Sheaf) : Signal →ₗ[K] Axis where
  toFun χ := torque χ lam x
  map_add' _ _ := FloodLaw.torque_add ..
  map_smul' _ _ := FloodLaw.torque_smul ..

theorem torqueL_apply (lam x χ) : torqueL lam x χ = torque χ lam x := rfl

end

end Pr
end
end

noncomputable section

section
namespace Pr.FloodProof
open ZoomCalc Pack Screen Tide
open scoped Matrix

/-! ## Proof: action on a sheaf -/

variable [Request] [Design] [Block] [Loom] [Tide] [TideDetail]

def B : Signal →ₗ[K] Sheaf →ₗ[K] Sheaf :=
  LinearMap.mk₂ K testCol
    (fun _ _ _ => funext fun _ => TideDetail.add_op ..)
    (fun _ _ _ => funext fun _ => TideDetail.smul_op ..)
    (fun _ _ _ => funext fun _ => TideDetail.op_add ..)
    (fun c χ x => funext fun w => by
      change op χ (c • x w) = c • op χ (x w)
      rw [← algebraMap_smul KC, TideDetail.op_smul, algebraMap_smul])

variable {χ : Signal} {x y : Sheaf} {p q : ℝ}

omit [Loom] in
theorem op_zero : op χ 0 = 0 := by
  simpa only [zero_smul] using TideDetail.op_smul 0 χ 0

theorem support {w} (h : testCol χ x w ≠ 0) : x w ≠ 0 :=
  fun e => h (by rw [testCol, e, op_zero])

omit [Loom] [Tide] [TideDetail] in
theorem large (h : Test 1.1 χ) : Test 10 χ := h.mono (by norm_num)

theorem testCol_act (h : Test 1.1 χ) (hx : x.Plain) (r α) :
    testCol (rot r χ) (x.act r α) = (testCol χ x).act r α := by
  funext w
  rw [testCol, Sheaf.act, Sheaf.act, testCol, TideDetail.op_smul,
    TideDetail.op_spin r (by norm_num) (large h) (hx.band w)]

theorem pair_symm (h : Test 1.1 χ) (hx : x.Plain) (hy : y.Plain) (lam) :
    budPair lam (testCol χ x) y = budPair lam x (testCol χ y) :=
  integralZ_congr fun w _ => by
    rw [testCol, testCol, TideDetail.op_adjoint (by norm_num) (large h) (hx.band w) (hy.band w)]

theorem tap (h : Test 1.1 χ) (hx : x.Plain) (lam j) :
    phaseTap lam (testCol χ x) x j = 0 :=
  neg_eq_self.mp (by
    rw [← phaseTap_skew, phaseTap_eq, phaseTap_eq]
    exact integralZ_congr fun w _ => by
      rw [testCol, TideDetail.op_adjoint (by norm_num) (large h) (hx.band w) (hx.band w)])

theorem cost (h : Test 1.1 χ) (hx : x.Plain) (hp : Price p χ) (hq : Price q x) :
    Price (p + q - 10^10 * 10) (testCol χ x) :=
  fun w => TideDetail.op_price (by norm_num) (large h) (hx.band w) hp (hq w)

variable [Degree.PairTheory]

/-- Lift on slices with bounded positive pairing. -/
theorem joint {U R : Type} [Reps U R] {χ : U → Signal} {x : U → Sheaf} {S}
    (q : ℝ) (h : ∀ u ∈ S, Test 1.1 (χ u)) (hq : ∀ u ∈ S, Price q (χ u))
    (hx : ∀ u ∈ S, (x u).Plain)
    (lc : LiftsOn (fun p : U × K => χ p.1 p.2) {p | p.1 ∈ S})
    (lx : Sheaf.Joint x S) :
    Sheaf.Joint (fun u => testCol (χ u) (x u)) S := by
  let m u := budPair 1 (x u) (x u)
  have lm : LiftsOn m S := liftsOn_budPair hx hx lx lx (.const 1)
  apply LiftsOn.of_price_comp (lm.comp (.fst .id) (fun _ hz => hz.1))
  intro p
  let T := {z : U × Word | (z.1 ∈ S ∧ IntWord z.2) ∧ Price p (m z.1)}
  have lop := TideDetail.op_lifts (S := T) (χ := fun z => χ z.1) (x := fun z => x z.1 z.2)
    (by norm_num)
    (fun z hz => large (h _ hz.1.1))
    (fun z hz => (hx _ hz.1.1).band _)
    (fun z hz => hq _ hz.1.1)
    (fun z hz => (hx _ hz.1.1).price_of_budPair hz.2 z.2)
    (lc.comp (.pair (.fst (.fst .id)) (.snd .id)) fun _ hz => hz.1.1.1)
    (lx.comp (.pair (.fst (.fst .id)) (.pair (.snd (.fst .id)) (.snd .id))) fun _ hz => hz.1.1)
  exact lop.comp (.pair (.pair (.fst .id) (.fst (.snd .id))) (.snd (.snd .id)))
    fun _ hz => ⟨hz, Set.mem_univ _⟩

variable [GenericTheory] [IntegrationTheory]

theorem plain (h : Test 1.1 χ) (hx : x.Plain) : (testCol χ x).Plain where
  lifts := by
    obtain ⟨q, hq⟩ := h.priced
    exact (joint (S := Set.univ (α := K)) q (fun _ _ => h) (fun _ _ => hq)
      (fun _ _ => hx) (h.reg.liftsOn.comp (.snd .id) (fun _ _ => Set.mem_univ _))
      hx.lifts.joint).liftsVal (Set.mem_univ 0)
  short hn := hx.short (support hn)
  band w := TideDetail.op_band (by norm_num) (large h) (hx.band w)

/-! ## Retention in tubes -/

variable {C : Canopy} {e : Bool}

omit [Tide] [TideDetail] [Degree.PairTheory] [GenericTheory] [IntegrationTheory] in
public theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Canopy.Ready.impact {w}
    (h : C.Ready e p) (hw : C.Positive w) (ext) :
    Impact p (C.row ext w) := by
  obtain ⟨_, b, _⟩ := h.base
  refine ⟨b.rowGood h.tier h.fits hw ext, fun φ => ?_⟩
  obtain ⟨_, hs⟩ := exists_exact (b.span_pos hw.1).ne'
  simpa only [sub_self, Canopy.row] using
    ((b.exact_G hw.1 hs φ).div (b.exact_row_F hw.1 hs ext 0)).low

variable [FitTheory]

theorem tight (h : Test p χ) (hc : C.Ready e p) (hx : Sheaf.Tight C e p x) :
    Sheaf.Tight C e p (testCol χ x) := by
  have hp : 0 < p := lt_of_lt_of_le (by norm_num) hc.tier.1
  refine ⟨fun hn => hx.shot (support hn), fun hn => hx.odd (support hn), ?_, ?_,
    (plain (h.mono hc.tier.2) (hx.plain hc)).lifts⟩
  · intro w
    rw [testCol, ← TideDetail.op_flip hp h (hx.rad hc w), hx.flip]
  · intro w
    by_cases hn : x w = 0
    · rw [testCol, hn, op_zero]; exact .zero
    have hi := hc.impact (hx.shot hn)
    obtain ⟨_, _, hf, he, eq⟩ := hx.tube w
    exact ⟨_, _, TideDetail.op_tube hp h (hi _) hf, TideDetail.op_tube hp h (hi _) he,
      by rw [testCol, eq, TideDetail.op_add]⟩

theorem fits (h : Test p χ) (hc : C.Buffered e p) (hx : Sheaf.Fits C e p x) :
    Sheaf.Fits C e p (testCol χ x) := by
  have key : (testCol χ x).unsat = testCol χ x.unsat := by
    funext w
    simp only [testCol, Sheaf.unsat]
    split
    · rfl
    · exact op_zero.symm
  rw [Sheaf.fits_iff hc, key]
  exact ⟨tight h hc.drop hx.unsat,
    fun _ hq ht hf => tight (h.mono hq) (hc.wide ht hf) ((hx.mono hq).tight hf)⟩

/-! ## Torque -/

def T (lam : K) (x : Sheaf) : Signal →ₗ[K] Axis where
  toFun χ := torque χ lam x
  map_add' χ ψ := by
    funext j
    have : testCol (χ + ψ) x = _ := map_add (B.flip x) χ ψ
    rw [torque, this, budPair_bilinear.add_left]; rfl
  map_smul' a χ := by
    funext j
    have : testCol (a • χ) x = _ := map_smul (B.flip x) a χ
    rw [torque, this, budPair_bilinear.smul_left]; rfl

variable {lam : K}

theorem bound (h : Test 1.1 χ) (hx : x.Plain) (hp : Price p χ)
    (hl : Price 0 lam) (hq : Price q x) :
    Price (p + 2 * q - 10^12) (torque χ lam x) := by
  intro j
  have hj : Price 0 (lat j) := by
    intro i
    by_cases hi : i = j.castSucc
    · rw [hi, lat, Pi.single_eq_same]; exact .one
    · rw [lat, Pi.single_eq_of_ne hi]; exact .zero
  have hb := price_budPair (plain h hx) (hx.retain.spin (lat j))
    (cost h hx hp hq) ((hx.actions hq).spin hj) hl
  exact hb.mono (by linarith only)

variable [ArcTheory]

omit [Degree.PairTheory] in
theorem arcCol {x : K → Sheaf} (h : Test 1.1 χ)
    (hx : ∀ t ∈ delta, (x t).Plain) (ax : Arc x) :
    Arc (fun t => testCol χ (x t)) := by
  obtain ⟨p, hp⟩ := h.priced
  have hl : Solid.Link Sheaf.Plain (testCol χ) :=
    ⟨fun _ _ => map_add (B χ) .., fun _ _ => map_smul (B χ) ..,
      p - 10^10 * 10, fun hx hq => (cost h hx hp hq).mono (by linarith only)⟩
  exact hl.arc Sheaf.solid_plain hx ax

theorem arc {lam : K → K} {x : K → Sheaf} (h : Test 1.1 χ)
    (hx : ∀ t ∈ delta, (x t).Plain) (al : Arc lam) (ax : Arc x) :
    Arc (fun t => torque χ (lam t) (x t)) :=
  fun _ => arc_budPair (fun t ht => plain h (hx t ht)) (fun t ht => (hx t ht).retain.spin _)
    (arcCol h hx ax) ((Sheaf.arc_actions ax hx).spin (.const _)) al

theorem sub {lam' : K} {ψ : Signal} {s : ℝ}
    (h : BroadAt 1.1 χ) (k : BroadAt 1.1 ψ) (hx : x.Plain) (hy : y.Plain)
    (pl : Price 0 lam) (pl' : Price 0 lam') (px : Price q x) (py : Price q y)
    (ec : Price s (χ - ψ)) (el : Price s (lam - lam')) (ex : Price (q + s) (x - y)) :
    Price (2 * q + s - c 15) (torque χ lam x - torque ψ lam' y) := by
  rcases le_or_gt s 0 with hs | hs
  · exact ((bound h.test hx h.price pl px).sub (bound k.test hy k.price pl' py)).mono
      (by price [hs])
  let dx := mon (-s) • (x - y)
  let dl := mon (-s) • (lam - lam')
  have pdx : Price q dx := ((Price.mon (-s)).smul ex).mono (by linarith only)
  have pdl : Price 0 dl := ((Price.mon (-s)).smul el).mono (by linarith only)
  have hx' (t : K) : Sheaf.Plain (y + t • dx) := hy.add (((hx.sub hy).smul _).smul t)
  have ha := arc k.test (fun _ _ => hx' _) (.line lam' dl) (.gline y dx)
  have hp (t) (ht : t ∈ delta) :
      Price (-100 + 2 * q - 10^12) (torque ψ (lam' + t • dl) (y + t • dx)) := by
    have pt := (mem_delta.mp ht).price
    exact bound k.test (hx' t) k.price
      (pl'.add (by simpa only [zero_add] using pt.smul pdl))
      (py.add (by simpa only [zero_add] using pt.smul pdx))
  have pd : Price s (mon s - 0) := (Price.mon s).sub .zero
  have hsub := ha.price_sub hp ((Price.mon s).high hs) zero_mem_delta pd
  simp only [dx, dl, smul_smul, ← mon_add, add_neg_cancel, mon_zero, one_smul,
    add_sub_cancel, zero_mul, zero_smul, add_zero] at hsub
  have hcol := bound (h.test.sub k.test) hx ec pl px
  have hlin : torque (χ - ψ) lam x = torque χ lam x - torque ψ lam x := map_sub (T lam x) χ ψ
  rw [hlin] at hcol
  rw [← sub_add_sub_cancel (torque χ lam x) (torque ψ lam x)]
  exact (hcol.mono (by price [])).add (hsub.mono (by price []))

variable [MomentTheory]

omit [ArcTheory] in
theorem torque_az (h : Test 1.1 χ) (hx : x.Plain) (θ α lam) :
    torque (rot (KS3.az θ) χ) lam (x.act (KS3.az θ) α) = yaw θ *ᵥ torque χ lam x := by
  funext j
  rw [torque, testCol_act h hx, ← rotate_lat θ j, ← hx.rotation.spin,
    budPair_act (plain h hx) (hx.retain.spin _)]
  have e : x.rTurn (∑ k, yaw θ j k • lat k) = ∑ k, yaw θ j k • x.rTurn (lat k) := by
    simpa only [map_smul, Sheaf.Plain.turnL_apply] using
      map_sum hx.turnL (fun k => yaw θ j k • lat k) Finset.univ
  rw [e, budPair_bilinear.sum_right]
  exact Finset.sum_congr rfl fun k _ => budPair_bilinear.smul_right _ _ _

public theorem make : FloodLaw where
  testCol_add_left _ _ x := map_add (B.flip x) ..
  testCol_smul_left _ _ x := map_smul (B.flip x) ..
  testCol_add_right χ := map_add (B χ)
  testCol_smul_right χ := map_smul (B χ)
  tight := tight
  fits := fits
  plain := plain
  testCol_price h hx hp hq := (cost h hx hp hq).mono (by price [])
  pair_symm := pair_symm
  tap := tap
  testCol_act := testCol_act
  torque_add _ _ lam x := map_add (T lam x) ..
  torque_smul _ _ lam x := map_smul (T lam x) ..
  torque_price h hx hp pl hq := (bound h hx hp pl hq).mono (by price [])
  torque_lip := sub
  torque_az := torque_az
  testCol_arc := arcCol
  torque_arc := arc
  testCol_joint := joint
  torque_joint q h hp hx lc ll lx := LiftsOn.pi fun _ =>
    liftsOn_budPair (fun _ hu => plain (h _ hu) (hx _ hu)) (fun _ hu => (hx _ hu).retain.spin _)
      (joint q h hp hx lc lx) ((lx.actions hx).spin (.const _)) ll

end Pr.FloodProof
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Pr.FloodProof.make

/-! ## Frozen controls -/

section
namespace Pr
open ZoomCalc

variable [Request] [Design] [Block] [Loom] [Tide] [Loft] [Keys]

public theorem makeTuned [LoftLaws] [FitTheory] [FloodLaw] [Keys.OK] : Tuned := by
  have hx := LoftLaws.regular.fits.X
  have hxj : Sheaf.Joint Loft.o.X Set.univ := hx.lifts.mono fun _ h => h.2
  have hpx := Sh.eye_X.price LoftLaws.regular.price
  have hb := acres_tier base_mem_acres
  have hc : Loft.tray.Buffered false baseTier := fun i =>
    ⟨hb, ⟨_, (LoftLaws.valid i).basic, bot_le⟩,
      (LoftLaws.valid i).fits.mono (acres_tier top_mem_acres).2, LoftLaws.drop i⟩
  have hp := hx.plain hc
  have ht (k i) := (Keys.OK.broad i k).test.mono hb.2
  have hpt (k i) := (Keys.OK.broad i k).price
  constructor
  · intro k
    refine ⟨fun i => FloodLaw.fits (Keys.OK.broad i k).test (hc i) (hx.site i), ?_⟩
    exact (FloodLaw.testCol_joint (-100) (fun i _ => ht k i) (fun i _ => hpt k i)
      (fun i _ => hp.site i) ((Keys.OK.lifts k).mono (Set.subset_univ _)) hxj).mono
        fun _ h => ⟨Set.mem_univ _, h⟩
  · intro i k
    exact (FloodLaw.testCol_price (ht k i) (hp.site i) (hpt k i) (hpx i)).mono (by price [])
  · intro k
    exact FloodLaw.torque_joint (-100) (fun i _ => ht k i) (fun i _ => hpt k i)
      (fun i _ => hp.site i) ((Keys.OK.lifts k).mono (Set.subset_univ _))
      LoftLaws.regular.fits.lam hxj
  · intro i k
    have pl : Price 0 Loft.o.lam := LoftLaws.lam.symm ▸ Price.zero
    exact (FloodLaw.torque_price (ht k i) (hp.site i) (hpt k i) (pl i) (hpx i)).mono
      (by price [])

end Pr
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Pr.makeTuned

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
