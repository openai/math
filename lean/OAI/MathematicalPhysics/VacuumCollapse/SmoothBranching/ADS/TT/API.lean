module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseTTField
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameNorm

/-!
# Interface to the graviton theorem

ADS qres, qecho. Compact-cylinder description of free modes,
with the oscillator normalization of `WBase.Modes`, spatial
symmetries and gauge-independent wall readout.

* **Spatial** `TT.Both m k`: joint eigenspace of right and left
  Casimirs on 3×3 two-tensors. On STF, curl eigenvalue is the
  difference of the two eigenvalues (up to factor 8); on TT, for
  positive curl `m+3`, `k=m+4`. The spinor construction gives
  precisely this eigenspace (and every such mode is TT).
* **Evolution**: TT data can be propagated either by oscillatory
  expansions or by a local formula using the sine propagator.
* **Graviton**: an isomorphism from oscillator data to free waves.
  We allow complexified data (`GravPair`) and either doubled chiral
  waves (`TT.Free`) or a pair of mirror-matched chiral waves on
  the half-cylinder (`TT.HalfFree`, `TT.WeakFree`). The angular
  tracefree wall response is injective.

Contract: `[TT.Theory]`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.TT

set_option autoImplicit false

@[expose] public section
noncomputable section

open Matrix Set
open scoped ContDiff ComplexConjugate Real Matrix.Norms.Elementwise Topology

local notation "SpaceF" => S3 → CM 3
local notation "WaveF" => ESU → CM 3

/-- Slice inner product on frame two-tensors, full sphere, area
(not probability). -/
def sliceIP (f g : SpaceF) : ℂ :=
  ∫ p, ((f p)ᴴ * g p).trace ∂area3

def slice (t : ℝ) (f : WaveF) : SpaceF :=
  fun p => f (t, p)

def bar {α : Type*} (f : α → CM 3) : α → CM 3 :=
  fun x => (f x).map (starRingEnd ℂ)

/-- Energy cubed minus energy. -/
def cube (a : GravOsc) : GravOsc :=
  Grav.energy (Grav.energy (Grav.energy a)) - Grav.energy a

set_option genSizeOf false in
set_option genInjectivity false in
class Theory : Prop where
  -- Reflection
  mirror_mirror (f : SpaceF) : mirror (mirror f) = f
  flip_flip (f : WaveF) : flip (flip f) = f
  mirror_add (f g : SpaceF) : mirror (f+g) = mirror f + mirror g
  mirror_smul (z : ℂ) (f : SpaceF) : mirror (z • f) = z • mirror f
  mirror_bar (f : SpaceF) : mirror (bar f) = bar (mirror f)
  continuous_mirror {f : SpaceF} : Continuous f → Continuous (mirror f)
  cm_mirror {f : SpaceF} : Cm S3 ∞ f → Cm S3 ∞ (mirror f)
  sliceIP_mirror (f g : SpaceF) : sliceIP (mirror f) (mirror g) = sliceIP f g
  flipO_equator (p : S2) : flipO (S3.equator p) = WCart.refM (Complex.ofReal ∘ p.val)
  trace_flip (f : WaveF) : trace (flip f) = trace f
  trace_bar (f : WaveF) : trace (bar f) = bar (trace f)
  cmAt_flip {f : WaveF} {x} : CmAt ESU ∞ f (ESU.mirror x) → CmAt ESU ∞ (flip f) x
  jet_flip {f : WaveF} {x} : CmAt ESU ∞ f (ESU.mirror x) →
    jet (flip f) x = WCart.pullDC (flipO x.2) (f (ESU.mirror x)) (jet f (ESU.mirror x))
  jet_flipB {b : ESU → WCart.RHS ℂ} {x} : CmAt ESU ∞ b (ESU.mirror x) →
    jet (flipB b) x = WCart.pullDB (flipO x.2) (b (ESU.mirror x)) (jet b (ESU.mirror x))
  d_flip {f : WaveF} {x} : CmAt ESU ∞ f (ESU.mirror x) → IsSTF (f (ESU.mirror x)) →
    ∀ χ, d χ (flip f) x = flipB (d (-χ) f) x
  q_flip {b : ESU → WCart.RHS ℂ} {x} : CmAt ESU ∞ b (ESU.mirror x) →
    IsSTF (b (ESU.mirror x)).1 →
    ∀ χ, q χ (flipB b) x = (flipO x.2)ᵀ *ᵥ q (-χ) b (ESU.mirror x)
  -- Angular spectrum
  left_lap {f : SpaceF} : Cm S3 ∞ f → ∀ p,
    mirror (S3.lap (mirror f)) p =
      S3.lap f p -
        (4 : ℂ) • ∑ i, crossAction i (Qderiv i f p - crossAction i (f p))
  both_curl {m k} {f : SpaceF} : Both m k f → (∀ p, IsSTF (f p)) →
    curl f = (((k+1 : ℂ)^2 - (m+1 : ℂ)^2) / 8) • f
  project_comm {f : SpaceF} : Continuous f → ∀ m k,
    leftProject k (S3.project m f) = S3.project m (leftProject k f)
  both_band {m k} {f : SpaceF} : Both m k f → f ≠ 0 →
    m ≤ k+4 ∧ k ≤ m+4 ∧ m % 2 = k % 2
  both_triangle {m k} {f : SpaceF} : Both m k f → (∀ p, IsSTF (f p)) → f ≠ 0 → 4 ≤ m+k
  both_bar {m k} {f : SpaceF} : Both m k f → Both m k (bar f)
  both_IP {m k n l} {f g : SpaceF} : Both m k f → Both n l g →
    (m, k) ≠ (n, l) → sliceIP f g = 0
  both_antipode {m k} {f : SpaceF} : Both m k f → ∀ p : S3, f (-p) = (-1 : ℂ)^m • f p
  both_cm {m k} {f : SpaceF} : Both m k f → Cm S3 ∞ f
  both_harmonic (n B) : Both n (n+4) (harmonic n B)
  both_spatial (k : GMode) : Both k.1 (k.1+4) k.spatial
  spatial_IP (k l : GMode) :
    sliceIP k.spatial l.spatial =
      if k = l then 512 * π^4 * ((k.freq : ℂ)^3 - k.freq) else 0
  spatial_span {n} {f : SpaceF} : Both n (n+4) f →
    ∃ c : Fin (n+5) × Fin (n+1) → ℂ, f = ∑ j, c j • GMode.spatial ⟨n, j⟩
  both_tt {m k} {f : SpaceF} : Both m k f → (k = m+4 ∨ m = k+4) → IsTT f
  both_tt_gap {m k} {f : SpaceF} : Both m k f → IsTT f → f ≠ 0 → k = m+4 ∨ m = k+4
  -- Transverse-tracefree potentials
  tt_add {f g : SpaceF} : IsTT f → IsTT g → IsTT (f+g)
  tt_smul (z : ℂ) {f : SpaceF} : IsTT f → IsTT (z • f)
  tt_mirror {f : SpaceF} : IsTT f → IsTT (mirror f)
  tt_bar {f : SpaceF} : IsTT f → IsTT (bar f)
  tt_cotton {f : SpaceF} : Cm S3 ∞ f → (∀ p, IsSTF (f p)) → IsTT (cotton f)
  cotton_add {f g : SpaceF} : Cm S3 ∞ f → Cm S3 ∞ g → cotton (f+g) = cotton f + cotton g
  cotton_grad {v} : Cm S3 ∞ v → cotton (grad v) = 0
  ofCotton_spec {f : SpaceF} : IsTT f → IsTT (ofCotton f) ∧ cotton (ofCotton f) = f
  -- Evolution
  tt_slice {f} : Free f → ∀ t, IsTT (slice t f)
  evol_slice {f} : Free f → evol (slice 0 f) = f
  evol_zero {f} : IsTT f → slice 0 (evol f) = f
  free_evol {f} : IsTT f → Free (evol f)
  reality_evol {f} : IsTT f → mirror f = bar f → flip (evol f) = bar (evol f)
  cone_evol {f} : IsTT f → ∀ x : ESU,
    (∀ n : S2, f =ᶠ[𝓝 (S3.polar (-x.1) n * x.2)] 0) → evol f x = 0
  -- Graviton, positive frequency
  graviton_zero : graviton 0 = 0
  graviton_add {a b} : Rapid a → Rapid b → graviton (a+b) = graviton a + graviton b
  graviton_smul (z : ℂ) {a} : Rapid a → graviton (z • a) = z • graviton a
  graviton_proj {a} : Rapid a → graviton (Grav.proj a) = graviton a
  rapObs_graviton (x i j) : RapObs (fun a => graviton a x i j)
  graviton_beam (v w) : graviton (Grav.beam v w) = Grav.beamField v w
  graviton_fock (k : GMode) (x : ESU) : graviton k.fock x =
    Complex.exp (-Complex.I * k.freq * (x.1 : ℝ)) • k.spatial x.2
  hasSum_graviton {a} : Rapid a →
    HasSum (fun k : GMode => ip2 k.fock a • graviton k.fock) (graviton a)
  free_graviton {a} : Rapid a → Free (graviton a)
  graviton_energy {a} : Rapid a →
    graviton (Grav.energy a) = Complex.I • Ederiv 0 (graviton a)
  IP_graviton {a b} : Grav.State a → Grav.State b → ∀ t,
    sliceIP (slice t (graviton a)) (slice t (graviton b)) =
      512 * π^4 * ip2 a (cube b)
  graviton_low {a} : Rapid a → ∀ n : ℤ, n < 3 → ∀ p,
    (∫ t : ℝ in 0..(2*π), Complex.exp (Complex.I * n * t) • graviton a (t,p)) = 0
  -- Both frequencies
  IP_polar {a b c d} : Grav.State a → Grav.State b → Grav.State c → Grav.State d →
    ∀ t, sliceIP (slice t (Grav.polar a b)) (slice t (Grav.polar c d)) =
      512 * π^4 * (ip2 a (cube c) + conj (ip2 b (cube d)))
  IP_polar_lower {a b} : Grav.State a → Grav.State b →
    ∀ t, (ip2 a a + ip2 b b).re ≤
      (sliceIP (slice t (Grav.polar a b)) (slice t (Grav.polar a b))).re
  free_field {a : GravPair} : a.State → Free a.field
  field_add {a b : GravPair} : a.State → b.State →
    GravPair.field (a+b) = a.field + b.field
  field_smul (z : ℂ) {a : GravPair} : a.State → GravPair.field (z • a) = z • a.field
  weyl_add {a b : GravPair} : a.State → b.State →
    GravPair.weyl (a+b) = a.weyl + b.weyl
  weyl_smul (z : ℂ) {a : GravPair} : a.State → GravPair.weyl (z • a) = z • a.weyl
  weyl_flip {a : GravPair} : a.State → a.flip.weyl = star a.weyl
  /-- Equality test, also convenient for reading time-translation
  eigenvalues. The exponential signs match because we conjugate
  the negative-frequency datum to take its oscillator coefficients. -/
  weyl_shift_iff {a b : GravPair} (ha : a.State) (hb : b.State) (t : ℝ) :
    (∀ x ∈ ESU.half, a.weyl (ESU.shift t x) = b.weyl x) ↔
      ∀ k : GMode,
        Complex.exp (-Complex.I * k.freq * t) * ip2 k.fock a.1 = ip2 k.fock b.1 ∧
        Complex.exp (-Complex.I * k.freq * t) * ip2 k.fock (star a.2) =
          ip2 k.fock (star b.2)
  -- Classification
  exists_field {f} : Free f → ∃ a : GravPair, a.State ∧ a.field = f
  projective {f} : Free f → ∀ x, f (ESU.shift π (ESU.opposite x)) = -f x
  weak_pack {f} : Free f → WeakFree (pack f)
  weak_chiral {w} : WeakFree w →
    HalfFree (WCart.chiral Complex.I ∘ w) (WCart.chiral (-Complex.I) ∘ w)
  exists_half {p m} : HalfFree p m →
    ∃ a : GravPair, a.State ∧ EqOn a.field p ESU.half ∧ EqOn (flip a.field) m ESU.half
  state_ofWeyl {w} : WeakFree w → (GravPair.ofWeyl w).State
  weyl_ofWeyl {w} : WeakFree w → EqOn (GravPair.ofWeyl w).weyl w ESU.half
  ofWeyl_eq {a : GravPair} {w} : a.State → EqOn a.weyl w ESU.half → GravPair.ofWeyl w = a
  -- Wall
  cm_trace {f} : Free f → Cm cyl ∞ (trace f)
  trace_inj {f g} : Free f → Free g → trace f = trace g → f = g
  wall_eq (a : GravPair) :
    a.wall = Grav.wall a.1 + bar (Grav.wall (star a.2))
  wall_inj {a b : GravPair} : a.State → b.State → a.wall = b.wall → a = b
  wallReal_inj {a b} : Grav.State a → Grav.State b → Grav.wallReal a = Grav.wallReal b → a = b
  -- Tame estimates
  spatial_est (j : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ k : GMode,
    qSup j k.spatial univ ≤ C * (k.freq : ℝ) ^ (j + 20)
  ofCotton_est (j : ℕ) : ∃ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ f, IsTT f →
    qSup j (ofCotton f) univ ≤ C * qSup k f univ
  evol_est (j : ℕ) : ∃ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ f, IsTT f →
    ∀ x, eNorm j (evol f) x ≤ C * qSup k f univ
  graviton_est (j : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ a, Rapid a →
    ∀ x, eNorm j (graviton a) x ≤ C * spn (10 * (j+100)) a
  fock_est (j : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ k : GMode,
    ∀ x, eNorm j (graviton k.fock) x ≤ C * (k.freq : ℝ) ^ (j + 20)
  weyl_est (j : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ a : GravPair, a.State →
    ∀ x, eNorm j a.weyl x ≤ C * (spn (10 * (j+100)) a.1 + spn (10 * (j+100)) a.2)
  ofWeyl_est (j : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ w, WeakFree w →
    spn j (GravPair.ofWeyl w).1 + spn j (GravPair.ofWeyl w).2 ≤
      C * eSup (10 * (j+100)) w (ESU.half ∩ {x | x.1 = 0})
  /-- Approximation by modes up to a cutoff. We give a version in
  the real mirror sector. -/
  tt_approx : ∃ C : ℝ, 0 < C ∧ ∀ f, IsTT f → mirror f = bar f →
    ∀ (t B : ℝ), 0 < B → ∀ s : Finset GMode, (∀ k : GMode, k.freq < B → k ∈ s) →
      ∃ c : GMode → ℂ, ∀ p : S3,
        let g := ∑ k ∈ s, c k • slice t (graviton k.fock)
        ‖f p - (g + bar (mirror g)) p‖ ≤ C / B * qSup 100 f univ

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.TT
