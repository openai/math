module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Voices
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.MaterialKernel.Definition
import OAI.MathematicalPhysics.NavierStokes.StableCascade.Observer.ApertureDetection
import OAI.MathematicalPhysics.NavierStokes.StableCascade.Endpoint.Coupling
import OAI.MathematicalPhysics.NavierStokes.StableCascade.Endpoint.Dynamics
import OAI.Analysis.AsymptoticField.AnalyticDisc.RestrictedRegularity
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Voice collocation and assembly

Paper IV §CA.5 "Exact evaluation on jets": solve for interpolation
using a tensor-product cluster of markers over an aperture grid point.

We use a **square** collocation system.

* Tensor cardinal fields for 4×4×4 nodes: these synthesize polynomials
  through degree three.
* Measure them by the voices just at star (giving the ordinary endpoint
  coefficients; no heat correction there).
* No restriction to solenoidal fields here: our voice extensions
  still have the spatial estimate. Since the node spacing is much
  greater than the packet scale, a tensor field looks nearly constant
  to a measuring triplet. Thus nominal calibration (for constants)
  makes our system well-conditioned.
* Invert, also checking NI in grid index (needed to transport the
  rank bound). `collocate` delivers the combination coefficients for
  one end.

Combine on both ends. The interaction across the aperture exactly
reproduces the combined measurement by coupling. Here we're interested
in the **variation** of that measurement, modified by the row
subtraction of the rank test; we implement the subtraction in the
receiver-end combination.

All together, this puts us in the setting of Observer. We get
detection: the marker-matrix low-rank condition forces a null signal
(`detect`).
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.Endpoint

open Analysis.AsymptoticField HarmonicTransfer SensingAperture MaterialKernel Observer
open ChronologicalExpansion Filter Set Metric
open scoped FastNormed FastCol FastMatrix
open scoped Matrix Matrix.Norms.Elementwise Topology

section
variable [Scale] [Params]

/-! ## Interpolation -/

/-- Read a voice mixture using the nominal parts. -/
def nominal (v : AsymptoticVector3) : Mixer :=
  (LinearMap.fst 𝓡 𝓡 𝓡).smulRight v

section
variable [FarApart]
variable {I : ℕ → Type} {G : Grid}

/-- Probe given by a nominal cluster reading. -/
def clusterNom (b : Combinations a I G) (x : AsymptoticVector3) (p : Ultra I → Voice) :
    𝓡 → Probe :=
  ∑ k, (p (b.marker k x)).mix (nominal (b.coeff k x))

/-- At x we're reading nearby markers and the reading is exact
on centered polynomials at star. -/
structure Tuned (m : Motion) (z : Ultra I → AsymptoticVector3) (p : Ultra I → Voice)
    (b : Combinations a I G) (x : AsymptoticVector3) : Prop where
  near : ∀ k, z (b.marker k x) ∈ closedBall x (fine a)
  exact : Exact x (clusterNom b x p m.star)

end

namespace Collocation
open Cues

/-! ## Tensor interpolation -/

abbrev pitch := SensingAperture.V (-0.665)

lemma step_norm (i : Fin 3) : ‖step i‖ = pitch := by
  fin_cases i <;> simp [step, spacing, pitch, SensingAperture.V, norm_cpowN]

lemma step_ne (i) : step i ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [step_norm]; exact (Real.exp_pos _).ne')

def sample (j : Fin 4) : 𝓡 := j.val

omit [Params] in
lemma samples : UnitNodes sample :=
  unitNodes_natCast.comp Fin.val_injective

/-- One-dimensional cardinal, including node scaling. -/
def card (i : Fin 3) (j : Fin 4) (z : 𝓡) :=
  Tate.cardinal sample j ((step i)⁻¹ * z)

lemma moment (i) (k : Fin 4) (z : 𝓡) :
    ∑ j, card i j z * (step i * sample j) ^ k.val = z ^ k.val := by
  simp_rw [card, mul_pow, mul_left_comm (Tate.cardinal _ _ _) ((step i)^_)]
  rw [← Finset.mul_sum, Tate.cardinal_moment samples.injective _ k,
    ← mul_pow, mul_inv_cancel_left₀ (step_ne _)]

/-- Cardinal on the node lattice, to be used centered at x. -/
def tensor (q : Node) (z : AsymptoticVector3) :=
  ∏ i, card i (q i) (z i)

lemma offset (x q) : node x q - x = fun i => step i * sample (q i) :=
  add_sub_cancel_left ..

lemma tensor_at (x q r) :
    tensor q (node x r - x) = if r = q then 1 else 0 := by
  rw [offset, tensor]
  simp only [card, inv_mul_cancel_left₀ (step_ne _), Tate.cardinal_at samples.injective]
  split
  · rename_i h; simp [h]
  · rename_i h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- Cardinal synthesis reproduces centered monomials. -/
lemma reproduce (j : Fin 4) (m : Multi j.val) (x z) :
    ∑ q, tensor q (z - x) * m.mono (node x q - x) = m.mono (z - x) := by
  let f (i : Fin 3) (j : Fin 4) := card i j ((z - x) i) * (step i * sample j) ^ m.count i
  simp only [tensor, Multi.mono_eq_prod, offset, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum f]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact moment i ⟨m.count i, (Multiset.count_le_card _ _).trans_lt (m.prop.symm ▸ j.isLt)⟩ _

variable {x : AsymptoticVector3} {r : ℝ}

/-- Jet bound on any ball containing the cluster; cubic growth along
each dimension. -/
lemma card_jet (hr : pitch ≤ r) (i j) :
    BallJet x r (fun z => card i j ((z - x) i)) ((r / pitch) ^ 3) := by
  let f z := (step i)⁻¹ * ((z - x) i)
  have hp : 0 < pitch := Real.exp_pos _
  have ho := BallJet.offset (x := x) (hp.trans_le hr)
  have hi : BallJet x r (fun z => (z - x) i) r :=
    ⟨ho.pos, ho.reg.apply i, fun z hz => (ho.jet z hz).apply i⟩
  have hf : BallJet x r f (r / pitch) :=
    (hi.const_smul _).mono (by rw [norm_inv, step_norm, mul_comm, div_eq_mul_inv])
  simp only [card, Tate.cardinal, ← Finset.sum_fn]
  have he : 1 ≤ r / pitch := (one_le_div hp).mpr hr
  have hn : 0 ≤ r / pitch := zero_le_one.trans he
  refine BallJet.sum ho.pos (pow_nonneg hn _) fun k _ => ?_
  have hj : BallJet x r (fun z => f z ^ k.val) ((r / pitch) ^ k.val) :=
    ⟨hf.pos, hf.reg.pow _, fun z hz => (hf.jet z hz).pow _⟩
  exact (hj.smul (.const ho.pos _)).mono
    ((mul_le_of_le_one_right (pow_nonneg hn _) (samples.norm_vandermonde_inv_le ..)).trans
      (pow_le_pow_right₀ he (Nat.le_of_lt_succ k.isLt)))

lemma tensor_jet (hr : pitch ≤ r) (q : Node) :
    BallJet x r (fun z => tensor q (z - x)) (((r / pitch) ^ 3) ^ 3) := by
  simp only [tensor, Fin.prod_univ_three]
  rw [pow_succ, pow_two]
  exact ((card_jet hr 0 _).smul (card_jet hr 1 _)).smul (card_jet hr 2 _)

/-- One marker per node and axis. -/
abbrev Key := Node × Fin 3

def block (c : Key → 𝓡) (q : Node) : AsymptoticVector3 := fun i => c (q, i)

/-- Tensor synthesis. -/
def synth (x : AsymptoticVector3) : (Key → 𝓡) →ₗ[𝓡] Velocity where
  toFun c z := ∑ q, tensor q (z - x) • block c q
  map_add' c d := funext fun z => by
    simp only [show block (c + d) = block c + block d from rfl,
      Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' b c := funext fun z => by
    simp only [show block (b • c) = b • block c from rfl,
      Pi.smul_apply, smul_comm _ b, Finset.smul_sum, RingHom.id_apply]

lemma synth_at (x c q) : synth x c (node x q) = block c q := by
  change ∑ r, tensor r (node x q - x) • _ = _
  simp [tensor_at]

lemma synth_here (x c) : synth x c x = block c 0 := by
  have h := synth_at x c 0
  rw [show node x 0 = x by ext; simp [node]] at h
  exact h

lemma synth_offset (x c z) : synth x c z = synth 0 c (z - x) := by
  change ∑ r, tensor r (z - x) • block c r = ∑ r, tensor r ((z - x) - 0) • block c r
  simp only [sub_zero]

lemma synthesis (j : Fin 4) (m : Multi j.val) (x v) :
    ∃ c, synth x c = fun z => m.mono (z - x) • v := by
  refine ⟨fun k => (m.mono (node x k.1 - x) • v) k.2, funext fun z => ?_⟩
  change ∑ q, tensor q (z - x) • m.mono (node x q - x) • v = _
  simp only [smul_smul, ← Finset.sum_smul, reproduce j]

omit [Params] in
lemma block_le (c q) : ‖block c q‖ ≤ ‖c‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm c (q, i)

lemma synth_jet (hr : pitch ≤ r) (c) :
    BallJet x r (synth x c) ((((r / pitch) ^ 3) ^ 3) * ‖c‖) := by
  change BallJet x r (fun z => ∑ q, tensor q (z - x) • block c q) _
  have hn : 0 ≤ r / pitch := by trop [hr]
  simp only [← Finset.sum_fn]
  have hp := (Real.exp_pos _).trans_le hr
  exact BallJet.sum hp (mul_nonneg (pow_nonneg (pow_nonneg hn _) _) (norm_nonneg _)) fun q _ =>
    (tensor_jet hr q).smul ((BallJet.const hp (block c q)).mono (block_le ..))

lemma node_mem (x q) : node x q ∈ closedBall x pitch := by
  rw [mem_closedBall, dist_eq_norm_sub, offset]
  exact (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr fun i => by
    trop [step_norm i, samples.norm_le (q i)]

variable [FarApart]

/-- Near one node q on grain scale, field is nearly its value at q. -/
lemma deviation (c q) {y} (hy : ‖y - node x q‖ ≤ SensingAperture.V (-0.666)) :
    BallJet y grain (synth x c - fun _ => block c q) (‖c‖ * SensingAperture.V (-0.001)) := by
  have small := ((synth_jet (x := x) le_rfl c).move (node_mem x q)).vary
    (s := SensingAperture.V (-0.666)) (Real.exp_pos _) (by trop [])
  rw [synth_at] at small
  exact ((small.move (mem_closedBall_iff_norm.mpr hy)).shrink (Real.exp_pos _) (by trop [])).mono
    (by trop [])

/-! ## Collocation system -/

variable {m : Motion} {I : ℕ → Type} {z : Ultra I → AsymptoticVector3}
  {triple : (Fin 3 → Ultra I) → Prop} {p : Ultra I → Voice} {sign : 𝓡}
variable (r : Arrayed z triple sign)

lemma unit (hx : x ∈ r.grid.sites) : x ∈ closedBall 0 1 := by
  rw [mem_closedBall_zero_iff]
  trop [(r.valid.subset hx).1]

lemma near (hx : x ∈ r.grid.sites) (q i) :
    z (r.pick q i x) ∈ closedBall x (fine a) := by
  have hn := node_mem x q
  rw [mem_closedBall, dist_eq_norm_sub] at hn ⊢
  rw [← sub_add_sub_cancel _ (node x q)]
  trop [r.close q i x hx, hn]

/-- Voice collocation matrix, measured at star. -/
def system (m : Motion) (p : Ultra I → Voice) (x : AsymptoticVector3) : Matrix Key Key 𝓡 :=
  LinearMap.toMatrix' (LinearMap.pi fun k =>
    (LinearMap.fst 𝓡 𝓡 𝓡) ∘ₗ (p (r.pick k.1 k.2 x) m.star) ∘ₗ synth x)

lemma system_apply (x c k) :
    (system r m p x *ᵥ c) k = (p (r.pick k.1 k.2 x) m.star (synth x c)).1 := by
  rw [system, LinearMap.toMatrix'_mulVec]
  rfl

variable (ha : m.star ∈ m.I) (h : Choir m z triple p)
include ha h

/-- Collocation measurements control all coefficients. -/
lemma bound (hx : x ∈ r.grid.sites) (c) : ‖c‖ ≤ feeI * ‖system r m p x *ᵥ c‖ := by
  let D := max ‖system r m p x *ᵥ c‖ (feeI * (‖c‖ * SensingAperture.V (-0.001)))
  -- Read the nodal value using calibration of constants;
  -- the difference with the reading of the whole polynomial costs
  -- us ‖c‖ but with a gain to absorb it.
  have est q : ‖block c q‖ ≤ feeI * D := by
    refine (h.rank _ (r.chosen q x hx) _).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    refine (pi_norm_le_iff_of_nonneg (by unfold D; trop [])).mpr fun i => ?_
    have de := (le_max_left ..).trans
      (h.loc _ (deviation c q (r.close q i x hx)) _ ha)
    rw [map_sub, Prod.fst_sub, ← system_apply r x c (q, i)] at de
    unfold D
    trop [de, norm_le_pi_norm (system r m p x *ᵥ c) (q, i)]
  have est' : ‖c‖ ≤ feeI * D :=
    (pi_norm_le_iff_of_nonneg (by unfold D; trop [])).mpr fun k =>
      (norm_le_pi_norm (block c k.1) k.2).trans (est _)
  trop [est']

lemma det (hx : x ∈ r.grid.sites) : IsUnit (system r m p x).det :=
  unit_of_norm_lower (bound r ha h hx)

lemma inverse_le (hx : x ∈ r.grid.sites) (i k) : ‖(system r m p x)⁻¹ i k‖ ≤ feeI :=
  (Matrix.norm_le_iff (Real.exp_pos _).le).mp
    (inv_of_norm_lower (bound r ha h hx) (Real.exp_pos _).le) i k

omit ha h in
-- The field also gives a regular test on the whole unit ball.
-- Hence its reading is NI as a function of grid address by Choir.ni;
-- this gives the NI check for the matrix (and thus also its inverse).
lemma tests (c) :
    Tests univ 0 1 (fun i => synth (r.grid.loc i) c) where
  ni := by
    unfold Function.uncurry
    simp only [synth_offset (r.grid.loc _)]
    refine (synth_jet (x := 0) (r := 1) (by trop []) c).reg.ni.comp
      (NearlyInternalOn.id.snd.sub
        (NearlyInternalOn.comp r.grid.ni NearlyInternalOn.id.fst (fun _ _ => trivial))) ?_
    rintro ⟨i, w⟩ ⟨-, hw⟩
    change w - r.grid.loc i ∈ closedBall 0 1
    have hx := unit r (x := r.grid.loc i) ⟨i, rfl⟩
    rw [mem_closedBall_zero_iff] at hx hw ⊢
    trop [hx, hw]
  jet := ⟨_, fun i _ => (synth_jet (by trop []) c).move
    (mem_closedBall_comm.mp (unit r ⟨i, rfl⟩))⟩

lemma ni : NearlyInternalOn (fun i => (system r m p (r.grid.loc i))⁻¹) univ := by
  refine NearlyInternalOn.matInv
    (NearlyInternalOn.of_entry fun k j => ?_) fun i _ => (det r ha h ⟨i, rfl⟩).ne_zero
  simp only [system, LinearMap.toMatrix'_apply]
  refine (h.ni (r.ni k.1 k.2) (.const m.star) (fun _ _ => ha)
    (by trop []) ?_ (tests r (Pi.single j 1))).fst
  intro i _
  change z (r.pick _ _ (r.grid.loc i)) ∈ _
  have hx := unit r (x := r.grid.loc i) ⟨i, rfl⟩
  rw [IsUltrametricDist.closedBall_eq_of_mem hx]
  exact closedBall_subset_closedBall (by trop []) (near r ⟨i, rfl⟩ k.1 k.2)

end Collocation

open Collocation in
/-- Solve for a combination realizing evaluation, using the
block of the inverse corresponding to the center node. -/
theorem collocate [FarApart] {m : Motion} {I : ℕ → Type}
    {z : Ultra I → AsymptoticVector3} {triple p sign}
    (r : Cues.Arrayed z triple sign) (ha : m.star ∈ m.I) (h : Choir m z triple p) :
    ∃ b : Combinations a I r.grid, ∀ x ∈ r.grid.sites, Tuned m z p b x := by
  let b : Combinations a I r.grid := {
    Index := Key
    marker := fun k => r.pick k.1 k.2
    coeff := fun k x i => (system r m p x)⁻¹ (0, i) k
    ni_marker := fun _ => r.ni ..
    ni_coeff := fun _ _ => (ni r ha h).entry ..
    bound := fun _ _ hx => (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr fun _ =>
      inverse_le r ha h hx ..
  }
  refine ⟨b, fun x hx => ⟨fun _ => near r hx .., ?_⟩⟩
  intro j s v
  obtain ⟨c, hc⟩ := synthesis j s x v
  change _ = (fun z => Multi.mono s (z - x) • v) x
  rw [← hc, synth_here]
  funext i
  rw [clusterNom, Finset.sum_apply, LinearMap.sum_apply, Finset.sum_apply]
  calc
    _ = ((system r m p x)⁻¹ *ᵥ (system r m p x *ᵥ c)) (0, i) := by
      change _ = ∑ j, (system r m p x)⁻¹ (0, i) j * (system r m p x *ᵥ c) j
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [system_apply, mul_comm]
      rfl
    _ = _ := by
      rw [inv_mulVec _ (det r ha h hx)]
      rfl

/-! ## Cluster measurements -/

namespace Assembly

variable [FarApart]

/-- Weight a varied reading after allowing a c multiple of
its nominal part to be subtracted. -/
def varied {X : Type} [AddCommGroup X] [Module 𝓡 X] (c : 𝓡) (v : X) : Pair →ₗ[𝓡] X :=
  (LinearMap.snd 𝓡 𝓡 𝓡 - c • LinearMap.fst 𝓡 𝓡 𝓡).smulRight v

lemma nominal_cost {v} (h : ‖v‖ ≤ feeI) : Cost (nominal v) 1 := by
  refine ⟨zero_le_one, fun z => ?_⟩
  change ‖z.1 • v‖ ≤ _
  unfold dm
  trop [h]

lemma varied_cost {v c} (h : ‖v‖ ≤ feeI) (hc : ‖c‖ ≤ SensingAperture.V 1.01) :
    Cost (varied c v) (SensingAperture.V 1.03) := by
  refine ⟨(Real.exp_pos _).le, fun z => ?_⟩
  change ‖(z.2 - c * z.1) • v‖ ≤ _
  unfold dm
  trop [h, hc]

variable {C : SimultaneousObservation.Params} {d : Run C} {p : Voices C}
  {R S : Grid} {r : Combinations a C.Row R} {s : Combinations a C.ColIx S}
  {x y : AsymptoticVector3} {α : C.Y}

variable {I : ℕ → Type} {G : Grid}

/-- Probe and (corrected) variation probe with same coefficients. -/
def cluster (b : Combinations a I G) (v : Ultra I → Voice) (c : Ultra I → 𝓡) (x : AsymptoticVector3) :
    Probes where
  nom := clusterNom b x v
  var := ∑ k, (v (b.marker k x)).mix (varied (c (b.marker k x)) (b.coeff k x))

lemma interpolate {tx} {b : Combinations a I G} {v z c} (hx : x ∈ G.sites)
    (h : Tuned d.m z v b x) (hv : ∀ i, Follows d tx (z i) (v i))
    (hc : ∀ i, ‖c i‖ ≤ SensingAperture.V 1.01) :
    Interpolates a d.m d.r.γ tx x (cluster b v c x) where
  nominal := Admissible.sum (fun k =>
    (hv (b.marker k x) (nominal_cost (b.bound k x hx))).move (h.near k))
  variation := Admissible.sum (fun k =>
    (hv (b.marker k x) (varied_cost (b.bound k x hx) (hc (b.marker k x)))).move (h.near k))
  exact := h.exact

def rx (r : Combinations a C.Row R) (p : Voices C) (α : C.Y) :=
  cluster r p.rx (cget α)

def tx (s : Combinations a C.ColIx S) (p : Voices C) :=
  cluster s p.tx (fun _ => 0)

/-!
## Interaction

The velocity emitted by our source cluster is a linear combination
of single-marker emissions; likewise its variation. Thus the observer
signal too distributes over the cluster; varied interaction with row
subtraction is built up from single-marker interactions via the linear
maps `part`.
-/

lemma emit_col (m : Motion) (t j) :
    (fun z => (emit m (tx s p y) t z).col j) =
      ∑ l, s.coeff l y j • voiceEmit m (p.tx (s.marker l y)) t := by
  funext z i
  change clusterNom s y p.tx t _ j = _
  rw [clusterNom, Finset.sum_apply, LinearMap.sum_apply, Finset.sum_apply,
    Finset.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

lemma dot_col (m : Motion) (t j) :
    (fun z => (dotEmit m (tx s p y) t z).col j) =
      ∑ l, s.coeff l y j • dotVoiceEmit m (p.tx (s.marker l y)) t := by
  funext z i
  change (tx s p y).nom t (fun w => J m t z w i) j +
    (tx s p y).var t (fun w => m.K t z w i) j = _
  simp only [tx, cluster, clusterNom, Finset.sum_apply, LinearMap.sum_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  let u := p.tx (s.marker l y) t (fun w => J m t z w i)
  let v := p.tx (s.marker l y) t (fun w => m.K t z w i)
  let c := s.coeff l y j
  change u.1 * c + (v.2 - 0 * v.1) * c = c * (v.2 + u.1)
  rw [zero_mul, sub_zero, ← add_mul, add_comm u.1, mul_comm]

def part (r : Combinations a C.Row R) (s : Combinations a C.ColIx S)
    (α : C.Y) (x y : AsymptoticVector3) (k : r.Index) (l : s.Index) : Pair →ₗ[𝓡] AsymptoticMatrix3 :=
  varied (cget α (r.marker k x)) (Matrix.vecMulVec (r.coeff k x) (s.coeff l y))

lemma signal_eq (m : Motion) (t) :
    signal m (rx r p α x) (tx s p y) t =
      ∑ k, ∑ l, part r s α x y k l (heard m (p.rx (r.marker k x)) (p.tx (s.marker l y)) t) := by
  ext i j
  simp only [signal, columns, Matrix.add_apply, Matrix.of_apply, dot_col, emit_col]
  simp only [rx, cluster, clusterNom, Matrix.sum_apply, Finset.sum_apply, LinearMap.sum_apply]
  simp only [map_sum, map_smul, Finset.sum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  let u := p.rx (r.marker k x) t (voiceEmit m (p.tx (s.marker l y)) t)
  let v := p.rx (r.marker k x) t (dotVoiceEmit m (p.tx (s.marker l y)) t)
  let c := r.coeff k x i
  let d := s.coeff l y j
  let b := cget α (r.marker k x)
  change d * (v.1 * c) + d * ((u.2 - b * u.1) * c) = (u.2 + v.1 - b * u.1) * (c * d)
  rw [← mul_add, ← add_mul, ← add_sub_assoc, add_comm v.1, mul_comm d, mul_assoc]

lemma combined :
    combine a C r s (d.dK - C.rowMul α d.K) x y =
      ∑ k, ∑ l, part r s α x y k l
        (C.entry d.K (r.marker k x) (s.marker l y), C.entry d.dK (r.marker k x) (s.marker l y)) := by
  simp only [combine, C.entry_sub_rowMul]
  rfl

lemma slow {ι : Type} [Fintype ι] {A : AsymptoticVector3 → AsymptoticMatrix3}
    {f : ι → Velocity} {M : ℝ} (c : ι → AsymptoticVector3)
    (hA : ∀ j, (fun z => (A z).col j) = ∑ i, c i j • f i)
    (hf : ∀ i, BallJet x (wide a) (f i) M) :
    ∃ N, BallJet x (wide a) A N := by
  obtain ⟨N, hN⟩ := Finite.exists_le (fun i : ι × Fin 3 => ‖c i.1 i.2‖ * M)
  have col j : BallJet x (wide a) (fun z => (A z).col j) (max 0 N) := by
    rw [hA]
    exact BallJet.sum vpos (le_max_left ..) fun i _ =>
      ((hf i).const_smul _).mono ((hN (i, j)).trans (le_max_right ..))
  exact ⟨max 0 N, vpos, RegularOn.of_entry (fun i j => (col j).reg.apply i), fun z hz =>
    JetBound.of_entry (le_max_left ..) (fun i j => ((col j).jet z hz).apply i)⟩

lemma interaction (hd : d.OK) (hv : Dynamics d p) (he : Coupled d p) (hf : Far a x y)
    (hr : Tuned d.m d.c.rx p.rx r x) (hs : Tuned d.m d.c.tx p.tx s y) :
    let L := rx r p α x
    let G := tx s p y
    Regular a d.m x L G ∧
    intervalIntegral d.m.t₀ d.m.t₁ (signal d.m L G) =
      combine a C r s (d.dK - C.rowMul α d.K) x y := by
  have far l := hf.right (closedBall_subset_closedBall fine_le_wide (hs.near l))
  have venue := hd.venue
  intro L G
  have ci_signal : HasCI d.m.t₀ d.m.t₁ (signal d.m L G)
      (combine a C r s (d.dK - C.rowMul α d.K) x y) := by
    unfold L G
    rw [combined, funext (signal_eq _)]
    refine HasCI.total fun k => HasCI.total fun l => ?_
    exact (he _ _ ((far l).left (closedBall_subset_closedBall fine_le_wide (hr.near k)))).linear
      (part r s α x y k l)
  refine ⟨⟨?_, ?_, venue.interval ▸ ci_signal.ni⟩, ci_signal.eq⟩
  · intro t ht
    exact slow (fun l => s.coeff l y) (emit_col _ _) fun l => hv.tx.test_emit _ ht venue (far l)
  · intro t ht
    exact slow (fun l => s.coeff l y) (dot_col _ _) fun l => hv.tx.test_dot _ ht venue (far l)

theorem assemble (hd : d.OK) (hv : Dynamics d p) (he : Coupled d p)
    (U : Cues.Arrayed d.c.rx d.c.rx3 1) (V : Cues.Arrayed d.c.tx d.c.tx3 (-1))
    (α : C.Y) (hα : ‖α‖ ≤ vpow a 1.01) :
    Endpoints a d.m C U.grid V.grid (d.dK - C.rowMul α d.K) := by
  obtain ⟨r, hr⟩ := collocate U hd.controls.star hv.rx
  obtain ⟨s, hs⟩ := collocate V hd.controls.star hv.tx
  exact ⟨r, s, d.r.γ, rx r p α, tx s p, hd.anchor.gamma,
    fun x hx => interpolate hx (hr x hx) hv.receiver (fun i => (norm_cget_le α i).trans hα),
    fun y hy => interpolate hy (hs y hy) hv.source (fun _ => by trop []),
    fun x hx y hy => interaction hd hv he (far_sites U.valid V.valid hx hy) (hr x hx) (hs y hy)⟩

end Assembly

end

/-- Rank deficit for an anchored experiment implies a null signal
on any matching illuminated motion (Paper IV §CA.5). -/
public theorem detect [Scale] [Params] [FarApart]
    {C : SimultaneousObservation.Params} {K dK : C.Mat} {c l r m ψ}
    (hp : a.p = C.p) (hq : a.q = C.q)
    (hc : Cues.Clustered c) (hl : Lease.Valid l) (ha : Deletion.Anchor c l r K dK)
    (hm : Mirrors fee m l ψ) (hu : Controls a m) (hi : Illuminates a m)
    (hr : C.RawRank K dK) : ∃ v h, NullSignal a m v h := by
  let d : Run C := ⟨c, l, r, K, dK, m, ψ⟩
  have hd : d.OK := ⟨hc.toCaps, hl, ha, hm, hu⟩
  obtain ⟨R⟩ := hc.receiver
  obtain ⟨S⟩ := hc.emitter
  obtain ⟨p, f, hv⟩ := voices hd
  exact Observer.detect hp hq hu hi R.valid S.valid
    (Assembly.assemble hd hv (couple hd f hv) R S) hr

end StableCascade.Endpoint

end

end OAI.MathematicalPhysics.NavierStokes
