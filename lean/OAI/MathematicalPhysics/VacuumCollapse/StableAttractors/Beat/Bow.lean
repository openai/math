module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Optics
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Score
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Oars
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Tuning
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Diff.GeoTensorDiffIdentities

/-!
# Probe segments: bow construction and transport

To control the single-probe metric mode even in the dark (weak)
variation slot we work along a segment of that probe, with an
eikonal defining it (`Stroke`). Here are two ingredients:

* `Bow` of Beat.Tuning: restrict the center phase variation to the eikonal graph.
  We can pull back even weakly by horizontality of the wavefront.
  The phase equation on the graph will let us calibrate a gauge along
  this segment (`plumb`) so as to keep the probe characteristic
  to first order. There is still freedom to prescribe all remaining
  transverse components of the gauge at endpoints.
* `Bowing.carry`: propagate an improved weak bound along this segment
  via a geometric optics system for principal amplitudes in normal
  slice (`OpticLaw`). Here we use Beat.Oars.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat

set_option autoImplicit false

open scoped TensRing

open Filter Topology Weak ER
open scoped Accelerate FastAdditive
open scoped Quick

variable {K : Scale} {S : Set ST} {x : ST} {z : Z} {u : Dark} {φ : ScalF}

variable {V : 𝒲 VecF}

/-! ## Gauge calibration -/

section
open Diff

lemma null_lie {R : Type} [CommRing R] [Algebra ℚ R] {m : GPair R} {k : V4 R}
    (D : Diff i4 R)
    (hn : bil m.u k k = 0) (hc : ∀ i j, D i (k j) = D j (k i)) (v : V4 R) :
    bil (D.lie v m.g) (m.sharp k) (m.sharp k) =
      2 * ∑ i, m.sharp k i * D i (k ⬝ᵥ v) := by
  have metric i a b := deriv_metric_inv (D.derivation i) m.pair a b
  simp only [derivation_apply, dInv] at metric
  have e i := congrArg (D i) hn
  simp only [bil, Diff.sum, Diff.mul, Diff.zero, metric] at e
  simp only [bil, Diff.lie, GPair.sharp, mv, dotProduct, Diff.sum, Diff.mul]
  tens_ring [e, m.pair.symm_inv, m.pair.symm, hc, m.pair.mul]

end

variable {a : ℝ}

variable {k : V4 (A K S)} {b : GPair (A K S)} {w : M4 (A K S)}

variable {E F : A K S}

lemma Background.line_tells (bg : Background u b w) (p : Pitch φ k E F) (i) :
    Tells (fun x => line u.g φ x i) (b.sharp k i) :=
  Tells.sum (fun j => (bg.inv i j).mul (p.freq j))

lemma Background.test (bg : Background u b w) (p : Pitch φ k E F)
    (hn : ∀ x ∈ S, line u.g φ x 0 ≠ 0) :
    ∃ t : V4 (A K S), (∀ i, Standard (t i)) ∧ k ⬝ᵥ t = 1 := by
  obtain ⟨r, tr, e⟩ := (bg.line_tells p 0).inv hn
  refine ⟨fun i => b.u 0 i * r, fun i => ⟨_, (bg.inv 0 i).mul tr⟩, ?_⟩
  rw [dotProduct, ← e, GPair.sharp, Diff.mv, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

section
variable (bg : Background u b w) (p : Pitch φ k E F)
  (h : ∀ x ∈ S, Bow u φ x)
include bg p h

private lemma null_k : Diff.bil b.u k k = 0 := by
  have t : Tells (fun x => (phys u.g x).inv.bil (grad4 φ x) (grad4 φ x))
      (Diff.bil b.u k k) :=
    Tells.sum fun i =>
      Tells.sum fun j => ((bg.inv i j).mul (p.freq i)).mul (p.freq j)
  exact (t.eq .zero).mpr (eventually_nhdsSet_iff_forall.mpr fun x hx => (h x hx).null)

private lemma hears_transport {c} (t : Hears (shadow u φ) c) :
    2 * ∑ i, (-b.sharp k i) * d i c = Diff.bil w (b.sharp k) (b.sharp k) := by
  have tv i : Tells (fun x => tangent u.g (backRay φ x) i) (-b.sharp k i) := by
    refine (bg.line_tells p i).neg.congr (eventually_nhdsSet_iff_forall.mpr fun x hx => ?_)
    filter_upwards [(h x hx).eik] with y f
    rw [line_eik f.2, Pi.neg_apply, neg_neg]
  have t2 : Tells (fun _ => 2) (2 : A K S) := by
    simpa [map_ofNat] using (Tells.rat (S := S) (K := K) 2)
  have left := (Hears.sum (fun i => (t.d i).mul_left (tv i))).mul_left t2
  have right := Hears.sum (fun i => Hears.sum (fun j =>
    ((bg.field i j).mul_right (tv i)).mul_right (tv j)))
  simp only [mul_neg, neg_mul, neg_neg] at right
  refine (left.eq right).mpr fun x hx => ?_
  simpa [fderiv_eq_sum, Mat.bil] using (h x hx).scan

private lemma null_gauged {n : V4 (A K S)} (t : Hears (shadow u φ) (k ⬝ᵥ n)) :
    Diff.bil (w + d.lie n b.g) (b.sharp k) (b.sharp k) = 0 := by
  have e := null_lie d (m := b) (null_k bg p h) p.closed n
  have eq := hears_transport bg p h t
  have sum (f g : M4 (A K S)) (v : V4 (A K S)) :
      Diff.bil (f+g) v v = Diff.bil f v v + Diff.bil g v v := by
    simp [Diff.bil, add_mul, Finset.sum_add_distrib]
  simp only [neg_mul, Finset.sum_neg_distrib, mul_neg] at eq
  rw [sum, e, ← eq, neg_add_cancel]

end

/-- Correct a gauge n to impose `k ⬝ᵥ n = c`, adjusting along t. -/
private def mend (k t : V4 (A K S)) (c : A K S) (n : V4 (A K S)) :=
  n + (c - k ⬝ᵥ n) • t

/-- Gauge restricts to the prescribed vector distribution at a point. -/
def EchoAt (V : 𝒲 VecF) (n : V4 (A K S)) (hx : x ∈ S) : Prop :=
  ∀ i, Hears (fun x => V x i) (here hx (n i))

private lemma echo_mend (hx : x ∈ S) (p : Pitch φ k E F) (t : V4 (A K S))
    (hv : Held u φ V x) {n : V4 (A K S)} (hn : EchoAt V n hx)
    {c} (e : Hears (shadow u φ) c) :
    EchoAt V (mend k t c n) hx := by
  have l : Hears (fun x => grad4 φ x ⬝ᵥ V x) (here hx (k ⬝ᵥ n)) := by
    simp only [dotProduct, map_sum, map_mul]
    exact Hears.sum fun i => (hn i).mul_left ((p.freq i).res _)
  have r : here hx (k ⬝ᵥ n) = here hx c :=
    (l.eq (e.res _)).mpr (by rintro _ rfl; exact hv.eqn)
  intro i
  simp only [mend, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, map_sub, r,
    sub_self, zero_mul, add_zero]
  exact hn i

private lemma paste1 {x y : ST} (hx : x ∈ S) (hy : y ∈ S) (h : x ≠ y)
    (v : WAt V x) (K : Scale) (i : i4) :
    ∃ c : A K S, pr c = 0 ∧ Slow c ∧ Hears (fun x => V x i) (here hx c) ∧ here hy c = 0 := by
  have e := hears K (S := {x}) (u := fun x => V x i) (by rintro _ rfl; exact v.clm (.proj i))
  obtain ⟨c, r, l, d, s⟩ := e.slow.extend_wk e.null hx (eventually_ne_nhds h)
  exact ⟨c, d, s, r.symm ▸ e, l y hy (not_not.mpr rfl)⟩

/-- k is null and remains so to first order, i.e. the inverse-metric
variation vanishes upon testing on k with itself. -/
structure Plumb {R : Type} [CommRing R] (b : GPair R) (w : M4 R) (k : V4 R) : Prop where
  primal : Diff.bil b.u k k = 0
  tangent : Diff.bil w (b.sharp k) (b.sharp k) = 0

lemma Plumb.smul {R : Type} [CommRing R] [Algebra ℚ R] {b : GPair R} {w : M4 R} {k : V4 R}
    (h : Plumb b w k) (a : R) : Plumb b w (a • k) := by
  rcases h with ⟨p, q⟩
  constructor <;> simp only [GPair.sharp, Diff.mv, Diff.bil, Pi.smul_apply, smul_eq_mul] at *
  all_goals tens_ring [p, q]

section
variable {y : ST} (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) (bg : Background u b w)
  (h : ∀ x ∈ S, Bow u φ x)
  {U : 𝒲 VecF} (hxV : Held u φ V x) (hyU : Held u φ U y)

include hx hy hne bg h hxV hyU

private lemma mend_plumb (p : Pitch φ k E F) :
    ∃ n : V4 (A K S), (∀ i, pr (n i) = 0) ∧ (∀ i, Slow (n i)) ∧
      EchoAt V n hx ∧ EchoAt U n hy ∧ Plumb b (w + d.lie n b.g) k := by
  -- Combine the two prescriptions and correct longitudinally by the shadow.
  choose r r0 rs rx ry using paste1 hx hy hne hxV.valid K
  choose s s0 ss sy sx using paste1 hy hx hne.symm hyU.valid K
  obtain ⟨t, st, kt⟩ := bg.test p fun x hx => (h x hx).line_neg.ne
  let c := hear K S (shadow u φ)
  have e : Hears (shadow u φ) c := hears K fun x hx => (h x hx).valid_shadow
  refine ⟨mend k t c (r+s), ?_, ?_, echo_mend hx p t hxV ?_ e,
    echo_mend hy p t hyU ?_ e, null_k bg p h, null_gauged bg p h ?_⟩
  · simp [mend, dotProduct, e.null, r0, s0]
  · intro i
    have j := fun i => (rs i).add (ss i)
    exact (j i).add ((e.slow.sub (Low.sum _ (fun i => (p.freq i).slow.mul (j i)))).mul (st i).slow)
  · intro i
    simpa [sx] using rx i
  · intro i
    simpa [ry] using sy i
  · rwa [mend, dotProduct_add, dotProduct_smul, kt, smul_eq_mul, mul_one, add_sub_cancel]

/-- Given prescriptions (`Held`) at two points, gauge the variation
so the probe stays characteristic to first order. -/
lemma plumb (p : Pitch (a • φ) k E F) :
    ∃ n : V4 (A K S), (∀ i, pr (n i) = 0) ∧ (∀ i, Slow (n i)) ∧
      EchoAt V n hx ∧ EchoAt U n hy ∧ Plumb b (w + d.lie n b.g) k := by
  have reg := eventually_nhdsSet_iff_forall.mpr fun x hx => (h x hx).eik.mono fun _ r => r.1
  obtain ⟨k', _, _, p'⟩ := Pitch.get K reg
  obtain ⟨n, q, s, x, y, r⟩ := mend_plumb hx hy hne bg h hxV hyU p'
  refine ⟨n, q, s, x, y, ?_⟩
  have t := tells K (S := S) (f := fun _ => a) (Eventually.of_forall fun _ => contDiffAt_const)
  have e : k = tell K S (fun _ => a) • k' :=
    funext fun i => ((p.freq i).eq (t.mul (p'.freq i))).mpr
      (reg.mono fun _ r => congrFun (grad_scale r a) i)
  rw [e]
  exact r.smul _

end

/-! ### At linearity endpoints -/

lemma Signal.affine {δ : ℋ ℝ} {v : ℋ (Cube Dark)}
    (h : Signal u K δ v z) (ha : AllLinear v z) : u.Aff z := by
  obtain ⟨_, n, s⟩ := h.same
  obtain ⟨_, m, t⟩ := ha
  obtain ⟨_, g, a⟩ := Eventually.exists (s.and t)
  have g := g z (mem_of_mem_nhds n)
  obtain ⟨V, r, e⟩ := a z (mem_of_mem_nhds m) none none
  refine ⟨V, ?_, ?_⟩
  · exact wAt_fixed r
  · rw [g.metric]
    exact g.transform.trans e

variable {n : V4 (A K S)}

lemma EchoAt.readout {hx : z.1 ∈ S} (h : EchoAt V n hx)
    {y : A K {z}} (hy : Hears u.y y)
    {q : V4 (A K {z})} (hq : ∀ i, Tells (fun p => p.q u.G i) (q i))
    (r : Above {z} S) :
    Hears (readout u V) (y + q ⬝ᵥ vmap (air r) n) := by
  have hv i : Hears (fun p => V p.1 i) (air r (n i)) := by
    simpa only [here, air_res] using (h i).air (above_singleton z)
  exact hy.add (Hears.sum fun i => (hv i).mul_left (hq i))

/-! ## Transport -/

abbrev crest {E ι : Type} [Fintype ι] [Room E ι]
    {S : Set E} : RPass (d : Diff ι (A K S)) (gd : Diff ι (Gr K S)) where
  rel := Lead
  add := Stage.Rel.add
  mul := Stage.Rel.mul
  rat := Stage.Rel.rat
  deriv i _ _ h := h.gd i
  uniq := Stage.Rel.unique

/-- Conditions for transport of metric amplitude along a probe. -/
structure Bowing (m : GPair (A K S)) (k : V4 (A K S)) : Prop where
  met i j : Standard (m.g i j)
  inv i j : Standard (m.u i j)
  freq i : Standard (k i)
  sweep : ∃ c : A K S, Standard c ∧ Sweep (c • m.sharp k)

private def standards : RLink (d : Diff i4 (A K S)) (d : Diff i4 (A K S)) where
  rel x _ := Standard x
  add h k := h.add k
  mul h k := h.mul k
  rat q := .rat q
  deriv i _ _ h := h.d i

variable {m : GPair (A K S)} {k t : V4 (A K S)}

/-- A weak metric amplitude b of order zero: if its principal class
b' satisfies `OpticLaw`, and vanishes as a germ at one point, then
b is of lower order throughout. -/
theorem Bowing.carry (s : Bowing m k) (ht : ∀ i, Standard (t i))
    {M : GPair (Gr K S)} (hm : crest.metric m M)
    {k' t'} (hk : crest.vec k k') (ht' : crest.vec t t')
    {b : M4 (A K S)} {b' : M4 (Gr K S)} (hb : crest.mat b b') (hw : ∀ i j, pr (b i j) = 0)
    (o : OpticLaw gd M k' t' b')
    (hx : x ∈ S) (h₀ : ∀ i j, Low lo (here hx (b i j))) :
    ∀ i j, Low lo (b i j) := by
  obtain ⟨c, hc, sw⟩ := s.sweep
  let a := rayCoupling d m k t
  have ha i j r l : Standard (a i j r l) :=
    standards.rayCoupling (n := m) (k' := k) (t' := t) ⟨s.met, s.inv⟩ s.freq ht i j r l
  intro i j
  refine sw.carry (ι := i4 × i4) (fun u v => hc.mul (ha u.1 u.2 v.1 v.2))
    (fun u => hw u.1 u.2)
    ?_ hx (fun _ => h₀ ..) (i, j)
  rintro ⟨i, j⟩
  simp only [Fintype.sum_prod_type, Pi.smul_apply, smul_eq_mul, mul_assoc,
    ← Finset.mul_sum, ← mul_sub]
  have e := crest.sub (crest.sum fun r =>
      crest.mul (crest.mv hm.2 hk r) (crest.deriv r (hb i j)))
    (crest.sum fun r => crest.sum fun l =>
      crest.mul (crest.rayCoupling hm hk ht' i j r l) (hb r l))
  exact (hc.slow.lead.mul e).eq_zero.mp
    (mul_eq_zero_of_right _ (sub_eq_zero.mpr (o.transport i j)))

/-- Segment along a probe. -/
structure Stroke (u : Dark) (φ : ScalF) (S : Set ST) : Prop where
  compact : IsCompact S
  bow (x : ST) : x ∈ S → Bow u φ x
  runs : Runs S (fun x => (Z.ray u.G (backRay φ x)).1)

lemma Stroke.bowing (s : Stroke u φ S) {w} (bg : Background u m w)
    {a : ℝ} (ha : a ≠ 0) (p : Pitch (a • φ) k E F) :
    Bowing m k where
  met i j := ⟨_, bg.g i j⟩
  inv i j := ⟨_, bg.inv i j⟩
  freq i := ⟨_, p.freq i⟩
  sweep := by
    obtain ⟨c, h, -⟩ := (bg.line_tells p 0).inv (fun x hx => (s.bow x hx).scaled_ne ha)
    obtain ⟨I, hi, γ, e, hd⟩ := s.runs
    let l := line u.g (a • φ)
    refine ⟨c, ⟨_, h⟩, s.compact, (fun x => (l x 0)⁻¹ • l x),
      (fun i => h.mul (bg.line_tells p i)), I, hi, γ, e, fun r hr => (hd r hr).congr_deriv ?_⟩
    have b := s.bow _ (e.symm.subset ⟨r, hr, rfl⟩)
    refine (eq_inv_smul_iff₀ (b.scaled_ne ha)).mpr ?_
    unfold l
    rw [line_scale _ b.eik.self_of_nhds.1, line_eik b.eik.self_of_nhds.2,
      Pi.smul_apply, Pi.neg_apply, smul_assoc, neg_smul,
      tangent_ray b.valid.temporal.self_of_nhds b.valid.nonzero]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat
