module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Bow
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Depot

/-!
# Estimating one dark mode (V J3.2)

On a probe segment. We work with a vacuum solution and an infinitesimal
vacuum solution at it (the "dark" field), through single variation by an
oscillatory probe. Higher dark slots might be **large** compared to
geometric optics scaling.

* `Soft.normalize`: adding a Lie derivative, arrange that contraction
  with a suitable vector is of order 0 after demodulation.
* `Solo.slow`: then bootstrap the full field to order 0 after
  demodulation. Rescaling by a negative power of K, we get in principal
  algebra:
  * normal slice;
  * homogeneous transport and polarization from vacuum (`Sol.singlePeak`;
    essential input: zeroth-order gauge has been calibrated so that
    the frequency remains null through dark variation);
  * initial condition from the linear-response end. We have the dark
    metric's conformal-plus-gauge representation (`Pledge`) there. We
    reduce it to principal algebra; in particular **we bootstrap the
    representing vector simultaneously** so it can be rescaled to
    have a principal part.

This obtains the central bound during propagation rather than before
temporal gauge fixing as in V. We can even stay in the phase-space
algebra at the linear-response end.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat

set_option autoImplicit false

open Filter Diff
open scoped DualNumber Quick Accelerate

variable {K : Scale}

/-! ## Order estimates -/

section
open scoped Room

variable {L ι : Type} [Fintype ι] [Room L ι] {U : Set L}

/-- Differential subalgebra of order 0. -/
abbrev soft : Depot (d : Diff ι (A K U)) where
  rel x _ := Slow x
  add h k := Low.add h k
  mul h k := Low.mul h k
  deriv i _ _ h := Low.d h i
  rat := Low.rat

lemma soft_cover : crest.Covers (soft (U := U) (K := K)) :=
  fun _ h => ⟨_, Low.lead h⟩

def LowV (n : ℝ) (v : V4 (A K U)) := ∀ i, Low n (v i)
def LowM (n : ℝ) (b : M4 (A K U)) := ∀ i j, Low n (b i j)

abbrev Soft (m : GPair (A K U)) := soft.metric m m

variable {v : V4 (A K U)} {b : M4 (A K U)} {n : ℝ} {a : A K U}

lemma LowV.times (h : LowV 0 v) (l : Low n a) : LowV n (a • v) :=
  fun _ => l.mul_right (h _)

lemma LowM.times (h : LowM 0 b) (l : Low n a) : LowM n (a • b) :=
  fun _ _ => l.mul_right (h _ _)

lemma pure_high (h : pr a = 0) (hc : IsCompact U) : ∀ᶠ n in atTop, Low n a :=
  moderate_high hc (by rw [h]; exact .zero)

lemma pure_highV (h : ∀ i, pr (v i) = 0) (hc : IsCompact U) :
    ∀ᶠ n in atTop, LowV n v :=
  eventually_all.mpr fun _ => pure_high (h _) hc

lemma pure_highM (h : ∀ i j, pr (b i j) = 0) (hc : IsCompact U) :
    ∀ᶠ n in atTop, LowM n b :=
  eventually_all.mpr fun _ => eventually_all.mpr fun _ => pure_high (h ..) hc

lemma lead_h : Lead (powK (-1) : A K U) 0 :=
  ((low_powK _).inc (by unfold lo; norm_num)).lead_zero

end

/-! ## Gauge algebra -/

section
variable {R : Type} [CommRing R]

lemma sub_mv (b c : M4 R) (t : V4 R) : mv (b - c) t = mv b t - mv c t :=
  funext fun _ => sub_dotProduct ..

lemma smul_mv (a : R) (b : M4 R) (t : V4 R) : mv (a • b) t = a • mv b t :=
  funext fun i => smul_dotProduct a (b i) t

variable [Split R]

lemma pure_lie {D : Diff i4 R} (h : Compatible D)
    {v : V4 R} (hv : ∀ i, pr (v i) = 0) (g : M4 R) (i j) :
    pr (D.lie v g i j) = 0 := by
  simp [Diff.lie, h _ _, hv]

end

section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
  {D : Diff i4 R} {P : Diff i4 S}
  {m : GPair R} {n : GPair S} {k t : V4 R} {k' t' : V4 S}
  {h F : R} {v V : V4 R} {V' : V4 S}

/-- A suitably scaled Lie derivative passes to a pure gauge polarization. -/
lemma RPass.polar_lie (p : RPass D P) (hm : p.metric m n) (hk : p.vec k k')
    (hh : p.rel h 0) (hu : IsUnit h) (dh : ∀ i, D i h = 0) (df : Fall D h k F)
    (ev : F • v = h • V) (hv : p.vec V V') :
    p.mat (F • D.lie v m.g) (polar k' (n.flat V')) := by
  rw [lie_demod dh df hu m ev]
  intro i j
  simpa only [zero_mul, add_zero] using!
    p.add (p.polar hk (p.mv hm.1 hv) i j) (p.mul hh (p.lie hv hm.1 i j))

variable {g w b : M4 R} {w' b' : M4 S} {a c : R}

lemma RPass.coeff (p : RPass D P) (hm : p.metric m n) (hw : p.mat w w')
    (eq : w = a • m.g) : ∃ a' : S, p.rel a a' ∧ w' = a' • n.g := by
  have ha := p.mul (p.rat (1/4)) (p.trace hm.2 hw)
  rw [coeff_trace eq] at ha
  rw [eq] at hw
  exact ⟨_, ha, funext fun i => funext fun j => p.uniq (hw i j) (p.mul ha (hm.1 i j))⟩

/-- Passing a conformal-plus-Lie representation. No order estimates
on conformal factors required since we can extract by trace. -/
lemma RPass.disguise (p : RPass D P) (hm : p.metric m n) (hw : p.mat w w')
    (ew : w = a • m.g) (eb : b = a • g + c • m.g + D.lie v m.g)
    (hg : p.mat (F • g) 0) (hb : p.mat (F • b) b')
    {u} (hv : p.mat (F • D.lie v m.g) u) :
    ∃ c' : S, b' = c' • n.g + u := by
  obtain ⟨x, ha, -⟩ := p.coeff hm hw ew
  have h : p.mat (F • b - F • D.lie v m.g - a • F • g) (b' - u - x • (0 : M4 S)) :=
    fun i j => p.sub (p.sub (hb i j) (hv i j)) (p.mul ha (hg i j))
  obtain ⟨_, -, e⟩ := p.coeff hm h (a := F*c) (by
    rw [eb, smul_add, add_sub_cancel_right, smul_add, smul_comm F a,
      add_sub_cancel_left, smul_smul])
  rw [smul_zero, sub_zero] at e
  exact ⟨_, sub_eq_iff_eq_add.mp e⟩

/-- A polarized normal mode in disguise (conformal plus gauge)
must vanish; and so must the disguising vector. -/
lemma polar_null_zero (kt : k ⬝ᵥ t = 1) (hn : bil m.u k k = 0)
    (norm : mv b t = 0) (gauge : lor m k b = 0)
    (eq : b = c • m.g + polar k (m.flat v)) :
    b = 0 ∧ v = 0 := by
  subst b
  have hc : -c • k = 0 := funext fun i =>
    (lor_conformal_polar hn c (m.flat v) i).symm.trans (congrFun gauge i)
  have : c = 0 := by simpa [kt] using congrArg (· ⬝ᵥ t) hc
  rw [this, zero_smul, zero_add] at norm ⊢
  have f := polar_zero kt norm
  rw [f, ← m.sharp_flat v, f]
  constructor
  · funext; simp [polar]
  · funext; simp [GPair.sharp, mv]

end

/-! ## Neumann-type iteration -/

open ER

variable {S : Set ST} {m : GPair (A K S)} {φ : ScalF}
  {k t : V4 (A K S)} {E F : A K S}

local notation "ℏ" => powK (-1)

lemma Pitch.fall (p : Pitch φ k E F) : Fall d ℏ k F := by
  intro i
  rw [p.d_minus, mul_neg, ← mul_assoc, powK_cancel_left', mul_comm]

/-- Work in the normal slice up to order zero. The weak gauge is not
a priori demodulated-slow. Each step makes its would-be cost one order
lower, because an oscillating Lie derivative scaled by one inverse
frequency passes through demodulation as gauge polarization + an
`O(1/K)` differential operator. -/
theorem Soft.normalize (s : Soft m) (hc : IsCompact S)
    (p : Pitch φ k E F) (ht : LowV 0 t) (kt : k ⬝ᵥ t = 1)
    {w : M4 (A K S)} (hw : ∀ i j, pr (w i j) = 0) :
    ∃ v : V4 (A K S), (∀ i, pr (v i) = 0) ∧ LowV 0 (mv (F • (w + d.lie v m.g)) t) := by
  obtain ⟨N, hm⟩ := soft_cover.metric s.1 s.2
  have hk : crest.vec k (vmap gr k) := fun i => (p.freq i).slow.lead
  have ht : crest.vec t (vmap gr t) := fun i => (ht i).lead
  let r v := mv (F • (w + d.lie v m.g)) t
  have hp v (hv : ∀ i, pr (v i) = 0) (i) : pr (r v i) = 0 := by
    simp [r, mv, hw, pure_lie compat_d hv]
  have z : ∀ i, pr ((0 : V4 (A K S)) i) = 0 := by simp
  refine lower_order (fun n => ∃ v, (∀ i, pr (v i) = 0) ∧ LowV n (r v))
    ((pure_highV (hp 0 z) hc).mono fun _ h => ⟨_, z, h⟩) ?_
  -- One step: kill the principal part of the rescaled contraction x.
  rintro n _ ⟨v, hv, b⟩
  let f := powK (-n) * F
  let x := (powK (-n) : A K S) • r v
  let V := m.sharp (reset k t x)
  let u := (powK n * E) • ((ℏ : A K S) • V)
  refine ⟨v + -u, fun i => ?_, ?_⟩
  · simp [hv, u, V, x, GPair.sharp, reset, mv, dotProduct, hp v hv]
  have ev : f • u = (ℏ : A K S) • V := by
    rw [show u = _ from rfl, smul_smul, mul_mul_mul_comm, powK_cancel', p.cancel, mul_one, one_smul]
  have hx : crest.vec x (vmap gr x) := fun i => (b i).normalize.lead
  have lie := crest.polar_lie hm hk lead_h (powK_unit _) (fun _ => d_powK ..)
    (p.fall.scale (fun _ => d_powK ..)) ev (crest.mv hm.2 (crest.reset hk ht hx))
  have corr := crest.mv lie ht
  rw [N.flat_sharp, polar_reset (crest.eq kt (crest.dot hk ht) crest.one)] at corr
  have eq : (powK (-n) : A K S) • r (v + -u) = x - mv (f • d.lie u m.g) t := by
    unfold x r f
    rw [← smul_smul, smul_mv (powK ..), ← smul_sub, ← sub_mv, ← smul_sub, lie_add, lie_neg,
      ← add_assoc, sub_eq_add_neg]
  intro i
  apply lowered
  change crest.rel (((powK (-n) : A K S) • r (v + -u)) i) _
  rw [eq]
  simpa only [sub_self] using! crest.sub (hx i) (corr i)

/-! ## One mode -/

open TrivSqZeroExt

lemma Bowing.compact (s : Bowing m k) : IsCompact S :=
  s.sweep.choose_spec.2.1

/-- Dark base and single have this representation, in terms of base
metric m, single g, and a phase-space gauge vector v. -/
def Pledge (m : GPair (A K S)) (g w b : M4 (A K S)) {z : Z} (r : Above {z} S)
    (v : V4 (A K {z})) : Prop :=
  let l := air (K := K) r
  let μ := m.map l
  (∀ i, pr (v i) = 0) ∧ ∃ a c : A K {z},
    mmap l w = a • μ.g ∧
    mmap l b = a • mmap l g + c • μ.g + (dx d).lie v μ.g

/-- Configuration along a probe. We deal just with one oscillatory probe
here (dual numbers), even though we'll use this on information projected
from full jets (two probes). -/
structure Solo (φ : ScalF) (k t : V4 (A K S)) (E F : A K S)
    (m : GPair (A K S)[ε]) (w : M4 (A K S)[ε]) : Prop where
  pitch : Pitch φ k E F
  frame i : Standard (t i)
  unit : k ⬝ᵥ t = 1
  bow : Bowing (m.map db) k
  plumb : Plumb (m.map db) (mmap fst w) k
  base : LowM 0 (mmap fst w)
  pure i j : pr ((w i j).snd) = 0
  wave : LowM 0 (F • m.snd)
  slice : LowV 0 (mv (F • mmap snd w) t)
  sol : Sol d.onDual m w
  pledge : ∃ z : Z, ∃ r : Above {z} S, ∃ v, Pledge (m.map db) m.snd (mmap fst w) (mmap snd w) r v

variable {M : GPair (A K S)[ε]} {w : M4 (A K S)[ε]} {z : Z} {r : Above {z} S}

abbrev RPass.dx {R S : Type} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
    {D : Diff iZ R} {P : Diff iZ S} (p : RPass D P) : RPass (dx D) (dx P) :=
  { p with deriv := fun i => p.deriv (.inl i) }

/-- Lift from spacetime to phase space here at z, then pass to principal algebra. -/
private abbrev endPass (r : Above {z} S) :
    RPass (d : Diff _ (A K S)) (dx (gd : Diff _ (Gr K {z}))) where
  rel x y := Lead (air (K := K) r x) y
  add h k := (air r).map_add .. ▸ h.add k
  mul h k := (air r).map_mul .. ▸ h.mul k
  rat q := by rw [RingHom.map_rat_algebraMap]; exact .rat _
  deriv i _ _ h := by rw [hom_air r]; exact h.gd _
  uniq := Stage.Rel.unique

/-- With rescaling in force (already included in f), force simultaneous
vanishing of principal parts. -/
private lemma Solo.improve (s : Solo φ k t E F M w)
    {v V : V4 (A K {z})} (pledge : Pledge (M.map db) M.snd (mmap fst w) (mmap snd w) r v)
    {f} (df : Fall d ℏ k f)
    (wave : LowM lo (f • M.snd)) (slice : LowV lo (mv (f • mmap snd w) t))
    (sb : LowM 0 (f • mmap snd w)) (sv : LowV 0 V)
    (ev : air r f • v = (ℏ : A K {z}) • V) :
    crest.mat (f • mmap snd w) 0 ∧ crest.vec V 0 := by
  -- The rescaled dark mode passes in a normal slice, with optic law.
  -- Do it for a general notion of principal algebra: we'll need both
  -- `crest` (whole segment) and `endPass` (phase space at one end).
  have peak {R : Type} [CommRing R] [Algebra ℚ R] {D : Diff i4 R}
      (p : RPass d D) (cov : p.Covers soft) (kill : ∀ {x}, Low lo x → p.rel x 0) :
      ∃ N k' t' w' b, p.metric (M.map db) N ∧ p.vec k k' ∧ p.vec t t' ∧
        p.mat (mmap fst w) w' ∧ p.mat (f • M.snd) 0 ∧ p.mat (f • mmap snd w) b ∧
        OpticLaw D N k' t' b ∧ mv b t' = 0 := by
    obtain ⟨N, hm⟩ := cov.metric (m := M.map db)
      (fun _ _ => (s.bow.met ..).slow) (fun _ _ => (s.bow.inv ..).slow)
    choose k' hk using fun i => cov (s.bow.freq i).slow
    choose t' ht using fun i => cov (s.frame i).slow
    choose w' hw using fun i j => cov (s.base i j)
    choose b hb using fun i j => cov (sb i j)
    have norm : mv b t' = 0 :=
      funext fun i => p.uniq (p.mv hb ht i) (kill (slice i))
    have hg : p.mat (f • M.snd) 0 := fun _ _ => kill (wave ..)
    exact ⟨_, _, _, _, _, hm, hk, ht, hw, hg, hb,
      s.sol.singlePeak p hm hw hk ht s.unit s.plumb.primal s.plumb.tangent
        (kill (Stage.rel_zero_iff.mp lead_h)) (powK_unit _) (fun _ => d_powK ..)
        df hg hb norm, norm⟩

  -- Both principal parts vanish at z (in phase space). Indeed, by
  -- pledge, b is the sum of conformal and gauge polarizations.
  let l := air (K := K) r
  have last : (endPass r).mat (f • mmap snd w) 0 ∧ crest.vec V 0 := by
    let p := endPass (K := K) r
    obtain ⟨N, k', t', w', b, hm, hk, ht, hw, hg, hb, o, norm⟩ :=
      peak p (fun _ h => ⟨_, (Low.air h r).lead⟩) (fun h => (h.air r).lead_zero)
    have kt := p.eq s.unit (p.dot hk ht) p.one
    have hn := p.eq s.plumb.primal (p.bil hm.2 hk hk) p.zero
    have dx : Fall (dx d) ℏ (vmap l k) (l f) :=
      air_powK (h := r) _ ▸ df.map (hom_air r)
    have hv : crest.vec V (vmap gr V) := fun i => (sv i).lead
    have hm : crest.metric ((M.map db).map l) N := hm
    have hLie := crest.dx.polar_lie hm hk lead_h (powK_unit _) (fun _ => d_powK ..) dx ev hv
    have flip {g : M4 _} {g'} (h : p.mat (f • g) g') : crest.mat (l f • mmap l g) g' :=
      fun i j => show crest.rel (l f * l (g i j)) _ from (l.map_mul ..) ▸ (h i j)
    obtain ⟨-, a, c, ew, eb⟩ := pledge
    obtain ⟨u, eu⟩ := crest.dx.disguise hm hw ew eb (flip hg) (flip hb) hLie
    obtain ⟨rfl, e⟩ := polar_null_zero kt hn norm o.gauge eu
    exact ⟨hb, e ▸ hv⟩

  -- So the spacetime principal part vanishes at z's projection.
  -- Transport carrying the improved bound.
  obtain ⟨N, k', t', w', b, hm, hk, ht, -, -, hb, o, -⟩ :=
    peak crest soft_cover (fun h => h.lead_zero)
  refine ⟨fun i j => Low.lead_zero (s.bow.carry s.frame hm hk ht hb (by simp [s.pure])
    o (r (Set.mem_singleton z)) ?_ i j), last.2⟩
  intro i j
  apply Low.of_air (h := above_singleton z) _ (by rintro _ rfl; exact ⟨z, rfl, rfl⟩)
  rw [here, air_res]
  exact Stage.rel_zero_iff.mp (last.1 i j)

theorem Solo.slow (s : Solo φ k t E F M w) :
    LowM 0 (F • mmap snd w) := by
  obtain ⟨z, r, v, h⟩ := s.pledge
  let V := (powK 1 : A K {z}) • air r F • v
  refine (lower_order (fun n => LowM n (F • mmap snd w) ∧ LowV n V)
    ((pure_highM (by simp [s.pure]) s.bow.compact).and
      (pure_highV (by simp [V, h.1]) isCompact_singleton)) ?_).1
  rintro n hn ⟨high, highV⟩
  let f := powK (-n) * F
  let b := f • mmap snd w
  have df : Fall d ℏ k f := s.pitch.fall.scale (fun _ => d_powK ..)
  have small : Low lo (powK (-n) : A K S) := (low_powK _).inc (neg_le.mp hn)
  have wave : LowM lo (f • M.snd) := by
    rw [show f = _ from rfl, ← smul_smul]
    exact s.wave.times small
  have norm : LowV lo (mv b t) := by
    unfold b f
    rw [← smul_smul, smul_mv]
    exact s.slice.times small
  have sb : LowM 0 b := by
    unfold b f; rw [← smul_smul]
    exact fun _ _ => (high ..).normalize
  let X := (powK (-n) : A K {z}) • V
  have ev : air r f • v = (ℏ : A K {z}) • X := by
    rw [show X = _ from rfl, smul_comm (powK (-1)) (powK (-n))]
    simp [V, f, smul_smul]
  obtain ⟨hb, hv⟩ := s.improve h df wave norm sb (fun i => (highV i).normalize) ev
  rw [show f = _ from rfl, ← smul_smul] at hb
  exact ⟨fun _ _ => lowered (hb ..), fun _ => lowered (hv _)⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat
