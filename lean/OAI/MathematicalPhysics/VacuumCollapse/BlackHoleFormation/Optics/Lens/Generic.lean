module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Lens.API
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Lens.Legendre
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Lens.Stability

/-!
# Genericity II: the lens theorem

We derive the GoodPath criterion generically, using parametric transversality
and Legendre patches. Finally we assemble the provider of Lens.API.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false

noncomputable section

open Filter Set Topology Function
open scoped ContDiff

section
namespace Optics.Lens

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

section

/-!
## Test quantities for parametric transversality

Here we show that in the parameter directions we can vary the tests
arbitrarily. For a mixed (one-swap) frame the main quantities are:
* phase and its two first derivatives ("triple");
* bend;
* phase and its first and second vertical derivatives ("stack").

In a full (two-swap) frame, we use the three Hessian entries of the
potential.

The tests use derivatives of at most fourth order in space; we can vary
these using the realization results from `Legendre.lean`. For triples
at two distinct points we can vary both simultaneously.
-/

/-! ### Test polynomials -/

variable {i j : Fin 2} {q : Plane}

lemma Push.scale {f : Plane → ℝ} {v w} (h : Push f q v w) (c : ℝ) :
    Push (fun z => c * f z) q v (c * w) :=
  ((Push.const c).mul h).asEq (by rw [mul_zero, add_zero])

lemma quadratic (q : Plane) (a b c : ℝ) :
    ∃ f, ContDiffAt ℝ 4 f q ∧
      pd 0 (pd 0 f) q = a ∧ pd 1 (pd 1 f) q = b ∧ pd 0 (pd 1 f) q = c := by
  let f (z : Plane) := a / 2 * (z 0 * z 0) + c * (z 0 * z 1) + b / 2 * (z 1 * z 1)
  have d (z v : Plane) :
      Push f z v (v 0 * (a * z 0 + c * z 1) + v 1 * (c * z 0 + b * z 1)) := by
    have x := (Push.id z v).coord 0
    have y := (Push.id z v).coord 1
    exact ((((x.mul x).scale (a / 2)).add ((x.mul y).scale c)).add
      ((y.mul y).scale (b / 2))).asEq (by ring)
  have h : axis 0 1 = 0 := axis_of_ne (by decide)
  have k : axis 1 0 = 0 := axis_of_ne (by decide)
  have dx : pd 0 f = fun z => a * z 0 + c * z 1 :=
    funext fun z => (d z _).eq.trans (by rw [axis_self, h, zero_mul, one_mul, add_zero])
  have dy : pd 1 f = fun z => c * z 0 + b * z 1 :=
    funext fun z => (d z _).eq.trans (by rw [axis_self, k, zero_mul, one_mul, zero_add])
  have lin (i : Fin 2) (a b : ℝ) :
      pd i (fun z => a * z 0 + b * z 1) q = a * axis i 0 + b * axis i 1 :=
    ((((Push.id q (axis i)).coord 0).scale a).add
      (((Push.id q (axis i)).coord 1).scale b)).eq
  have cd : ContDiffAt ℝ 4 f q := by unfold f; fun_prop
  refine ⟨f, cd, ?_⟩
  rw [dx, dy, lin, lin, lin, h, k, axis_self, axis_self]
  simp

def twice (j : Fin 2) (f : Plane → ℝ) := pd j (pd j f)

structure Script (j : Fin 2) (q : Plane) (t : ℝ × Plane) (b : ℝ) where
  f : Plane → ℝ
  cd : ContDiffAt ℝ 4 f q
  value : twice j f q = t.1
  grad : ∀ i, pd i (twice j f) q = t.2 i
  bend : twice j (twice j f) q = b

lemma quartic (j q t b) : Nonempty (Script j q t b) := by
  obtain ⟨i, ij⟩ := exists_ne j
  let y (z : Plane) := z j - q j
  let a (z : Plane) := t.1 + t.2 i * (z i - q i)
  let u := t.2 j
  let f z := (y z * y z) * ((1 / 2) * a z + y z * (u / 6 + (b / 24) * y z))
  let g z := y z * (a z + y z * (u / 2 + (b / 6) * y z))
  let h z := a z + y z * (u + (b / 2) * y z)
  have shift (k z v) : Push (fun r : Plane => r k - q k) z v (v k) :=
    (((Push.id z v).coord k).sub (Push.const _)).asEq (sub_zero _)
  have dy (z) : Push y z (axis j) 1 := (shift _ _ _).asEq (axis_self j)
  have da (z v) : Push a z v (t.2 i * v i) :=
    ((Push.const _).add ((shift _ _ _).scale _)).asEq (zero_add _)
  have da0 (z) : Push a z (axis j) 0 :=
    (da _ _).asEq (by rw [axis_of_ne ij, mul_zero])
  have df : pd j f = g := by
    funext z
    have r := (dy z).mul ((Push.const (u / 6)).add ((dy z).scale (b / 24)))
    refine (((dy z).mul (dy z)).mul (((da0 z).scale (1 / 2)).add r)).eq.trans ?_
    unfold g; ring
  have dg : pd j g = h := by
    funext z
    have r := (dy z).mul ((Push.const (u / 2)).add ((dy z).scale (b / 6)))
    refine ((dy z).mul ((da0 z).add r)).eq.trans ?_
    unfold h; ring
  have twice_eq : twice j f = h := by rw [twice, df, dg]
  have dh (k z) :
      pd k h z = t.2 i * axis k i + (u + b * y z) * axis k j := by
    have r : Push y z (axis k) (axis k j) := shift _ _ _
    refine ((da _ _).add (r.mul ((Push.const u).add (r.scale (b / 2))))).eq.trans ?_
    ring
  refine ⟨⟨f, ?_, ?_, ?_, ?_⟩⟩
  · unfold f a y; fun_prop
  · rw [twice_eq]; simp [h, y, a]
  · intro k
    rw [twice_eq, dh, show y q = 0 from sub_self _, mul_zero, add_zero]
    rcases two_cases ij k with e | e
    · rw [e, axis_self, axis_of_ne ij.symm, mul_zero, mul_one, add_zero]
    · rw [e, axis_self, axis_of_ne ij, mul_zero, mul_one, zero_add]
  · have e : pd j h = fun z => u + b * y z := by
      funext z; rw [dh, axis_of_ne ij, axis_self, mul_zero, mul_one, zero_add]
    rw [twice_eq, twice, e]
    exact ((Push.const u).add ((dy q).scale b)).eq.trans (by rw [mul_one, zero_add])

/-! ### A specialization of parametric transversality to our tests -/

open MeasureTheory Module

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

section
variable {S W : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

def Varies (f : ℝ × E → S → W) (p : ℝ × E) (x : S) : Prop :=
  ∀ w, ∃ v, Push (uncurry f) (p, x) ((0, v), 0) w

def cut (f : ℝ × E → S → W) (e : E) (z : ℝ × S) := f (z.1, e) z.2

structure Inverts (f : ℝ × E → S → W) (p : ℝ × E) (x : S) : Prop where
  cd : ContDiffAt ℝ 1 (cut f p.2) (p.1, x)
  inv : (fderiv ℝ (cut f p.2) (p.1, x)).IsInvertible

variable {f : ℝ × E → S → W} {p : ℝ × E} {x : S}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma Inverts.push (h : Inverts f p x) (v) :
    Push (f p) x v (fderiv ℝ (cut f p.2) (p.1, x) (0, v)) :=
  push_slice (Push.of_cd h.cd (0, v))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma Inverts.kernel (h : Inverts f p x) {v} (d : Push (f p) x v 0) : v = 0 :=
  congrArg Prod.snd (h.inv.injective
    (show fderiv ℝ (cut f p.2) (p.1, x) (0, v) = _ from
      ((h.push v).unique d).trans (map_zero _).symm))

variable [FiniteDimensional ℝ S]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma Inverts.discrete (h : Inverts f p x) :
    ∀ᶠ y in 𝓝 x, f p x = f p y → x = y := by
  obtain ⟨g, -, l, -⟩ := local_inverse h.cd (by decide) h.inv
  filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually l] with y e eq
  have : (p.1, x) = (p.1, y) :=
    l.self_of_nhds.symm.trans ((congrArg g eq).trans e)
  exact congrArg Prod.snd this

variable [FiniteDimensional ℝ W] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  (f : ℝ × E → S → W)

private lemma ae_cut (dim : finrank ℝ (ℝ × S) ≤ finrank ℝ W) :
    ∀ᵐ e ∂μ, ∀ b x, Varies f (b, e) x → f (b, e) x = 0 →
      ContDiffAt ℝ 1 (cut f e) (b, x) ∧ Surjective (fderiv ℝ (cut f e) (b, x)) := by
  let g := uncurry (cut f)
  filter_upwards [parametric_transverse μ g dim] with e h b x var z
  have sub (w) : ∃ v, Push g (e, b, x) v w := by
    obtain ⟨v, d⟩ := var w
    have a := Push.fst (e, b, x) (v, 0, 0)
    have s := Push.snd (e, b, x) (v, 0, 0)
    exact ⟨_, (((s.post (Push.fst ..)).prod a).prod (s.post (Push.snd ..))).post d⟩
  obtain ⟨_, d⟩ := sub 0
  exact ⟨cd_right d.cd, h (b, x) d.cd (fun w => (sub w).imp fun _ hw => hw.eq) z⟩

lemma ae_inverts (dim : finrank ℝ (ℝ × S) = finrank ℝ W) :
    ∀ᵐ e ∂μ, ∀ b x, Varies f (b, e) x → f (b, e) x = 0 → Inverts f (b, e) x := by
  filter_upwards [ae_cut μ f dim.le] with e h b x var z
  obtain ⟨c, surj⟩ := h b x var z
  exact ⟨c, inv_of_surj surj dim⟩

lemma ae_avoids (dim : finrank ℝ (ℝ × S) < finrank ℝ W) :
    ∀ᵐ e ∂μ, ∀ b x, Varies f (b, e) x → f (b, e) x ≠ 0 := by
  filter_upwards [ae_cut μ f dim.le] with e h b x var z
  exact dim.not_ge (LinearMap.finrank_le_finrank_of_surjective
    (f := (fderiv ℝ (cut f e) (b, x)).toLinearMap) (h b x var z).2)

end

variable {F : ℝ × E → Lens} {region : Set (ℝ × E)} {s t s' t' : Bool}
  {p : ℝ × E}

namespace Frame

/-- `(H₀₀, H₁₁, H₀₁)`, where Hᵢⱼ differentiates angle j in
direction i. -/
def hessian (A : Frame F s t univ) (p : ℝ × E) (q : Plane) :=
  (pd 0 (A.component 0 p) q, pd 1 (A.component 1 p) q, pd 0 (A.component 1 p) q)

lemma Win.varies_hessian {A : Frame F s t univ} (h : A.Win region p q)
    (fine : Fine F region) : Varies A.hessian p q := by
  rintro ⟨a, b, c⟩
  obtain ⟨f, cf, rfl, rfl, rfl⟩ := quadratic q a b c
  obtain ⟨v, r⟩ := h.one fine cf
  have d (i j) := ((h.component_jet (mem_univ i) r).spatial j).push
  exact ⟨v, (d 0 0).prod ((d 1 1).prod (d 1 0))⟩

variable (A : Frame F s t {j}) (B : Frame F s' t' {i})

def triple (p) := (A.view p).triple

def quad (p q) := (A.triple p q, (A.view p).bend q)

def stack (p q) :=
  ((A.view p).phase q, (A.view p).grad q j, (A.view p).bend q)

def both (p) (z : Plane × Plane) := (A.triple p z.1, B.triple p z.2)

variable {A B}

lemma Good.phase_jet (h : A.Good p q) {k v f}
    (r : Realizes (k + 2) (p, q) v A.potential f) :
    Realizes k (p, q) v (fun p => (A.view p).phase) (twice j f) :=
  (h.component_jet (mem_singleton j) r).spatial j

lemma Good.triple_push (h : A.Good p q) {k v t b}
    (S : Script j q t b)
    (r : Realizes (k + 3) (p, q) v A.potential S.f) :
    Push (uncurry A.triple) (p, q) v t := by
  have e := h.phase_jet (k := k + 1) r
  have g : Push (fun z => (A.view z.1).grad z.2) (p, q) v t.2 :=
    Push.plane fun i => (e.spatial i).push.asEq (S.grad i)
  exact (e.push.asEq S.value).prod g

lemma Win.varies_quad (h : A.Win region p q) (fine : Fine F region) :
    Varies A.quad p q := by
  rintro ⟨t, b⟩
  obtain ⟨S⟩ := quartic j q t b
  obtain ⟨v, r⟩ := h.one fine S.cd
  exact ⟨v, (h.triple_push S r).prod
    ((((h.phase_jet r).spatial j).spatial j).push.asEq S.bend)⟩

lemma Win.varies_triple (h : A.Win region p q) (fine : Fine F region) :
    Varies A.triple p q := by
  intro t
  obtain ⟨v, d⟩ := h.varies_quad fine (t, 0)
  exact ⟨v, d.post (Push.fst ..)⟩

lemma Win.varies_stack (h : A.Win region p q) (fine : Fine F region) :
    Varies A.stack p q := by
  rintro ⟨a, b, c⟩
  obtain ⟨v, d⟩ := h.varies_quad fine ((a, fun _ => b), c)
  have z := d.post (Push.fst ..)
  exact ⟨v, (z.post (Push.fst ..)).prod
    (((z.post (Push.snd ..)).coord j).prod (d.post (Push.snd ..)))⟩

lemma Win.varies_both {q'} (h : A.Win region p q) (h' : B.Win region p q')
    (fine : Fine F region) (ne : A.edge p q ≠ B.edge p q') :
    Varies (A.both B) p (q, q') := by
  rintro ⟨t, t'⟩
  obtain ⟨S⟩ := quartic j q t 0
  obtain ⟨S'⟩ := quartic i q' t' 0
  obtain ⟨v, d, d'⟩ := h.pair h' fine ne (S.cd.of_le (by decide)) (S'.cd.of_le (by decide))
  have a := Push.fst (p, q, q') ((0, v), 0)
  have b := Push.snd (p, q, q') ((0, v), 0)
  exact ⟨v, ((a.prod (b.post (Push.fst ..))).post (h.triple_push S d)).prod
    ((a.prod (b.post (Push.snd ..))).post (h'.triple_push S' d'))⟩

/-- Test criteria, imposed on each winning mixed frame. -/
structure Pass (A : Frame F s t {j}) (p : ℝ × E) (q : Plane) : Prop where
  triple : A.triple p q = 0 → Inverts A.triple p q
  stack : A.stack p q = 0 → Inverts A.stack p q
  quad : A.quad p q ≠ 0

end Frame

/-! ### Countable choices and almost-everywhere results -/

def Covers (region : Set (ℝ × E)) {J} (S : Set (Frame F s t J)) : Prop :=
  ∀ p ∈ region, ∀ x, (F p).Winner s t x → (F p).Usable s t J x →
    ∃ A ∈ S, ∃ q, A.back p q = x ∧ A.Win region p q

structure Atlas (F : ℝ × E → Lens) (region : Set (ℝ × E)) where
  frames : (s t : Bool) → (J : Set (Fin 2)) → Set (Frame F s t J)
  countable (s t J) : (frames s t J).Countable
  covers (s t J) : Covers region (frames s t J)

lemma Fine.atlas [FiniteDimensional ℝ E] (fine : Fine F region) :
    Nonempty (Atlas F region) := by
  suffices h : ∀ s t J, ∃ S : Set (Frame F s t J), S.Countable ∧ Covers region S by
    choose f c d using h
    exact ⟨⟨f, c, d⟩⟩
  intro s t J
  let W := {z : (ℝ × E) × Plane |
    z.1 ∈ region ∧ (F z.1).Winner s t z.2 ∧ (F z.1).Usable s t J z.2}
  let U (A : Frame F s t J) :=
    {z : (ℝ × E) × Plane | ∃ q, A.back z.1 q = z.2 ∧ A.Good z.1 q}
  have loc : ∀ z ∈ W, ∃ A, U A ∈ 𝓝 z :=
    fun _ hz => Frame.exists_frame fine hz.1 hz.2.1 hz.2.2
  have : Nonempty (Frame F s t J) := ⟨⟨fun _ => id⟩⟩
  choose! A hA using loc
  have lind : IsLindelof W := isLindelof_iff_lindelofSpace.mpr inferInstance
  obtain ⟨S, c, -, sub⟩ := lind.elim_nhds_subcover (fun z => U (A z)) hA
  refine ⟨_, c.image A, fun p m x w u => ?_⟩
  obtain ⟨z, mz, q, e : (A _).back p _ = x, g⟩ := mem_iUnion₂.mp
    (sub (show (p, x) ∈ W from ⟨m, w, u⟩))
  subst x
  exact ⟨_, ⟨z, mz, rfl⟩, q, rfl, g, m, w⟩

/-- Pointwise hypotheses after parametric transversality. At full
frames, the Hessian test is transverse. At mixed frames we have Pass:
triple and stack tests transverse, and quad test never zero. At a pair
of mixed frames, distinct sources: triple tests never both zero. -/
structure Typical (H : Atlas F region) (p : ℝ × E) : Prop where
  fine : Fine F region
  mem : p ∈ region
  full {s t : Bool} : ∀ A ∈ H.frames s t univ, ∀ q, A.Win region p q →
    A.hessian p q = 0 → Inverts A.hessian p q
  mixed {s t : Bool} {j : Fin 2} : ∀ A ∈ H.frames s t {j}, ∀ q, A.Win region p q →
    A.Pass p q
  pair {s t s' t' : Bool} {j i : Fin 2} : ∀ A ∈ H.frames s t {j}, ∀ B ∈ H.frames s' t' {i},
    ∀ q r, A.Win region p q → B.Win region p r →
    A.edge p q ≠ B.edge p r → A.both B p (q, r) ≠ 0

lemma Fine.typical [FiniteDimensional ℝ E] (fine : Fine F region) (H : Atlas F region)
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∀ᵐ e ∂μ, ∀ b, (b, e) ∈ region → Typical H (b, e) := by
  have rank : finrank ℝ Plane = 2 := by
    rw [finrank_fintype_fun_eq_card, Fintype.card_fin]
  have r3 : finrank ℝ (ℝ × Plane) = 3 := by rw [finrank_prod, finrank_self, rank]
  have square : finrank ℝ (ℝ × Plane) = finrank ℝ (ℝ × ℝ × ℝ) := by
    rw [r3, finrank_prod, finrank_prod, finrank_self]
  have four : finrank ℝ (ℝ × Plane) < finrank ℝ ((ℝ × Plane) × ℝ) := by
    rw [finrank_prod (M := ℝ × Plane), finrank_self]; exact Nat.lt_succ_self _
  have six : finrank ℝ (ℝ × Plane × Plane) < finrank ℝ ((ℝ × Plane) × (ℝ × Plane)) := by
    rw [finrank_prod, finrank_prod, finrank_prod, finrank_self, rank, r3]
    decide
  have full : ∀ᵐ e ∂μ, ∀ s t, ∀ A ∈ H.frames s t univ, ∀ b q, A.Win region (b, e) q →
      A.hessian (b, e) q = 0 → Inverts A.hessian (b, e) q := by
    rw [ae_all_iff]
    intro s
    rw [ae_all_iff]
    refine fun t => (ae_ball_iff (H.countable ..)).mpr fun A _ => ?_
    filter_upwards [ae_inverts μ A.hessian square] with _ h b q w
    exact h b q (w.varies_hessian fine)
  have mixed : ∀ᵐ e ∂μ, ∀ s t j, ∀ A ∈ H.frames s t {j}, ∀ b q, A.Win region (b, e) q →
      A.Pass (b, e) q := by
    iterate 3 rw [ae_all_iff]; intro _
    refine (ae_ball_iff (H.countable ..)).mpr fun A _ => ?_
    filter_upwards [ae_inverts μ A.triple rfl, ae_inverts μ A.stack square,
      ae_avoids μ A.quad four] with _ h g n b q w
    exact ⟨h b q (w.varies_triple fine), g b q (w.varies_stack fine), n b q (w.varies_quad fine)⟩
  have pair : ∀ᵐ e ∂μ, ∀ s t s' t' j i,
      ∀ A ∈ H.frames s t {j}, ∀ B ∈ H.frames s' t' {i}, ∀ b q r,
        A.Win region (b, e) q → B.Win region (b, e) r →
        A.edge (b, e) q ≠ B.edge (b, e) r → A.both B (b, e) (q, r) ≠ 0 := by
    iterate 6 rw [ae_all_iff]; intro _
    refine (ae_ball_iff (H.countable ..)).mpr fun A _ =>
      (ae_ball_iff (H.countable ..)).mpr fun B _ => ?_
    filter_upwards [ae_avoids μ (A.both B) six] with _ h b q r w w' ne
    exact h b (q, r) (w.varies_both w' fine ne)
  filter_upwards [full, mixed, pair] with _ f g h b m
  exact ⟨fine, m, fun A a => f _ _ A a b, fun A a => g _ _ _ A a b,
    fun A a B c => h _ _ _ _ _ _ A a B c b⟩

end

/-!
## Generic paths of lenses

Put the genericity argument together:

1. We have the transversality / avoidance tests on winning frames.
2. The tests imply the desired countability of all winner fibers.
   Thus the lens is Single or has a Gap.
3. If Single they drastically tighten the allowed singularities,
   giving exactly what we need to certify transitions.
-/

/-! ### An inequality and the flat case

For a full Legendre frame on a Single lens, all points are winners.
The slope bound gives

    (r − q) · (F(r) − F(q)) ≤ C |F(r) − F(q)|²

for the angle F. Along each coordinate direction i we then get

    (∂ᵢF)ᵢ ≤ C |∂ᵢF|² .

Thus at any flat point the diagonal entries have vanishing derivatives
(in all spatial directions). This will contradict transversality.
-/

variable {f : Plane → Plane} {q : Plane} {C : ℝ}

private def ray (q v : Plane) (t : ℝ) := q + t • v
private def tilt (f : Plane → Plane) (q v : Plane) (t : ℝ) :=
  t⁻¹ • (f (ray q v t) - f q)

private lemma shift_limit (q v) : Tendsto (ray q v) (𝓝[>] 0) (𝓝 q) := shift_right q v

private lemma tilt_eq (v : Plane) {t : ℝ} (ht : 0 < t) :
    f (ray q v t) - f q = t • tilt f q v t :=
  (smul_inv_smul₀ ht.ne' _).symm

private lemma tilt_limit (d : DifferentiableAt ℝ f q) (v) :
    Tendsto (tilt f q v) (𝓝[>] 0) (𝓝 (dd v f q)) :=
  (d.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right

private def SlopeBound (f : Plane → Plane) (C : ℝ) (q r : Plane) : Prop :=
  (r - q) ⬝ᵥ (f r - f q) ≤ C * ‖f r - f q‖ ^ 2

private lemma diagonal (d : DifferentiableAt ℝ f q)
    (h : ∀ᶠ r in 𝓝 q, SlopeBound f C q r) (i : Fin 2) :
    dd (axis i) f q i ≤ C * ‖dd (axis i) f q‖ ^ 2 := by
  have l := tilt_limit d (axis i)
  refine le_of_tendsto_of_tendsto (l.apply_nhds i) ((l.norm.pow 2).const_mul C) ?_
  filter_upwards [(shift_limit q (axis i)).eventually h, self_mem_nhdsWithin]
    with t a (pos : 0 < t)
  have eq : ray q (axis i) t - q = t • axis i := add_sub_cancel_left ..
  have sel (v) : axis i ⬝ᵥ v = v i := by simp [axis]
  rw [SlopeBound, tilt_eq _ pos, eq, smul_dotProduct, sel, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, norm_smul, Real.norm_of_nonneg pos.le] at a
  apply le_of_mul_le_mul_left _ (mul_pos pos pos)
  calc
    _ = _ := mul_assoc ..
    _ ≤ _ := a
    _ = _ := by ring

private lemma at_zero (d : DifferentiableAt ℝ f q) (z : f q = 0)
    {i} (h : ∀ᶠ r in 𝓝 q, f r i ≤ C * ‖f r‖ ^ 2) (v) :
    dd v f q i = 0 := by
  have le (v) : dd v f q i ≤ 0 := by
    have l := tilt_limit d v
    have t : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have r := t.mul ((l.norm.pow 2).const_mul C)
    rw [zero_mul] at r
    refine le_of_tendsto_of_tendsto (l.apply_nhds i) r ?_
    filter_upwards [(shift_limit q v).eventually h, self_mem_nhdsWithin] with t a (pos : 0 < t)
    have e := tilt_eq (q := q) (f := f) v pos
    rw [z, sub_zero] at e
    rw [e, norm_smul, Real.norm_of_nonneg pos.le] at a
    exact le_of_mul_le_mul_left (a.trans (by apply le_of_eq; ring)) pos
  have l := le (-v)
  rw [dd, map_neg, Pi.neg_apply, neg_nonpos] at l
  exact le_antisymm (le v) l

private lemma zero_push (c : ContDiffAt ℝ 2 f q)
    (h : ∀ᶠ p in 𝓝 (q, q), SlopeBound f C p.1 p.2)
    (flat : ∀ v, dd v f q = 0) (i v) :
    Push (pd i (fun z => f z i)) q v 0 := by
  let g := dd (axis i) f
  have ev := c.eventually (by decide)
  have cg : ContDiffAt ℝ 1 g q := cd_dd 1 c _
  have lim : ∀ᶠ z in 𝓝 q, g z i ≤ C * ‖g z‖ ^ 2 := by
    filter_upwards [ev, (tendsto_id.prodMk_nhds tendsto_id).eventually h.eventually_nhds]
      with z cz hh
    exact diagonal (cz.differentiableAt (by decide))
      ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hh) i
  refine (((Push.of_cd cg v).coord i).asEq
    (at_zero (cg.differentiableAt (by decide)) (flat _) lim v)).congr ?_
  filter_upwards [ev] with z cz
  exact ((Push.of_cd cz (axis i)).coord i).eq

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : ℝ × E → Lens} {region : Set (ℝ × E)} {H : Atlas F region}
  {s t : Bool} {p : ℝ × E} {j : Fin 2}

namespace Frame.Good

variable {A : Frame F s t univ}

lemma angle_zero (h : A.Good p q) (flat : (F p).Flat s t (A.back p q)) (v) :
    dd v (A.angle p) q = 0 := by
  refine ((Push.of_cd (cd_right h.cd) v).post (Push.of_cd (cd_right h.wave.X) _)).eq.trans ?_
  rw [flat]; rfl

lemma hessian_zero (h : A.Good p q) (flat : (F p).Flat s t (A.back p q)) :
    A.hessian p q = 0 := by
  have pd0 (i j) : pd i (A.component j p) q = 0 :=
    ((Push.of_cd (cd_right h.angle) (axis i)).coord j).eq.trans (congrFun (h.angle_zero flat _) j)
  exact Prod.ext (pd0 _ _) (Prod.ext (pd0 _ _) (pd0 _ _))

lemma full_slope (h : A.Good p q) : (F p).slope t (A.edge p q) = q := by
  have e := h.center
  rw [Q_univ] at e
  exact e

lemma full_win (h : A.Good p q) (d : (F p).Sound) (g : (F p).Single) :
    (F p).wins ((chart t).symm (A.angle p q)) (A.edge p q) := by
  change (F p).wins ((chart t).symm (chart t ((F p).hit (A.edge p q)))) _
  rw [edge, (chart t).left_inv h.wave.target]
  exact d.all_winners g _

private lemma full_bound (h : A.Good p q) (d : (F p).Sound) (g : (F p).Single) :
    ∃ C, ∀ᶠ z in 𝓝 (q, q), SlopeBound (A.angle p) C z.1 z.2 := by
  obtain ⟨C, b⟩ := d.slope_bound t (A.angle p q)
  use C
  have c := (cd_right h.angle).continuousAt
  filter_upwards [(c.tendsto.prodMap_nhds c.tendsto).eventually b,
    continuousAt_fst.tendsto.eventually h.slice, continuousAt_snd.tendsto.eventually h.slice]
    with z m a u
  have e := m _ _ (a.full_win d g) (u.full_win d g)
  rw [a.full_slope, u.full_slope] at e
  exact e

lemma not_single (h : A.Good p q) (flat : (F p).Flat s t (A.back p q))
    (d : (F p).Sound) (trans : Inverts A.hessian p q) :
    ¬ (F p).Single := by
  intro g
  obtain ⟨_, b⟩ := h.full_bound d g
  have c : ContDiffAt ℝ 2 (A.angle p) q :=
    (cd_right h.angle).of_le (by decide)
  have diag (i v) : Push (pd i (A.component i p)) q v 0 :=
    zero_push c b (h.angle_zero flat) i v
  have c1 : ContDiffAt ℝ 2 (A.component 1 p) q := contDiffAt_pi.mp c 1
  have other : Push (pd 0 (A.component 1 p)) q (axis 1) 0 :=
    ⟨cd_pd 1 c1 0, (dd_comm c1 _ _).trans (diag 1 (axis 0)).eq⟩
  exact axis_ne_zero 1 (trans.kernel ((diag 0 _).prod ((diag 1 _).prod other)))

lemma discrete (h : A.Good p q) (flat : (F p).Flat s t (A.back p q))
    (trans : Inverts A.hessian p q) :
    ∀ᶠ x in 𝓝 (A.back p q), (F p).Flat s t x → A.back p q = x := by
  have lim := (cd_right (h.wave.Q univ)).continuousAt.tendsto
  rw [h.center] at lim
  filter_upwards [lim.eventually h.slice, lim.eventually trans.discrete,
    (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually h.left] with x g u l fx
  change A.back p ((F p).Q s t univ x) = x at l
  rw [u ((h.hessian_zero flat).trans (g.hessian_zero (by rwa [l])).symm), l]

end Frame.Good

/-! ### Mixed frames -/

namespace Frame

variable {A : Frame F s t {j}}

/-- Accumulation in a winning fiber would force a stack test zero
with noninjective derivative (vertical derivative zero). -/
lemma Pass.isolated (test : A.Pass p q) (h : A.Good p q) :
    (F p).Isolated (A.edge p q) := by
  refine View.isolated (v := A.view p) (q := q) h.heres ?_
  intro acc
  let v := A.view p
  obtain ⟨a, b, c, acc'⟩ := acc.third h.here.shape
  change v.phase q = 0 at a
  change pd j v.phase q = 0 at b
  change v.bend q = 0 at c
  have cs : ContDiffAt ℝ 5 v.shape q :=
    contDiffAt_pi.mp (cd_right h.angle) j
  have cp := cd_pd 4 cs j
  have cb := cd_pd 3 cp j
  have cc : ContDiffAt ℝ 1 v.bend q := cd_pd 1 cb j
  have e : pd j v.bend q = 0 := (acc'.rolle cc).1
  have push : Push (A.stack p) q (axis j) 0 :=
    ((Push.of_cd cp _).asEq b).prod
      (((Push.of_cd cb _).asEq c).prod ((Push.of_cd cc _).asEq e))
  exact axis_ne_zero j ((test.stack (Prod.ext a (Prod.ext b c))).kernel push)

def path (F : ℝ × E → Lens) (p : ℝ × E) (b : ℝ) := F (b, p.2)

def views (A : Frame F s t {j}) (p : ℝ × E) (b : ℝ) :
    View (path F p b) s t j := A.view (b, p.2)

lemma Pass.certificate (test : A.Pass p q) (h : A.Good p q)
    (d : (F p).Sound) (g : (F p).Single) (z : A.triple p q = 0)
    (rest : ∀ y, y ≠ A.edge p q → (F p).Regular ((F p).hit y) y) :
    Certificate (A.views p) p.1 q := by
  let i (z : ℝ × Plane) := ((z.1, p.2), z.2)
  have c : ContDiff ℝ 3 i := (contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd
  have lim (r) : Tendsto i (𝓝 (p.1, r)) (𝓝 (p, r)) :=
    c.continuous.tendsto _
  have zero := congrArg Prod.fst z
  have le : (3 : ℕ∞ω) ≤ 5 := by decide
  have x := (h.wave.X.of_le le).comp (f := i) (p.1, A.back p q) c.contDiffAt
  have pitch := (h.wave.P.of_le le).comp (f := i) (p.1, A.back p q) c.contDiffAt
  exact ⟨d, g, zero, rest, fun e => test.quad (Prod.ext z e),
    ((lim q).eventually h.eventually).mono (fun _ a => a.here), x, pitch,
    (lim _).eventually h.left, (test.triple z).cd, (test.triple z).inv⟩

end Frame

/-! ### Consequences at a typical lens -/

namespace Typical

variable (h : Typical H p) {x : Plane} {y z : Sky}
include h

lemma sound : (F p).Sound := h.fine.sound p h.mem

lemma at_flat (win : (F p).Winner s t x) (flat : (F p).Flat s t x) :
    ¬ (F p).Single ∧ (∀ᶠ r in 𝓝 x, (F p).Flat s t r → x = r) := by
  obtain ⟨A, m, q, rfl, w⟩ := H.covers _ _ _ p h.mem x win (h.fine.full h.mem win flat)
  have trans := h.full A m q w (w.hessian_zero flat)
  exact ⟨w.not_single flat h.sound trans, w.discrete flat trans⟩

lemma get_frame (hs : z ∈ (chart s).source) (ht : y ∈ (chart t).source)
    (win : (F p).wins y z) (sing : ¬ (F p).Regular y z)
    (nf : ¬ (F p).Flat s t (chart s z)) :
    ∃ j, ∃ A ∈ H.frames s t {j}, ∃ q, A.edge p q = z ∧ A.Win region p q := by
  have w := winner_chart win hs ht
  obtain ⟨j, u⟩ := h.fine.mixed h.mem w (fun a => sing ⟨s, t, hs, ht, a⟩) nf
  obtain ⟨A, m, q, e, v⟩ := H.covers _ _ _ p h.mem _ w u
  exact ⟨j, A, m, q, by rw [Frame.edge, e, (chart s).left_inv hs], v⟩

lemma flat_nonisolated (hs : z ∈ (chart s).source) (ht : y ∈ (chart t).source)
    (win : (F p).wins y z) (n : ¬ (F p).Isolated z) :
    (F p).Flat s t (chart s z) := by
  obtain rfl := (h.sound.hit y z win).symm
  by_contra nf
  obtain ⟨_, A, m, q, rfl, w⟩ := h.get_frame hs ht win (fun r => n (r.isolated h.sound win)) nf
  exact n ((h.mixed A m q w).isolated w.toGood)

lemma countable (y : Sky) : (Set.ofPred ((F p).wins y)).Countable := by
  have ct : {z | (F p).wins y z ∧ ¬ (F p).Isolated z}.Countable := by
    apply countable_sky
    rintro z ⟨win, n⟩
    obtain ⟨s, hs⟩ := choose_chart z
    obtain ⟨t, ht⟩ := choose_chart y
    have loc := (h.at_flat (winner_chart win hs ht) (h.flat_nonisolated hs ht win n)).2
    filter_upwards [((chart s).continuousAt hs).tendsto.eventually loc,
      (chart s).open_source.eventually_mem hs] with v g hv
    rintro ⟨w, n⟩
    exact (chart s).injOn hs hv (g (h.flat_nonisolated hv ht w n))
  refine ((h.sound.countable_isolated y).union ct).mono fun z w => ?_
  rcases em ((F p).Isolated z) with yes | no
  exact Or.inl ⟨w, yes⟩
  exact Or.inr ⟨w, no⟩

lemma single_or_gap : (F p).Single ∨ (F p).Gap :=
  h.sound.single_or_gap h.countable

lemma event (g : (F p).Single) (sing : ¬ (F p).Regular ((F p).hit z) z) :
    ∃ s t j, ∃ A ∈ H.frames s t {j}, ∃ q,
      A.edge p q = z ∧ A.Win region p q ∧ A.triple p q = 0 := by
  obtain ⟨s, hs⟩ := choose_chart z
  obtain ⟨t, ht⟩ := choose_chart ((F p).hit z)
  have win := h.sound.all_winners g z
  obtain ⟨j, A, m, q, rfl, w⟩ := h.get_frame hs ht win sing
    (fun flat => (h.at_flat (winner_chart win hs ht) flat).1 g)
  exact ⟨s, t, j, A, m, q, rfl, w, View.triple_zero w.heres h.sound g sing⟩

lemma certificate (mid : (F p).Middle) :
    ∃ s t j, ∃ v : (b : ℝ) → View (Frame.path F p b) s t j, ∃ q, Certificate v p.1 q := by
  have g := h.single_or_gap.resolve_right mid.2
  obtain ⟨z, sing⟩ := mid.singular h.sound g
  obtain ⟨_, _, _, A, m, q, rfl, w, a⟩ := h.event g sing
  have rest (y) (ne : y ≠ A.edge p q) : (F p).Regular ((F p).hit y) y := by
    by_contra bad
    obtain ⟨_, _, _, B, n, r, rfl, v, b⟩ := h.event g bad
    exact h.pair A m B n q r w v ne.symm (Prod.ext a b)
  exact ⟨_, _, _, _, _, (h.mixed A m q w).certificate w.toGood h.sound g a rest⟩

end Typical

open MeasureTheory

lemma Fine.generic [FiniteDimensional ℝ E] (fine : Fine F region) :
    Dense {e | GoodPath (fun b => F (b, e)) {b | (b, e) ∈ region}} := by
  classical
  borelize E
  obtain ⟨H⟩ := fine.atlas
  refine Measure.dense_of_ae (μ := Measure.addHaar) ?_
  filter_upwards [fine.typical H Measure.addHaar] with e ok
  refine goodPath_of_certificate (fun b m => (ok b m).sound)
    (fun b m => ?_) (fun b m => (ok b m).certificate)
  exact (fine.near (b, e) m).reindex (tendsto_id.prodMk_nhds tendsto_const_nhds)

/-! ## Assembly provider -/

public theorem provider : API where
  clear := Near.clear
  gap := Near.gap
  disjoint := Gap.not_single
  all_winners := Sound.all_winners
  regular := Near.regular
  singular := Near.singular
  forward := Sound.forward
  threshold := Crossing.threshold
  generic := Fine.generic

end Optics.Lens
end

namespace Assembly.Main
public section
attribute [scoped instance] BlackHoleFormation.Optics.Lens.provider

end
end Assembly.Main
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
