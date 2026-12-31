module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Window.Scene.RadSpec
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Rad.Focus -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Rad.Cutoffs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi

-- internal

/-!
# Radiative solver in an optical window

Principal radiative evolution for both thick propagation and the Born
solver. This includes the dispersion and confinement arguments: control
of the energy, smallness on thin regions at the dispersive scales, and
power-frequency confinement up to possible steering in the fan (only
at higher scales).

We solve with both data and bulk forcing. This facilitates including all
lower order terms in a Born-type expansion even in the thick regime.

After the construction and first estimates in Rad.Evolution,
Rad.Focus, and Rad.Cutoffs, the remaining steps are:

* Spatial localization of solution and packets.
* A transverse strip estimate via a commutator with the generator.
* A narrower-strip estimate without velocity weight, via a commutator
  with the velocity.
* Steering: momentum of radiative packets not near incoming momentum.
* Dispersion through the waist.
* Transfer to `Scene.Evolved`.

The public declarations are at the end.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth

set_option autoImplicit false

-- begin internal

section
namespace Rad
open scoped Price

open Scale Torus Q Window

/-! ## Spatial localization -/

namespace Stage

variable {s : Stage} {z w : Q s.K} {pos : (ℋ (X 3)) → Prop}

namespace Iris

lemma wave (hz : s.Iris z) (v : s.Wave) (hd : z*v.d = 0) (hf : z*v.f = 0) : z*v.u = 0 := by
  have ha : s.Admissible (z*v.u) 0 (cm (mx z) s.gen v.u) := by
    refine admissible_free v.shutter (hz.low.work v.work) (v.short.mul z) ?_ ?_
    · have h := congrArg (tr s.start) hd
      rw [map_mul, ← v.trace, tr_tr, map_zero] at h
      rwa [map_mul]
    · rw [dv_mul, hz.static, v.evolve, cm_apply, mx_apply, mx_apply,
        mul_add z, mul_left_comm z v.shutter.ζ, hf]
      ring
  by_contra hn
  obtain ⟨p, hp⟩ := lm_exists hn
  have := ha.witness hp .zero (hz.comm v.work hp.l)
  price [s.sc]

lemma factor (hz : s.Iris z) (F : s.Focus) (i : Fin 4) (hw : z*w = 0) :
    z * F.factor i w = 0 := by
  obtain ⟨g, hg, dg⟩ := hz.rate i
  have he := F.factor_mul i z w
  rw [hw, map_zero, dg, mul_assoc, eq_comm, sub_eq_zero] at he
  by_contra hn
  obtain ⟨p, hp⟩ := lm_exists hn
  have h := (F.factor_cost i (hg.mulL hp.l)).smul F.α_bd
  rw [← he] at h
  price [hp.le h, F.upper, s.sc]

end Iris

lemma Wave.located (v : s.Wave) (hp : PosStable s.K s.δ pos)
    (hd : s.Located pos v.d) (hf : s.Located pos v.f) : s.Located pos v.u := by
  rw [located_iff hp] at hd hf ⊢
  exact fun x hx => (s.iris_ok x).wave v (hd x hx) (hf x hx)

lemma Focus.located (F : s.Focus) (hp : PosStable s.K s.δ pos)
    (l : List F.Dir) (hz : s.Located pos z) : s.Located pos (F.wt l z) := by
  induction l generalizing z with
  | nil => rw [wt]; exact hz
  | cons i l ih =>
    rw [wt, Module.End.mul_apply]
    apply ih
    rw [located_iff hp] at hz ⊢
    exact fun x hx => (s.iris_ok x).factor F i (hz x hx)

end Stage

/-! ## Positive commutator

Goal `High.commutator`: for a transverse strip cutoff B with approximate
primitive F of its square, velocity vector field E in the same direction,

`[residual, F] * (dx 0) ≈ B * E * B.`

The right factor `dx 0` clears the denominator in the symbol; the exact
algebra calculation is in `Side.identity`, taking care with ordering
(Jordan form). Then for approximate solutions z we can sandwich the
commutator between Ez and `dx 0 z`, pay only a small residual cost on
each one, and deduce small L² cost on `B * E z` (`High.strip`). -/

namespace Q
variable {K : Scale}

/-- Anticommutator divided by two. -/
def jordan (S T : Op K) := half K • (S*T + T*S)

lemma jordan_left (S T V : Op K) : jordan (S-T) V = jordan S V - jordan T V := by
  unfold jordan
  rw [sub_mul, mul_sub, sub_add_sub_comm, smul_sub]

lemma jordan_right (S T V : Op K) : jordan S (T-V) = jordan S T - jordan S V := by
  unfold jordan
  rw [mul_sub, sub_mul, sub_add_sub_comm, smul_sub]

lemma half_double (S : Op K) : half K • (S+S) = S := by
  rw [smul_add, ← add_smul]
  have h : half K + half K = 1 := add_halves _
  rw [h, one_smul]

lemma jordan_commute (S T : Op K) (h : T*S = S*T) : jordan S T = S*T := by
  rw [jordan, h, half_double]

lemma jordan_sq (S T : Op K) (h : cm S (cm T S) = 0) : jordan (S*S) T = S*(T*S) := by
  rw [cm_def, cm_def, mul_sub, sub_mul, ← mul_assoc S S T,
    mul_assoc T S S, mul_assoc S T S] at h
  have e : S*S*T + T*(S*S) = S*(T*S) + S*(T*S) := by
    symm; rw [← sub_eq_zero, ← h]
    abel
  rw [jordan, e, half_double]

end Q

namespace Stage

variable (s : Stage)

/-- A normalized transverse velocity vector field, with proxy
coefficients (so it has a good phase derivative). -/
def E (i : Fin 2) : Op s.K := mx (s.C i) * s.dx 0 - s.cross (s.G i)

def metric (i j : Fin 2) := s.b * s.γ i j

def physical (i : Fin 2) : Op s.K := mx (s.e i) * s.dx 0 - s.cross (s.metric i)

lemma E_adj (i : Fin 2) : s.Adj s.slack true (s.E i) :=
  Adj.sub (((s.C_ok i).adj.mul (s.dx_adj 0)).mono (zero_add _).le)
    (s.cross_adj (fun j => (s.G_ok i j).adj))

lemma E_good (i : Fin 2) : s.Good s.slack (s.E i) := (s.E_adj i).toBound

lemma physical_error (i : Fin 2) :
    s.Good (-0.95*s.h + s.slack) (s.physical i - s.E i) := by
  have ha := Bound.mx (((s.e_soft i).low).sub (s.C_ok i).low) (s.C_error i)
  have hb : s.Good (-0.95*s.h + s.slack) (s.cross (fun j => s.metric i j - s.G i j)) :=
    s.cross_good
      (fun j => (s.b_ok.low.mul (s.γ_ok i j).low).sub (s.G_ok i j).low)
      (s.G_error i)
  simp only [cross, map_sub, sub_mul, Finset.sum_sub_distrib] at hb
  rw [map_sub] at ha
  have hst := ha.mul (s.dx_good 0)
  rw [sub_mul] at hst
  rw [physical, E, sub_sub_sub_comm]
  exact hst.sub hb

lemma Bound.jordan {s : Stage} {a b : ℝ} {S T : Op s.K} (h : s.Good a S) (g : s.Good b T) :
    s.Good (a+b) (jordan S T) :=
  (((h.mul g).add ((g.mul h).mono (by price))).smul half_bd).mono (zero_add _).le

/-! ### Exact commutators with transverse functions -/

/-- Symbolic momentum differentiation: a derivation sending each
normalized derivative to multiplication by the derivative of the
weight. -/
def hit (f : Q s.K) : Op s.K →ₗ[s.K.A ℂ] Op s.K :=
  -(s.M • cm (mx f))

lemma hit_eq (f : Q s.K) (T : Op s.K) : s.hit f T = -(s.M • cm (mx f) T) := rfl

lemma hit_mul (f : Q s.K) (S T : Op s.K) : s.hit f (S*T) = s.hit f S * T + S * s.hit f T := by
  rw [hit_eq, hit_eq, hit_eq, cm_mul, smul_add, neg_add, neg_mul _ T, mul_neg S,
    smul_mul_assoc s.M _ T, mul_smul_comm s.M S]

lemma hit_coeff (f g : Q s.K) (S : Op s.K) : s.hit f (mx g * S) = mx g * s.hit f S := by
  rw [hit_mul, hit_eq, cm_mx, smul_zero, neg_zero, zero_mul, zero_add]

lemma hit_dx (f : Q s.K) (j : Fin 3) : s.hit f (s.dx j) = mx (dv j.succ f) := by
  rw [hit_eq, cm_mx_dx, smul_neg, neg_neg, ← map_smul, dx, M_D]

def Side (i : Fin 2) (f : Q s.K) : Prop :=
  ∀ j : Fin 4, j ≠ i.succ.succ → dv j f = 0

abbrev Y (i : Fin 2) : Op s.K := dv i.succ.succ

namespace Side
variable {s} {i : Fin 2} {f : Q s.K} (h : s.Side i f)
include h

lemma der : s.Side i (s.Y i f) := by
  intro j hj
  rw [Y, dv_comm, h j hj, map_zero]

lemma phase : dv 0 f = 0 := h 0 (Ne.symm (Fin.succ_ne_zero _))

lemma long : dv (0:Fin 3).succ f = 0 :=
  h _ (fun he => i.succ_ne_zero (Fin.succ_injective _ he.symm))

lemma dx0 : s.hit f (s.dx 0) = 0 := by rw [hit_dx, h.long, map_zero]

lemma dx_off (j : Fin 2) (hj : j ≠ i) : s.hit f (s.dx j.succ) = 0 := by
  rw [hit_dx, h _ (by simpa), map_zero]

lemma cross (g : Fin 2 → Q s.K) : s.hit f (s.cross g) = mx (s.Y i f * g i) := by
  rw [Stage.cross, map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [hit_coeff, hit_dx, mul_comm (s.Y i f), map_mul]
  · intro j _ hj; rw [hit_coeff, h.dx_off j hj, mul_zero]

lemma velocity : s.M • cm (mx f) (s.E i) = mx (s.Y i f * s.G i i) := by
  rw [← neg_neg (s.M • _), ← hit_eq, E, map_sub, h.cross, hit_coeff, h.dx0,
    mul_zero, zero_sub, neg_neg]

lemma T : s.hit f s.T = mx (s.Y i f * s.β i) := by
  rw [Stage.T, map_add, h.cross, h.dx0, zero_add]

lemma form : s.hit f s.form = jordan (mx (s.Y i f)) (s.cross (s.metric i)) := by
  rw [s.form_sum, map_smul, jordan]
  simp only [map_sum, hit_coeff]
  simp only [hit_mul, mul_add, Finset.sum_add_distrib]
  congr 1
  congr 1
  · rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · rw [Stage.cross, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [hit_dx, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
      rw [mul_comm (s.Y i f)]
      rfl
    · intro j _ hj
      simp only [h.dx_off j hj, zero_mul, mul_zero, Finset.sum_const_zero]
  · rw [Stage.cross, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · rw [hit_dx, mul_assoc, s.γ_symm]
      rfl
    · intro k _ hk
      rw [h.dx_off k hk, mul_zero, mul_zero]

lemma drift :
    jordan (mx (s.Y i f)) (mx (s.e i) * s.dx 0) =
      mx (s.Y i f * s.e i) * s.dx 0 := by
  have h0 : cm (mx (s.Y i f)) (mx (s.e i) * s.dx 0) = 0 := by
    rw [cm_mul, cm_mx, cm_mx_dx, dx, D_apply, h.der.long,
      smul_zero, map_zero, neg_zero, zero_mul, mul_zero, add_zero]
  rw [cm_def, sub_eq_zero] at h0
  rw [jordan_commute _ _ h0.symm, ← mul_assoc, ← map_mul]

/-- Exact identity up to two remaining terms, whose difference has a
good error estimate (`High.quad_error`). -/
lemma identity :
    cm s.residual (mx f) * s.dx 0 - jordan (mx (s.Y i f)) (s.physical i) =
      s.hit f s.form - s.hit f s.quad * s.dx 0 := by
  have hz : cm (mx f) (dv 0) = 0 := cm_zero _ _ fun z => by
    rw [mx_apply, mx_apply, dv_mul, h.phase, zero_mul, zero_add]
  rw [cm_swap, residual, map_sub, hz, zero_sub, neg_neg, gen, map_smul]
  rw [← neg_neg (s.M • _), ← hit_eq, par, map_sub, map_sub, h.cross,
    vert, hit_coeff, h.dx0, mul_zero, sub_zero, neg_sub, sub_mul]
  rw [physical, jordan_right, h.drift, h.form]
  abel

end Side

/-! ### Positive commutator up to errors -/

def High : Prop := 0.997*s.h ≤ s.m

@[price_unfold] abbrev stripWidth := 0.8*s.h

abbrev B (i : Fin 2) := s.rib i s.stripWidth
abbrev F (i : Fin 2) := s.ramp i s.stripWidth 0

variable {s}

lemma Path.ramp_side {a b : ℝ} (h : s.Path a b) (i : Fin 2) :
    s.Side i (s.ramp i a b) :=
  h.ramp_off i

lemma Path.rib_side {a b : ℝ} (h : s.Path a b) (i : Fin 2) : s.Side i (s.rib i a) :=
  h.inner.bump_recipe.off _ _

lemma Bound.route {a : ℝ} {S T V : Op s.K}
    (h : s.Good a (S-T)) (g : s.Good a (T-V)) : s.Good a (S-V) := by
  simpa only [sub_add_sub_cancel] using h.add g

lemma Bound.hit {a b : ℝ} {S : Op s.K} {f : Q s.K}
    (h : s.Good a S) (g : s.Good b (Q.mx f)) :
    s.Good (s.m + (a+b)) (s.hit f S) := by
  rw [hit_eq, cm_def]
  exact ((((g.mul h).mono (by price)).sub (h.mul g)).smul s.M_bd).neg

namespace High

variable (h : s.High)
include h

lemma lower : 0.997*s.h ≤ s.m := h

lemma outerPath : s.Path s.stripWidth 0 :=
  ⟨le_rfl, by price [s.sc], by price [s.sc, h.lower]⟩

variable (i : Fin 2)

lemma F_good : s.Good (-s.stripWidth) (mx (s.F i)) :=
  .mx (h.outerPath.ramp_low _) (h.outerPath.ramp_size _)

lemma YF_good : s.Good 0 (mx (s.Y i (s.F i))) :=
  .mx ((h.outerPath.ramp_low _).dv_low _) (h.outerPath.ramp_der _)

lemma hit_quad : s.Good (3*s.slack) (s.hit (s.F i) s.quad) := by
  have hc := (h.outerPath.ramp_soft i).regular.cm_good s.quad_adj.toRegular
  rw [hit_eq]
  exact (hc.smul s.M_bd).neg.mono (by price)

lemma quad_error :
    s.Good (-0.79*s.h) (s.hit (s.F i) s.form - s.hit (s.F i) s.quad * s.dx 0) := by
  apply Bound.route (T := s.hit (s.F i) (s.quad * s.T))
  · rw [← map_sub]
    have hg := s.quad_T.neg
    rw [neg_sub] at hg
    exact (hg.hit (h.F_good i)).mono (by price [s.sc])
  rw [hit_mul, (h.outerPath.ramp_side i).T, T, mul_add, add_assoc, add_sub_cancel_left]
  apply Bound.add
  · exact ((h.hit_quad i).mul s.drift_small).mono (by price [s.sc])
  · rw [map_mul]
    exact (s.quad_adj.toBound.mul ((h.YF_good i).mul
      (.mx (s.β_ok i).low (s.β_small i)))).mono (by price [s.sc])

lemma cm_B :
    cm (s.E i) (mx (s.B i)) = -(s.M⁻¹ • mx (s.Y i (s.B i) * s.G i i)) := by
  rw [cm_swap, ← (h.outerPath.rib_side i).velocity, inv_smul_smul₀ s.M_ne]

lemma cm_B_good : s.Good (s.stripWidth-s.m) (cm (s.E i) (mx (s.B i))) := by
  have hb := Bound.mx ((h.outerPath.rib_low i).dv_low _) (h.outerPath.rib_der i)
  rw [h.cm_B, map_mul]
  exact ((hb.mul (s.G_ok i i).adj.toBound).smul s.Mi_bd).neg.mono (by price)

lemma commutator :
    s.Good (-0.79*s.h)
      (cm s.residual (mx (s.F i)) * s.dx 0 - mx (s.B i) * (s.E i * mx (s.B i))) := by
  apply Bound.route (T := jordan (mx (s.Y i (s.F i))) (s.physical i))
  · rw [(h.outerPath.ramp_side i).identity]
    exact h.quad_error i
  apply Bound.route (T := jordan (mx (s.Y i (s.F i))) (s.E i))
  · rw [← jordan_right]
    exact ((h.YF_good i).jordan (s.physical_error i)).mono (by price [s.sc])
  have hb := h.outerPath.rib_low i
  rw [← jordan_sq, ← jordan_left, ← map_mul, ← map_sub]
  · exact ((Bound.mx (((h.outerPath.ramp_low i).dv_low _).sub (hb.mul hb))
      (h.outerPath.error i)).jordan (s.E_good i)).mono (by price [s.sc])
  · rw [h.cm_B, map_neg, map_smul, cm_mx, smul_zero, neg_zero]

end High

/-! ### Propagation and the velocity estimate -/

/-- Approximate solution, loosely enough to accommodate the frequency
packets too. -/
structure Ray (s : Stage) (p : ℝ) (z : Q s.K) : Prop where
  work : s.Work z
  cost : L p z
  residual : L (p + 0.002*s.h) (s.residual z)

namespace Ray

variable {p : ℝ} {z w : Q s.K}

lemma sub (hz : s.Ray p z) (hw : s.Ray p w) : s.Ray p (z-w) :=
  ⟨hz.work.sub hw.work, hz.cost.sub hw.cost, by rw [map_sub]; exact hz.residual.sub hw.residual⟩

lemma add (hz : s.Ray p z) (hw : s.Ray p w) : s.Ray p (z+w) :=
  ⟨hz.work.add hw.work, hz.cost.add hw.cost, by rw [map_add]; exact hz.residual.add hw.residual⟩

lemma propagate (hz : s.Ray p z) {S : Op s.K} {a : ℝ} (h : s.Regular a S)
    (ht : s.Good (a + 0.002*s.h) (cm (dv 0) S)) :
    s.Ray (p+a) (S z) := by
  have hc : s.Good (a + 0.002*s.h) (cm s.residual S) := by
    rw [cm_swap, Stage.residual, map_sub, neg_sub, cm_swap S (dv 0), sub_neg_eq_add]
    exact ((h.cm_good s.gen_regular).mono (by price [s.sc])).add ht
  refine ⟨h.toBound.work hz.work, h.cost hz.work hz.cost, ?_⟩
  rw [← sub_add_cancel (s.residual (S z)) (S (s.residual z)), ← cm_apply]
  exact ((hc.cost hz.work hz.cost).mono (by price)).add
    ((h.cost (s.residual_keeps.work hz.work) hz.residual).mono (by price))

lemma dx (hz : s.Ray p z) (i : Fin 3) : s.Ray (p+s.slack) (s.dx i z) :=
  hz.propagate (s.dx_regular i) (by rw [cm_zero _ _ (s.dv_D _ _)]; exact .zero)

lemma mul (hz : s.Ray p z) (h : s.Soft 0 w) (ht : U (0.001*s.h) (dv 0 w)) :
    s.Ray p (w*z) := by
  rw [← mx_apply, ← add_zero p]
  apply hz.propagate h.regular
  have e : cm (dv 0) (mx w) = mx (dv 0 w) := by
    apply LinearMap.ext
    intro x
    rw [cm_apply, mx_apply, mx_apply, mx_apply, dv_mul, add_sub_cancel_right]
  rw [e]
  exact (Bound.mx (h.low.dv_low _) ht).mono (by price [s.sc])

lemma velocity (hz : s.Ray p z) (i : Fin 2) : s.Ray (p+s.slack) (s.E i z) := by
  rw [E, LinearMap.sub_apply, Module.End.mul_apply, mx_apply, cross_apply, Fin.sum_univ_two]
  exact ((hz.dx _).mul (s.C_ok i).soft (s.C_time i)).sub <|
    ((hz.dx _).mul (s.G_ok i _).soft (s.G_time i _)).add
    ((hz.dx _).mul (s.G_ok i _).soft (s.G_time i _))

end Ray

variable {p q : ℝ} {z w : Q s.K}

lemma Ray.test (hz : s.Ray p z) (hw : s.Work w) (hl : L q w) :
    A.Bd (p+q+0.002*s.h) (pairQ .full z (s.residual w)) := by
  have hg := s.gen_skew .full hz.work hw hz.cost hl
  have hr : pairQ .full z (s.residual w) =
      -(pairQ .full (s.gen z) w + pairQ .full z (s.gen w)) - pairQ .full (s.residual z) w := by
    rw [residual_apply, residual_apply, pairQ_sub_right, pairQ_sub_left]
    have e := pairQ_full_dv z w 0
    rw [add_comm] at e
    rw [eq_neg_of_add_eq_zero_left e]
    abel
  rw [hr]
  exact (hg.neg.mono (by price [s.sc])).sub ((hz.residual.pairQ .full hl).mono (by price))

lemma Ray.test_comm (hz : s.Ray p z) (hw : s.Ray q w) {S : Op s.K} {a : ℝ} (h : s.Good a S) :
    A.Bd (p + (q+a) + 0.002*s.h) (pairQ .full z (cm s.residual S w)) := by
  rw [cm_apply, pairQ_sub_right]
  exact (hz.test (h.work hw.work) (h.cost hw.work hw.cost)).sub
    ((hz.cost.pairQ .full (h.cost (s.residual_keeps.work hw.work) hw.residual)).mono (by price))

@[price_unfold] abbrev gain (s : Stage) := max (-0.39*s.h) (s.stripWidth-s.m)

lemma cost_error {K : Scale} {a : ℝ} {c d : K.A ℂ} (h : A.Bd a c) (e : A.Bd a (c-d)) :
    A.Bd a d := by simpa only [sub_sub_self] using h.sub e

namespace High

variable (h : s.High)
include h

lemma pair_velocity (hz : s.Ray p z) (i : Fin 2) :
    A.Bd (2*p - 0.78*s.h)
      (pairQ .full (s.B i * s.E i z) (s.E i (s.B i * z))) := by
  have hv := hz.velocity i
  have htest := hv.test_comm (hz.dx 0) (h.F_good i)
  have he := hv.cost.pairQ .full ((h.commutator i).cost hz.work hz.cost)
  rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply,
    mx_apply, mx_apply, pairQ_sub_right, pairQ_mul, h.outerPath.rib_real] at he
  exact cost_error (htest.mono (by price [s.sc])) (he.mono (by price [s.sc]))

theorem strip (hz : s.Ray p z) (i : Fin 2) : L (p+s.gain) (s.B i * s.E i z) := by
  apply L.absorb
  intro t ht hm
  have he := hm.l.pairQ .full ((h.cm_B_good i).cost hz.work hz.cost)
  rw [cm_apply, mx_apply, mx_apply, pairQ_sub_right] at he
  have hs := h.pair_velocity hz i
  have hlt : 2*p - 0.78*s.h ≤ t + (p+s.gain) := by price
  have hb := cost_error (hs.mono hlt) (he.mono (by price))
  have hh := hm.mass.lo.le hb
  price

/-! ### A narrower estimate without velocity weight

Use a positive commutator again, this time with velocity as the operator
commuted against the weight. -/

variable {a : ℝ}

lemma inner_pair (ha : s.Path a s.stripWidth) (i : Fin 2) (hz : s.Ray p z) (hw : s.Ray q w) :
    A.Bd (p+q+s.gain-a)
      (pairQ .full z (cm (mx (s.ramp i a s.stripWidth)) (s.E i) w)) := by
  let g := s.ramp i a s.stripWidth
  have hg : U (-a) g := ha.ramp_size i
  have hgE {r : ℝ} {u : Q s.K} (hu : s.Ray r u) : L (-a + (r+s.gain)) (g * s.E i u) := by
    have := hg.mulL (h.strip hu i)
    rwa [← mul_assoc, mul_comm g (s.B i), ha.nested] at this
  rw [cm_apply, pairQ_sub_right, mx_apply, mx_apply]
  apply ((hz.cost.pairQ .full (hgE hw)).mono (by price)).sub
  have he := (s.E_adj i).flip.skew .full hz.work ((ha.ramp_low i).work hw.work)
    hz.cost (hg.mulL hw.cost)
  rw [pairQ_mul, ha.ramp_real] at he
  have hs : p + (-a+q) + s.slack - s.m ≤ p+q+s.gain-a := by price [s.sc]
  have := (he.mono hs).sub (((hgE hz).pairQ .full hw.cost).mono (by price))
  rwa [add_sub_cancel_left] at this

lemma inner_mass (ha : s.Path a s.stripWidth) (i : Fin 2) (hz : s.Ray p z) :
    L (p + (s.gain-a+s.m)/2) (s.rib i a * (s.G i i * z)) := by
  let g := s.ramp i a s.stripWidth
  let u := s.G i i * z
  have hu : s.Ray p u := hz.mul (s.G_ok i i).soft (s.G_time i i)
  have hs : A.Bd (s.m + (p+p+s.gain-a)) (pairQ .full u (s.Y i g * u)) := by
    rw [show s.Y i g * u = mx (s.Y i g * s.G i i) z from (mul_assoc _ _ _).symm,
        ← (ha.ramp_side i).velocity, LinearMap.smul_apply, pairQ_smul_right, conj_M]
    exact s.M_bd.mul (h.inner_pair ha i hu hz)
  have he := hu.cost.pairQ .full ((ha.error i).mulL hu.cost)
  rw [sub_mul, pairQ_sub_right] at he
  have hb := cost_error hs (he.mono (by price))
  rw [mul_assoc, pairQ_mul, ha.rib_real] at hb
  exact L.of_mass (hb.mono (by price))

theorem inner (ha : s.Path a s.stripWidth) (i : Fin 2) (hz : s.Ray p z) :
    L (p + (s.gain-a+s.m)/2) (s.rib i a * z) := by
  have lo (x : ℋ (X 4)) : A.Lo 0 (eval x (s.G i i)) := by
    have hg := (s.G_ok i i).rep
    rw [hg.eval, asc_lo (hg.val x)]
    change s.K.Lo 0 (Complex.ofReal (s.V.g i i x))
    exact (s.proxy.diag x i).mono_left (by evt []; simp)
  have hm := h.inner_mass ha i hz
  rw [mul_left_comm] at hm
  exact (hm.cancel lo).mono (by price)

end High

/-! ### Steering

An isolated packet of solution spectrum, away from incoming
momenta, must see a large momentum force from a transverse
derivative of v. By the model assumptions, this happens only in the
waist and only above a certain relative frequency. In the regime
where the narrower estimate applies we get a contradiction, and in
the remaining regime we deduce that the transverse velocity symbol
is small at an actual position in the strong region.

To realize all these comparisons on the *same* portion of the wave,
we use the sampling formulation of L² estimates. -/

open Filter

def shear (s : Stage) (i : Fin 2) : Q s.K := s.Y i s.v

lemma shear_low (s : Stage) (i : Fin 2) : s.Low (s.shear i) :=
  s.v_ok.low.dv_low _

lemma shear_size (s : Stage) (i : Fin 2) : U s.δ (s.shear i) :=
  s.v_ok.space _

/-- A sample at which the momentum force can act on the packet. -/
structure Hit (i : Fin 2) (z : Q s.K) (q : ℝ) (t : Sample) : Prop where
  lo : A.Lo (q+t.r) (eval t.x (s.shear i * z))
  high : s.High
  strong : Ev (t.x ∈ s.W.deck.strong)
  c : Ev (∀ j, s.V.c j t.x = s.W.deck.host.shift j t.x)
  g : Ev (∀ j k, s.V.g j k t.x =
    s.W.deck.host.lapse t.x * s.W.deck.host.gamma j k t.x)

variable {i : Fin 2}

lemma frequently_hit (hz : L p z) (hm : LM q (s.shear i * z)) (hq : p + 0.1*s.δ < q) :
    ∃ᶠ t in samples s.K, Hit i z q t := by
  apply (hm.test.and_eventually hz.test).mono
  rintro t ⟨hlo, hzt⟩
  have hforce : ¬ s.K.Bd 0 (pd i.succ.succ (cx s.P.v) t.x) := by
    intro hf
    have hb : A.Bd 0 (eval t.x (s.shear i)) := by
      have hr := s.v_ok.rep.dv i.succ.succ
      rw [shear, Y, hr.eval, asc_bd (hr.val _)]
      exact hf
    rw [map_mul] at hlo
    price [hlo.le (hb.mul hzt), s.sc]
  obtain ⟨h1, h2, h3, h4⟩ := s.proxy.force _ t.cube _ hforce
  exact ⟨hlo, h1, h2, h3, h4⟩

lemma Hit.rib {a b : ℝ} {t : Sample} (ht : Hit i z q t) (hp : s.Path a b)
    (ha : a < 0.99*s.h) (j : Fin 2) :
    eval t.x (s.rib j a) = 1 :=
  hp.plateau _ (s.radius_strong ht.strong) (by price)

lemma Hit.nonzero {t : Sample} (ht : Hit i z q t) : eval t.x z ≠ 0 := by
  have := ht.lo.ne_zero
  rw [map_mul] at this
  exact (mul_ne_zero_iff.mp this).2

lemma Ray.large (hz : s.Ray p z) (hm : LM q (s.shear i * z)) (hq : p + 0.1*s.δ < q) :
    1.32*s.h < s.m := by
  have hf := frequently_hit hz.cost hm hq
  have hh := hf.exists.choose_spec.high
  have hp : s.Path (0.98*s.h) s.stripWidth :=
    ⟨by price [s.sc], by price [s.sc], by price [s.sc, hh.lower]⟩
  obtain ⟨t, ht, hb⟩ := (hf.and_eventually (hh.inner hp i hz).test).exists
  rw [map_mul, ht.rib hp (by price [s.sc]), one_mul] at hb
  have lo := ht.lo
  rw [map_mul] at lo
  price [lo.le ((s.shear_size i t.x).mul hb), s.sc]

section
variable (s)

def slip (k : ℋ (Z 4)) (i : Fin 2) : Q s.K :=
  s.latQ k 1 • s.C i - ∑ j, s.latQ k j.succ.succ • s.G i j

/-- Transverse velocity with proxy coefficients, normalized as
a linear form on momenta. -/
def wind : ℋ (X 4 → X 3 → Fin 2 → ℝ) := fun x p i =>
  s.V.c i x * p 0 - ∑ j, s.V.g i j x * p j.succ

lemma slip_apply (k : ℋ (Z 4)) (i : Fin 2) (z : Q s.K) :
    (s.η • s.slip k i) * z =
      s.C i * (s.freq k 1 • z) - ∑ j, s.G i j * (s.freq k j.succ.succ • z) := by
  simp only [slip, smul_sub, Finset.smul_sum, smul_smul, η_mul,
    sub_mul, Finset.sum_mul, smul_mul_assoc, mul_smul_comm]

end

lemma slip_rep {k : ℋ (Z 4)} (hk : s.Working k) (i : Fin 2) :
    Rep (cx (fun x => s.wind x (X.tail (lat k)) i)) (s.slip k i) :=
  ((s.C_ok i).rep.real_smul (hk.space 0).modt).real_sub <|
    .real_total (fun j => (s.G_ok i j).rep.real_smul (hk.space j.succ).modt)

lemma Hit.wind {t : Sample} (h : Hit i z q t) (p' : ℋ (X 3)) (j : Fin 2) :
    Ev (s.wind t.x p' j = s.W.deck.host.transverse t.x p' j) := by
  have hc := h.c
  have hg := h.g
  evt [hc, hg]
  simp only [Stage.wind, Box.transverse, hc, hg, Fin.sum_univ_two]
  ring

lemma High.slip {k : ℋ (Z 4)} (h : s.High) (hz : s.Ray p z) (hq : p ≤ q) (i : Fin 2)
    (dev : ∀ j, L (q-0.7*s.δ) (s.shear i * (s.dx j z - s.freq k j.succ • z)))
    (j : Fin 2) :
    L (q-0.7*s.δ) (s.B j * ((s.shear i * z) * (s.η • s.slip k j))) := by
  have herr : L (q-0.7*s.δ) (s.shear i * (s.E j z - (s.η • s.slip k j)*z)) := by
    rw [slip_apply, E, LinearMap.sub_apply, Module.End.mul_apply, mx_apply, cross_apply,
      sub_sub_sub_comm, ← mul_sub, ← Finset.sum_sub_distrib, mul_sub, Finset.mul_sum]
    apply L.sub
    · rw [mul_left_comm]; exact (s.C_ok _).size.mulL_free (dev _)
    · apply L.total
      intro l
      rw [← mul_sub, mul_left_comm]
      exact (s.G_ok _ _).size.mulL_free (dev _)
  have he := (h.outerPath.rib_size j).mulL_free herr
  have hnear := (s.shear_size i).mulL (h.strip hz j)
  have ha : s.δ + (p+s.gain) ≤ q - 0.7*s.δ := by price [s.sc, h.lower]
  convert! (hnear.mono ha).sub he using 1
  ring

variable {k : ℋ (Z 4)} {pos : (ℋ (X 3)) → Prop}

lemma Ray.steer (hz : s.Ray p z) (hl : s.Located pos z) (hm : LM q (s.shear i * z))
    (hq : p + 0.1*s.δ < q) (hk : s.Working k)
    (dev : ∀ j, L (q-0.7*s.δ) (s.shear i * (s.dx j z - s.freq k j.succ • z))) :
    1.32*s.h < s.m ∧ NearFan s.K s.W.deck s.m s.δ pos (X.tail (lat k)) := by
  refine ⟨hz.large hm hq, ?_⟩
  have hf := frequently_hit hz.cost hm hq
  have hh := hf.exists.choose_spec.high
  have he := Filter.eventually_all.mpr
    (fun j => (hh.slip hz (by price [s.sc]) i dev j).test)
  obtain ⟨t, ht, hb⟩ := (hf.and_eventually he).exists
  refine ⟨t.x, ht.strong, t.cube, hl _ ht.nonzero, fun j => ?_⟩
  specialize hb j
  rw [map_mul, ht.rib hh.outerPath (by price [s.sc]), one_mul, map_mul, map_smul,
    smul_eq_mul] at hb
  have hs := cost_cancel s.η_mag.lo (cost_cancel ht.lo hb)
  apply Bd.congr _ (ht.wind _ j)
  exact ((slip_rep hk j).real_bd_iff t.x).mp (hs.mono (by price [s.sc]))

namespace Wave

variable (v : s.Wave)

theorem momentum (hp : PosStable s.K s.δ pos) (hu : s.Located pos v.u) (hk : Sp v.u k) :
    (∃ l : ℋ (Z 4), v.Incoming l ∧
      s.K.Bd (s.m-0.55*s.δ) (X.tail (lat k)-X.tail (lat l))) ∨
    (1.32*s.h < s.m ∧ NearFan s.K s.W.deck s.m s.δ pos (X.tail (lat k))) := by
  let dirs := List.ofFn (fun i : Fin 3 => i.succ)
  have hs : 0 ∉ dirs := by simp [dirs]
  let f : s.Focus := {
    k := k
    dirs := dirs
    d := 0.8*s.δ
    ε := 0.01*s.δ
    work := v.work k hk
    upper := by price [s.sc]
    pos := by price [s.sc]
    born := fun h => False.elim (hs h)
  }
  have hdir (j : Fin 3) : j.succ ∈ f.dirs := List.mem_ofFn.mpr ⟨j, rfl⟩
  have hd : f.d = 0.8*s.δ := rfl
  have he : f.ε = 0.01*s.δ := rfl
  have space : f.Space := hs
  rcases v.dichotomy f space hk (0.1*s.δ) (by price [s.sc]) (by price [s.sc]) with
    ⟨l, hl, hl'⟩ | ⟨l, p, packet, hforce, i, hi, q, hq, hm⟩
  · left
    refine ⟨l, hl, ?_⟩
    have hb : s.K.Bd f.width (X.tail (lat l)-X.tail (lat k)) := Bd.pi (fun j => hl' _ (hdir j))
    apply (hb.neg.mono (by price [s.sc])).congr
    evt []; exact neg_sub _ _
  right
  have hr : s.Ray p (f.wt l v.u) :=
    ⟨packet.work, packet.lm.l, (v.residual_wt 0 (.inr ⟨rfl, space⟩)
      packet.lm.l hforce).mono (by price [s.sc])⟩
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hi
  cases j using Fin.cases with
  | zero => price only [hm.le (s.v_ok.t.mulL hr.cost), hq, s.sc]
  | succ i =>
    change LM q (s.shear i * _) at hm
    apply hr.steer (f.located hp l hu) hm hq f.work
    intro j
    exact (packet.localized (hdir j) (s.shear_low i) (s.shear_size i)
      (by price [s.sc]) hm.l).mono (by price [s.sc])

theorem single (hp : PosStable s.K s.δ pos) (hu : s.Located pos v.u)
    (p₀ : ℋ (X 3)) (hoff : ¬ NearFan s.K s.W.deck s.m s.δ pos p₀)
    (hin : ∀ k : ℋ (Z 4), v.Incoming k → s.Cell (s.m-0.35*s.δ) p₀ k) :
    Fq (s.Cell (s.m-0.35*s.δ) p₀) v.u := by
  apply v.one_cell (by price [s.sc]) (b := s.m-0.55*s.δ) (by price [s.sc]) hin
  intro k hk hcell
  exact (v.momentum hp hu hk).resolve_right fun h =>
    hoff (h.2.slide s.scene.table (hcell.neg.congr (by evt []; exact neg_sub _ _)))

end Wave

/-! ### Dispersion through the waist -/

lemma Wave.ray (v : s.Wave) (hd : L p v.d) (hf : L p v.f) :
    s.Ray (p-s.δ/2) v.u := by
  have h := v.bound hd hf
  exact ⟨v.work, h, (v.residual_bound (h.mono (by price [s.sc])) hf).mono (by price [s.sc])⟩

lemma Ray.smul (hz : s.Ray p z) {c : s.K.A ℂ} (hc : A.Bd q c) :
    s.Ray (q+p) (c • z) where
  work := hz.work.smul _
  cost := hz.cost.smul hc
  residual := by rw [map_smul]; exact (hz.residual.smul hc).mono (by price)

lemma Ray.dv (hz : s.Ray p z) (j : Fin 3) :
    s.Ray (s.m + (p+s.slack)) (dv j.succ z) := by
  rw [← s.M_D]
  exact (hz.dx j).smul s.M_bd

lemma High.disperse (h : s.High) (hm : s.m ≤ 1.003*s.h)
    {b : ℝ} {f u : ℋ (X 4 → ℂ)} (hf : s.K.SupT (b+0.02*s.h) f)
    (loc : ∀ x : ℋ (X 4), Ev (x ∈ cube 4) → ¬ s.K.Bd b (f x) →
      s.K.Bd (-0.89*s.h) (s.W.deck.radius x))
    (hz : s.Ray p z) (hu : Rep u z) :
    s.K.L2T (p+b) (f*u) := by
  have hp : s.Path (0.88*s.h) s.stripWidth :=
    ⟨by price [s.sc], by price [s.sc], by price [s.sc, h.lower]⟩
  apply l2_of_test (fun x => (hf x).modt.mul (hu.val _))
  filter_upwards [hz.cost.test, (h.inner hp 0 hz).test] with t hb hi
  change s.K.Bd _ (f t.x * u t.x)
  by_cases ht : s.K.Bd b (f t.x)
  · rw [hu.eval, asc_bd (hu.val _)] at hb
    exact (ht.mul hb).mono (by price)
  · rw [map_mul, hp.plateau _ (loc t.x t.cube ht) (by price [s.sc]), one_mul,
      hu.eval, asc_bd (hu.val _)] at hi
    exact ((hf t.x).mul hi).mono (by price [s.sc])

/-! ### Transfer to representatives -/

namespace Wave.Reps

variable {d : ℋ (X 3 → ℂ)} {f u : ℋ (X 4 → ℂ)} {v : s.Wave}
variable (r : v.Reps d f u)
include r

lemma data_cost (h : s.K.L2T p d) : L p v.d := (r.data.l_over r.reg).mpr h

lemma incoming (hk : v.Incoming k) : s.scene.Incoming d f (X.tail (lat k)) := by
  rcases hk with hk | hk
  · exact .inl ⟨tailZ k, ((r.data.sp.mp hk).of_overU r.reg).2, by evt []; rfl⟩
  · exact .inr ⟨k, r.force.sp.mp hk, by evt []; rfl⟩

lemma located (hp : s.scene.Situated d f pos) : s.Located pos v.u :=
  v.located hp.1
    (fun x hx => hp.2.1 (X.tail x) (fun h => hx ((r.data.eval_zero x).mpr h)))
    (fun x hx => hp.2.2 x (fun h => hx ((r.force.eval_zero x).mpr h)))

theorem evolved : s.scene.Evolved d f s.P u where
  rad := (sharp_iff r.output).mp v.sharp
  eqn x hx := by
    have ht := v.shutter.phase x hx
    apply ((((r.output.dv 0).sub (s.gen_rep r.output)).sub r.force).eval_zero x).mp
    rw [v.evolve, map_sub, map_sub, map_add, map_add, map_mul, map_mul,
      ht.1, ht.2, one_mul, zero_mul]
    abel
  trace x := by
    have ht := ((r.output.tr s.start).eq_iff r.data).mp v.trace (X.cons 0 x)
    exact ht
  short x hx hn := v.short x hx (fun h => hn ((r.output.eval_zero x).mp h))
  energy := v.energy r.reg r.data r.force r.output
  l2 a hd hf := r.output.l.mp (v.bound (r.data_cost hd) (r.force.l.mpr hf))
  location _ hp x hn := r.located hp x (fun h => hn ((r.output.eval_zero x).mp h))
  long k hk := by
    obtain ⟨l, hl, he⟩ := v.long (r.output.sp.mpr hk)
    exact ⟨_, r.incoming hl, he⟩
  momentum _ hp k hk := by
    rcases v.momentum hp.1 (r.located hp) (r.output.sp.mpr hk) with ⟨l, hl, he⟩ | h
    · exact .inl ⟨_, r.incoming hl, he⟩
    · exact .inr h
  single _ hp p₀ hoff hin k hk :=
    v.single hp.1 (r.located hp) p₀ hoff (fun _ hl => hin _ (r.incoming hl))
      k (r.output.sp.mpr hk)
  detune hb k hk := by
    rcases v.detune hb (r.output.sp.mpr hk) with ⟨l, hl, he⟩ | ⟨x, hx⟩
    · exact .inl ⟨l, r.force.sp.mp hl, he⟩
    · exact .inr ⟨x, 1, by evt []; simp, by simpa only [one_mul] using hx⟩
  disperse lower upper a hd hf b z hz loc := by
    have h := v.ray (r.data_cost hd) (r.force.l.mpr hf)
    have hh : s.High := lower
    exact ⟨(hh.disperse upper hz loc h r.output).mono (by price [s.sc]), fun i =>
      (hh.disperse upper hz loc (h.dv i) (r.output.dv i.succ)).mono (by price [s.sc])⟩

end Wave.Reps
end Stage
end Rad
end

-- end internal

/-! ## Radiative solver -/

public section

namespace Window

open Torus

/-- Internal radiative solver. -/
def evolve (W : Window) (P : Principal) :
    ((X 3 → ℂ) × (X 4 → ℂ)) →ₗ[ℂ] X 4 → ℂ := /-impl-/
  (Rad.makeCuts W).evolve W P

namespace Scene

variable {W : ℋ Window} (s : Scene W)
  (d : ℋ (X 3 → ℂ)) (f : ℋ (X 4 → ℂ))

theorem fits : Gal.Fits s.strip W.gal (s.h - s.σ) := /-impl-/
  (Rad.scene_fits_both s).1

variable {s d f} {P : ℋ Principal}

/-- Power radiative evolution in a window. -/
theorem Model.solve (h : s.Model P) (hd : s.Inlet d) (hf : s.Radiative f) :
    s.Evolved d f P (W.evolve P (d, f)) := /-impl-/ by
  obtain ⟨V, hV⟩ := h.proxy
  let S : Rad.Stage := ⟨W, s, P, h, V, hV⟩
  obtain ⟨_, hv⟩ := S.setup.solve hd hf
  exact hv.evolved

end Scene
end Window

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth
