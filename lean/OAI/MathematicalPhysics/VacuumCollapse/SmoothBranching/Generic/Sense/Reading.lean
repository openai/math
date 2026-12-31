module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Menu
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.SenseAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabGenericSenseTailCalc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Kick.Volley
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetOps

/-!
# Reading on a struck link

Cf. Combine an arbitrary mark multiplier (jet test) and the sensing
functional (transverse derivative of primitive). Read this combination
on the varied chart. For probes meeting in a short window before the cut,
transfer the kick signal to this reading. More precisely its two-probe
coefficient equals the corresponding readout of the signal up to tiny
errors. We only need agreement with an exit through *first order* in
the slow variation.

Besides the regular plates themselves, all that is needed from the phase
readers is `Attached`: actual propagation of sampled rays across the cut
and privacy in the past. Thus no full variation of phase on moving rays or
infinite tail is needed.

A second application, with a point detector in place of sensing functional,
appears at the end. Main consequences: `Stand.Good.full` (a sensing
blind-spot causes a clash) and `Point.Blind.cap` (a point blind-spot
leads to an exceptional time).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Sense

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Ultra.Grow

open Ultra Filter Topology Kick Bichar
open scoped ContDiff FastInstances FastInstances.Normed

/-! ### Taylor estimate for a small kick-displacement -/

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ}

section
open SmoothBranching.Extensions
variable {x : Hy E} {A B : HC (E → F)}

lemma point_error {D : HC (E → F →L[ℝ] G)} (hD : JRegular duo n D x) (h : JRegular duo n A x)
    (hL : JZero {0} n A x) (hR : JZero {1} n A x) :
    JSmall n (coef duo (fun y => D y (A y)) - fun y => vertex ∅ D y (coef duo A y)) x := by
  refine (JBound.delta_two_pass (by decide : 0 ∉ insert 1 (∅ : Finset ℕ))
    (by decide) hD h hL hR).base.congr (.of_forall ?_)
  intro
  simp only [duo, coef_two (by decide : (0 : ℕ) ≠ 1)]
  exact .rfl

lemma point_secant [CompleteSpace G]
    {a : F} {g : F → G} (hg : ContDiffAt ℝ ((duo.card+n : ℕ) + 1) g a)
    (hA : JRegular duo n A x) (hB : JRegular duo n B x)
    (hL : JZero {0} n (A-B) x) (hR : JZero {1} n (A-B) x)
    (e : Ev (vertex ∅ A =ᶠ[𝓝 x] vertex ∅ B))
    (h : Close (vertex ∅ B x) a) :
    JSmall n (coef duo (g ∘ A) - coef duo (g ∘ B) -
      fun y => fderiv ℝ g (vertex ∅ B y) (coef duo (A-B) y)) x := by
  let sec (z : F × F) := segDeriv g z.1 z.2
  have cd : ContDiffAt ℝ (duo.card+n : ℕ) sec (a,a) :=
    (TendsCAt.segDeriv (l := pure ()) contDiffAt_fst.tendsCAt contDiffAt_snd.tendsCAt
      (by simpa [TendsCOn] using hg.tendsCAt (l := pure ())) le_rfl (by simp)).contDiffAt
  have h' : Close (vertex ∅ A x) a :=
    .trans (.of_ev (e.mono fun he => he.self_of_nhds)) h
  let D : HC (E → _) := fun y => sec (B y, A y)
  have hD : JRegular duo n D x :=
    (hB.pair hA).comp ((localJ_const cd).move (h.pair h'))
  refine (point_error hD (hA.sub hB) hL hR).congr ?_
  have hg1 : ContDiffAt ℝ 1 g a := hg.of_le le_add_self
  have hc : ∀ᶠ p in 𝓝 (a,a), g p.2 - g p.1 = sec p (p.2 - p.1) := by
    filter_upwards [(tendsto_id.prodMk tendsto_id).eventually
      (hg1.tendsCAt.eventually_segDeriv (l := 𝓝 (a,a)))] with p hp
    exact hp.symm
  have ht : Ev (OnCube duo ((g ∘ A - g ∘ B) =ᶠ[𝓝 x] fun y => D y ((A-B) y))) := by
    rw [ev_cube]
    intro t hts
    have l := ((hB.val.close_vertex hts).trans h).tendsto.prodMk_nhds
      ((hA.val.close_vertex hts).trans h').tendsto
    filter_upwards [l.eventually (eventually_eventually_nhds.mpr hc), ev_cube.mp (hB.pair hA).cd t hts]
      with _ hsec hcd
    exact hcd.continuousAt.eventually hsec
  filter_upwards [ht,e] with _ h₁ h₂
  rw [← coef_sub]
  refine (coef_congr_germ h₁).sub ?_
  filter_upwards [h₂] with y ey
  change _ = segDeriv g (vertex ∅ B y) (vertex ∅ A y) _
  rw [ey, segDeriv_self]

end

/-! ### The jet test on a scalar function -/

structure Ear where
  m : ℕ
  S : Finset (Multiset (Fin 3))
  w : S → ℝ
  v : V 3
  two : 2 ≤ m
  enough : ∀ s : S, s.val.card ≤ m

local notation "X" => V 3
local notation "Y" => ℝ × X

namespace Ear

open Taylor (coeff coeff_congr coeff_add coeff_const_smul)

variable (e : Ear)

def flat (f : Y → ℝ) (x : X) := f (0,x)

def tilt (f : Y → ℝ) (x : X) := deriv (fun t => f (t,x)) 0

def Touches (f : Y → ℝ) (u p : X → ℝ) : Prop :=
  ContDiffAt ℝ e.m u 0 ∧ flat f =ᶠ[𝓝 0] u ∧
    DifferentiableAt ℝ p 0 ∧ ∀ᶠ x in 𝓝 0, HasDerivAt (fun t => f (t,x)) (p x) 0

def test (b : ℝ) (u p : X → ℝ) :=
  jetTest e.S e.w u + b * fderiv ℝ p 0 e.v

def tone (b : ℝ) (f : Y → ℝ) := e.test b (flat f) (tilt f)

variable {e} {f g : Y → ℝ} {u v p q : X → ℝ}

lemma Touches.tone (h : e.Touches f u p) (b) : e.tone b f = e.test b u p := by
  have d : tilt f =ᶠ[𝓝 0] p := h.2.2.2.mono fun _ hx => hx.deriv
  simp only [Ear.tone,test,jetTest,coeff_congr h.2.1,d.fderiv_eq]

lemma Touches.zero (e : Ear) : e.Touches 0 0 0 :=
  ⟨contDiffAt_const, .rfl, differentiableAt_const _, .of_forall fun _ => hasDerivAt_const _ _⟩

lemma Touches.add (h : e.Touches f u p) (j : e.Touches g v q) :
    e.Touches (f+g) (u+v) (p+q) :=
  ⟨h.1.add j.1, h.2.1.add j.2.1, h.2.2.1.add j.2.2.1,
    (h.2.2.2.and j.2.2.2).mono fun _ t => t.1.add t.2⟩

lemma Touches.smul (h : e.Touches f u p) (c : ℝ) :
    e.Touches (c • f) (c • u) (c • p) :=
  ⟨h.1.const_smul c, h.2.1.const_smul c, h.2.2.1.const_smul c,
    h.2.2.2.mono fun _ t => t.const_smul c⟩

lemma test_add (hu : ContDiffAt ℝ e.m u 0) (hv : ContDiffAt ℝ e.m v 0)
    (hp : DifferentiableAt ℝ p 0) (hq : DifferentiableAt ℝ q 0) (b) :
    e.test b (u+v) (p+q) = e.test b u p + e.test b v q := by
  have add (s : e.S) :
      coeff (u+v) s.val = coeff u s.val + coeff v s.val :=
    coeff_add (hu.of_le (by exact_mod_cast e.enough s)) (hv.of_le (by exact_mod_cast e.enough s))
  simp only [test, jetTest, fderiv_add hp hq, add_apply, add,
    mul_add, Finset.sum_add_distrib]
  abel

lemma test_smul (e : Ear) (hp : DifferentiableAt ℝ p 0) (b c : ℝ) :
    e.test b (c • u) (c • p) = c • e.test b u p := by
  have smul (s : Multiset _) :
      coeff (c • u) s = c • coeff u s := coeff_const_smul ..
  simp only [test, jetTest, smul, fderiv_const_smul hp, smul_apply, smul_eq_mul,
    mul_left_comm _ c, ← Finset.mul_sum, ← mul_add]

def range (e : Ear) : Submodule ℝ (Y → ℝ) where
  carrier := {f | ∃ u p, e.Touches f u p}
  add_mem' := by
    rintro _ _ ⟨_,_,h⟩ ⟨_,_,j⟩
    exact ⟨_,_,h.add j⟩
  zero_mem' := ⟨_,_,.zero e⟩
  smul_mem' := by
    rintro c _ ⟨_,_,h⟩
    exact ⟨_,_,h.smul c⟩

def tune (e : Ear) (b : ℝ) : e.range →ₗ[ℝ] ℝ where
  toFun f := e.tone b f
  map_add' := by
    rintro ⟨f,_,_,h⟩ ⟨g,_,_,j⟩
    change e.tone b (f+g) = e.tone b f + e.tone b g
    rw [(h.add j).tone, h.tone, j.tone]
    exact test_add h.1 j.1 h.2.2.1 j.2.2.1 b
  map_smul' := by
    rintro c ⟨f,_,_,h⟩
    change e.tone b (c • f) = c • e.tone b f
    rw [(h.smul c).tone, h.tone]
    exact test_smul e h.2.2.1 b c

/-- Total linearized test on functions of the slow and spatial variables.
Choosing arbitrary linear extensions off the regular domain saves
checking intermediate differentiabilities when doing algebra. -/
def hear (e : Ear) (b : ℝ) : (Y → ℝ) →ₗ[ℝ] ℝ :=
  (e.tune b).exists_extend.choose

lemma Touches.hear (h : e.Touches f u p) (b) :
    e.hear b f = e.test b u p :=
  (DFunLike.congr_fun (e.tune b).exists_extend.choose_spec (⟨f,_,_,h⟩ : e.range)).trans
    (h.tone b)

open Spark (d)

lemma hear_cd (h : ContDiffAt ℝ e.m f 0) (b) :
    e.hear b f = jetTest e.S e.w (flat f) + b * d (0,e.v) (d (1,0) f) 0 := by
  have h₂ : ContDiffAt ℝ 2 f 0 := h.of_le (by exact_mod_cast e.two)
  have hd : DifferentiableAt ℝ (d (1,0) f) 0 :=
    (Spark.cd_d (m := 1) (by simpa [one_add_one_eq_two] using h₂) _).differentiableAt (by simp)
  let L := ContinuousLinearMap.inr ℝ ℝ X
  have t : e.Touches f (flat f) ((d (1,0) f) ∘ L) := by
    refine ⟨h.comp (f := L) _ L.contDiff.contDiffAt, .rfl,
      hd.comp (f := L) _ L.differentiableAt, ?_⟩
    filter_upwards [(L.continuous.tendsto 0).eventually (h₂.eventually (by simp))] with x hx
    exact (hx.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq 0
      ((hasDerivAt_id' 0).prodMk (hasDerivAt_const _ x)) rfl
  rw [t.hear, test, fderiv_comp 0 (f := L) hd L.differentiableAt, L.fderiv]
  rfl

section

private lemma tiny_sum {α : Type} {s : Finset α} {f : Hy (α → ℝ)}
    (h : ∀ a ∈ s, f a ≺[poly] 1) : ∑ a ∈ s, f a ≺[poly] 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    ugrow []
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact Budget.StrictBound.add (h a (by simp)) (ih (fun i hi => h i (by simp [hi])))

private lemma tiny_value {f : Hy (E → ℝ)} {x : Hy E} {a : Hy ℝ}
    (hs : a ≺[poly] 1) (h : JetAt poly n a f x) : f x ≺[poly] 1 := by
  have := h.val
  ugrow [this, hs]

private lemma jet_pds {f : Hy (X → ℝ)} {a : Hy ℝ} (l : List (Fin 3))
    (h : JetAt poly (n+l.length) a f 0) : JetAt poly n a (pds l f) 0 := by
  induction l generalizing n with
  | nil => exact h
  | cons i l ih =>
    simp only [pds_cons]
    exact pd_jetAt (ih (h.of_le (.of_forall (by simp; omega)))) i

lemma tiny_coeff {f : Hy (X → ℝ)} (h : JSmall n f 0)
    (s : Multiset (Fin 3)) (hs : s.card ≤ n) : coeff f s ≺[poly] 1 :=
  (tiny_value h.small (jet_pds (n := 0) s.toList (h.self.of_le (.of_forall (by intro; simpa)))) : _)

private lemma tiny_mul {a c : Hy ℝ} (hc : c ≲[poly] 1) (h : a ≺[poly] 1) :
    c * a ≺[poly] 1 := by ugrow [hc,h]

lemma tiny_hear {b : Hy ℝ} {f : Hy (Y → ℝ)}
    (h : JSmall e.m f 0) (hb : b ≲[poly] 1) : e.hear b f ≺[poly] 1 := by
  have hf : JSmall e.m (flat f) 0 :=
    let L := ContinuousLinearMap.inr ℝ ℝ X
    h.comp (f := L) ((JBound.of_cd L.contDiff.contDiffAt duo).base.jet)
  refine Budget.Bound.trans_strict (.of_ev_eq (h.cd.mono fun hj => hear_cd hj b)) ?_
  apply Budget.StrictBound.add
  · exact tiny_sum fun s _ => tiny_mul (.const (e.w s)) (tiny_coeff hf _ (e.enough s))
  · exact tiny_mul hb (tiny_value h.small (Spark.jet_d (m := 0)
      (Spark.jet_d (h.self.of_le (.of_forall e.two)) _) _))
end

variable (e)

def tax (d : Plate) : ℝ := e.test 1 d.u d.P

def wave (d : Plate) (b : ℝ) (y : Y) : ℝ := d.affine (y.1 / b) y.2

lemma hear_wave (d : Plate) {b : ℝ} (hb : b ≠ 0)
    (hu : ContDiffAt ℝ e.m d.u 0) (hp : DifferentiableAt ℝ d.P 0) :
    e.hear b (wave d b) = e.tax d := by
  have h : e.Touches (wave d b) d.u (b⁻¹ • d.P) := by
    refine ⟨hu, .of_forall (fun _ => by simp [flat,wave]), hp.const_smul _, .of_forall fun x => ?_⟩
    have t := ((((hasDerivAt_id' (0:ℝ)).div_const b).mul_const (d.P x)).const_add (d.u x))
    rwa [one_div] at t
  rw [h.hear, tax, test, test, fderiv_const_smul hp, smul_apply, smul_eq_mul,
    mul_inv_cancel_left₀ hb, one_mul]

lemma hear_invisible {f : Y → ℝ} {p : X → ℝ}
    (z : ∀ᶠ y in 𝓝 0, f (0,y) = 0)
    (dp : DifferentiableAt ℝ p 0) (hv : fderiv ℝ p 0 e.v = 0)
    (s : ∀ᶠ y in 𝓝 0, HasDerivAt (fun t => f (t,y)) (p y) 0)
    (b : ℝ) : e.hear b f = 0 := by
  have t : e.Touches f 0 p := ⟨contDiffAt_const, z, dp, s⟩
  rw [t.hear, test, hv]
  have h (s : Multiset (Fin 3)) : coeff (0 : X → ℝ) s = 0 := Taylor.coeff_zero
  simp [jetTest,h]
end Ear

local notation "Z" => ℝ × Phase

lemma like_jet {z : Phase} {f g : Z → Phase}
    (hf : DifferentiableAt ℝ f (0,z)) (hg : DifferentiableAt ℝ g (0,z)) (h : Like z f g) :
    fderiv ℝ f (0,z) = fderiv ℝ g (0,z) := by
  let L := ContinuousLinearMap.inr ℝ ℝ Phase
  have e : f ∘ L =ᶠ[𝓝 z] g ∘ L := h.mono fun _ hx => hx.1
  have d := e.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp z (f := L) hf L.differentiableAt, fderiv_comp z (f := L) hg L.differentiableAt,
    L.fderiv] at d
  apply ContinuousLinearMap.ext
  rintro ⟨t,v⟩
  have m : fderiv ℝ f (0,z) (L v) = _ := DFunLike.congr_fun d v
  change _ = fderiv ℝ g (0,z) (L v) at m
  rw [show (t,v) = t • ((1 : ℝ),(0 : Phase)) + L v by ext <;> simp [L]]
  rw [map_add,map_add,map_smul,map_smul,m,h.self_of_nhds.2]

lemma dim_coeff {x : Hy ℝ} {c : ℝ} (hc : c ≠ 0) : Dim (c * x) ↔ Dim x := by
  constructor
  · intro h
    refine (h.mul (.const c⁻¹)).congr (.of_forall ?_)
    intro
    exact mul_right_comm c _ _ |>.trans (by rw [mul_inv_cancel₀ hc,one_mul])
  · intro h
    exact (h.mul (.const c)).congr (.of_forall (mul_comm ..))

lemma clear_sqrt {x : Hy ℝ} (h : Dim ((Real.sqrt K)⁻¹ * x)) :
    Limit x 0 := by
  unfold Dim at h
  exact Limit.congr (near_zero_iff.mpr h) (.of_forall (mul_inv_cancel_left₀ (Real.sqrt_pos.mpr Spark.freq_pos).ne' _))

/-! ### The strike formula -/

/-- A fixed listening setup with an ambient family of plates indexed by `E`.
At the root parameter it plays at a dock. -/
structure Stand (E : Type) where
  family : E → Plate
  root : E
  e : Ear
  k : ℕ
  x : X
  A : ℝ
  B : ℝ
  t : ℝ
  T : ℕ → ℝ

namespace Stand

variable (c : Stand E)

abbrev d : Plate := c.family c.root

def φ (y : Y) := c.d.emit c.A c.B c.x y.1 y.2

def court : Passage := ⟨c.d.g, c.A, c.B, c.φ 0, c.t⟩

def play (y : E × Y) := (c.family y.1).affine y.2.1 y.2.2

def tax (q : E) := c.e.tax (c.family q)

structure Good : Prop where
  order : c.e.m + 2 ≤ c.k
  dock : c.d.Dock c.k c.T c.A c.B c.x c.e.v
  cd : ContDiffAt ℝ (c.k + 1) c.play (c.root,0)
  alive : Lives c.d.g c.B (c.d.state c.x 0) c.t

def Attached (p : E) := c.d.Attached (c.family p) c.k c.T c.A c.B c.x

structure Keys (p : HC E) : Prop where
  root : Ev (vertex ∅ p = c.root)
  regular : Regular duo p
  attached : Ev (OnCube duo (c.Attached p))
  valid : Ev (OnCube duo ((c.family p).Valid c.k c.T c.B c.x 0))

def lift (b : ℝ) (y : Y) : Z := (y.1, c.φ (y.1/b, y.2))

def out (p : E) (b : ℝ) (y : Z) :=
  (c.family p).run c.A c.B (y.1/b) y.2

def after (p : E) (b : ℝ) (f : Z → Phase) (y : Y) :=
  (c.family p).affine (y.1/b) ((f (c.lift b y)).1 - c.x)

namespace Good
variable {c} (hc : c.Good)
include hc

lemma two : 2 ≤ (c.k : ℕ∞ω) := by
  exact_mod_cast (show 2 ≤ c.k by have := hc.order; omega)

lemma cdφ : ContDiffAt ℝ c.e.m c.φ 0 :=
  hc.dock.cd.of_le (by exact_mod_cast Nat.le_trans (Nat.le_add_right _ _) hc.order)

lemma heard_true {p : E} (a : c.Attached p) (b) :
    c.e.hear b (c.after p b (c.out p b)) =
      c.e.hear b (Ear.wave c.d b) := by
  rw [← sub_eq_zero, ← map_sub]
  obtain ⟨hz,r,dr,hr,ds⟩ := hc.dock.invisible a
  apply Ear.hear_invisible (p := b⁻¹ • r)
  · filter_upwards [hz] with y hy
    simpa only [Pi.sub_apply, after,out,lift,φ,Ear.wave,zero_div] using hy
  · exact dr.const_smul _
  · rw [fderiv_const_smul dr, smul_apply, hr, smul_zero]
  · filter_upwards [ds] with y dy
    rw [Pi.smul_apply, ← one_div]
    have db := (hasDerivAt_id' (0:ℝ)).div_const b
    have dt := dy.scomp_of_eq 0 db (zero_div _).symm
    exact dt

lemma heard {p : E} (a : c.Attached p) (b) {f : Z → Phase}
    (cd : ContDiffAt ℝ 1 f (0,c.φ 0))
    (hlike : Like (c.φ 0) f (c.out p b)) :
    c.e.hear b (c.after p b f) = c.e.hear b (Ear.wave c.d b) := by
  let g := c.out p b
  have cg : ContDiffAt ℝ 1 g (0,c.φ 0) := by
    have r := a.hits.self_of_nhds
    have d := (r.valid.cd_run r.live).of_le r.valid.le
    apply ContDiffAt.comp (g := fun z : Z => (c.family p).run c.A c.B z.1 z.2)
      (f := fun z : Z => (z.1/b,z.2)) _ _ ((contDiffAt_fst.div_const b).prodMk contDiffAt_snd)
    simpa [φ] using d
  let z := c.lift b
  let p0 (y : X) := c.φ (0,y)
  have zz (y : X) : z (0,y) = (0,p0 y) := by simp [z,lift,p0]
  have cz : ContDiffAt ℝ 1 z 0 := by
    apply contDiffAt_fst.prodMk
    apply ContDiffAt.comp (g := c.φ) (f := fun z : Y => (z.1/b,z.2)) _
      _ ((contDiffAt_fst.div_const b).prodMk contDiffAt_snd)
    simp
    exact (hc.dock.cd.of_le hc.dock.base.le)
  have t₀ : Tendsto p0 (𝓝 0) (𝓝 (c.φ 0)) :=
    hc.cdφ.continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds tendsto_id)
  rw [← hc.heard_true a b, ← sub_eq_zero, ← map_sub]
  apply Ear.hear_invisible (p := 0)
  · filter_upwards [t₀.eventually hlike] with y hy
    unfold z at zz
    rw [Pi.sub_apply,after,after,zz y, hy.1,sub_self]
  · exact differentiableAt_const _
  · simp
  · have t : Tendsto (fun y => ((0:ℝ),p0 y)) (𝓝 0) (𝓝 (0,c.φ 0)) :=
      tendsto_const_nhds.prodMk_nhds t₀
    have i : Tendsto (fun y : X => ((0:ℝ),y)) (𝓝 0) (𝓝 (0,0)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [a.hits, t.eventually (cd.eventually (by simp)),
      t.eventually (cg.eventually (by simp)),
      i.eventually (cz.eventually (by simp)), t₀.eventually
        (eventually_eventually_nhds.mpr hlike)]
      with y r cf cg cz lk
    have df := cf.differentiableAt_one
    have dg := cg.differentiableAt_one
    have line := (hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const _ y)
    have dz := cz.differentiableAt_one.hasFDerivAt.comp_hasDerivAt_of_eq 0 line rfl
    have dl := like_jet df dg lk
    have eo : (g (0,p0 y)).1 - c.x =
        (c.family p).foot c.A c.B c.x (p0 y) := by
      simp [g,out,Plate.foot]
    have dpost := (r.valid.cd_affine.differentiableAt (by simp)).hasFDerivAt
    have dfz := df.hasFDerivAt.comp_hasDerivAt_of_eq 0 dz (zz y).symm
    have dgz := dg.hasFDerivAt.comp_hasDerivAt_of_eq 0 dz (zz y).symm
    rw [dl] at dfz
    have db := (hasDerivAt_id' (0:ℝ)).div_const b
    have dfy := dpost.comp_hasDerivAt_of_eq 0 (db.prodMk (dfz.fst.sub_const c.x)) (by
      simp only [Function.comp_apply,zz,zero_div,lk.self_of_nhds.1]
      rw [eo]
      rfl)
    have dgy := dpost.comp_hasDerivAt_of_eq 0 (db.prodMk (dgz.fst.sub_const c.x)) (by
      simp only [Function.comp_apply,zz,zero_div]
      rw [eo]
      rfl)
    have := dfy.sub dgy
    rw [sub_self] at this
    exact this
end Good

def Shot (r : ℕ) (p : HC E) (f : Exit) (s : Hy (Z → ℝ)) : Prop :=
  Strike c.court r (c.family p).g (c.family p).m f s

variable {r : ℕ}

def before (p : HC E) (r : ℕ) : HC (Y → E × Y) :=
  fun y => (p,resize r y)

def rear (p : HC E) (r : ℕ) (f : Exit) : HC (Y → E × Y) :=
  fun y => (p,(resize r y).1,(f (c.lift (K^r) y)).1 - c.x)

namespace Good
variable {c} (hc : c.Good) {p : HC E} (hp : c.Keys p)
    {f : Exit} {s : Hy (Z → ℝ)} (sh : c.Shot r p f s)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma start (c : Stand E) (b : ℝ) : c.lift b 0 = (0,c.φ 0) := by simp [lift]; rfl

include hc hp sh

lemma unheard :
    Ev (c.e.hear (K^r) (coef duo (c.play ∘ c.rear p r f)) = 0) := by
  filter_upwards [hp.attached, sh.like', (sh.regular 1).cd] with i a l d
  rw [← coef_map]
  refine (coef_congr (y := c.e.hear (K^r) (Ear.wave c.d (K^r))) ?_).trans
    (coef_const (by decide) _)
  intro _ j
  exact hc.heard (a j) _ (by simpa [court] using d j) (l j)

omit sh in
lemma heard_before :
    Ev (c.e.hear (K^r) (coef duo (c.play ∘ before p r)) = coef duo (c.tax p)) := by
  filter_upwards [hp.valid] with _ h
  rw [← coef_map]
  apply coef_congr
  intro _ j
  have hmk : c.e.m ≤ c.k := (Nat.le_add_right _ _).trans hc.order
  exact c.e.hear_wave _ (pow_pos Spark.freq_pos _).ne'
    ((h j).phase.of_le ((show (c.e.m : ℕ∞ω) ≤ c.k by exact_mod_cast hmk).trans le_self_add))
    ((h j).primitive.differentiableAt (by simp))

omit hp sh in
lemma jet (r : ℕ) :
    JetAt poly c.e.m 1 (c.lift (K^r)) 0 :=
  (Spark.jet_lift (r := r) (x := 0) hc.cdφ).mono_budget (Budget.base_le _)

lemma root_return :
    Ev (∀ᶠ y in 𝓝 0,
      vertex ∅ f (c.lift (K^r) y) = c.d.wedge c.x (resize r y).1 y.2) := by
  filter_upwards [hp.root, sh.root, (hc.jet r).cd] with i h e d
  have t : Tendsto (c.lift (K^r)) (𝓝 0) (𝓝 (0,c.φ 0)) := by
    rw [← start c (K^r)]
    exact d.continuousAt
  have q : Tendsto (resize (E := X) r) (𝓝 0) (𝓝 0) :=
    ((Spark.resize_cd r 0).continuous.tendsto' 0 0 (Spark.resize_slice r 0))
  filter_upwards [t.eventually e, q.eventually hc.dock.returns] with y hy he
  rw [hy]
  change c.out (vertex ∅ p) _ _ = _
  rw [h]
  exact he

lemma root_eq :
    Ev (vertex ∅ (c.rear p r f) =ᶠ[𝓝 0] vertex ∅ (before p r)) := by
  filter_upwards [hc.root_return hp sh] with _ h
  filter_upwards [h] with y hy
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change (vertex ∅ f (c.lift (K^r) y)).1 - c.x = y.2
  simp [hy,Plate.wedge]

omit hc sh in
lemma before_regular :
    JRegular duo c.e.m (before p r) 0 :=
  (hp.regular.const_jet _ _).pair
    (.of_JAt (.of_jet ((Spark.jet_resize ..).mono_budget (Budget.base_le _))))

lemma rear_regular : JRegular duo c.e.m (c.rear p r f) 0 := by
  have a : JRegular duo c.e.m (f ∘ c.lift (K^r)) 0 :=
    .precomp (by simp only [start]; exact sh.regular _) (hc.jet _)
  have b := before_regular (r := r) hp
  let M : (E × Y) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ E _)
  exact (hp.regular.const_jet _ _).pair ((b.map M).pair
    ((a.map (ContinuousLinearMap.fst ℝ _ _)).sub (JBound.of_cd (contDiffAt_const (c := c.x)) _)))

omit hc hp sh in
def shift : Phase →L[ℝ] E × Y :=
  (ContinuousLinearMap.inr ℝ E Y).comp ((ContinuousLinearMap.inr ℝ ℝ X).comp
    (ContinuousLinearMap.fst ℝ _ _))

omit hc hp sh in
lemma coef_change [UIdx] {t : Finset ℕ} (ht : t.Nonempty) (y : Y) :
    coef t (c.rear p r f - before p r) y = shift (coef t f (c.lift (K^r) y)) := by
  rw [coef_apply, coef_apply, ← coef_map]
  let w : E × Y := (0,0,c.x + y.2)
  conv_rhs => rw [← sub_zero (coef ..), ← coef_const ht w, ← coef_sub]
  refine coef_congr ?_
  intro _ _
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change p - p = 0 - 0
    simp
  · change y.1 / K^r - y.1 / K^r = 0 - 0
    simp
  · exact sub_sub _ _ _

lemma singleton {i : ℕ} (hi : ({i} : Finset ℕ) ⊆ duo)
    (h : JSmall c.e.m (coef {i} f) (0,c.φ 0)) :
    JZero {i} c.e.m (c.rear p r f - before p r) 0 := by
  refine ⟨(((hc.rear_regular hp sh).sub (before_regular hp)).subset hi).cd, ?_⟩
  intro t ht
  rcases Finset.subset_singleton_iff.mp ht with rfl|rfl
  · simp only [coef_empty]
    refine JAt.zero.congr ?_
    filter_upwards [hc.root_eq hp sh] with _ h
    filter_upwards [h] with y hy
    exact sub_eq_zero.mpr hy
  · have d : JSmall c.e.m (coef {i} f ∘ c.lift (K^r)) 0 :=
      .comp (by simp only [start]; exact h) (hc.jet r)
    exact (d.map shift).congr (.of_forall (.of_forall (coef_change (by simp))))

omit hc hp sh in
lemma deriv_play {y : Y}
    (h : DifferentiableAt ℝ c.play (c.root,y))
    (v : Phase) :
    fderiv ℝ c.play (c.root,y) (shift v) =
      taut (c.d.wedge c.x y.1 y.2) v := by
  let i (x : X) := (c.root,y.1,x)
  change _ = grad (c.play ∘ i) y.2 ⬝ᵥ v.1
  have di : HasFDerivAt i
      ((ContinuousLinearMap.inr ℝ E Y).comp (ContinuousLinearMap.inr ℝ ℝ X)) y.2 :=
    ((hasFDerivAt_const c.root y.2).prodMk ((hasFDerivAt_const y.1 y.2).prodMk
      (hasFDerivAt_id (𝕜 := ℝ) _)) : _)
  rw [grad_dot, fderiv_comp y.2 (f := i) h di.differentiableAt, di.fderiv]
  rfl

/-- Taylor at fixed cut: tiny error at the level of joint jets.
The top coefficient of the shift pairs exit momentum and exit motion,
hence is minus the imprint.-/
lemma corrected :
    JSmall c.e.m (coef duo (c.play ∘ c.rear p r f) - coef duo (c.play ∘ before p r) -
      -(imprint f ∘ c.lift (K^r))) 0 := by
  have o : Close (vertex ∅ (before p r) 0) (c.root,0) :=
    .of_ev (hp.root.mono fun e => Prod.ext e (Spark.resize_slice r 0))
  have d := point_secant
    (hc.cd.of_le (by rw [card_duo,add_comm 2]; exact add_le_add_left (by exact_mod_cast hc.order) _))
    (hc.rear_regular hp sh) (before_regular hp)
    (hc.singleton hp sh (by decide) (sh.left _)) (hc.singleton hp sh (by decide) (sh.right _))
    (hc.root_eq hp sh) o
  refine d.congr ?_
  filter_upwards [hp.root, hc.root_return hp sh] with _ h ht
  have t : Tendsto (fun y : Y => (c.root,resize r y)) (𝓝 0) (𝓝 (c.root,0)) :=
    tendsto_const_nhds.prodMk_nhds ((Spark.resize_cd r 0).continuous.tendsto' 0 0
      (Spark.resize_slice r 0))
  refine EventuallyEq.sub .rfl ?_
  filter_upwards [ht, t.eventually (hc.cd.eventually (by simp))] with y hy dy
  rw [Pi.neg_apply,Function.comp_apply,imprint,hy,neg_neg,coef_change (by decide),
    show vertex ∅ (before p r) y = (c.root,resize r y) from Prod.ext h rfl,
    deriv_play (dy.differentiableAt (by simp))]
  rfl

/-- Mixed strike readout. The imprint, pulled back to launch phases,
is the linearized shift between reading at the moved cut and reading
at the original cut. -/
theorem transfer :
    (Real.sqrt K)⁻¹ * c.e.hear (K^r) (s ∘ c.lift (K^r)) -
      coef duo (c.tax p) ≺[poly] 1 := by
  have e : JSmall c.e.m
      (imprint f ∘ c.lift (K^r) - (Real.sqrt K)⁻¹ • (s ∘ c.lift (K^r))) 0 :=
    (JAt.comp (g := imprint f - (Real.sqrt K)⁻¹ • s)
      (by simp only [start]; exact sh.error _) (hc.jet r) : _)
  have b : K ^ r ≲[poly] 1 := by simpa using K_poly.pow r
  refine Budget.Bound.trans_strict (.of_ev_eq ?_) (Ear.tiny_hear
    ((hc.corrected hp sh).sub e) b)
  filter_upwards [hc.unheard hp sh, hc.heard_before (r := r) hp] with _ a b
  rw [map_sub,map_sub,map_sub,a,b,map_neg,map_sub,map_smul,smul_eq_mul]
  abel

omit sh in
theorem off (h : c.Shot r p f 0) : coef duo (c.tax p) ≺[poly] 1 := by
  have t := hc.transfer hp h
  change (Real.sqrt K)⁻¹ * c.e.hear (K^r) 0 - _ ≺[poly] 1 at t
  simp only [map_zero, mul_zero, zero_sub] at t
  ugrow [t]

theorem on (h : Dim (coef duo (c.tax p))) :
    Limit (c.e.hear (K^r) (s ∘ c.lift (K^r))) 0 := by
  have t := (Dim.tiny (hc.transfer hp sh)).add h
  simp only [sub_add_cancel] at t
  exact clear_sqrt t

omit hp sh in
lemma tilt_gradient {l : Spark Phase} (cd : DifferentiableAt ℝ l.phase (0,c.φ 0))
    (q : X) (slope : ∀ w, fderiv ℝ l.phase (0,c.φ 0) (0,w) = c.court.slope q w) :
    (l.precomp r c.φ).gradient = c.d.pull c.B c.x c.t q := by
  have dx := hc.cdφ.differentiableAt (by exact_mod_cast (by have := c.e.two; omega : c.e.m ≠ 0))
  let L := ContinuousLinearMap.inr ℝ ℝ X
  have e : fderiv ℝ (c.d.emit c.A c.B c.x 0) 0 = (fderiv ℝ c.φ 0).comp L :=
    ((dx.hasFDerivAt.comp (f := L) 0 L.hasFDerivAt).fderiv : _)
  funext i
  rw [Plate.pull_apply, ← hc.dock.velocity_emit hc.alive, e]
  change fderiv ℝ (l.phase ∘ (fun y : Y => (y.1,c.φ y))) 0 _ = _
  rw [(cd.hasFDerivAt.comp 0 ((hasFDerivAt_fst ..).prodMk dx.hasFDerivAt)).fderiv]
  exact slope _

end Good

def clash (W : Word) (labels : X → Phase) : Clash :=
  ⟨c.e.v, W, c.e.S, c.e.w, c.e.m, labels, c.d.pull c.B c.x c.t⟩

structure Aligned (a : Target (HC E)) (p : HC E) extends c.Keys p where
  metrics : Ev (OnCube duo ((c.family p).g = a.g p ∧ (c.family p).m = a.m p))
  reads : a.small p ↔ Dim (coef duo (c.tax p))

variable {c} {a : Target (HC E)}

lemma Aligned.shot {p : HC E} (h : c.Aligned a p) {f : Exit} {s : Hy (Z → ℝ)}
    (d : Strike c.court a.r (a.g p) (a.m p) f s) : c.Shot a.r p f s := by
  let x : Exit := trueExit c.court a.r (c.family p).g (c.family p).m
  let y : Exit := trueExit c.court a.r (a.g p) (a.m p)
  have e : Ev (OnCube duo (x = y)) := by
    filter_upwards [h.metrics] with i h
    intro _ j
    funext t
    dsimp only [x,y,trueExit]
    rw [(h j).1,(h j).2]
  refine ⟨?_,?_,d.regular,d.left,d.right,d.error⟩
  · filter_upwards [ev_cube.mp e ∅ (by simp), d.root] with i he h
    exact h.trans (.of_eq he.symm)
  · filter_upwards [e, d.like'] with i he h
    intro _ j
    change Like _ _ x
    rw [he j]
    exact h j

/-- Volley forces cancellation across the whole resonance menu. -/
theorem Good.full (hc : c.Good) {U : Set X} {W : Word} {labels : X → Phase}
    (proper : ProperWord W) (nonzero : c.e.v ≠ 0)
    (onto : Function.Surjective (c.d.pull c.B c.x c.t))
    (r : a.r = (c.clash W labels).r) (tag : a.tag = (c.clash W labels).tag)
    (vol : Volley c.court a U) (aligned : ∀ p, a.ok p → c.Aligned a p) :
    (c.clash W labels).Full U := by
  refine ⟨proper,c.e.two,c.e.enough,nonzero,onto,?_⟩
  replace vol := vol (fun p _ ok shot =>
    let h := aligned p ok
    h.reads.mpr (.tiny (hc.off h.toKeys (h.shot shot))))
  have hm : c.e.m ≠ 0 := by have := c.e.two; omega
  intro Q hQ
  obtain ⟨d,T,hd,t,v⟩ := vol Q hQ
  refine ⟨d,T,hd,t,?_⟩
  intro _ ha _ hb ne
  obtain ⟨l,g,s,u⟩ := v _ ha _ hb ne
  have gl := (g c.e.m).precomp (x := 0) hc.cdφ hm
  unfold Clash.beat
  rw [← r, ← tag]
  refine ⟨_,gl,hc.tilt_gradient ((g 1).cd.differentiableAt (by simp)) _ s,Limit.matrix ?_⟩
  intro i j
  obtain ⟨p,f,ok,shot,small⟩ := u i j
  have h := aligned _ ok
  refine (hc.on h.toKeys (h.shot shot) (h.reads.mp small)).congr ?_
  filter_upwards [gl.cd_drive i j] with _ cd
  exact Ear.hear_cd cd _

end Stand

/-! ### Reading a smooth test at a kicked ray

For sampling the label functions we use kicks as point testers, not
measuring any echo. A smooth scalar response to a kicked exit has mixed
coefficient given by a covector on its motion (when the passive response
is tiny). Pairing that covector as `dtaut` reads out a derivative of
the imprint itself. Thus an undetected covector can only give a Jacobi
field momentarily vertical. And a radial Jacobi field is tested by the
*value* of the imprint.
-/

namespace Point

structure Dart (x : HC E) (a : E) : Prop where
  reg : Regular duo x
  hit : Ev (vertex ∅ x = a)
  single : ∀ t, t ⊂ duo → Match t x a

namespace Dart

variable {x : HC E} {a : E}

lemma pair {y : HC F} {b : F} (h : Dart x a) (j : Dart y b) :
    Dart (x,y) (a,b) :=
  ⟨h.reg.pair j.reg,(h.hit.and j.hit).mono fun e => Prod.ext e.1 e.2,
    fun t ht => (h.single t ht).pair (j.single t ht)⟩

lemma make (reg : Regular duo x) (hit : Ev (vertex ∅ x = a))
    (l : Close (coef {0} x) 0) (r : Close (coef {1} x) 0) : Dart x a := by
  refine ⟨reg,hit,?_⟩
  intro t h u hu
  have q : u ∈ duo.powerset := Finset.mem_powerset.mpr (hu.trans h.1)
  rw [show duo.powerset = {∅,{0},{1},duo} by decide] at q
  simp only [Finset.mem_insert,Finset.mem_singleton] at q
  rcases q with rfl|rfl|rfl|rfl
  · simp only [coef_empty]
    exact .of_ev hit
  · simp only [coef_const, Finset.singleton_nonempty]
    exact l
  · simp only [coef_const, Finset.singleton_nonempty]
    exact r
  · exact (h.2 hu).elim

lemma read (h : Dart x a) {f : E → G} (d : ContDiffAt ℝ 3 f a) :
    Close (coef duo (f x)) (fderiv ℝ f a (coef duo x)) := by
  have ne : duo.Nonempty := by decide
  have z := close_apply_top (x := x) (y := a) (f := f) ne (localJ_const (by simpa [card_duo] using d)) h.reg
    (.const a) h.single
  simp only [coef_sub, coef_const, ne, sub_zero] at z
  exact z

lemma slip (h : Dart x a) {y : HC F} {b : F} (reg : Regular duo y)
    (hit : Ev (vertex ∅ y = b)) {f : F × E → G} (d : ContDiffAt ℝ 3 f (b,a)) :
    Close (coef duo (f (y,x) - f (y,a)))
      (fderiv ℝ f (b,a) (0,coef duo x)) := by
  have ne : duo.Nonempty := by decide
  have cd := localJ_const (s := duo) (m := duo.card + 1)
    (f := f) (a := (b,a)) (by simpa [card_duo] using d)
  have cd := cd.move ((Close.of_ev hit).pair (.refl a))
  have t := close_apply_top (x := (y,x)) (y := (y,a)) (f := f)
    ne cd (reg.pair h.reg) (reg.pair (.const a))
    (fun _ ht => Match.pair .rfl (h.single _ ht))
  refine t.trans (.of_ev ?_)
  filter_upwards [hit] with i e
  rw [coef_sub,coef_pair,coef_pair,coef_const ne,Prod.mk_sub_mk,sub_self,sub_zero]
  change fderiv ℝ f (vertex ∅ y,a) _ = _
  rw [e]

end Dart

def origin (p : Passage) : Z := (0,p.z)

def endpt (p : Passage) (g : Met) := ray g p.A p.z p.B

def Jac (p : Passage) (g : Met) (v : Phase) := phaseD (ray g) p.A p.z p.B v

def dx (f : Z → Phase) (p : Passage) (v : Phase) :=
  fderiv ℝ f (origin p) (0,v)

def tug (p : Passage) (g : HC Met) : Hy Phase := coef duo (endpt p g)

structure Flight (p : Passage) (g : HC Met) : Prop where
  root : Ev (vertex ∅ g = p.g)
  lives : Ev (OnCube duo (Lives g p.A p.z p.B))

structure Ping (p : Passage) (g : HC Met) (s : Hy (Z → ℝ)) extends Flight p g where
  strike : ∃ (r : ℕ) (m : HC Met) (f : Exit), Strike p r g m f s

variable {p : Passage} {g : HC Met} {s : Hy (Z → ℝ)} {f : Exit}

/-- Value and derivative imprint. -/
structure Ink (p : Passage) (g : HC Met) (s : Hy (Z → ℝ)) : Prop where
  dart : Dart (endpt p g) (endpt p p.g)
  val : Close ((Real.sqrt K)⁻¹ * s (origin p)) (-taut (endpt p p.g) (tug p g))
  deriv (v : Phase) :
    Close ((Real.sqrt K)⁻¹ * fderiv ℝ s (origin p) (0,v)) (-dtaut (Jac p p.g v) (tug p g))

lemma Dart.congr {x y : HC E} {a : E} (h : Dart x a) (e : Ev (OnCube duo (x = y))) :
    Dart y a :=
  ⟨h.reg.congr e, ((ev_cube.mp e ∅ (by simp)).and h.hit).mono fun r => r.1.symm.trans r.2,
    fun t ht => (((Match.of_ev e).symm).subset ht.1).trans (h.single t ht)⟩

lemma coef_dx [UIdx] {t : Finset ℕ}
    {u : Cu (Z → Phase)} (d : OnCube t (DifferentiableAt ℝ u (origin p))) (v : Phase) :
    dx (coef t u) p v = coef t (dx u p v) := by
  rw [dx, fderiv_coef d]
  exact (coef_map t (ContinuousLinearMap.apply ℝ Phase ((0:ℝ),v)) (fderiv ℝ u (origin p))).symm

lemma tiny_dx {f : Hy (E → F)} {x : E} (h : JSmall 1 f x) (v : E) :
    Close (fderiv ℝ f x v) 0 :=
  close_zero.mpr (((h.deriv (m := 0)).app
    (.of_jet (.const (.const ‖v‖)))).value.2 (Or.inl trivial))

lemma contact_diff {A B : Z → Phase} {s : Z → ℝ}
    (dA : DifferentiableAt ℝ A (origin p)) (dB : DifferentiableAt ℝ B (origin p))
    (d : DifferentiableAt ℝ ((fun y => -taut (A y) (B y)) - s) (origin p)) (v : Phase) :
    fderiv ℝ ((fun y => -taut (A y) (B y)) - s) (origin p) (0,v) =
      -(taut (A (origin p)) (dx B p v) + taut (dx A p v) (B (origin p))) -
        fderiv ℝ s (origin p) (0,v) := by
  let S y := - tautB (A y) (B y)
  have ds := ((tautB.hasFDerivAt.comp _ dA.hasFDerivAt).clm_apply dB.hasFDerivAt).neg
  have ds' : DifferentiableAt ℝ S (origin p) := ds.differentiableAt
  change DifferentiableAt ℝ (S - s) _ at d
  have d' : DifferentiableAt ℝ s (origin p) := by simpa using ds'.sub d
  exact DFunLike.congr_fun (ds.sub d'.hasFDerivAt).fderiv (0,v)

lemma bend {y : HC Phase} {z : Phase}
    (dv : Dart (endpt p g) (endpt p p.g)) (dj : Dart y z)
    (eq : Ev (OnCube duo (taut (endpt p g) y = taut (endpt p p.g) z))) :
    Close 0 (taut (endpt p p.g) (coef duo y) + taut (tug p g) z) := by
  let L := tautB
  let F (p : Phase × Phase) := L p.1 p.2
  have h := (dv.pair dj).read (f := F) (by unfold F; fun_prop)
  have d := (L.hasFDerivAt.comp (endpt p p.g,z) (hasFDerivAt_fst ..)).clm_apply
    (hasFDerivAt_snd ..)
  refine (Close.of_ev ?_).trans (h.trans (Close.of_ev ?_))
  · filter_upwards [eq] with i e
    exact (coef_const (by decide : duo.Nonempty) _).symm.trans (coef_congr e).symm
  · exact .of_forall (by
      intro
      rw [coef_pair]
      exact DFunLike.congr_fun d.fderiv _)

theorem Ping.ink (h : Ping p g s) : Ink p g s := by
  obtain ⟨r,m,f,b⟩ := h.strike
  have n := b.regular 1
  have d : Ev (OnCube duo (DifferentiableAt ℝ f (origin p))) := by
    filter_upwards [n.cd] with i hi
    exact fun _ j => (hi j).differentiableAt (by simp)
  have e : Ev (OnCube duo (f (origin p) = endpt p g)) := by
    filter_upwards [b.like'] with i hi
    intro _ j
    simpa [trueExit,endpt,origin] using (hi j).self_of_nhds.1
  have r₀ : Ev (vertex ∅ (f (origin p)) = endpt p p.g) := by
    filter_upwards [ev_cube.mp e ∅ (by simp), h.root] with i hi eq
    exact hi.trans (congrArg (endpt p) eq)
  have end_eq : Ev (coef duo f (origin p) = tug p g) := by
    filter_upwards [e] with _ ei
    exact (coef_apply ..).trans (coef_congr ei)
  have small {t} (k : JSmall 1 (coef t f) (origin p)) : Close (coef t (f (origin p))) 0 :=
    (Close.of_ev (.of_forall (coef_apply t f (origin p)).symm)).trans
      (close_zero.mpr (k.value.2 trivial))
  have dv := (Dart.make n.val r₀ (small (b.left 1)) (small (b.right 1))).congr e
  refine ⟨dv, ?_, ?_⟩
  · symm
    refine (Close.of_ev ?_).trans (show Close (imprint f (origin p)) _ from (b.error 0).value.2 trivial)
    filter_upwards [r₀,end_eq] with i a t
    rw [← t, ← a]
    rfl
  intro v
  have r₁ : Ev (OnCube duo (dx f p v = Jac p g v)) := by
    filter_upwards [d,b.like'] with i hi k
    intro _ j
    let L := ContinuousLinearMap.inr ℝ ℝ Phase
    have t : f ∘ L =ᶠ[𝓝 p.z] (fun z => ray g p.A z p.B) := by
      filter_upwards [k j] with z hz
      simpa [trueExit,L] using hz.1
    have q := ((hi j).hasFDerivAt.comp p.z L.hasFDerivAt).fderiv
    exact DFunLike.congr_fun (q.symm.trans t.fderiv_eq) v

  have rr : Ev (dx (vertex ∅ f) p v = Jac p p.g v) := by
    filter_upwards [ev_cube.mp r₁ ∅ (by simp), h.root] with _ k l
    exact k.trans (congrArg (fun g => Jac p g v) l)
  have small' {t} (k : JSmall 1 (coef t f) (origin p)) (ht : t ⊆ duo) :
      Close (coef t (dx f p v)) 0 := by
    refine (Close.of_ev ?_).trans (tiny_dx k (0,v))
    filter_upwards [d] with i hi
    exact (coef_dx (fun _ j => hi (j.trans ht)) v).symm
  have dj : Dart (dx f p v) (Jac p p.g v) :=
    .make ((n.deriv (m := 0)).val.app (.const _)) rr
      (small' (b.left 1) (by decide)) (small' (b.right 1) (by decide))
  have live : Lives p.g p.A p.z p.B := by
    obtain ⟨_,l,r⟩ := ((ev_cube.mp h.lives ∅ (by simp)).and h.root).exists
    rw [← r]
    exact l
  have ta : Ev (OnCube duo (taut (endpt p g) (dx f p v) = taut (endpt p p.g) (Jac p p.g v))) := by
    filter_upwards [h.lives,r₁] with _ l k
    intro _ j
    rw [k j]
    exact ((l j).taut_ray v).trans (live.taut_ray v).symm
  have bend := bend dv dj ta
  -- -dtaut - s = derivative error + (bend)
  refine Close.symm ?_
  refine (Close.of_ev ?_).trans
    ((((tiny_dx (b.error 1) (0,v)).add bend.symm).add
      (.refl ((Real.sqrt K)⁻¹ * fderiv ℝ s (origin p) (0,v)))).trans
      (Close.of_ev (.of_forall (by intro; rw [add_zero,zero_add]))))
  filter_upwards [d, r₀, rr, end_eq, (b.error 1).cd, n.cd] with _ d' a j k c cf
  have e := contact_diff
    (show DifferentiableAt ℝ (vertex ∅ f) (origin p) from d' (by simp))
    (show DifferentiableAt ℝ (coef duo f) (origin p) from
      (coef_cd cf).differentiableAt (by simp)) (c.differentiableAt (by simp)) v
  change vertex ∅ f (origin p) = _ at a
  rw [a, j, k, coef_dx d', fderiv_const_smul_field, Pi.smul_apply, smul_apply, smul_eq_mul] at e
  erw [e, dtaut]
  abel

lemma signal_lim {r : ℕ} {l : Spark E} {z : E} {B : M2}
    (h : l.Glow 1 r z B) (v : E) :
    Limit (l.drive r 0 0 (0,z)) l.c.re ∧
    Limit (K⁻¹ * fderiv ℝ (l.drive r 0 0) (0,z) (0,v))
      (-fderiv ℝ l.phase (0,z) (0,v) * l.c.im) := by
  have c := h.value 0 0
  simp at c
  have e : Ev ((l.phase ∘ resize r) (0,z) = 0) := .of_forall (by simp [h.zero])
  refine ⟨c.re.congr (e.mono fun ei => (Spark.signal_eq K ei).symm), ?_⟩
  obtain ⟨b,hb⟩ := Limit.exists_of_bound (Budget.bound_base.mp
    (Spark.jet_d (m := 0) (h.jet 0 0) (0,v)).val)
  let d := fderiv ℝ l.phase (0,z) (0,v)
  have t := ((Limit.const (-d)).mul (c.map Complex.continuous_im.continuousAt)).add
    (Spark.inv_freq.mul hb.re)
  rw [zero_mul,add_zero] at t
  refine t.congr ?_
  filter_upwards [e,(h.jet 0 0).cd] with _ ei ai
  let L := Spark.resizeL (E := E) r
  have he : resize (E := E) r = L := funext fun _ => (Spark.resizeL_apply ..).symm
  have cd : DifferentiableAt ℝ l.phase (resize r (0,z)) := by
    rw [Spark.resize_slice]
    exact h.cd.differentiableAt (by simp)
  change _ = K⁻¹ *
    Spark.d (0,v) (Spark.signal K (l.phase ∘ resize r) (l.amp 0 0)) (0,z)
  rw [he] at ei cd ⊢
  rw [Spark.d_signal K (cd.comp _ L.differentiableAt)
    (ai.differentiableAt (by simp)),Spark.signal_eq K ei,Spark.update,
    Spark.d_comp L cd,← he,Spark.resize_slice,Spark.resize_slice]
  simp [Spark.d,d]
  have := Spark.freq_pos.ne'
  field_simp

variable {α : Type*} {a : Target α}

structure Blind (p : Passage) (a : Target α) (v : Phase) : Prop where
  flight {x} : a.ok x → Flight p (a.g x)
  mute {x} : a.ok x → Dart (endpt p (a.g x)) (endpt p p.g) →
    (a.small x ↔ Dim (-dtaut (Jac p p.g v) (tug p (a.g x))))

namespace Blind

variable {v : Phase} (h : Blind p a v)
include h

lemma off (x) (f : Exit) (ok : a.ok x)
    (strike : Strike p a.r (a.g x) (a.m x) f 0) : a.small x := by
  have ink := Ping.ink ⟨h.flight ok,_,_,_,strike⟩
  apply (h.mute ok ink.dart).mpr
  apply Dim.zero.close
  simpa using (ink.deriv v).symm

lemma radial_tiny {g : HC Met} {c : ℝ} {x} (ok : a.ok x)
    (t : Dim (-dtaut (Jac p p.g v) (tug p g)))
    (e : v = c • radial p.z) (ne : c ≠ 0) :
    Dim (-taut (endpt p p.g) (tug p g)) := by
  have live : Lives p.g p.A p.z p.B := by
    obtain ⟨_,l,r⟩ := ((ev_cube.mp (h.flight ok).lives ∅ (by simp)).and (h.flight ok).root).exists
    rw [← r]
    exact l
  have q (w : Phase) :
      -dtaut (Jac p p.g v) w = c * -taut (endpt p p.g) w := by
    rw [e,Jac,map_smul,live.phaseD_radial,dtaut_eq,map_smul,smul_apply,← dtaut_eq]
    simp [dtaut,taut,radial,endpt]
  simp only [q] at t
  exact (dim_coeff ne).mp t

lemma pair {U : Set X} (vol : Volley p a U) {q r} (hq : q ∈ U) (hr : r ∈ U) (ne : q ≠ r) :
    p.slope (q-r) v = 0 ∧ ∀ c : ℝ, v = c • radial p.z → c = 0 := by
  classical
  obtain ⟨d,T,pos,-,res⟩ := vol h.off {q,r} (by simp [Set.insert_subset_iff,hq,hr])
  obtain ⟨l,glow,grad,menu⟩ := res q (by simp) r (by simp) ne
  obtain ⟨x,f,ok,strike,small⟩ := menu 0 0
  have ink := Ping.ink ⟨h.flight ok,_,_,_,strike⟩
  have t := (h.mute ok ink.dart).mp small
  obtain ⟨lval,ld⟩ := signal_lim (glow 1) v
  constructor
  · have z := ld.unique (Spark.inv_freq.mul (clear_sqrt (t.close (ink.deriv v))))
    rw [mul_zero,grad,← smul_sub] at z
    have eq : p.slope (d • (q-r)) v = d * p.slope (q-r) v :=
      smul_dotProduct ..
    rwa [mul_eq_zero, or_iff_left (glow 1).im, neg_eq_zero, eq,
      mul_eq_zero, or_iff_right pos.ne'] at z
  · intro c e
    by_contra ne
    exact (glow 1).re (lval.unique (clear_sqrt ((h.radial_tiny ok t e ne).close ink.val)))

theorem cap {U : Set X} {G : Mat 4 4} {k : X}
    (vol : Volley p a (sky G k '' U))
    (g : Sliced G) (nk : k ≠ 0) (u : (interior U).Nonempty) :
    (phaseD (ray p.g) p.A p.z p.t v).1 = 0 ∧ ∀ c : ℝ, v = c • radial p.z → c = 0 := by
  obtain ⟨x,hx⟩ := u
  have ix := interior_subset hx
  have choose (L : X →L[ℝ] ℝ) (hL : L ≠ 0) :
      ∃ y ∈ U, sky G k y ≠ sky G k x ∧ L (sky G k y - sky G k x) ≠ 0 := by
    obtain ⟨y,hy⟩ := interior_sky_avoid g nk hL (L (sky G k x)) ⟨x,hx⟩
    obtain ⟨hu,-,e⟩ := interior_subset hy
    exact ⟨y,hu,ne_of_apply_ne L e, by rwa [map_sub, sub_ne_zero]⟩
  let w := (phaseD (ray p.g) p.A p.z p.t v).1
  let L := LinearMap.toContinuousLinearMap
    ({ toFun := fun q => q ⬝ᵥ w
       map_add' := fun _ _ => add_dotProduct ..
       map_smul' := fun _ _ => smul_dotProduct .. } : X →ₗ[ℝ] ℝ)
  have z : L = 0 := by
    by_contra ne
    obtain ⟨y,hy,hne,nn⟩ := choose L ne
    exact nn (h.pair vol ⟨_,hy,rfl⟩ ⟨_,ix,rfl⟩ hne).1
  constructor
  · exact dotProduct_self_eq_zero.mp (show w ⬝ᵥ w = 0 from DFunLike.congr_fun z w)
  let P : X →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have pn : P ≠ 0 := fun e => one_ne_zero (show (1:ℝ) = 0 from DFunLike.congr_fun e (fun _ => 1))
  obtain ⟨y,hy,hne,-⟩ := choose P pn
  exact (h.pair vol ⟨_,hy,rfl⟩ ⟨_,ix,rfl⟩ hne).2

end Blind
end Point

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Sense
