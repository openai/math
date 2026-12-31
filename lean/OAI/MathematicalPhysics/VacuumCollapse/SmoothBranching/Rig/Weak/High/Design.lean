module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Weak.High.Pair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Knot.Stability
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc

/-!
# Solving in grades (Nn)

Design of high phase targets and limiting metric profiles. The two
spanning results in `Hb.Knot.Span` are dual statements at individual
grades. We first give a mechanism `fill` to assemble grades (with smooth
parameters) when we can realize pure-grade tests from those span theorems.
We apply it in two settings:

* Write residual: phase high parts, constant along generators; and a
  polynomial quotient adjustment away from the constant term.
* Physical metric: high part of the gauge (chart); and plane waves
  realizable as jets through the requested degree by WaveDesign.

Then we solve simultaneously, with link phases and single phases of
emitters (including choice of special conformal knob to ensure projection
at crossings). See `target` (before tiny-site beam choices) and `palette`
(after). `Score` and `Palette` collect the identities we'll use around a
trial to prove convergence of rows.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Weak.High

set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open Hb Code _root_.Matrix _root_.Set _root_.Filter Taylor
open scoped Matrix.Norms.Elementwise _root_.ContDiff Topology
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

/-! ## Graded spanning, in families -/

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma fill {κ : Type} [DecidableEq κ]
    (I : Finset ℕ) (s : ℕ → Finset κ)
    (P : (E → κ → ℝ) → Prop) (zero : P 0)
    (plus : ∀ f g, P f → P g → P (f+g))
    (congr : ∀ f g, P f → (∀ h, ∀ k ∈ I, ∀ m ∈ s k, f h m = g h m) → P g)
    (span : ∀ k ∈ I, ∀ (L : Module.Dual ℝ (s k → ℝ)),
      (∀ v, (∀ a : E → ℝ, ContDiff ℝ ∞ a →
        P (fun h m => if hm : m ∈ s k then a h * v ⟨m, hm⟩ else 0)) → L v = 0) →
      ∀ v, L v = 0)
    (f : E → κ → ℝ) (hf : ∀ m, ContDiff ℝ ∞ (fun h => f h m)) : P f := by
  let R k (v : s k → ℝ) := ∀ a : E → ℝ, ContDiff ℝ ∞ a →
    P (fun h m => if hm : m ∈ s k then a h * v ⟨m, hm⟩ else 0)
  have single (r : κ) (hr : r ∈ I.biUnion s) :
      P (fun h m => if r = m then f h r else 0) := by
    obtain ⟨k, hk, hm⟩ := Finset.mem_biUnion.mp hr
    let S : Submodule ℝ (s k → ℝ) :=
      { carrier := R k
        zero_mem' := show R k 0 from fun _ _ => congr _ _ zero (by intros; simp)
        add_mem' := fun {u v} hu hv a ha =>
          congr _ _ (plus _ _ (hu a ha) (hv a ha)) fun h _ _ m _ => by
            simp only [Pi.add_apply]; split <;> simp [mul_add]
        smul_mem' := fun c _ hu a ha =>
          congr _ _ (hu _ (ha.mul (contDiff_const (c := c)))) fun h _ _ m _ => by
            split <;> simp [mul_assoc] }
    have top : S = ⊤ := by
      rw [← Submodule.dualAnnihilator_eq_bot_iff]
      refine bot_unique fun L hL => show L = 0 from ?_
      exact LinearMap.ext (span k hk L ((Submodule.mem_dualAnnihilator L).mp hL))
    have h : R k (fun i => if r = i then 1 else 0) :=
      by change (fun i => if r = i.val then 1 else 0) ∈ S; rw [top]; trivial
    refine congr _ _ (h _ (hf r)) fun _ _ _ m _ => ?_
    by_cases e : r = m
    · subst m; simp [hm]
    · simp [e]
  have allIt (u : Finset κ) (hu : u ⊆ I.biUnion s) :
      P (fun h m => ∑ r ∈ u, if r = m then f h r else 0) := by
    induction u using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact zero
    | insert _ _ hr ih =>
      obtain ⟨a, b⟩ := Finset.insert_subset_iff.mp hu
      simp only [Finset.sum_insert hr]
      exact plus _ _ (single _ a) (ih b)
  exact congr _ _ (allIt _ (Finset.Subset.refl _)) fun h k hk m hm => by
    simp [Finset.mem_biUnion.mpr ⟨k, hk, hm⟩]

open Function
variable {n k : ℕ}

@[expose] public section

lemma single_coeff (f : V n → F) (i : Fin n) : coeff f {i} = pd i f 0 := by
  simp [coeff]; rfl

lemma cd_nat {f : E → F} (hf : ContDiff ℝ ∞ f) (x : E) (k : ℕ) :
    ContDiffAt ℝ k f x := hf.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)

/-- No terms below grade two. -/
structure HighPart (f : E → V n → F) : Prop where
  cd : ContDiff ℝ ∞ (uncurry f)
  z : ∀ h, f h 0 = 0
  d : ∀ h, fderiv ℝ (f h) 0 = 0

namespace HighPart

variable {f g : E → V n → F}

lemma fiber (hf : HighPart f) (h : E) : ContDiff ℝ ∞ (f h) :=
  hf.cd.comp (contDiff_const.prodMk contDiff_id)

lemma diff (hf : HighPart f) (h x) : DifferentiableAt ℝ (f h) x :=
  (hf.fiber h).differentiable (by simp) x

lemma grd (hf : HighPart f) (h) : grad (f h) 0 = 0 := funext fun i => by
  simp [grad, pd, hf.d]

lemma low (hf : HighPart f) (h) (m : DKey n) (hm : m.card ≤ 1) : coeff (f h) m = 0 := by
  rcases Nat.eq_zero_or_pos m.card with he|he
  · rw [Multiset.card_eq_zero.mp he, coeff_empty, hf.z]
  obtain ⟨i, rfl⟩ := Multiset.card_eq_one.mp (show m.card = 1 by omega)
  rw [single_coeff, pd, hf.d]; rfl

lemma zero : HighPart (fun (_ : E) (_ : V n) => (0 : F)) :=
  ⟨contDiff_const, fun _ => rfl, by simp⟩

lemma add (hf : HighPart f) (hg : HighPart g) :
    HighPart (fun h x => f h x + g h x) :=
  ⟨hf.cd.add hg.cd, by simp [hf.z, hg.z], fun _ => by
    rw [fderiv_fun_add (hf.diff ..) (hg.diff ..), hf.d, hg.d, add_zero]⟩

lemma comp (hf : HighPart f) (L : V k →L[ℝ] V n) :
    HighPart (fun h x => f h (L x)) :=
  ⟨hf.cd.comp (contDiff_fst.prodMk (L.contDiff.comp contDiff_snd)),
    by simp [hf.z], fun _ => by
    rw [fderiv_fun_comp _ (hf.diff ..) L.differentiableAt, map_zero, hf.d]
    rfl⟩

lemma of_low (hf : ContDiff ℝ ∞ (uncurry f))
    (low : ∀ h (m : DKey n), m.card ≤ 1 → coeff (f h) m = 0) : HighPart f := by
  refine ⟨hf, fun h => by rw [← coeff_empty (f := f h), low _ _ (by simp)], fun h =>
    ContinuousLinearMap.ext fun v => ?_⟩
  simp [fderiv_apply_eq_sum_pd, ← single_coeff, low]

lemma hom (hk : 2 ≤ k) (hf : ContDiff ℝ ∞ (uncurry f)) (p : ∀ h, IsHom k (f h)) :
    HighPart f := of_low hf (fun h _ hm => (p h).coeff_zero (by omega))

lemma const (hk : 2 ≤ k) {q : V n → F} (hq : IsHom k q) :
    HighPart (fun (_ : E) x => q x) := hom hk (hq.contDiff.comp contDiff_snd) fun _ => hq

end HighPart

variable {j : Job}

def dial (h : H j) (r : Row) := if hr : r ∈ highs j then h ⟨r, hr⟩ else 0

/-- A high part in gate coordinates, for an arm with normal `p`.
It is constant along the generators. -/
structure Generator (p : V 4) (F : E → V 4 → ℝ) extends HighPart F where
  slide : ∀ h y (t : ℝ), F h (y + t • (eta 4 *ᵥ p)) = F h y

/-- Write response of the high parts `P` at a gate (slots 0–3).
The quotient `b` is used in boosted coordinates. -/
def written (p : V 4) (P : Fin 4 → V 4 → ℝ) (b : V 4 → ℝ) (y : V 4) :=
  (∑ i, Hb.sign i * P i y) - (red ⬝ᵥ y)*(p ⬝ᵥ y) - (red ⬝ᵥ y)^2 * b y

end

variable {j : Job}

lemma dial_cd (r : Row) : ContDiff ℝ ∞ (fun h : H j => dial h r) := by
  unfold dial
  split
  · exact contDiff_apply ..
  · exact contDiff_const

/-! ## Write controls -/

namespace Write

variable {p : V 4} {P Q : E → V 4 → ℝ}

lemma zero : Generator p (fun (_ : E) _ => 0) := ⟨.zero, fun _ _ _ => rfl⟩

lemma add (hp : Generator p P) (hq : Generator p Q) :
    Generator p (fun h x => P h x + Q h x) :=
  ⟨hp.toHighPart.add hq.toHighPart, by simp [hp.slide, hq.slide]⟩

lemma power {w : V 4} (hk : 2 ≤ k) (hw : w ⬝ᵥ eta 4 *ᵥ p = 0)
    {a : E → ℝ} (ha : ContDiff ℝ ∞ a) :
    Generator p (fun h x => a h * (w ⬝ᵥ x)^k) :=
  ⟨.hom hk ((ha.comp contDiff_fst).mul ((isHom_dot_pow _).contDiff.comp contDiff_snd))
      (fun _ => (isHom_dot_pow _).const_smul _),
    by simp [dotProduct_add, dotProduct_smul, hw]⟩

-- The linear part. Here we adjust the quotient by subtracting `q`.

def response (P : Fin 4 → E → V 4 → ℝ) (q : E → V 4 → ℝ) (h : E) (y : V 4) :=
  (∑ i, Hb.sign i * P i h y) + (red ⬝ᵥ y)^2 * q h y

lemma cd {p : Fin 4 → V 4} {P : Fin 4 → E → V 4 → ℝ} {q : E → V 4 → ℝ}
    (hp : ∀ i, Generator (p i) (P i)) (hq : ContDiff ℝ ∞ (uncurry q)) (h : E) :
    ContDiff ℝ ∞ (response P q h) :=
  (ContDiff.sum fun i _ => contDiff_const.mul ((hp i).fiber h)).add
    ((isHom_dot_pow _).contDiff.mul (hq.comp (contDiff_const.prodMk contDiff_id)))

lemma prescribed {F : V 4 → ℝ} (hf : IsHom k F) (a : ℝ) (m : DKey 4) :
    coeff (fun y => a * F y) m =
      if h : m ∈ layer _ k then a * Knot.grade k F ⟨m, h⟩ else 0 := by
  simp only [← smul_eq_mul, coeff_const_smul]
  split
  · rfl
  · rename_i h
    rw [hf.coeff_zero (mem_layer.not.mp h), smul_zero]

def Hit (j : Job) (g : Gate) (f : E → DKey 4 → ℝ) : Prop :=
  ∃ (P : Fin 4 → E → V 4 → ℝ) (q : E → V 4 → ℝ),
    (∀ i, Generator (j.d.phase g (some i)) (P i)) ∧ ContDiff ℝ ∞ (uncurry q) ∧
    (∀ h, IsPoly (j.d.J-2) (q h)) ∧ (∀ h, q h 0 = 0) ∧
    ∀ h (m : DKey 4), 2 ≤ m.card → m.card ≤ j.d.J → coeff (response P q h) m = f h m

lemma hit (hj : j.Good) {g} (hg : g ∈ j.c.writes)
    (f : E → DKey 4 → ℝ) (hf : ∀ m, ContDiff ℝ ∞ (fun h => f h m)) :
    Hit j g f := by
  refine fill (Finset.Icc 2 j.d.J) (layer _) (Hit j g) ?_ ?_ ?_ ?_ f hf
  · refine ⟨_, _, fun _ => zero, contDiff_const, fun _ => .zero, fun _ => rfl, ?_⟩
    unfold response; simp
  · rintro _ _ ⟨P, q, hp, c, p, z, u⟩ ⟨P', q', hp', c', p', z', u'⟩
    refine ⟨_, fun h y => q h y + q' h y, fun i => add (hp i) (hp' i), c.add c',
      fun h => (p h).add (p' h), by simp [z, z'], fun h m hm hj => ?_⟩
    simp only [Pi.add_apply, ← u h m hm hj, ← u' h m hm hj]
    rw [← coeff_add (cd_nat (cd hp c h) _ _) (cd_nat (cd hp' c' h) _ _)]
    congr 1
    ext y
    simp only [response, mul_add, Finset.sum_add_distrib]
    ring
  · rintro _ _ ⟨P, q, hp, c, p, z, u⟩ he
    exact ⟨P, q, hp, c, p, z, fun h m l b => (u h m l b).trans
      (he h m.card (Finset.mem_Icc.mpr ⟨l, b⟩) m (mem_layer.mpr rfl))⟩
  intro k hk L hL
  obtain ⟨hk, hj'⟩ := Finset.mem_Icc.mp hk
  obtain ⟨_, d⟩ := hj.2
  refine Knot.write_span d hg hk L ?_ ?_
  · intro hk' q hq
    refine hL _ fun a ha =>
      ⟨_, fun h y => a h * q y, fun _ => zero,
        (ha.comp contDiff_fst).mul (hq.contDiff.comp contDiff_snd),
        fun h => ((hq.const_smul (a h)).isPoly.mono (by omega)),
        by simp [hq.at_zero (by omega)], fun h m _ _ => ?_⟩
    refine Eq.trans ?_ (prescribed (by
      simpa only [show 2 + (k-2) = k by omega] using (isHom_dot_pow (n := 2) red).mul hq) _ _)
    congr 1
    ext
    simp only [response, mul_zero, Finset.sum_const_zero]
    ring
  · intro i w hw
    refine hL _ fun a ha => ?_
    let P b h y := if b = i then Hb.sign i * a h * (w ⬝ᵥ y)^k else 0
    refine ⟨P, _, ?_, contDiff_const, fun _ => .zero, fun _ => rfl, fun h m _ _ => ?_⟩
    · intro b
      unfold P
      split
      · subst b; exact power hk hw (contDiff_const.mul ha)
      · exact zero
    · refine Eq.trans ?_ (prescribed (isHom_dot_pow _) _ _)
      congr 1
      ext
      simp [P, response]
      unfold Hb.sign; split <;> ring

lemma solve (hj : j.Good) {g} (hg : g ∈ j.c.writes) :
    ∃ (P : Fin 4 → H j → V 4 → ℝ) (b : H j → V 4 → ℝ),
      (∀ i, Generator (j.d.phase g (some i)) (P i)) ∧
      ContDiff ℝ ∞ (uncurry b) ∧ (∀ h, IsPoly (j.d.J-2) (b h)) ∧ (∀ h, b h 0 = 1) ∧
      ∀ h (m : DKey 4), 2 ≤ m.card → m.card ≤ j.d.J →
        coeff (written (j.d.phase g (some 0)) (fun i => P i h) (b h)) m =
          dial h (.write g m) := by
  let F (y : V 4) := (red ⬝ᵥ y)*(j.d.phase g (some 0) ⬝ᵥ y) + (red ⬝ᵥ y)^2
  have hF : IsHom 2 F := ((isHom_dot _).mul (isHom_dot _)).add (isHom_dot_pow _)
  obtain ⟨P, q, hp, c, p, z, u⟩ := hit hj hg
    (fun h m => dial h (.write g m) + coeff F m)
    (fun _ => (dial_cd _).add contDiff_const)
  refine ⟨P, fun h y => 1 - q h y, hp, contDiff_const.sub c,
    fun h => (IsPoly.const _).sub (p h), by simp [z], fun h m l r => ?_⟩
  have e : written (j.d.phase g (some 0)) (fun i => P i h) (fun y => 1-q h y) =
      fun y => response P q h y - F y := by
    ext; unfold written response F; ring
  rw [e, coeff_sub (cd_nat (cd hp c h) _ _) hF.contDiffAt, u h m l r, add_sub_cancel_right]

end Write

/-! ## Metric controls -/

namespace Gauge

open Hb.Knot EAlg

@[expose] public def response (X : V 4 → V 4) (p : Profile) (y : V 4) : Mat 4 4 :=
  Cyl.met p.wave y + lie X y

lemma component (X : V 4 → V 4) (i j y) :
    lie X y i j = eta 4 j j * pd i X y j + eta 4 i i * pd j X y i := by
  simp [lie, jacmat, eta, mul_comm]

lemma hom {X} (hx : IsHom (k+1) X) (i j) : IsHom k (fun y => lie X y i j) := by
  simp only [component]
  exact (((hx.pd i).apply j).const_smul _).add (((hx.pd j).apply i).const_smul _)

lemma lie_add {X Y} {y} (dx : DifferentiableAt ℝ X y) (dy : DifferentiableAt ℝ Y y) :
    lie (X+Y) y = lie X y + lie Y y := by
  ext
  simp only [Matrix.add_apply, component, pd_add dx dy, Pi.add_apply]; ring

lemma lie_zero (y) : lie 0 y = 0 := by
  ext; simp [component, pd_zero]

lemma lie_smul (X) (a : ℝ) (y) : lie (a • X) y = a • lie X y := by
  ext
  simp only [Matrix.smul_apply, smul_eq_mul, component, pd_const_smul, Pi.smul_apply]; ring

lemma cd [Profile.WaveTheory] {X} (c : ContDiff ℝ ∞ X)
    {p : Profile} (hp : p.Good) (i j) : ContDiff ℝ ∞ (fun y => response X p y i j) := by
  simp only [response, Cyl.met, Matrix.add_apply, mat_apply, component]
  exact ((contDiff_apply ..).comp hp.cd_wave).add
    ((contDiff_const.mul ((contDiff_apply ..).comp (c.pd i (by simp)))).add
      (contDiff_const.mul ((contDiff_apply ..).comp (c.pd j (by simp)))))

def Hit (J : ℕ) (A : Set (V 3)) (f : E → MKey → ℝ) : Prop :=
  ∃ X : E → V 4 → V 4, ∃ p : E → Profile,
    HighPart X ∧ (∀ h, IsPoly (J+1) (X h)) ∧
    Profile.Family p univ ∧ (∀ h, (p h).Support A) ∧
    ∀ h i j (m : DKey 4), 1 ≤ m.card → m.card ≤ J → (i, j, m) ∈ metricRows m.card →
      coeff (fun y => response (X h) (p h) y i j) m = f h (i, j, m)

lemma degree {i j m} (hm : (i, j, m) ∈ metricRows k) : m.card = k :=
  (metricRows_spec k).1.1 _ _ _ hm

-- One homogeneous mode can only hit readings from its own layer.

lemma projectGrade {g} (a : ℝ) (i j) (hf : IsHom k (fun y : V 4 => g y i j))
    (m : DKey 4) (hm : (i, j, m) ∈ metricRows m.card) :
    a * coeff (fun y => g y i j) m =
      if h : (i, j, m) ∈ metricRows k then a * pick k (mjet g) ⟨_, h⟩ else 0 := by
  split
  · rfl
  · rename_i h
    rw [hf.coeff_zero (by rintro rfl; contradiction), mul_zero]

variable [Profile.WaveTheory] [Profile.WaveDesign]

lemma plane {A} {J : ℕ} {w} (hu : rad w = 1) (hw : w ∈ interior A)
    (hk : k ≤ J) {B} (ht : TT w B) :
    ∃ p : Profile, p.Good ∧ p.Support A ∧
      ∀ i j (m : DKey 4), m.card ≤ J →
        coeff (fun y => Cyl.met p.wave y i j) m =
        coeff (fun y => ((tx 1 (-w) ⬝ᵥ y)^k • B) i j) m := by
  have eq := mat_ten_of_isSymm ht.sym
  have tt : Pulse.TT w (ten B) := by
    constructor <;> rw [eq]
    · ext i; simp [Pulse.e₀, mulVec, tx_single_zero, ht.time]
    · exact ht.transverse
    · exact ht.trace
  obtain ⟨p, hp, hs, cut⟩ := Profile.plane_jet J hk hu hw tt
  refine ⟨p, hp, hs, fun i j m l => ?_⟩
  unfold Profile.U at cut
  have co := congrFun (congrArg (fun f => coeff f m) cut) (ix i j)
  rw [coeff_cut, ite_eq_left l, ← coeff_apply (cd_nat hp.cd_wave _ _),
    ← coeff_apply ((isHom_dot_pow _).smul_const _).contDiffAt] at co
  refine co.trans ?_
  simp only [← mat_apply, map_smul, eq]

lemma hit {J : ℕ} {A} (hA : Beam A)
    (f : E → MKey → ℝ) (hf : ∀ m, ContDiff ℝ ∞ (fun h => f h m)) :
    Hit J A f := by
  refine fill (Finset.Icc 1 J) metricRows (Hit J A) ?_ ?_ ?_ ?_ f hf
  · refine ⟨fun _ => 0, fun _ => 0, .zero, fun _ => .zero, .zero, fun _ => .zero, ?_⟩
    simp [response, lie_zero, Profile.wave_zero, Cyl.met]
  · rintro _ _ ⟨X, p, hx, c, hp, s, u⟩ ⟨Y, q, hy, d, hq, t, v⟩
    refine ⟨X+Y, p+q, hx.add hy, fun h => (c h).add (d h),
      hp.add hq, fun h => (s h).add (t h), fun h i j m l r hm => ?_⟩
    have gp := hp.good _ (mem_univ h)
    have gq := hq.good _ (mem_univ h)
    simp only [Pi.add_apply, ← u h i j m l r hm, ← v h i j m l r hm]
    rw [← coeff_add (cd_nat (cd (hx.fiber h) gp i j) _ _) (cd_nat (cd (hy.fiber h) gq i j) _ _)]
    congr 1
    ext y
    simp only [response, Cyl.met, Profile.wave_add gp gq, Pi.add_apply, map_add,
      lie_add (hx.diff h y) (hy.diff h y), Matrix.add_apply]
    ring
  · rintro _ _ ⟨X, p, hx, c, hp, s, u⟩ he
    exact ⟨X, p, hx, c, hp, s, fun h i j m l r hm => (u h i j m l r hm).trans
      (he h m.card (Finset.mem_Icc.mpr ⟨l, r⟩) _ hm)⟩
  intro k hk L hL
  obtain ⟨hk, hj⟩ := Finset.mem_Icc.mp hk
  refine metric_span hk L ?_ ?_
  · intro X hx
    refine hL _ fun a ha =>
      ⟨fun h => a h • X, fun _ => 0,
        .hom (show 2 ≤ k+1 by omega) ((ha.comp contDiff_fst).smul
          (hx.contDiff.comp contDiff_snd)) (fun _ => hx.const_smul _),
        fun h => (hx.const_smul (a h)).isPoly.mono (by omega),
        .zero, fun _ => .zero, fun h i j m _ _ hm => ?_⟩
    refine Eq.trans ?_ (projectGrade (a h) i j (hom hx i j) m hm)
    simp only [response, lie_smul, Profile.wave_zero, Cyl.met, Pi.zero_apply, map_zero,
      zero_add, Matrix.smul_apply, coeff_const_smul]
    rfl
  · intro _
    obtain ⟨w, huw, hw⟩ := hA
    refine ⟨w, huw, ?_⟩
    filter_upwards [isOpen_interior.mem_nhds hw] with w hw hu B ht
    obtain ⟨p, hp, hs, c⟩ := plane hu hw hj ht
    refine hL _ fun a ha =>
      ⟨fun _ => 0, fun h => a h • p, .zero, fun _ => .zero,
        hp.family.smul ha.continuous.continuousOn, fun _ => hs.smul _,
        fun h i j m _ hj hm => ?_⟩
    refine Eq.trans ?_ (projectGrade (a h) i j ((isHom_dot_pow _).smul_const (B i j)) m hm)
    rw [← c i j m hj]
    simp only [response, lie_zero, add_zero, Profile.wave_smul, Cyl.met, Pi.smul_apply,
      map_smul, Matrix.smul_apply, coeff_const_smul]
    rfl

end Gauge

/-! ## Coordinate correction and arm extension -/

open Coord

def applyConn (Γ : T3 4) : V 4 →L[ℝ] V 4 →L[ℝ] V 4 :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp
      (LinearMap.mk₂ ℝ (fun v w i => ∑ j, ∑ k, Γ i j k * v j * w k)
        (by intros; ext; simp [mul_add, add_mul, Finset.sum_add_distrib])
        (by
          intros; ext
          simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          congr 1; ext; congr 1; ext; ring)
        (by intros; ext; simp [mul_add, Finset.sum_add_distrib])
        (by
          intros; ext
          simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          congr 1; ext; congr 1; ext; ring)))

@[expose] public section

/-- Quadratic normal-coordinate correction. -/
def bend (Γ : T3 4) (v : V 4) : V 4 :=
  (2:ℝ)⁻¹ • fun i => ∑ j, ∑ k, Γ i j k * v j * v k

lemma bend_cd : ContDiff ℝ ∞ (uncurry bend) := by
  unfold uncurry bend
  fun_prop

lemma bend_hom (Γ) : IsHom 2 (bend Γ) :=
  (IsHom.id.bilinear (applyConn Γ) IsHom.id).const_smul _

lemma bend_deriv [CurvatureAPI] {g : Bichar.Met} {x} (hg : IsMetricAt 1 g x) (v w) :
    fderiv ℝ (bend (christ g x)) v w = christApply g x v w := by
  change fderiv ℝ ((2:ℝ)⁻¹ • fun v => applyConn (christ g x) (id v) (id v)) v w = _
  rw [fderiv_const_smul_field, Pi.smul_apply, (applyConn _).fderiv_of_bilinear
    differentiableAt_id differentiableAt_id, fderiv_id]
  change (2:ℝ)⁻¹ • (christApply g x v w + christApply g x w v) = _
  rw [CurvatureAPI.christApply_symm hg w, ← two_smul ℝ, smul_smul,
    inv_mul_cancel₀ two_ne_zero, one_smul]

def covector (M : Mat 4 4) (p : V 4) := Mᵀ⁻¹ *ᵥ p

/-- Chamber expression for a high part with the given normal. -/
def ambient (Γ : T3 4) (M : Mat 4 4) (p : V 4) (F : V 4 → ℝ) (y : V 4) : ℝ :=
  F (M⁻¹ *ᵥ y) + covector M p ⬝ᵥ bend Γ y

lemma HighPart.ambient {P : E → V 4 → ℝ} (hp : HighPart P) (Γ M p) :
    HighPart (fun h => ambient Γ M p (P h)) :=
  (hp.comp (mulVecB (M⁻¹))).add (.const le_rfl ((bend_hom Γ).clm (dotProductB (covector M p))))

end

-- Project along null lines back to the frame's horizontal slice.

def foot (l : V 4) : V 4 →L[ℝ] V 3 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun y => sp (y - (y 0 / l 0) • l)
    map_add' := by
      intros; simp [add_div, add_smul, sp_sub, sp_add]; abel
    map_smul' := by intros; simp [mul_div_assoc, mul_smul, ← smul_sub, sp_smul]
  }

lemma foot_slice (l y) : foot l (tx 0 y) = y := by
  change sp (tx 0 y - (0 / l 0) • l) = y
  simp

lemma foot_zero {l : V 4} (hl : l 0 ≠ 0) : foot l l = 0 := by
  change sp (l - (l 0 / l 0) • l) = _
  simp [hl]

lemma foot_kernel {l : V 4} (hl : l 0 ≠ 0) {y} (h : foot l y = 0) :
    ∃ t : ℝ, y = t • l := by
  let u := y - (y 0 / l 0) • l
  have hu : u 0 = 0 := by simp [u, div_mul_cancel₀ _ hl]
  refine ⟨_, sub_eq_zero.mp (show u = 0 from ?_)⟩
  rw [← tx_sp u, hu, show sp u = 0 from h, tx_zero_zero]

lemma vertical {p} (hp : PastNull p) : (eta 4 *ᵥ p) 0 ≠ 0 := by
  simp [eta_mulVec_apply, hp.1.ne']

lemma foot_tilt {g M b p} (hg : Sliced g) (ht : Tetrad g M b) (hp : PastNull p) :
    Injective ((foot (eta 4 *ᵥ p)).comp ((mulVecB (M⁻¹)).comp hor)) := by
  let l := eta 4 *ᵥ p
  have hl : bil (eta 4) l l = 0 := by
    unfold l bil
    rw [mulVec_mulVec, eta_mul_eta, one_mulVec, dotProduct_comm]; exact hp.2
  refine (injective_iff_map_eq_zero _).mpr fun y h => ?_
  obtain ⟨r, hr⟩ := foot_kernel (vertical hp) (show foot l (M⁻¹ *ᵥ tx 0 y) = 0 from h)
  have he : M *ᵥ (r • l) = tx 0 y := by
    rw [← hr, mulVec_mulVec, M.mul_nonsing_inv (isUnit_iff_ne_zero.mpr ht.orient.ne'), one_mulVec]
  suffices tx 0 y = 0 from by rw [← sp_tx 0 y, this, sp_zero]
  refine hg.spacelikeTime _ ?_ rfl
  rw [← he, ← bil_pull, ht.pull, smul_bil, bil_smul_left, bil_smul_right, hl]
  simp

/-! ## Dials and joint targets -/

def patchKeys (J : ℕ) : Finset (DKey 3) :=
  (through _ J).filter (fun m => 2 ≤ m.card)

-- Polynomial collecting high dials for spatial jets.

def patch (row : DKey 3 → Row) (h : H j) : V 3 → ℝ :=
  poly (patchKeys j.d.J) fun m => dial h (row m)

lemma patch_high (row) : HighPart (patch (j := j) row) := by
  unfold patch
  refine .of_low (ContDiff.sum fun m _ =>
    ((IsHom.mon _).contDiff.comp contDiff_snd).smul
      ((dial_cd (row m)).comp contDiff_fst)) (fun h m hm => ?_)
  simp [coeff_poly, patchKeys, show ¬2 ≤ m.card by omega]

lemma patch_coeff {row} {h : H j} {m : DKey 3} (hm : 2 ≤ m.card) (hj : m.card ≤ j.d.J) :
    coeff (patch row h) m = dial h (row m) := by
  simp [patch, coeff_poly, patchKeys, hm, hj]

@[expose] public section

-- At logic arms the knob `r` controls the baseline quadratic.

def bowl (p : V 4) (r : ℝ) (x : V 3) := -r * p 0 * (x ⬝ᵥ x)

/-- The spatial target of an arm is built from a high part `P` in gate
coordinates. -/
def qArm (j : Job) (s : Sample) (a : Arm) (P : V 4 → ℝ) (x : V 3) :=
  ambient (christ (physical s.g) (s.gate a.gate)) (s.frame a.gate)
    (j.d.normal a) P (tx 0 x)

end

def emitter (a : Arm) (r : ℝ) (h : H j) (y : V 4) : ℝ :=
  let p := j.d.normal a
  let x := foot (eta 4 *ᵥ p) y
  bowl p r x + patch (.phase a) h x

variable {s : Sample} {cross : Terminal → ℝ}

lemma normal_past (hj : j.Good) {a} (ha : a ∈ j.c.arms) : PastNull (j.d.normal a) :=
  let ⟨_, good⟩ := hj.2
  let ⟨hg, hu⟩ := j.c.mem_arms.mp ha
  good.null _ hg _ hu

lemma genEmitter {a} (hp : PastNull (j.d.normal a)) (r) :
    Generator (j.d.normal a) (emitter (j := j) a r) := by
  have q : IsHom 2 (bowl (j.d.normal a) r) :=
    (IsHom.id.bilinear dotProductB IsHom.id).const_smul (-r * j.d.normal a 0)
  refine ⟨((HighPart.const le_rfl q).add (patch_high _)).comp (foot _), ?_⟩
  simp [emitter, foot_zero (vertical hp)]

lemma Generator.goal {a : Arm} {P : H j → V 4 → ℝ} (hp : Generator (j.d.normal a) P) :
    Goal (fun h => qArm j s a (P h)) :=
  have hq : HighPart (fun h => qArm j s a (P h)) :=
    (hp.toHighPart.ambient _ _ _).comp hor
  ⟨hq.cd, hq.z, hq.grd⟩

open Bichar hiding Phase

public lemma Goal.smooth {Q : E → V 3 → ℝ} (c : Goal Q) (h) : ContDiff ℝ ∞ (Q h) :=
  c.cd.comp (contDiff_const.prodMk contDiff_id)

lemma crossing (hs : Seed j s cross) :
    ∀ᶠ r in cofinite, ∀ t ∈ j.c.terms, t.gate ∈ j.c.emitters →
      let a := Socket.arm (.into t)
      let Q := qArm j s (.into t) (emitter (j := j) (.into t) r 0)
      Bijective fun y => (phaseD (ray s.g) (stamp s a) (state s a) (cross t)
        (y, fderiv ℝ (grad Q) 0 y)).1 := by
  refine (eventually_all_finset _).mpr fun t ht => ?_
  by_cases he : t.gate ∈ j.c.emitters
  · have hg := hs.regular.tetrad _ (j.c.mem_terms.mp ht)
    have ha := j.c.into_mem_arms.mpr ht
    have hp := normal_past hs.good ha
    let p := j.d.normal (.into t)
    have hsli : Sliced (s.g (s.gate t.gate)) :=
      (hs.regular.metric _ (j.c.arm_mem_cords.mpr ha)).sliced
    let Q r := qArm j s (.into t) (emitter (j := j) (.into t) r 0)
    have c := (genEmitter hp 0).goal (s := s)
    have d : ContDiff ℝ ∞ (Q 0) := Goal.smooth c 0
    refine (project (hs.lives t ht he) (foot_tilt hsli hg hp) (show -(p 0) ≠ 0 from
      neg_ne_zero.mpr hp.1.ne') (Q := Q) (d.of_le (by decide)) ?_).mono fun _ h _ => h
    intro r x
    let y := foot (eta 4 *ᵥ p) ((s.frame t.gate)⁻¹ *ᵥ tx 0 x)
    change -r * p 0 * (y ⬝ᵥ y) + _ + _ = -0 * p 0 * (y ⬝ᵥ y) + _ + _ + _ * (y ⬝ᵥ y)
    ring
  · exact .of_forall fun _ h => (he h).elim

@[expose] public section

def linkOffset (j : Job) (s : Sample) (e : Link) (x : V 3) :=
  piece 2 (targetLink j.d 0 e) (fderiv ℝ (s.linkCoords j.d e) 0 x)

/-- Certificate for phase controls: all the grade problems solved. -/
structure Score (j : Job) (s : Sample) (Q : Socket → H j → V 3 → ℝ)
    (P : Arm → H j → V 4 → ℝ) (b : Gate → H j → V 4 → ℝ) (r : ℝ) : Prop where
  gen : ∀ a ∈ j.c.arms, Generator (j.d.normal a) (P a)
  arm : ∀ a ∈ j.c.arms, ∀ h, Q (.arm a) h = qArm j s a (P a h)
  cd : ∀ g, ContDiff ℝ ∞ (uncurry (b g))
  poly : ∀ g ∈ j.c.writes, ∀ h, IsPoly (j.d.J-2) (b g h)
  fold : ∀ g ∈ j.c.writes, ∀ h, b g h 0 = 1
  write : ∀ g ∈ j.c.writes, ∀ h (m : DKey 4), 2 ≤ m.card → m.card ≤ j.d.J →
    coeff (written (j.d.phase g (some 0)) (fun i => P (.into ⟨g, i⟩) h) (b g h)) m =
      dial h (.write g m)
  logic : ∀ a ∈ j.c.arms, a.gate ∈ j.c.emitters →
    ∀ h (m : DKey 3), 2 ≤ m.card → m.card ≤ j.d.J →
    coeff (fun y => P a h (tx 0 y) - bowl (j.d.normal a) r y) m = dial h (.phase a m)
  link : ∀ e ∈ j.c.links, ∀ h (m : DKey 3), 2 ≤ m.card → m.card ≤ j.d.J →
    coeff (fun y => Q (.link e .unstable) h y - Q (.link e .stable) h y -
      linkOffset j s e y) m = dial h (.link e m)

end

def baseLink (s : Sample) (e : Link) := quad (fderiv ℝ (dU s (.link e .stable)) 0)

def linkQ (s : Sample) (e : Link) : Hb.End → H j → V 3 → ℝ
  | .stable => fun _ => baseLink s e
  | .unstable => fun h x => baseLink s e x + linkOffset j s e x + patch (.link e) h x

lemma link_goal (e side) : Goal (linkQ (j := j) s e side) := by
  suffices h : HighPart (linkQ (j := j) s e side) from ⟨h.cd, h.z, h.grd⟩
  have hb : HighPart (linkQ (j := j) s e .stable) :=
    .const le_rfl (((IsHom.id.clm (fderiv ℝ (dU s (.link e .stable)) 0)).bilinear
      dotProductB IsHom.id).const_smul (2:ℝ)⁻¹)
  cases side
  · exact hb
  · exact (hb.add ((HighPart.const le_rfl isHom_piece).comp _)).add (patch_high _)

public lemma target (hs : Seed j s cross) :
    ∃ Q P b r, Target j s cross Q ∧ Score j s Q P b r := by
  obtain ⟨r, hr⟩ := (crossing hs).exists
  choose! W B gen cd poly fold write using fun (g : Gate) (hg : g ∈ j.c.writes) =>
    Write.solve hs.good hg
  let b g := if g ∈ j.c.writes then B g else fun _ _ => 0
  let P (a : Arm) := if a.gate ∈ j.c.writes then W a.gate (a.slot.getD 0)
    else emitter a r
  have hemit (a : Arm) (hg : a.gate ∈ j.c.emitters) : P a = emitter a r :=
    ite_eq_right fun h => (j.c.mem_emitters.mp hg).2 (j.c.mem_writes.mp h).2
  have gens (a : Arm) (ha : a ∈ j.c.arms) : Generator (j.d.normal a) (P a) := by
    unfold P
    split
    · rename_i hw
      cases a
      · exact gen _ hw _
      · exact ((j.c.mem_emitters.mp (j.c.away_mem_arms.mp ha)).2
          (j.c.mem_writes.mp hw).2).elim
    · exact genEmitter (normal_past hs.good ha) _
  let Q : Socket → H j → V 3 → ℝ
    | .arm a => fun h => qArm j s a (P a h)
    | .link e side => linkQ s e side
  refine ⟨Q, P, b, r, ⟨?_, ?_, ?_⟩, gens, fun _ _ _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (a | ⟨⟩) ha
    · exact (gens _ (j.c.arm_mem_sockets.mp ha)).goal
    · exact link_goal ..
  · intro e he h
    exact congrFun (grad_quad (symmetric_load (hs.cd _ (j.c.link_mem_sockets.mpr he))))
  · intro t ht hg
    simp only [Q, hemit (.into t) hg]
    exact hr t ht hg
  · intro g; unfold b; split
    · exact cd _ (by assumption)
    · exact contDiff_const
  · intro g hg; simpa only [b, ite_eq_left hg] using poly g hg
  · intro g hg; simpa only [b, ite_eq_left hg] using fold g hg
  · intro g hg
    simpa [b, P, hg] using write g hg
  · intro a _ hg h m l u
    simpa [hemit _ hg, emitter, foot_slice] using
      (patch_coeff (row := .phase a) (h := h) l u)
  · intro e _ h m l u
    simp only [Q, linkQ]
    convert patch_coeff l u using 2
    ext; ring

/-! ## Second stage: after choosing beams -/

@[expose] public section

def dose (ε : ℝ) := ε ^ (1.463 : ℝ)

/-- Exact expression for the boosted chart. -/
def ink (ε : ℝ) (Γ : T3 4) (M : Mat 4 4) (X : V 4 → V 4) (y : V 4) : V 4 :=
  let z := M *ᵥ y
  z - ε • bend Γ z + dose ε • (M *ᵥ X y)

def gamma (s : Sample) (a : Gate) (bg : Met) :=
  christ (physical bg) (s.gate a)

structure Palette (t : Recipe j) (b : Gate → H j → V 4 → ℝ) (r : ℝ)
    (X : Gate → H j → V 4 → V 4) : Prop where
  high : ∀ a, HighPart (X a)
  metric : ∀ a ∈ j.c.emitters, ∀ h i l (m : DKey 4), 1 ≤ m.card → m.card ≤ j.d.J →
    (i, l, m) ∈ metricRows m.card →
    coeff (fun y => Gauge.response (X a h) (t.tiny a h) y i l) m =
      dial h (.metric a i l m)
  special : ∀ a, t.special a = r
  chart : ∀ {ε h bg s}, ε ≠ 0 → t.Fits ε h bg s → ∀ a ∈ j.c.emitters, ∀ y,
    s.chart j.d a (ε • y) = s.gate a + ε • ink ε (gamma s a bg) (s.frame a) (X a h) y
  quot : ∀ {ε h bg s}, ε ≠ 0 → t.Fits ε h bg s → ∀ a ∈ j.c.writes, ∀ y,
    quotient j.d s.z a (ε • y) = b a h y

end

def inkExtra (ε : ℝ) (Γ : T3 4) (M : Mat 4 4) (X : V 4 → V 4) (y : V 4) :=
  -bend Γ (M *ᵥ y) + (ε * dose ε) • (M *ᵥ X (ε⁻¹ • y))

lemma ink_poly {k : ℕ} (hk : 2 ≤ k) {ε Γ M X} (c : IsPoly k X)
    (hx : X 0 = 0) (dx : fderiv ℝ X 0 = 0) :
    IsPolyOn ((through _ k).filter (fun m => 2 ≤ m.card)) (inkExtra ε Γ M X) := by
  have b : IsHom 2 (fun y => -bend Γ (M *ᵥ y)) :=
    ((bend_hom Γ).comp (IsHom.id.clm (mulVecB M))).neg
  refine (b.mono ?_).add ?_
  · simp [Finset.subset_iff]; intros; omega
  · have p : IsPolyOn ((through _ k).filter (fun m => 2 ≤ m.card))
        (fun y => X (ε⁻¹ • y)) := by
      refine (c.scale _).restrict fun m hm h => ?_
      simp only [Finset.mem_filter, hm, true_and] at h
      let q : HighPart (fun (_ : ℝ) => X) := ⟨c.contDiff.comp contDiff_snd,
        fun _ => hx, fun _ => dx⟩
      exact (q.comp (ε⁻¹ • ContinuousLinearMap.id ℝ _)).low 0 m (by omega)
    exact (p.clm (mulVecB M)).const_smul _

lemma coeff_cont {g : E → V n → F} (hg : ContDiff ℝ ∞ (uncurry g)) (m) :
    Continuous (fun h => coeff (g h) m) :=
  continuous_iff_continuousAt.mpr fun _ => (((tendsCAt_const tendsto_id).prodMk
    tendsCAt_id).post hg.contDiffAt).tendsto_coeff (WithTop.coe_le_coe.mpr le_top)

/-- Complete the recipe after the beam choices. -/
public lemma palette [Profile.WaveTheory] [Profile.WaveDesign]
    (hj : j.Good) {Q P b r} (score : Score j s Q P b r)
    {A} (hA : ∀ g ∈ j.c.emitters, Beam (A g)) :
    ∃ t : Recipe j, ∃ X, t.Good A ∧ Palette t b r X := by
  choose! Y p high poly fam supp hit using fun g hg => Gauge.hit (J := j.d.J) (hA g hg)
    (fun (h : H j) i => dial h (.metric g i.1 i.2.1 i.2.2))
    (fun _ => dial_cd _)
  let X g := if g ∈ j.c.emitters then Y g else fun _ _ => 0
  have ci (g) : HighPart (X g) := by
    unfold X; split
    · exact high _ (by assumption)
    · exact .zero
  let t : Recipe j := {
    tiny := p
    special := fun _ => r
    chart := fun ε g h Γ M i m => coeff (inkExtra ε Γ M (X g h)) m i
    quotient := fun ε g h => coeff (fun y => b g h (ε⁻¹ • y)) }
  refine ⟨t, X, ⟨fam, supp, ?_, ?_, ?_⟩, ci, ?_, fun _ => rfl, ?_, ?_⟩
  · intro ε g
    have c : ContDiff ℝ ∞ (fun y : (H j × T3 4 × Mat 4 4) × V 4 =>
        inkExtra ε y.1.2.1 y.1.2.2 (X g y.1.1) y.2) :=
      ((bend_cd.comp (contDiff_fst.snd.fst.prodMk
        (contDiff_fst.snd.snd.matrix_mulVec contDiff_snd))).neg).add
        ((contDiff_const (c := ε * dose ε)).smul (contDiff_fst.snd.snd.matrix_mulVec
          ((ci g).cd.comp (contDiff_fst.fst.prodMk ((contDiff_const (c := ε⁻¹)).smul contDiff_snd)))))
    exact continuous_pi fun i => continuous_pi fun m =>
      (continuous_apply i).comp (coeff_cont c m)
  · intro ε g
    exact continuous_pi fun m => coeff_cont (g := fun h y => b g h (ε⁻¹ • y))
      ((score.cd g).comp
      (contDiff_fst.prodMk ((contDiff_const (c := ε⁻¹)).smul contDiff_snd))) _
  · intro _ _ g hg h
    simp only [t, coeff_empty, smul_zero, score.fold _ hg]
  · intro g hg
    simpa only [X, ite_eq_left hg] using hit g hg
  · intro ε h bg u he fits g hg y
    let M := u.frame g
    let Γ := gamma u g bg
    have cp : IsPoly (j.d.J+1) (X g h) := by simpa [X, hg] using poly g hg h
    have e : nonlinear j.d u.z g = inkExtra ε Γ M (X g h) := by
      refine isPolyOn_poly.ext (ink_poly (Nat.le.step hj.J) cp ((ci g).z h)
        ((ci g).d h)) fun m hm => ?_
      rw [coeff_poly, ite_eq_left hm]
      obtain ⟨hu, hl⟩ := Finset.mem_filter.mp hm
      exact funext fun i => fits.chart g hg i m hl (mem_through.mp hu)
    rw [Sample.chart, ite_eq_right (j.c.mem_emitters.mp hg).2, e, inkExtra,
      mulVec_smul, (bend_hom _).scale, inv_smul_smul₀ he]
    unfold ink M Γ
    module
  · intro ε h bg u he fits g hg y
    have e : quotient j.d u.z g = fun y => b g h (ε⁻¹ • y) := by
      refine isPolyOn_poly.ext ((score.poly g hg h).scale _) fun m hm => ?_
      rw [coeff_poly, ite_eq_left hm]
      exact fits.quotient g hg m (mem_through.mp hm)
    simp only [e, inv_smul_smul₀ he]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Weak.High
