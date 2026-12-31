module

public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SmoothBranchingCx
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ground.StabRegDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX

/-!
# Fields on closed chambers

For the rank transfers (Ha5). We do the Ward algebra directly on
the space of fields on a closed chamber, without specifying any exterior
values. The differential operators (also some feedback operators) descend
to these spaces with simple smoothness-loss bookkeeping.

* `Cell K E` : fields on the chamber (all time, space in K).
* `Silk k f` : restriction of a Cᵏ field.
* `Grade P z k f` : Silk with twist (multiplier z under time shift by P).
  `Grade.extend` gives an actual twisted Cᵏ representative.
* `induce` : descend a linear operator to Cells (arbitrary Hamel extension
  among nonsmooth fields). `Action`: properties of the spacetime operator
  that ensure the induced one behaves (`Arrow`).
* `Color` : matching law between two chambers. For example, matching
  on the overlap by pulling back as a covector; see `pattern`.
* `Duo` : pairs of complex fields; `Match`: Grade on both sides and matching.
* `Twin` : two chamber operators, acting on duos; `Moves`: respects matching.

Main lemmas:

* `Lease.stable`: lift single-chamber stability to twisted fields.
  In solving on the east chamber impose homogeneous data on the rim.
* `Moves.inverts`: given this stability on two overlapping chambers, for
  an operator that respects matching, solve on matched pairs (for the east
  chamber we need to allow prescribing the field throughout the overlap,
  compatibly with the west solution).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Shuttle

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/- Local shortcuts for synthesizing module instances along the same path
as the additive instances (via AddCommGroup and, at leaves, usually
NormedAddCommGroup). Intended for these fixed towers over real coordinate
spaces; as usual, changing priorities may affect section-variable capture.
-/

namespace FastModule

attribute [scoped instance 1001] AddCommGroup.toAddCommMonoid
attribute [scoped instance 1001] NormedAddCommGroup.toAddCommGroup
attribute [scoped instance 1002] Pi.addCommGroup Prod.instAddCommGroup

@[reducible] scoped instance (priority := 1001) normed (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] : Module ℝ E := by infer_instance

@[reducible] scoped instance (priority := 1002) pi (ι E : Type*)
    [AddCommGroup E] [Module ℝ E] : Module ℝ (ι → E) := by infer_instance

end FastModule

open scoped FastInstances FastModule

open Ground Set Filter
open scoped ContDiff Topology

/-- Fields on the chamber. -/
abbrev Cell (K : Set (V 3)) (E : Type) := {x : V 4 // sp x ∈ K} → E

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K S : Set (V 3)} {n m : ℕ} {P : ℝ}

/-- Restriction from spacetime to chamber. -/
def cut (K : Set (V 3)) : Ground E →ₗ[ℝ] Cell K E where
  toFun u x := u.uncurry x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma cut_at (u : Ground E) {x : V 4} (hx : sp x ∈ K) :
    cut K u ⟨x, hx⟩ = u.uncurry x := rfl

lemma cut_ext {u v : Ground E}
    (h : ∀ x, sp x ∈ K → u.uncurry x = v.uncurry x) : cut K u = cut K v :=
  funext fun x => h _ x.property

lemma uncut {u v : Ground E} (h : cut K u = cut K v) {x : V 4} (hx : sp x ∈ K) :
    u.uncurry x = v.uncurry x :=
  congrFun h ⟨x, hx⟩

/-- Time shift of spacetime coordinates. -/
def adv (P : ℝ) (x : V 4) := x + tx P 0

lemma adv_add (P Q : ℝ) (x : V 4) : adv (P + Q) x = adv Q (adv P x) := by
  simp only [adv, add_assoc, ← tx_add, add_zero]

@[simp] lemma adv_zero (x : V 4) : adv 0 x = x := by rw [adv, tx_zero_zero, add_zero]

@[simp] lemma adv_sp (P : ℝ) (x : V 4) : sp (adv P x) = sp x := by
  rw [adv, sp_add, sp_tx, add_zero]

@[simp] lemma adv_time (P : ℝ) (x : V 4) : adv P x 0 = x 0 + P := rfl

lemma adv_cd (P : ℝ) {k : ℕ∞ω} : ContDiff ℝ k (adv P) :=
  contDiff_id.add contDiff_const

/-- Shift on spacetime fields. -/
def roll (P : ℝ) : Ground E →ₗ[ℝ] Ground E where
  toFun u t := u (t + P)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma roll_at (P) (u : Ground E) (t) : roll P u t = u (t + P) := rfl

lemma roll_uncurry (P) (u : Ground E) :
    (roll P u).uncurry = u.uncurry ∘ adv P := by
  funext x
  rw [uncurry_apply, roll_at, Function.comp_apply, uncurry_apply, adv_sp, adv_time]

lemma adv_mem {x : V 4} (hx : sp x ∈ K) (P : ℝ) :
    sp (adv P x) ∈ K := by rwa [adv_sp]

/-- Shift on chamber fields. -/
def turn (P : ℝ) : Cell K E →ₗ[ℝ] Cell K E where
  toFun f x := f ⟨_, adv_mem x.property P⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma cut_roll (P : ℝ) (u : Ground E) :
    cut K (roll P u) = turn P (cut K u) := by
  funext x
  exact congrFun (roll_uncurry ..) x

lemma turn_at (P) (f : Cell K E) {x : V 4} (hx : sp x ∈ K) :
    turn P f ⟨x, hx⟩ = f ⟨adv P x, adv_mem hx P⟩ := rfl

lemma turn_add (P Q) (f : Cell K E) : turn (P + Q) f = turn P (turn Q f) :=
  funext fun x => congrArg f (Subtype.ext (adv_add P Q x))

lemma turn_zero (f : Cell K E) : turn 0 f = f :=
  funext fun x => congrArg f (Subtype.ext (adv_zero x))

/-- Smoothness of a spacetime field along the chamber (ambient derivatives). -/
def Local (K : Set (V 3)) (n : ℕ) (u : Ground E) : Prop :=
  ∀ x, sp x ∈ K → ContDiffAt ℝ n u.uncurry x

namespace Local

variable {u v : Ground E}

lemma zero : Local K n (0 : Ground E) := fun _ _ => contDiffAt_const
lemma add (hu : Local K n u) (hv : Local K n v) : Local K n (u + v) :=
  fun _ hx => (hu _ hx).add (hv _ hx)
lemma sub (hu : Local K n u) (hv : Local K n v) : Local K n (u - v) :=
  fun _ hx => (hu _ hx).sub (hv _ hx)
lemma smul (hu : Local K n u) (a : ℝ) : Local K n (a • u) :=
  fun _ hx => contDiffAt_const.smul (hu _ hx)
lemma roll (hu : Local K n u) (P : ℝ) : Local K n (roll P u) := by
  intro x hx
  rw [roll_uncurry]
  exact (hu _ (adv_mem hx P)).comp x (adv_cd P).contDiffAt

lemma lower (hu : Local K n u) (hm : m ≤ n) : Local K m u :=
  fun _ hx => (hu _ hx).of_le (by exact_mod_cast hm)

lemma mono (hu : Local K n u) (h : S ⊆ K) : Local S n u := fun _ hx => hu _ (h hx)
lemma of_cd (hu : ContDiff ℝ n u.uncurry) : Local K n u := fun _ _ => hu.contDiffAt
lemma of_class (hu : u.Class n univ) : Local K n u := fun _ _ => hu.at trivial

end Local

/-- Chamber smoothness: some smooth representative. -/
def Silk (n : ℕ) (f : Cell K E) : Prop :=
  ∃ u, Local K n u ∧ cut K u = f

lemma Local.silk {u : Ground E} (hu : Local K n u) : Silk n (cut K u) := ⟨u, hu, rfl⟩

namespace Silk

variable {f g : Cell K E}

lemma zero : Silk n (0 : Cell K E) := ⟨0, .zero, map_zero _⟩

lemma add (hf : Silk n f) (hg : Silk n g) : Silk n (f + g) := by
  obtain ⟨_, hu, rfl⟩ := hf
  obtain ⟨_, hv, rfl⟩ := hg
  exact ⟨_, hu.add hv, map_add ..⟩

lemma sub (hf : Silk n f) (hg : Silk n g) : Silk n (f - g) := by
  obtain ⟨_, hu, rfl⟩ := hf
  obtain ⟨_, hv, rfl⟩ := hg
  exact ⟨_, hu.sub hv, map_sub ..⟩

lemma smul (hf : Silk n f) (a : ℝ) : Silk n (a • f) := by
  obtain ⟨_, hu, rfl⟩ := hf
  exact ⟨_, hu.smul a, map_smul ..⟩

lemma lower (hf : Silk n f) (hm : m ≤ n) : Silk m f := by
  obtain ⟨_, hu, rfl⟩ := hf
  exact (hu.lower hm).silk

lemma turn (hf : Silk n f) (P : ℝ) : Silk n (turn P f) := by
  obtain ⟨_, hu, rfl⟩ := hf
  exact ⟨_, hu.roll P, cut_roll ..⟩

end Silk

structure Inside (K : Set (V 3)) : Prop where
  closed : IsClosed K
  small : ∀ x ∈ K, ‖x‖ < 1/3

lemma Silk.extend {f : Cell K E} (hf : Silk n f) (hK : Inside K) :
    ∃ u : Ground E, ContDiff ℝ n u.uncurry ∧ u.Per univ ∧ cut K u = f := by
  obtain ⟨u, hu, rfl⟩ := hf
  let W := {x : V 4 | ContDiffAt ℝ n u.uncurry x} ∩ {x | ‖sp x‖ < 1/3}
  have cs : Continuous (sp : V 4 → V 3) := (spCLM 3).continuous
  have hW : IsOpen W := by
    refine IsOpen.inter (isOpen_iff_mem_nhds.mpr ?_) (isOpen_lt cs.norm continuous_const)
    intro x hx
    exact (show ContDiffAt ℝ n u.uncurry x from hx).eventually (by simp)
  have hw : sp ⁻¹' K ⊆ W := fun _ hx => ⟨hu _ hx, hK.small _ hx⟩
  obtain ⟨χ, hχ, -, h₁, h₀⟩ := PDE.exists_contDiff_cutoff_of_isClosed
    (hK.closed.preimage cs) hW.isClosed_compl (disjoint_compl_right_iff_subset.mpr hw)
  let g (x : V 4) := χ x • u.uncurry x
  have hz {x : V 4} (hx : x ∈ Wᶜ) : g =ᶠ[𝓝 x] fun _ => 0 :=
    (h₀.filter_mono (nhds_le_nhdsSet hx)).mono fun _ he => smul_eq_zero_of_left he _
  have hg : ContDiff ℝ n g := by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases hx : x ∈ W
    · exact (hχ.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt.smul hx.1
    · exact contDiffAt_const.congr_of_eventuallyEq (hz hx)
  have hr : (1 : ℝ)/3 < 1/2 := by norm_num
  refine ⟨curry (PDE.periodize4 g), ?_, PDE.perOn_periodize4 g, cut_ext fun x hx => ?_⟩
  · rw [uncurry_curry]
    refine PDE.contDiff_periodize4 hg hr fun x h => (hz ?_).eq_of_nhds
    exact fun hx => h.not_gt hx.2
  · have he := (h₁.filter_mono (nhds_le_nhdsSet (show x ∈ sp ⁻¹' K from hx))).self_of_nhds
    rw [uncurry_curry, PDE.periodize4_eq g ((hK.small _ hx).trans hr)]
    exact (congrArg (· • u.uncurry x) he).trans (one_smul ..)

/-! ## Descent of operators to chambers

For any linear operator on smooth spacetime fields which respects equality
on the chamber, we can choose a total linear map on all chamber fields inducing it.
No longer having to track regularity to do linear algebra is convenient.
-/

section

variable {W : Type} [AddCommGroup W] [Module ℝ W]

structure Descends (K : Set (V 3)) (op : Ground E → W) : Prop where
  congr {u v} : Local K 4 u → Local K 4 v → cut K u = cut K v → op u = op v
  add {u v} : Local K 4 u → Local K 4 v → op (u + v) = op u + op v
  smul {u} : Local K 4 u → ∀ a : ℝ, op (a • u) = a • op u

private lemma Descends.choose {op : Ground E → W} (h : Descends K op) :
    ∃ l : Cell K E →ₗ[ℝ] W, ∀ u, Local K 4 u → l (cut K u) = op u := by
  let D : Submodule ℝ (Cell K E) :=
    { carrier := Silk 4
      zero_mem' := .zero
      add_mem' := Silk.add
      smul_mem' := fun a _ hf => Silk.smul hf a }
  choose f hf cf using fun x : D => show Silk 4 (x : Cell K E) from x.property
  let l : D →ₗ[ℝ] W :=
    { toFun x := op (f x)
      map_add' x y := by
        rw [← h.add (hf x) (hf y)]
        refine h.congr (hf _) ((hf x).add (hf y)) ?_
        rw [cf, map_add, cf, cf]
        rfl
      map_smul' a x := by
        rw [RingHom.id_apply, ← h.smul (hf x)]
        refine h.congr (hf _) ((hf x).smul _) ?_
        rw [cf, map_smul, cf]; rfl }
  obtain ⟨L, hL⟩ := l.exists_extend
  refine ⟨L, fun u hu => ?_⟩
  let x : D := ⟨cut K u, hu.silk⟩
  exact (DFunLike.congr_fun hL x).trans (h.congr (hf x) hu (cf x))

def descend (K : Set (V 3)) (op : Ground E → W) : Cell K E →ₗ[ℝ] W :=
  Classical.epsilon fun l => ∀ u, Local K 4 u → l (cut K u) = op u

lemma Descends.apply {op : Ground E → W} (h : Descends K op) {u} (hu : Local K 4 u) :
    descend K op (cut K u) = op u :=
  Classical.epsilon_spec h.choose u hu

end

variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Operator induced on the chamber by one on spacetime. -/
def induce (K : Set (V 3)) (op : Ground E → Ground F) : Cell K E →ₗ[ℝ] Cell K F :=
  descend K (cut K ∘ op)

/-! ## Twists

The operator algebra for all unit twists. Convention in a given chamber:
multiply by z (in complexification) when shifting forward by P.
-/

abbrev crop (K : Set (V 3)) : Cx (Ground E) →ₗ[ℂ] Cx (Cell K E) := Cx.map (cut K)

/-- A twisted smooth field in a chamber. -/
structure Grade (P : ℝ) (z : ℂ) (n : ℕ) (f : Cx (Cell K E)) : Prop where
  silk (w : ℂ) : Silk n (f w)
  turn (w : ℂ) : turn P (f w) = f (w * z)

variable {z : ℂ} {f g : Cx (Cell K E)}

lemma Grade.lower (hf : Grade P z n f) (hm : m ≤ n) : Grade P z m f :=
  ⟨fun w => (hf.silk w).lower hm, hf.turn⟩

lemma Grade.add (hf : Grade P z n f) (hg : Grade P z n g) : Grade P z n (f+g) where
  silk w := (hf.silk w).add (hg.silk w)
  turn w := by rw [Cx.add_apply, map_add, hf.turn, hg.turn, Cx.add_apply]

lemma Grade.sub (hf : Grade P z n f) (hg : Grade P z n g) : Grade P z n (f-g) where
  silk w := (hf.silk w).sub (hg.silk w)
  turn w := by rw [Cx.sub_apply, map_sub, hf.turn, hg.turn, Cx.sub_apply]

lemma Grade.zero : Grade P z n (0 : Cx (Cell K E)) :=
  ⟨fun _ => .zero, fun _ => map_zero _⟩

lemma backwards (hf : Grade P z n f) (w : ℂ) :
    turn (-P) (f (w*z)) = f w := by
  rw [← hf.turn, ← turn_add, neg_add_cancel, turn_zero]

lemma backwards_zpow (hf : Grade P z n f) (hz : z ≠ 0) (w : ℂ) (m : ℤ) :
    turn (-(m • P)) (f (w*z^m)) = f w := by
  induction m using Int.induction_on with
  | zero => rw [zero_smul, neg_zero, turn_zero, zpow_zero, mul_one]
  | succ i ih =>
    rw [zpow_add₀ hz, zpow_one, ← mul_assoc, add_smul, one_smul, neg_add, turn_add, backwards hf]
    exact ih
  | pred i ih =>
    rw [zpow_sub₀ hz, zpow_one, sub_zsmul, one_smul, neg_add, neg_neg, turn_add, hf.turn,
      mul_assoc, div_mul_cancel₀ _ hz]
    exact ih

namespace Extend

theorem plain (hf : Grade P z n f) (hK : Inside K) :
    ∃ u : Cx (Ground E), crop K u = f ∧
      (∀ w, ContDiff ℝ n (u w).uncurry) ∧ ∀ w, (u w).Per univ := by
  obtain ⟨u, cu, pu, eu⟩ := (hf.silk 1).extend hK
  obtain ⟨v, cv, pv, ev⟩ := (hf.silk (-Complex.I)).extend hK
  refine ⟨Cx.pair u v, Cx.ext fun w => ?_, fun w => ?_, fun w t ht => ?_⟩
  · rw [crop, Cx.map_apply, Cx.pair_apply, map_sub, map_smul, map_smul, eu, ev]
    exact (f.formula w).symm
  · rw [Cx.pair_apply]
    exact (contDiff_const.smul cu).sub (contDiff_const.smul cv)
  · rw [Cx.pair_apply]
    exact ((pu t ht).const_smul _).sub ((pv t ht).const_smul _)

def modulate (χ : ℝ → ℝ) : Ground E →ₗ[ℝ] Ground E where
  toFun u t := χ t • u t
  map_add' u v := funext fun t => smul_add (χ t) (u t) (v t)
  map_smul' a u := funext fun t => smul_comm (χ t) a (u t)

/-- Arrange the extension with twist law near one seam by interpolation. -/
theorem patch (hf : Grade P z n f) (hK : Inside K) (hp : 0 < P) :
    ∃ u : Cx (Ground E), crop K u = f ∧
      (∀ w, ContDiff ℝ n (u w).uncurry) ∧ (∀ w, (u w).Per univ) ∧
      ∀ w t, -(P/2) < t → t < 0 → u w (t+P) = u (w*z) t := by
  obtain ⟨u, hu, cu, pu⟩ := plain hf hK
  obtain ⟨χ, cχ, -, h₁, h₀⟩ := PDE.exists_contDiff_cutoff_of_isClosed
    (s := Ici (P/2)) (t := Iic 0) isClosed_Ici isClosed_Iic
    (disjoint_left.mpr fun _ ht ht' => (half_pos hp).not_ge (le_trans ht ht'))
  let v := Cx.map (roll (-P)) (z • u)
  have hv : crop K v = f := Cx.ext fun w => by
    change cut K (roll (-P) (u (w*z))) = f w
    rw [cut_roll, show cut K (u (w*z)) = f (w*z) from DFunLike.congr_fun hu _]
    exact backwards hf w
  let g := u + Cx.map (modulate χ) (v - u)
  have eq (w) (t : ℝ) : g w t = u w t + χ t • (v w t - u w t) := rfl
  refine ⟨g, ?_, fun w => ?_, fun w t ht => ?_, fun w t hl hr => ?_⟩
  · refine Eq.trans (Cx.ext fun w => ?_) hu
    change cut K (g w) = cut K (u w)
    refine cut_ext fun x hx => ?_
    have h : (v w).uncurry x = (u w).uncurry x :=
      uncut (DFunLike.congr_fun (hv.trans hu.symm) _) hx
    change (u w).uncurry x + χ (x 0) • ((v w).uncurry x - (u w).uncurry x) = _
    rw [h, sub_self, smul_zero, add_zero]
  · have cv : ContDiff ℝ n (v w).uncurry := by
      change ContDiff ℝ n (roll (-P) (u (w*z))).uncurry
      rw [roll_uncurry]
      exact (cu _).comp (adv_cd _)
    have cm : ContDiff ℝ n (fun x : V 4 => χ (x 0)) :=
      (cχ.of_le (WithTop.coe_le_coe.mpr le_top)).comp (contDiff_apply ..)
    exact (cu w).add (cm.smul (cv.sub (cu w)))
  · rw [eq]
    exact (pu w t ht).add (((pu _ _ trivial).sub (pu w t ht)).const_smul _)
  · have he : t+P ∈ Ici (P/2) := mem_Ici.mpr (by linarith only [hl])
    rw [eq, eq, (h₁.filter_mono (nhds_le_nhdsSet he)).self_of_nhds,
      (h₀.filter_mono (nhds_le_nhdsSet (mem_Iic.mpr hr.le))).self_of_nhds,
      one_smul, zero_smul, add_zero, add_sub_cancel]
    change u (w*z) (t+P+ -P) = _
    rw [add_neg_cancel_right]

end Extend

/-- A twisted chamber field extends to spacetime, at the same smoothness level.
We can impose spatial periodicity too. Make it work on one period
with consistent overlapping ends, then repeat, twisting appropriately. -/
lemma Grade.extend (hf : Grade P z n f) (hK : Inside K) (hp : 0 < P) (hz : z ≠ 0) :
    ∃ u : Cx (Ground E), crop K u = f ∧
      (∀ w, ContDiff ℝ n (u w).uncurry) ∧ (∀ w, (u w).Per univ) ∧
      ∀ w t, u w (t+P) = u (w*z) t := by
  obtain ⟨u, hu, cu, pu, seam⟩ := Extend.patch hf hK hp
  have tile (t : ℝ) : ∃! m : ℤ, t - m • P ∈ Ico 0 P := by
    simpa only [zero_add] using existsUnique_sub_zsmul_mem_Ico hp t 0
  let v (m : ℤ) := Cx.map (roll (-(m • P))) (z^m • u)
  have atv (m w t) : v m w t = u (w*z^m) (t - m • P) := rfl
  let g : Cx (Ground E) := Cx.ofLinear
    { toFun w t := v ((tile t).exists.choose) w t
      map_add' a b := funext fun t => congrFun (map_add (v _) a b) t
      map_smul' a b := funext fun t => congrFun (map_smul (v _) a b) t }
  have eq {t : ℝ} {m : ℤ} (ht : t - m • P ∈ Ico 0 P) (w) : g w t = v m w t := by
    rw [(tile t).unique ht (tile t).exists.choose_spec]
    rfl
  refine ⟨g, Cx.ext fun w => funext fun x => ?_, fun w => ?_, ?_, fun w t => ?_⟩
  · obtain ⟨m, hm⟩ := (tile (x.val 0)).exists
    have h : cut K (v m w) = f w := by
      change cut K (roll _ (u (w*z^m))) = _
      rw [cut_roll, show cut K (u (w*z^m)) = f (w*z^m) from DFunLike.congr_fun hu _]
      exact backwards_zpow hf hz w m
    exact (congrFun (eq hm w) _).trans (congrFun h x)
  · refine contDiff_iff_contDiffAt.mpr fun x => ?_
    obtain ⟨m, hm⟩ := (tile (x 0)).exists
    have cv : ContDiff ℝ n (v m w).uncurry := by
      change ContDiff ℝ n (roll _ (u (w*z^m))).uncurry
      rw [roll_uncurry]
      exact (cu _).comp (adv_cd _)
    refine cv.contDiffAt.congr_of_eventuallyEq ?_
    have hn : ∀ᶠ y in 𝓝 x, y 0 - m • P ∈ Ioo (-(P/2)) P :=
      ((continuous_apply 0).sub continuous_const).continuousAt.eventually
        (Ioo_mem_nhds ((neg_lt_zero.mpr (half_pos hp)).trans_le hm.1) hm.2)
    filter_upwards [hn] with y hy
    refine congrFun (show g w (y 0) = v m w (y 0) from ?_) (sp y)
    rcases le_or_gt 0 (y 0 - m • P) with h|h
    · exact eq ⟨h, hy.2⟩ w
    · have ident : y 0 - (m-1) • P = y 0 - m • P + P := by
        rw [sub_smul, one_smul]
        abel
      have hy' : y 0 - (m-1) • P ∈ Ico 0 P := by
        rw [ident]
        have := (neg_lt_neg (half_lt_self hp)).trans hy.1
        refine ⟨(neg_lt_iff_pos_add.mp this).le, ?_⟩
        rw [add_comm]
        exact (add_lt_iff_neg_left _).mpr h
      rw [eq hy', atv, atv, ident, seam _ _ hy.1 h, zpow_sub₀ hz, zpow_one, mul_assoc,
        div_mul_cancel₀ _ hz]
  · intro w t ht
    obtain ⟨m, hm⟩ := (tile t).exists
    rw [eq hm, atv]
    exact pu _ _ trivial
  · obtain ⟨m, hm⟩ := (tile t).exists
    have ident : (t+P) - (m+1) • P = t - m • P := by rw [add_smul, one_smul]; abel
    have hm' : (t+P) - (m+1) • P ∈ Ico 0 P := ident.symm ▸ hm
    rw [eq hm', eq hm, atv, atv, ident, zpow_add₀ hz, zpow_one, mul_comm (z^m), mul_assoc]

lemma Grade.crop {u : Cx (Ground E)} (h : ∀ w, Local K n (u w))
    (hs : ∀ w, cut K (roll P (u w)) = cut K (u (w*z))) : Grade P z n (crop K u) where
  silk w := (h w).silk
  turn w := (cut_roll _ _).symm.trans (hs w)

/-! ## Operator calculus: regularity and equivariance -/

variable {k d d' : ℕ} {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Acts on fields regular to any of the orders d to k; loses d derivatives.
Also commutes with the time shift on these fields. -/
structure Arrow (P : ℝ) (k d : ℕ) (a : Cell K E →ₗ[ℝ] Cell K F) : Prop where
  silk {n : ℕ} {f : Cell K E} : n+d ≤ k → Silk (n+d) f → Silk n (a f)
  turn {n : ℕ} {f : Cell K E} : n+d ≤ k → Silk (n+d) f → turn P (a f) = a (turn P f)

/-- Convenience for proving a 10-loss Arrow from spacetime operations. -/
structure Action (K : Set (V 3)) (P : ℝ) (k : ℕ) (op : Ground E → Ground F) : Prop where
  desc : Descends K (cut K ∘ op)
  regular {n u} : n + 10 ≤ k → Local K (n+10) u → Local K n (op u)
  shift {u} : Local K 4 u → cut K (roll P (op u)) = cut K (op (roll P u))

variable {op : Ground E → Ground F}

lemma Action.cut_eq (h : Action K P k op) {u} (hu : Local K 4 u) :
    induce K op (cut K u) = cut K (op u) :=
  h.desc.apply hu

lemma Action.arrow (h : Action K P k op) : Arrow P k 10 (induce K op) where
  silk hn hf := by
    obtain ⟨u, hu, rfl⟩ := hf
    rw [h.cut_eq (hu.lower (by omega))]
    exact (h.regular hn hu).silk
  turn _ hf := by
    obtain ⟨u, hu, rfl⟩ := hf
    have hu' : Local K 4 u := hu.lower (by omega)
    rw [h.cut_eq hu', ← cut_roll, ← cut_roll, h.cut_eq (hu'.roll P)]
    exact h.shift hu'

namespace Arrow

variable {a b : Cell K E →ₗ[ℝ] Cell K F} {c : Cell K F →ₗ[ℝ] Cell K G}

lemma grade (h : Arrow P k d a) (hn : n + d ≤ k)
    (hf : Grade P z (n+d) f) : Grade P z n (Cx.map a f) where
  silk w := h.silk hn (hf.silk w)
  turn w := (h.turn hn (hf.silk w)).trans (congrArg a (hf.turn w))

lemma add (ha : Arrow P k d a) (hb : Arrow P k d b) : Arrow P k d (a + b) where
  silk hn hf := (ha.silk hn hf).add (hb.silk hn hf)
  turn hn hf := by rw [LinearMap.add_apply, map_add, ha.turn hn hf, hb.turn hn hf]; rfl

lemma sub (ha : Arrow P k d a) (hb : Arrow P k d b) : Arrow P k d (a - b) where
  silk hn hf := (ha.silk hn hf).sub (hb.silk hn hf)
  turn hn hf := by rw [LinearMap.sub_apply, map_sub, ha.turn hn hf, hb.turn hn hf]; rfl

lemma comp (hc : Arrow P k d' c) (ha : Arrow P k d a) :
    Arrow P k (d'+d) (c.comp a) where
  silk hn hf := by
    rw [← add_assoc] at hn hf
    exact hc.silk (by omega) (ha.silk hn hf)
  turn hn hf := by
    rw [← add_assoc] at hn hf
    rw [LinearMap.comp_apply, hc.turn (by omega) (ha.silk hn hf), ha.turn hn hf]; rfl

lemma mono (ha : Arrow P k d a) (h : d ≤ d') : Arrow P k d' a where
  silk hn hf := ha.silk (by omega) (hf.lower (by omega))
  turn {n _} _ hf := ha.turn (n := n) (by omega) (hf.lower (by omega))

end Arrow

/-! ## Matched pairs

We use product fields on a west and an east chamber. Different mathematical
quantities have different matching laws through the overlap; each is linear.
Positive period in the west corresponds to negative in the east.
-/

/-- Matching law, in real fields. -/
structure Color (K S : Set (V 3)) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  join : Cell K E → Cell S E → Prop
  zero : join 0 0
  sub {a b c d} : join a b → join c d → join (a-c) (b-d)
  smul {a b} : join a b → ∀ r : ℝ, join (r • a) (r • b)

abbrev Duo (K S : Set (V 3)) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  Cx (Cell K E) × Cx (Cell S E)

/-- Matched twisted fields of given regularity. -/
structure Match (P : ℝ) (z : ℂ) (color : Color K S E) (n : ℕ) (p : Duo K S E) : Prop where
  west : Grade P z n p.1
  east : Grade P z⁻¹ n p.2
  join : ∀ w, color.join (p.1 w) (p.2 w)

variable {red : Color K S E} {blue : Color K S F} {green : Color K S G} {p q : Duo K S E}

lemma Color.add (c : Color K S E) {a b d e} (h : c.join a b) (h' : c.join d e) :
    c.join (a + d) (b + e) := by
  simpa only [zero_sub, sub_neg_eq_add] using c.sub h (c.sub c.zero h')

lemma Match.zero : Match P z red n 0 := ⟨.zero, .zero, fun _ => red.zero⟩

lemma Match.add (hp : Match P z red n p) (hq : Match P z red n q) :
    Match P z red n (p+q) :=
  ⟨hp.west.add hq.west, hp.east.add hq.east, fun w => red.add (hp.join w) (hq.join w)⟩

lemma Match.sub (hp : Match P z red n p) (hq : Match P z red n q) :
    Match P z red n (p-q) :=
  ⟨hp.west.sub hq.west, hp.east.sub hq.east, fun w => red.sub (hp.join w) (hq.join w)⟩

lemma Match.lower (hp : Match P z red n p) (hm : m ≤ n) : Match P z red m p :=
  ⟨hp.west.lower hm, hp.east.lower hm, hp.join⟩

/-- Chamber operators on the two sides. -/
abbrev Twin (K S : Set (V 3)) (E F : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  (Cell K E →ₗ[ℝ] Cell K F) × (Cell S E →ₗ[ℝ] Cell S F)

def Twin.act (a : Twin K S E F) : Duo K S E →ₗ[ℂ] Duo K S F :=
  (Cx.map a.1).prodMap (Cx.map a.2)

def Twin.comp (c : Twin K S F G) (a : Twin K S E F) : Twin K S E G :=
  (c.1.comp a.1, c.2.comp a.2)

lemma Twin.comp_apply (c : Twin K S F G) (a : Twin K S E F) (p) :
    (c.comp a).act p = c.act (a.act p) := rfl

lemma Twin.add_apply (a b : Twin K S E F) (p) :
    Twin.act (a+b) p = a.act p + b.act p := rfl

lemma Twin.sub_apply (a b : Twin K S E F) (p) :
    Twin.act (a-b) p = a.act p - b.act p := rfl

/-- The two operators respect matching (from red to blue), and have
the equivariance and order bounds above. -/
structure Moves (P : ℝ) (k d : ℕ) (red : Color K S E) (blue : Color K S F)
    (a : Twin K S E F) : Prop where
  west : Arrow P k d a.1
  east : Arrow P k d a.2
  moves {x y} : d ≤ k → Silk d x → Silk d y → red.join x y → blue.join (a.1 x) (a.2 y)

namespace Moves

variable {a b : Twin K S E F} {c : Twin K S F G}

lemma act (h : Moves P k d red blue a) (hn : n+d ≤ k) (hp : Match P z red (n+d) p) :
    Match P z blue n (a.act p) :=
  ⟨h.west.grade hn hp.west, h.east.grade hn hp.east, fun w =>
    h.moves (by omega) ((hp.west.silk w).lower (by omega))
      ((hp.east.silk w).lower (by omega)) (hp.join w)⟩

lemma add (ha : Moves P k d red blue a) (hb : Moves P k d red blue b) :
    Moves P k d red blue (a+b) :=
  ⟨ha.west.add hb.west, ha.east.add hb.east, fun hd hx hy h =>
    blue.add (ha.moves hd hx hy h) (hb.moves hd hx hy h)⟩

lemma sub (ha : Moves P k d red blue a) (hb : Moves P k d red blue b) :
    Moves P k d red blue (a-b) :=
  ⟨ha.west.sub hb.west, ha.east.sub hb.east, fun hd hx hy h =>
    blue.sub (ha.moves hd hx hy h) (hb.moves hd hx hy h)⟩

lemma mono (ha : Moves P k d red blue a) (hd : d ≤ d') :
    Moves P k d' red blue a :=
  ⟨ha.west.mono hd, ha.east.mono hd, fun he hx hy =>
    ha.moves (hd.trans he) (hx.lower hd) (hy.lower hd)⟩

lemma comp (hc : Moves P k d' blue green c) (ha : Moves P k d red blue a) :
    Moves P k (d'+d) red green (c.comp a) where
  west := hc.west.comp ha.west
  east := hc.east.comp ha.east
  moves hd hx hy h :=
    hc.moves (by omega) (ha.west.silk hd hx) (ha.east.silk hd hy)
      ((ha.mono (by omega)).moves hd hx hy h)

end Moves

/-- Vanishes on rim. -/
def Blank (R : Set (V 3)) (x : Cell K E) : Prop :=
  ∀ i, sp i.val ∈ R → x i = 0

def Unlit (R : Set (V 3)) (x : Cx (Cell K E)) : Prop :=
  ∀ w, Blank R (x w)

/-! ## Pair-solving

The rim in the east chamber is the prescribed overlap. To solve on
matched pairs, we solve first in the west, extend to a matched pair
("lend" a west solution to the east), then correct in the east under
homogeneous conditions on the rim.

Our levels are very high. We use stability results starting in the
millions; allow 9000 derivatives per single solve and 20000 per pair solve.
-/

variable {R : Set (V 3)}

lemma Unlit.empty : Unlit ∅ f := fun _ _ h => h.elim

/-- Basic geometric properties of the matching law. -/
structure Hue (P : ℝ) (z : ℂ) (k : ℕ) (R : Set (V 3)) (red : Color K S E) : Prop where
  blank {y} : red.join 0 y ↔ Blank R y
  lend {n x} : n ≤ k → Grade P z n x → ∃ y, Match P z red n (x, y)

/-- Stability consequences for a single chamber (with homogeneous rim condition
in the east). -/
structure Stable (P : ℝ) (z : ℂ) (k : ℕ) (R : Set (V 3))
    (op : Cell K E →ₗ[ℝ] Cell K F) : Prop where
  unique {x} : Grade P z 1000000 x → Unlit R x → Cx.map op x = 0 → x = 0
  solve {n y} : 2000000 ≤ n → n + 9000 ≤ k → Grade P z (n + 9000) y → Unlit R y →
    ∃ x, Grade P z n x ∧ Unlit R x ∧ Cx.map op x = y

structure Inverts (P : ℝ) (z : ℂ) (k : ℕ) (red : Color K S E) (blue : Color K S F)
    (a : Twin K S E F) : Prop where
  unique {x} : Match P z red 1000000 x → a.act x = 0 → x = 0
  solve {n y} : 2000000 ≤ n → n + 20000 ≤ k → Match P z blue (n + 20000) y →
    ∃ x, Match P z red n x ∧ a.act x = y

lemma Hue.east (hc : Hue P z k R red) (hp : Match P z red n p) (h : p.1 = 0) :
    Unlit R p.2 := fun w =>
  hc.blank.mp (by simpa only [h, Cx.zero_apply] using hp.join w)

/-- Extension property: solve east once a west solution is known. -/
def Continues (P : ℝ) (z : ℂ) (k : ℕ) (red : Color K S E) (blue : Color K S F)
    (a : Twin K S E F) : Prop :=
  ∀ {n y x}, 2000000 ≤ n → n + 10000 ≤ k → Match P z blue (n + 10000) y →
    Grade P z (n + 10000) x → Cx.map a.1 x = y.1 →
    ∃ x', Match P z red n (x, x') ∧ a.act (x, x') = y

variable {a : Twin K S E F}

lemma Moves.continues (ha : Moves P k d red blue a) (hd : d ≤ 1000)
    (hr : Hue P z k R red) (hb : Hue P z k R blue) (he : Stable P z⁻¹ k R a.2) :
    Continues P z k red blue a := by
  intro n y x hn hk hy hx ew
  obtain ⟨xe, hxe⟩ := hr.lend hk hx
  have res : Match P z blue (n + 9000) (y - a.act (x, xe)) :=
    (hy.lower (by omega)).sub (ha.act (by omega) (hxe.lower (by omega)))
  obtain ⟨u, hu, bu, eu⟩ :=
    he.solve hn (by omega) res.east (hb.east res (sub_eq_zero.mpr ew.symm))
  have cor : Match P z red n (0, u) :=
    ⟨.zero, hu, fun w => hr.blank.mpr (bu w)⟩
  refine ⟨xe + u, ?_, Prod.ext ew ?_⟩
  · simpa only [Prod.mk_add_mk, add_zero] using (hxe.lower (by omega)).add cor
  · change Cx.map a.2 (xe + u) = y.2
    change _ = y.2 - Cx.map a.2 xe at eu
    rw [map_add, eu, add_sub_cancel]

lemma Moves.inverts (ha : Moves P k d red blue a) (hd : d ≤ 1000)
    (hr : Hue P z k R red) (hb : Hue P z k R blue)
    (hw : Stable P z k ∅ a.1) (he : Stable P z⁻¹ k R a.2) :
    Inverts P z k red blue a where
  unique hp h := by
    have hw' := hw.unique hp.west .empty (congrArg Prod.fst h)
    exact Prod.ext hw' (he.unique hp.east (hr.east hp hw') (congrArg Prod.snd h))
  solve {n _} hn hk hy := by
    obtain ⟨x, hx, -, ew⟩ := hw.solve (n := n+10000) (by omega) (by omega)
      (hy.west.lower (by omega)) .empty
    obtain ⟨xe, hm, eq⟩ := ha.continues hd hr hb he hn (by omega) (hy.lower (by omega)) hx ew
    exact ⟨(x, xe), hm, eq⟩

/-! ## Matching laws from pointwise data -/

/-- Match on the rim via the coordinate switch σ and fiber map ℓ. -/
def pattern (K S R : Set (V 3)) (σ : V 4 → V 4) (ℓ : V 4 → E →ₗ[ℝ] E) :
    Color K S E where
  join a b := ∀ x : V 4, sp x ∈ R → ∀ he hw, b ⟨x, he⟩ = ℓ x (a ⟨σ x, hw⟩)
  zero _ _ _ _ := (map_zero _).symm
  sub h h' x hx he hw := by
    rw [Pi.sub_apply, Pi.sub_apply, map_sub, ← h x hx he hw, ← h' x hx he hw]
  smul h r x hx he hw := by
    rw [Pi.smul_apply, Pi.smul_apply, map_smul, ← h x hx he hw]

structure Rim (P : ℝ) (k : ℕ) (K S R : Set (V 3)) (σ : V 4 → V 4) : Prop where
  inside : Inside R
  west (x) : sp x ∈ R → sp (σ x) ∈ K
  east : R ⊆ S
  smooth (x) : sp x ∈ R → ContDiffAt ℝ k σ x
  shift (x) : sp x ∈ R → σ (adv P x) = adv (-P) (σ x)

variable {σ : V 4 → V 4}

lemma Rim.cut_iff (h : Rim P k K S R σ) (ℓ : V 4 → E →ₗ[ℝ] E)
    (u v : Ground E) :
    (pattern K S R σ ℓ).join (cut K u) (cut S v) ↔
      ∀ x, sp x ∈ R → v.uncurry x = ℓ x (u.uncurry (σ x)) :=
  ⟨fun e x hx => e x hx (h.east hx) (h.west x hx), fun e x hx _ _ => e x hx⟩

/-- A pointwise operator with no derivative loss. -/
structure Dye (P : ℝ) (k : ℕ) (K : Set (V 3)) (ℓ : V 4 → E →ₗ[ℝ] F) : Prop where
  shift (x) : sp x ∈ K → ℓ (adv P x) = ℓ x
  smooth {x} {n : ℕ} : sp x ∈ K → n ≤ k → ∀ g : V 4 → E, ContDiffAt ℝ n g x →
    ContDiffAt ℝ (n : ℕ∞ω) (fun y => ℓ y (g y)) x

def cross (σ : V 4 → V 4) (ℓ : V 4 → E →ₗ[ℝ] F) : Ground E →ₗ[ℝ] Ground F where
  toFun u := curry fun x => ℓ x (u.uncurry (σ x))
  map_add' _ _ := funext fun _ => funext fun _ => map_add ..
  map_smul' _ _ := funext fun _ => funext fun _ => map_smul ..

lemma cross_at (ℓ : V 4 → E →ₗ[ℝ] F) (u x) :
    (cross σ ℓ u).uncurry x = ℓ x (u.uncurry (σ x)) :=
  congrFun (uncurry_curry fun x => ℓ x (u.uncurry (σ x))) x

lemma Rim.hue (h : Rim P k K S R σ) (hp : 0 < P) (hz : z ≠ 0)
    {ℓ : V 4 → E →ₗ[ℝ] E} (d : Dye P k R ℓ)
    (hK : Inside K) :
    Hue P z k R (pattern K S R σ ℓ) where
  blank {y} :=
    ⟨fun e x hx => (e x hx x.2 (h.west _ hx)).trans (map_zero _),
      fun e _ hx he _ => (e ⟨_, he⟩ hx).trans (map_zero _).symm⟩
  lend {n f} hn hf := by
    obtain ⟨u, hu, cu, -, tw⟩ := hf.extend hK hp hz
    let b := Cx.map (cross σ ℓ) u
    have hb : Grade P z⁻¹ n (crop R b) := by
      refine Grade.crop (fun w x hx => ?_) fun w => cut_ext fun x hx => ?_
      · change ContDiffAt _ _ (cross σ ℓ (u w)).uncurry _
        rw [show (cross σ ℓ (u w)).uncurry = fun y => ℓ y ((u w).uncurry (σ y)) from
          funext (cross_at _ _)]
        refine d.smooth hx hn _ ?_
        exact (cu w).contDiffAt.comp _ ((h.smooth x hx).of_le (by exact_mod_cast hn))
      · rw [roll_uncurry, Function.comp_apply]
        change (cross σ ℓ _).uncurry _ = (cross σ ℓ _).uncurry _
        rw [cross_at, cross_at, d.shift x hx, h.shift x hx]
        rw [uncurry_apply, uncurry_apply, adv_time, adv_sp]
        have e := tw (w*z⁻¹) ((σ x) 0 + -P)
        rw [neg_add_cancel_right, inv_mul_cancel_right₀ hz] at e
        exact congrArg (ℓ x) (congrFun e.symm _)
    obtain ⟨v, hv, cv, -, tw'⟩ := hb.extend h.inside hp (inv_ne_zero hz)
    refine ⟨crop S v, hf, Grade.crop (fun w => .of_cd (cv w)) ?_, fun w x hx _ _ => ?_⟩
    · exact fun w => congrArg (cut S) (funext (tw' w))
    · rw [← hu]
      exact (uncut (DFunLike.congr_fun hv w) hx).trans (cross_at ..)

def stamp (K : Set (V 3)) (ℓ : V 4 → E →ₗ[ℝ] F) : Cell K E →ₗ[ℝ] Cell K F where
  toFun x i := ℓ i (x i)
  map_add' _ _ := funext fun _ => map_add ..
  map_smul' _ _ := funext fun _ => map_smul ..

variable {ℓ : V 4 → E →ₗ[ℝ] F} {rev : V 4 → F →ₗ[ℝ] E}

lemma Dye.arrow (h : Dye P k K ℓ) : Arrow P k 0 (stamp K ℓ) where
  silk hn hf := by
    obtain ⟨u, hu, rfl⟩ := hf
    refine ⟨curry fun x => ℓ x (u.uncurry x), fun x hx => ?_, ?_⟩
    · rw [uncurry_curry]
      exact h.smooth hx hn _ (hu x hx)
    · funext x
      rw [show x = ⟨x.val, x.property⟩ from rfl, cut_at, uncurry_curry]
      rfl
  turn _ _ := funext fun x =>
    DFunLike.congr_fun (h.shift _ x.property) _

lemma Dye.grade (h : Dye P k K ℓ) (hn : n ≤ k) (hf : Grade P z n f) :
    Grade P z n (Cx.map (stamp K ℓ) f) :=
  h.arrow.grade hn hf

lemma Blank.stamp (ℓ : V 4 → E →ₗ[ℝ] F) {x : Cell K E} (hx : Blank R x) :
    Blank R (stamp K ℓ x) := fun i hi => (congrArg (ℓ i) (hx _ hi)).trans (map_zero _)

lemma Unlit.stamp (ℓ : V 4 → E →ₗ[ℝ] F) (hf : Unlit R f) :
    Unlit R (Cx.map (stamp K ℓ) f) :=
  fun w => (hf w).stamp ℓ

/-- Invertible pointwise operator. -/
structure Ink (P : ℝ) (k : ℕ) (K : Set (V 3)) (ℓ : V 4 → E →ₗ[ℝ] F)
    (rev : V 4 → F →ₗ[ℝ] E) : Prop where
  dye : Dye P k K ℓ
  dye_rev : Dye P k K rev
  left (i) : sp i ∈ K → ∀ x, rev i (ℓ i x) = x
  right (i) : sp i ∈ K → ∀ y, ℓ i (rev i y) = y

lemma Ink.injective (h : Ink P k K ℓ rev) : Function.Injective (stamp K ℓ) :=
  Function.LeftInverse.injective (g := stamp K rev) fun _ => funext fun i => h.left i i.2 _

lemma Ink.cancel (h : Ink P k K ℓ rev) (x) : stamp K ℓ (stamp K rev x) = x :=
  funext fun i => h.right i i.2 _

/-! ## Lifting single-chamber stability to twists

Use real bounded solves (with zero rim as appropriate) to solve in the chamber.
Uniqueness again, testing the shift of that chamber solution, gives the twist law.
No estimates are needed here, only uniqueness among sufficiently regular bounded fields.
We allow normalization of the output in passing between the raw and chamber systems.
-/

structure Vib (n : ℕ) (u : Ground E) : Prop where
  iso : (Iso n univ).mem u
  per : u.Per univ

omit [NormedSpace ℝ E] in
lemma Vib.lower {u : Ground E} (h : Vib n u) (hm : m ≤ n) : Vib m u := by
  obtain ⟨_, hu⟩ := h.iso
  exact ⟨⟨_, Iso_of_le hu hm⟩, h.per⟩

def Bounded (R : Set (V 3)) (n : ℕ) (x : Cell K E) : Prop :=
  Blank R x ∧ ∃ u, Vib n u ∧ cut K u = x

namespace Bounded

variable {x y : Cell K E}

lemma lower (hx : Bounded R n x) (hm : m ≤ n) : Bounded R m x := by
  obtain ⟨b, _, h, rfl⟩ := hx
  exact ⟨b, _, h.lower hm, rfl⟩

lemma sub (hx : Bounded R n x) (hy : Bounded R n y) : Bounded R n (x-y) := by
  refine ⟨fun i h => sub_eq_zero.mpr ((hx.1 i h).trans (hy.1 i h).symm), ?_⟩
  obtain ⟨-, u, hu, rfl⟩ := hx
  obtain ⟨-, v, hv, rfl⟩ := hy
  exact ⟨_, ⟨Iso_valid.sub_mem hu.iso hv.iso,
    fun t ht => (hu.per t ht).sub (hv.per t ht)⟩, map_sub ..⟩

lemma smul (hx : Bounded R n x) (a : ℝ) : Bounded R n (a • x) := by
  refine ⟨fun i h => by rw [Pi.smul_apply, hx.1 i h, smul_zero], ?_⟩
  obtain ⟨-, u, hu, rfl⟩ := hx
  exact ⟨_, ⟨Iso_valid.smul_mem a hu.iso,
    fun t ht => (hu.per t ht).const_smul a⟩, map_smul ..⟩

lemma turn (hx : Bounded R n x) (P : ℝ) : Bounded R n (turn P x) := by
  obtain ⟨b, u, hu, rfl⟩ := hx
  refine ⟨fun i h => b _ (adv_mem h P), roll P u, ⟨?_, fun _ _ => hu.per _ trivial⟩,
    cut_roll ..⟩
  obtain ⟨r, h⟩ := hu.iso
  refine ⟨r, ?_⟩
  change Gauge.ofNorm.cube n _ (roll P u).uncurry r
  rw [roll_uncurry]
  exact Gauge.cube_translate h (fun _ _ => trivial)

end Bounded

/-- Standard regularity interchanges on this chamber.
(In particular we use this for twists of unit modulus only.) -/
structure Bridge (P : ℝ) (z : ℂ) (K : Set (V 3))
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop where
  cd {n : ℕ} {u : Ground E} : Vib (n+1) u → ContDiff ℝ (n : ℕ∞ω) u.uncurry
  vib {n : ℕ} {f : Cx (Cell K E)} : Grade P z n f → ∀ w, ∃ u, Vib n u ∧ cut K u = f w

lemma Bounded.silk (b : Bridge P z K E) {x : Cell K E} (hx : Bounded R (n+1) x) :
    Silk n x := by
  obtain ⟨-, u, hu, rfl⟩ := hx
  exact (Local.of_cd (b.cd hu)).silk

/-- Purely real wave solvability and uniqueness for the raw (wave-normalized)
operator. The rim may be empty. -/
structure Lease (K R : Set (V 3)) (k : ℕ) (op : Ground E → Ground F) : Prop where
  unique {u} : Vib 1000000 u → Blank R (cut K u) → cut K (op u) = 0 → cut K u = 0
  solve {n v} : 2000000 ≤ n → n + 8000 ≤ k → Vib (n + 8000) v → Blank R (cut K v) →
    ∃ u, Vib n u ∧ Blank R (cut K u) ∧ cut K (op u) = cut K v

lemma Lease.stable {L : Cell K E →ₗ[ℝ] Cell K F} {ℓ inv : V 4 → F →ₗ[ℝ] F}
    (lease : Lease K R k op) (ink : Ink P k K ℓ inv)
    (b : Bridge P z K E) (c : Bridge P z K F)
    (arrow : Arrow P k d L) (hd : d ≤ 1000)
    (link : ∀ u, Vib 1000000 u → L (cut K u) = stamp K ℓ (cut K (op u))) :
    Stable P z k R L := by
  have uniq {x} (hx : Bounded R 1000000 x) (e : L x = 0) : x = 0 := by
    obtain ⟨bx, u, hu, rfl⟩ := hx
    exact lease.unique hu bx
      (ink.injective (by rw [map_zero, ← link u hu, e]))
  constructor
  · intro x hx bx e
    exact Cx.ext fun w => uniq ⟨bx w, b.vib hx w⟩ (DFunLike.congr_fun e w)
  · intro n y hn hk hy by'
    have solve (w : ℂ) : ∃ x, Bounded R (n+1) x ∧ L x = y w := by
      obtain ⟨v, hv, ev⟩ := c.vib (ink.dye_rev.grade hk hy) w
      change cut K v = stamp K inv (y w) at ev
      obtain ⟨u, hu, bu, eu⟩ := lease.solve (n := n+1) (by omega) (by omega)
        (hv.lower (by omega)) (ev.symm ▸ (by' w).stamp inv)
      refine ⟨cut K u, ⟨bu, u, hu, rfl⟩, ?_⟩
      rw [link u (hu.lower (by omega)), eu, ev, ink.cancel]
    obtain ⟨xr, hr, er⟩ := solve 1
    obtain ⟨xi, hi, ei⟩ := solve (-Complex.I)
    let x := Cx.pair xr xi
    have bx (w : ℂ) : Bounded R (n+1) (x w) := (hr.smul w.re).sub (hi.smul w.im)
    have sol (w : ℂ) : L (x w) = y w := by
      dsimp only [x]
      rw [Cx.pair_apply, map_sub, map_smul, map_smul, er, ei]
      exact (y.formula w).symm
    have reg (w : ℂ) : Silk n (x w) := (bx w).silk b
    refine ⟨x, ⟨reg, fun w => sub_eq_zero.mp ?_⟩, fun w => (bx w).1, Cx.ext sol⟩
    -- The twist discrepancy solves the homogeneous equation.
    refine uniq ((((bx w).turn P).sub (bx _)).lower (by omega)) ?_
    rw [map_sub, ← arrow.turn (n := 0) (by omega) ((reg w).lower (by omega)),
      sol, sol, hy.turn, sub_self]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Shuttle
