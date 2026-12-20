module

public import OAI.NumberTheory.BSD.C02.PriceSpace.Shade

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02

open HeckeWeil.AR

universe u
variable {I : Type u} {K S : Type} [Field K] [CharZero K]
variable {a : Atmos I K} [a.Air] {c : Catalog S} {P : Panel a c}
variable {p : Paint P} {W : WOps a c} {d : p.Presentation W}
variable {A B C D : Row I} {R T U : Rack c}

namespace Row.Match
variable {z : Ultrafilter I} (h : Row.Match z A B)

include h

theorem blend_self (x : ℝ) : prop z A B * x + prop z B A * x = x := by
  rw [← add_mul, h.prop_add, one_mul]

theorem second_of_le {x y : ℝ} (le : prop z A B * x + prop z B A * y ≤ x) : y ≤ x :=
  le_of_mul_le_mul_left (le_of_add_le_add_left (le.trans_eq (h.blend_self x).symm))
    (prop_pos ..)

theorem second_of_eq {x y : ℝ} (eq : prop z A B * x + prop z B A * y = x) : y = x :=
  mul_left_cancel₀ (prop_ne z B A) (add_left_cancel (eq.trans (h.blend_self x).symm))

end Row.Match

namespace WOps

theorem continuous_v (x : W R A) : Continuous (fun e : W.Eval => e.v x) :=
  (continuous_apply x).comp ((continuous_apply A).comp (continuous_apply R))

/-- Translate by a spectator. -/
def Eval.tr (e : W.Eval) (x : W R A) : W.Eval :=
  fun _ _ y => e.v (W.ten x y) - e.v x

theorem Eval.tr_v (e : W.Eval) (x : W R A) (y : W T B) :
    (e.tr x).v y = e.v (W.ten x y) - e.v x := rfl

theorem continuous_tr (x : W R A) : Continuous (fun e : W.Eval => e.tr x) :=
  continuous_pi fun _ => continuous_pi fun _ => continuous_pi fun _ =>
    (continuous_v _).sub (continuous_v x)

/-- Tensor additivity. -/
def AddTen (e : W.Eval) : Prop :=
  ∀ {R T A B} (x : W R A) (y : W T B), e.v (W.ten x y) = e.v x + e.v y

local notation "w" => Row.prop a.U

namespace Law

variable {e : W.Eval} (he : Law e)
include he

theorem grade (h : Row.Match a.U A B) (x : W R (A+B)) :
    e.v x = w A B * e.v (W.pr h x) + w B A * e.v (W.res h x) :=
  Row.prop_eq_iff.mpr (he.grade_wt h x)

variable [WAlgebra W]

theorem sum (h : Row.Match a.U A B) (x : W R A) (y : W R B) :
    e.v (W.sum h x y) = w A B * e.v x + w B A * e.v y := by
  rw [he.grade h, W.pr_sum, W.res_sum]

theorem act_integral {g : Change a A B} (hg : g.Integral) (x : W R A) :
    e.v (W.act g x) = e.v x := by
  rw [he.act, W.act_zero _ hg, he.zero, add_zero]

theorem perm (p : Row.Iso A B) (x : W R A) :
    e.v (W.perm p x) = e.v x :=
  he.act_integral (Change.integral_perm ..) _

theorem swap (x : W (R*T) (A*B)) : e.v (W.swap x) = e.v x := by
  rw [WOps.swap, he.via, he.perm]

/-- Lattice valuation by shear. -/
theorem val (x y : W R A) : e.v (x ⊔ y) + e.v (x ⊓ y) = e.v x + e.v y := by
  have h := (he.grade (.refl _) (W.act (.shear 1) (W.sum (.refl _) x y))).symm
  rw [W.pr_shear, W.res_shear, he.act_integral (Change.integral_shear Mat.integral_one),
    he.sum, ← mul_add, ← mul_add] at h
  exact mul_left_cancel₀ (Row.prop_ne _ _ _) h

theorem tr_tr (x : W R A) (y : W T B) : (e.tr x).tr y = e.tr (W.ten x y) := by
  funext _ _ z
  show ((e.tr x).tr y).v z = (e.tr _).v z
  rw [Eval.tr_v, Eval.tr_v, Eval.tr_v, Eval.tr_v, sub_sub_sub_cancel_right,
    ← WAlgebra.ten_assoc, he.via, he.perm]

theorem lgrade (h : Row.Match a.U A B) (x : W R ((A+B)*C)) :
    e.v x = w A B * e.v (W.lpr h x) + w B A * e.v (W.lres h x) := by
  have hh := he.grade (h.mul_right C) (W.perm (Row.sumProd A B C) x)
  rwa [he.perm, Row.prop_mul_right, Row.prop_mul_right] at hh

theorem rgrade (h : Row.Match a.U A B) (x : W R (C*(A+B))) :
    e.v x = w A B * e.v (W.rpr h x) + w B A * e.v (W.rres h x) := by
  have hh := he.grade (h.mul_left C) (W.perm (Row.prodSum C A B) x)
  rwa [he.perm, Row.prop_mul_left, Row.prop_mul_left] at hh

/-- The spectator's value in the translate is subtracted; translation is a
valuation provided adjoining a zero generator preserves spectator value. -/
theorem tr (x : W R A)
    (h0 : ∀ T B, e.v (W.ten x (0 : W T B)) = e.v x) : Law (e.tr x) where
  mono := fun h => sub_le_sub (he.mono (W.ten_mono_snd x h)) le_rfl
  zero _ _ := by rw [Eval.tr_v, h0, sub_self]
  shift y t := by rw [Eval.tr_v, Eval.tr_v, W.ten_shift, he.shift, add_sub_right_comm]
  via i y := by rw [Eval.tr_v, Eval.tr_v, W.ten_via_snd, he.via]
  act g y := by
    rw [Eval.tr_v, Eval.tr_v, Eval.tr_v, W.ten_act_snd, W.ten_act_snd,
        he.act, he.act _ (W.ten x 0), h0, add_sub_cancel_left, add_sub_right_comm]
  grade_wt h y := by
    apply Row.prop_eq_iff.mp
    rw [Eval.tr_v, Eval.tr_v, Eval.tr_v, W.ten_pr', W.ten_res', he.rgrade h,
        mul_sub, mul_sub, sub_add_sub_comm, h.blend_self]

variable (h : Row.Match a.U A B) (x : W R (A+B))

/-- Concavity via left grading. -/
theorem concave {y : W T C} (hy : d.Lit y) :
    w A B * (e.tr (W.pr h x)).v y + w B A * (e.tr (W.res h x)).v y ≤ (e.tr x).v y := by
  rw [Eval.tr_v, Eval.tr_v, Eval.tr_v, mul_sub, mul_sub, sub_add_sub_comm, ← he.grade,
      he.lgrade h, hy.lpr_ten]
  exact sub_le_sub
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (he.mono (hy.le_lres_ten h x))
      (Row.prop_pos ..).le)) le_rfl

theorem affine {y : W T C} (hy : d.Seed y) :
    w A B * (e.tr (W.pr h x)).v y + w B A * (e.tr (W.res h x)).v y = (e.tr x).v y := by
  rw [Eval.tr_v, Eval.tr_v, Eval.tr_v, mul_sub, mul_sub, sub_add_sub_comm, ← he.grade,
      he.lgrade h, hy.lpr_ten, hy.lres_ten]

end Law
end WOps

namespace Paint.Presentation
open WOps

local notation "w" => Row.prop a.U

variable (d)

/-- Translates of the initial valuation. -/
def orbit : Set W.Eval :=
  {e | ∃ R A, ∃ (x : W R A), e = d.init.tr x}

/-- Orbit closure. -/
def Reach (e : W.Eval) : Prop :=
  e ∈ closure d.orbit

theorem reach_tr_init (x : W R A) : d.Reach (d.init.tr x) :=
  subset_closure (show d.init.tr x ∈ d.orbit from ⟨_, _, x, rfl⟩)

variable {d} {e : W.Eval}

theorem Reach.ind {L : W.Eval → Prop} (he : d.Reach e)
    (hc : IsClosed {e | L e}) (h : ∀ {R A} (x : W R A), L (d.init.tr x)) : L e :=
  closure_minimal (s := d.orbit) (fun _ ⟨_, _, x, eq⟩ => eq.symm ▸ h x) hc he

variable [WAlgebra W]

theorem Reach.tr (he : d.Reach e) (x : W R A) : d.Reach (e.tr x) := by
  refine he.ind (L := fun e => d.Reach (e.tr x))
    (isClosed_closure.preimage (continuous_tr x)) fun y => ?_
  rw [d.law.tr_tr]
  exact d.reach_tr_init _

variable [p.Valid]

private theorem Lit.tr_init {x : W R A} {y : W T B} (hx : d.Lit x) (hy : d.Lit y) :
    (d.init.tr x).v y = d.init.v y := by
  rw [Eval.tr_v, hx.init_ten hy, add_sub_cancel_left]

theorem Reach.bound (he : d.Reach e) {y : W T B} (hy : d.Lit y) :
    e.v y ≤ d.init.v y := by
  refine he.ind (L := fun e => e.v y ≤ _)
    (isClosed_le (continuous_v y) continuous_const) fun x => ?_
  obtain ⟨_, h, z, hz, rfl⟩ := d.cover x
  have hh := d.law.concave h z hy
  rw [hz.tr_init hy, (hz.pr h).tr_init hy] at hh
  exact h.second_of_le hh

theorem Reach.seed (he : d.Reach e) {y : W T B} (hy : d.Seed y) :
    e.v y = d.init.v y := by
  refine he.ind (L := fun e => e.v y = _)
    (isClosed_eq (continuous_v y) continuous_const) fun x => ?_
  obtain ⟨_, h, z, hz, rfl⟩ := d.cover x
  have hh := d.law.affine h z hy
  rw [hz.tr_init hy.lit, (hz.pr h).tr_init hy.lit] at hh
  exact h.second_of_eq hh

omit [p.Valid] in
theorem reach_init (d : p.Presentation W) : d.Reach d.init := by
  have h := d.reach_tr_init (W.o 1 1)
  have eq : d.init.tr (W.o 1 1) = d.init := by
    funext _ _ y
    show (d.init.tr _).v y = d.init.v y
    rw [Eval.tr_v, show d.init.v (W.o 1 1) = 0 from d.law.zero _ _, sub_zero]
    exact ((d.law.via _ _).trans (d.law.perm _ _)).symm.trans
      (congrArg (fun x => d.init.v x) (WAlgebra.unit_ten y))
  rwa [eq] at h

theorem Reach.ten_seed (he : d.Reach e) (x : W R A) {y : W T B} (hy : d.Seed y) :
    e.v (W.ten x y) = e.v x + e.v y := by
  rw [he.seed hy, ← (he.tr x).seed hy, Eval.tr_v, add_sub_cancel]

private theorem law_tr_init (d : p.Presentation W) (x : W R A) : Law (d.init.tr x) := by
  refine d.law.tr x fun T B => ?_
  rw [d.reach_init.ten_seed x (d.seed_zero T B), d.law.zero, add_zero]

theorem Reach.law (he : d.Reach e) : Law e where
  mono {_ _ x y} h := he.ind
    (isClosed_le (continuous_v x) (continuous_v y))
    fun z => (d.law_tr_init z).mono h
  zero R A := he.ind
    (isClosed_eq (continuous_v (0 : W R A)) continuous_const)
    fun z => (d.law_tr_init z).zero _ _
  shift x t := he.ind
    (isClosed_eq (continuous_v (shift x t)) ((continuous_v x).add continuous_const))
    fun z => (d.law_tr_init z).shift _ _
  act g x := he.ind
    (isClosed_eq (continuous_v (W.act g x))
      ((continuous_v x).add (continuous_v _)))
    fun z => (d.law_tr_init z).act _ _
  via i x := he.ind
    (isClosed_eq (continuous_v (W.via i x)) (continuous_v x))
    fun z => (d.law_tr_init z).via _ _
  grade_wt h x := he.ind
    (isClosed_eq (continuous_const.mul (continuous_v x))
      ((continuous_const.mul (continuous_v _)).add
        (continuous_const.mul (continuous_v _))))
    fun z => (d.law_tr_init z).grade_wt h _

theorem Reach.seed_ten (he : d.Reach e) {x : W R A} (hx : d.Seed x) (y : W T B) :
    e.v (W.ten x y) = e.v x + e.v y := by
  rw [← hx.opten_left, opten, he.law.swap, he.ten_seed y hx, add_comm]

theorem Reach.tr_seed (he : d.Reach e) {x : W R A} (hx : d.Seed x) : e.tr x = e := by
  funext _ _ y
  show (e.tr _).v y = e.v y
  rw [Eval.tr_v, he.seed_ten hx, add_sub_cancel_left]

theorem Reach.ext (he : d.Reach e) {f : W.Eval} (hf : d.Reach f)
    (eq : ∀ {R A} (x : W R A), d.Lit x → e.v x = f.v x) : e = f := by
  funext _ A x
  obtain ⟨B, h, y, hy, rfl⟩ := d.cover x
  have k := eq y hy
  rw [he.law.grade h, hf.law.grade h, eq _ (hy.pr h)] at k
  exact mul_left_cancel₀ (Row.prop_ne _ _ _) (add_left_cancel k)

/-! ### Coordinate bounds and compactness -/

variable (d)

/-- Upper bounds on arbitrary points by dominating with second projections. -/
theorem upper (x : W R A) : ∃ M, ∀ e, d.Reach e → e.v x ≤ M := by
  obtain ⟨_, h, y, ⟨_, hy⟩, rfl⟩ := d.cover x
  refine ⟨d.init.v (W.pr₂ h y), fun e he => ?_⟩
  exact (he.law.mono (W.res_le_pr₂ h y)).trans
    (he.bound ((hy.perm _).pr h.symm).lit)

/-- Lower bounds propagate through grading because the sibling has an upper bound. -/
theorem lower (x : W R A) : ∃ m, ∀ e, d.Reach e → m ≤ e.v x := by
  obtain ⟨B, h, y, hy, rfl⟩ := d.cover x
  have step : ∃ m, ∀ e, d.Reach e → m ≤ e.v y := by
    obtain ⟨C, k, z, hz, rfl⟩ := hy.seed_pr
    obtain ⟨M, hM⟩ := d.upper (W.res k z)
    refine ⟨(d.init.v z - w C (B+A) * M) / w (B+A) C, fun e he => ?_⟩
    rw [← he.seed hz, he.law.grade k, div_le_iff₀' (Row.prop_pos ..), sub_le_iff_le_add]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hM e he) (Row.prop_pos ..).le)
  obtain ⟨m, hm⟩ := step
  obtain ⟨M, hM⟩ := d.upper (W.pr h y)
  refine ⟨(m - w B A * M) / w A B, fun e he => ?_⟩
  rw [div_le_iff₀' (Row.prop_pos ..), sub_le_iff_le_add']
  apply (hm e he).trans
  rw [he.law.grade h]
  exact add_le_add (mul_le_mul_of_nonneg_left (hM e he) (Row.prop_pos ..).le) le_rfl

theorem compact : IsCompact {e | d.Reach e} := by
  let hi : W.Eval := fun _ _ x => (d.upper x).choose
  let lo : W.Eval := fun _ _ x => (d.lower x).choose
  apply (isCompact_Icc (a := lo) (b := hi)).of_isClosed_subset isClosed_closure
  intro e he
  exact ⟨fun _ _ x => (d.lower x).choose_spec e he, fun _ _ x => (d.upper x).choose_spec e he⟩

end Paint.Presentation

/-! ### Pareto minimum on compact spaces -/

namespace ExtremeMinimum
open Set

variable {X : Type*}
variable (G : Set (X → ℝ))

/-- The chord between y and z lies (at some positive proportions) beneath x,
in all observables. -/
def Under (x y z : X) : Prop :=
  ∃ p q : ℝ, 0 < p ∧ 0 < q ∧ p + q = 1 ∧ ∀ g ∈ G, p * g y + q * g z ≤ g x

variable {G}
variable [TopologicalSpace X]

private structure Face (G : Set (X → ℝ)) (K F : Set X) : Prop where
  closed : IsClosed F
  ne : F.Nonempty
  sub : F ⊆ K
  stable {x y z} : x ∈ F → y ∈ K → z ∈ K → Under G x y z → y ∈ F ∧ z ∈ F

variable [T2Space X] {K F : Set X}

private theorem minimal_face (G : Set (X → ℝ)) (cmp : IsCompact K) (ne : K.Nonempty) :
    ∃ F, Minimal (Face G K) F := by
  have hK : Face G K K := ⟨cmp.isClosed, ne, Subset.rfl, fun _ y z _ => ⟨y,z⟩⟩
  refine (zorn_superset_nonempty {F | Face G K F} ?_ K hK).imp fun F hf => hf.2
  intro c sub chain cne
  obtain ⟨i₀, hi₀⟩ := cne
  let j : c := ⟨i₀, hi₀⟩
  let t : c → Set X := fun i => i.val
  have : Nonempty c := ⟨j⟩
  have f (i : c) : Face G K (t i) := sub i.property
  refine ⟨⋂ i, t i, ⟨isClosed_iInter fun i => (f i).closed, ?_,
    (iInter_subset t j).trans (f j).sub, ?_⟩, fun s hs => iInter_subset t ⟨s,hs⟩⟩
  · refine IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t ?_
      (fun i => (f i).ne) (fun i => cmp.of_isClosed_subset (f i).closed (f i).sub)
      (fun i => (f i).closed)
    intro i j
    rcases chain.total i.property j.property with h|h
    · exact ⟨i, Subset.rfl, h⟩
    · exact ⟨j, h, Subset.rfl⟩
  · intro x y z hx hy hz h
    have p i := (f i).stable (mem_iInter.mp hx i) hy hz h
    exact ⟨mem_iInter.mpr fun i => (p i).1, mem_iInter.mpr fun i => (p i).2⟩

private theorem at_min {m y z p q : ℝ} (hp : 0 < p) (hq : 0 < q) (sum : p + q = 1)
    (hy : m ≤ y) (hz : m ≤ z) (h : p*y + q*z ≤ m) : y = m ∧ z = m := by
  have e : p*m + q*m = m := by rw [← add_mul, sum, one_mul]
  have hh := h.trans_eq e.symm
  constructor
  · exact le_antisymm (le_of_mul_le_mul_left (le_of_add_le_add_right
      ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hz hq.le)).trans hh)) hp) hy
  · exact le_antisymm (le_of_mul_le_mul_left (le_of_add_le_add_left
      ((add_le_add (mul_le_mul_of_nonneg_left hy hp.le) le_rfl).trans hh)) hq) hz

omit [T2Space X] in
private theorem const (cmp : IsCompact K) (mf : Minimal (Face G K) F)
    {g : X → ℝ} (cg : Continuous g) (hg : g ∈ G) {x y} (hx : x ∈ F) (hy : y ∈ F) :
    g x = g y := by
  obtain ⟨m, hm, low⟩ :=
    (cmp.of_isClosed_subset mf.1.closed mf.1.sub).exists_isMinOn mf.1.ne cg.continuousOn
  let L := F ∩ {x | g x = g m}
  have hf : Face G K L := by
    refine ⟨mf.1.closed.inter (isClosed_eq cg continuous_const), ⟨m, hm, rfl⟩,
      inter_subset_left.trans mf.1.sub, ?_⟩
    intro x y z hx hy hz h
    obtain ⟨fy, fz⟩ := mf.1.stable hx.1 hy hz h
    obtain ⟨_, _, hp, hq, sum, le⟩ := h
    obtain ⟨ey, ez⟩ := at_min hp hq sum (low fy) (low fz)
      ((le g hg).trans_eq hx.2)
    exact ⟨⟨fy, ey⟩, ⟨fz, ez⟩⟩
  have sub : F ⊆ L := mf.2 hf inter_subset_left
  exact Eq.trans (sub hx).2 (Eq.symm (sub hy).2)

/-- An extreme Pareto minimum for a separating family of observables.
No convexity or countability assumptions. -/
theorem exists_minimum (cmp : IsCompact K) (ne : K.Nonempty)
    (cg : ∀ g ∈ G, Continuous g)
    (sep : ∀ x ∈ K, ∀ y ∈ K, (∀ g ∈ G, g x = g y) → x = y) :
    ∃ x ∈ K, ∀ y ∈ K, ∀ z ∈ K, Under G x y z → y = x ∧ z = x := by
  obtain ⟨F, mf⟩ := minimal_face G cmp ne
  obtain ⟨x, hx⟩ := mf.1.ne
  have eq y (hy : y ∈ F) : y = x :=
    sep y (mf.1.sub hy) x (mf.1.sub hx) fun g hg => const cmp mf (cg g hg) hg hy hx
  refine ⟨x, mf.1.sub hx, fun y hy z hz h => ?_⟩
  obtain ⟨fy, fz⟩ := mf.1.stable hx hy hz h
  exact ⟨eq y fy, eq z fz⟩

end ExtremeMinimum

namespace Paint.Presentation

open WOps

variable (d)

/-- Predicates propagating through grading. -/
theorem propagate (L : ∀ {A}, W R A → Prop)
    (base : ∀ {A} (x : W R A), d.Seed x → L x)
    (step : ∀ {A B} (h : Row.Match a.U A B) (x : W R (A+B)),
      L x → L (W.pr h x) ∧ L (W.res h x))
    (x : W R A) : L x := by
  obtain ⟨_, h, y, hy, rfl⟩ := d.cover x
  obtain ⟨_, k, z, hz, rfl⟩ := hy.seed_pr
  exact (step h _ (step k z (base z hz)).1).2

variable [WAlgebra W] [p.Valid]

/-- Recovery valuation. -/
theorem exists_reach_addTen : ∃ e, d.Reach e ∧ AddTen e := by
  let G : Set (W.Eval → ℝ) := {g | ∃ R A, ∃ x : W R A, d.Lit x ∧ g = fun e => e.v x}
  have cg (g) (hg : g ∈ G) : Continuous g := by
    obtain ⟨_, _, _, _, rfl⟩ := hg
    exact continuous_v _
  obtain ⟨e, he, minimal⟩ :=
    ExtremeMinimum.exists_minimum d.compact ⟨_, d.reach_init⟩ cg fun _ he _ hf eq =>
      Reach.ext he hf fun x hx => eq _ ⟨_, _, x, hx, rfl⟩
  change d.Reach e at he
  refine ⟨e, he, ?_⟩
  intro R T A B x y
  have fix : e.tr x = e := by
    refine d.propagate (fun x => e.tr x = e) (fun _ hx => he.tr_seed hx) ?_ x
    intro A B h z hz
    refine minimal _ (he.tr _) _ (he.tr _)
      ⟨_, _, Row.prop_pos .., Row.prop_pos .., h.prop_add, ?_⟩
    intro g hg
    obtain ⟨_, _, _, hu, rfl⟩ := hg
    have le := he.law.concave h z hu
    rwa [hz] at le
  have h := Eval.tr_v e x y
  rw [fix] at h
  rw [h, add_sub_cancel]

end Paint.Presentation

end OAI.NumberTheory.BSD.C02
