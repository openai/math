module

public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Analysis.Convex.Integral

/-! Helpers for peak interpolation. -/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.VK

open Filter Metric MeasureTheory
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Mean value principle in a format convenient with an abstract
integration of top forms. A convex criterion on functions (e.g.
upper bound on their average on `K`), satisfied by the rotations
of the squared modulus, can also be satisfied with a lower bound
on `K` of almost the central squared modulus.

Proof: the holomorphic *square* has the desired mean identity.
-/
public lemma mean_smear (f : E → ℂ)
    (hf : ∀ x : E, ‖x‖ < 1 → DifferentiableAt ℂ f x)
    {K : Set E} (hK : IsCompact K) (hK' : ∀ x ∈ K, ‖x‖ < 1)
    (s : Set (E → ℝ)) (hs : Convex ℝ s)
    (rot : ∀ a : ℂ, ‖a‖ = 1 → (fun x ↦ ‖f (a • x)‖ ^ 2) ∈ s)
    {r : ℝ} (hr : r < ‖f 0‖ ^ 2) :
    ∃ g ∈ s, ∀ x ∈ K, r < g x := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let S : Set C(K,ℂ) := {z | ∃ g ∈ s, ∀ x : K, ‖z x‖ ≤ g x}
  have cS : Convex ℝ S := by
    rintro z ⟨g,hg,bg⟩ w ⟨k,hk,bk⟩ a b ha hb hab
    refine ⟨_,hs hg hk ha hb hab, fun x ↦ ?_⟩
    calc
      _ ≤ ‖a • z x‖ + ‖b • w x‖ := norm_add_le _ _
      _ ≤ a * g x + b * k x := by
        rw [norm_smul,norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb]
        exact add_le_add (mul_le_mul_of_nonneg_left (bg _) ha) (mul_le_mul_of_nonneg_left (bk _) hb)
  let c := circleMap 0 1
  have cn t : ‖c t‖ = 1 := by simp [c]
  let F : C(ℝ,C(K,ℂ)) :=
    ContinuousMap.curry ⟨fun p ↦ f (c p.1 • p.2.val) ^ 2, by
      apply Continuous.pow
      apply continuous_iff_continuousAt.mpr
      intro p
      have small : ‖c p.1 • p.2.val‖ < 1 := by
        rw [norm_smul,cn,one_mul]; exact hK' _ p.2.property
      exact (hf _ small).continuousAt.comp (f:=fun p : ℝ × K ↦ c p.1 • p.2.val)
        ((((continuous_circleMap _ _).comp continuous_fst).smul
          (continuous_subtype_val.comp continuous_snd)).continuousAt)⟩
  have mem t : F t ∈ S :=
    ⟨_,rot _ (cn t), fun x ↦ (norm_pow (f _) 2).le⟩
  let B := Set.Ioc (0:ℝ) (2*Real.pi)
  let u := ⨍ t in B, F t
  have iF : IntegrableOn F B := F.continuous.integrableOn_Ioc
  have hu : u ∈ closure S :=
    cS.set_average_mem_closure
      (by simp [B,Real.pi_pos]) (by unfold B; rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) (Eventually.of_forall mem) iF
  have ux (x : K) : u x = f 0 ^ 2 := by
    let g := fun z : ℂ ↦ f (z • x.val) ^ 2
    have dg : DifferentiableOn ℂ g (closedBall 0 |1|) := by
      intro z hz
      have small : ‖z • x.val‖ < 1 :=
        lt_of_le_of_lt (by
          rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) (by simpa using hz))
          (hK' _ x.property)
      exact (((hf _ small).comp z (f := fun a : ℂ ↦ a • x.val)
        (differentiableAt_id.smul_const _)).pow _).differentiableWithinAt
    have avg := (dg.diffContOnCl_ball (Set.Subset.refl _)).circleAverage
    rw [Real.circleAverage_eq_intervalAverage] at avg
    rw [Set.uIoc_of_le (by positivity)] at avg
    calc
      _ = ⨍ t in B, F t x := by
        unfold u
        rw [average_eq,average_eq,ContinuousMap.smul_apply,
          ContinuousMap.integral_apply iF]
      _ = g 0 := avg
      _ = _ := by simp [g]
  obtain ⟨z,⟨g,mg,hg⟩,hz⟩ := Metric.mem_closure_iff.mp hu _ (sub_pos.mpr hr)
  refine ⟨g,mg,fun x hx ↦ ?_⟩
  let y : K := ⟨x,hx⟩
  apply lt_of_lt_of_le _ (hg y)
  have b : ‖u y‖ - ‖z y‖ < ‖f 0‖ ^ 2 - r :=
    calc _ ≤ ‖u y - z y‖ := norm_sub_norm_le _ _
         _ ≤ ‖u-z‖ := (u-z).norm_coe_le_norm y
         _ < _ := by rwa [← dist_eq_norm]
  rw [ux,norm_pow] at b
  exact (sub_lt_sub_iff_left _).mp b

namespace Peak

variable {ι X : Type} [Fintype ι] [TopologicalSpace X]
  (x : X → (ι → ℂ)) (w : X → ℂ)

@[expose] public def Hol (f : X → ℂ) : Prop :=
  ∀ z ψ, ContinuousAt ψ z → x ∘ ψ =ᶠ[𝓝 z] id → DifferentiableAt ℂ (f ∘ ψ) z

@[expose] public def Plaque (p : X) (r : ℝ) (ψ : (ι → ℂ) → X) : Prop :=
  0 < r ∧ r ≤ 1 ∧ ψ (x p) = p ∧ ContinuousOn ψ (ball (x p) r) ∧ ∀ z ∈ ball (x p) r, x (ψ z) = z

@[expose] public def Grows (f : X → ℂ) : Prop :=
  ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧
    ∀ p r ψ, Plaque x p r ψ → ∀ M : ℝ, (∀ z ∈ ball (x p) r, ‖w (ψ z)‖ ≤ M) →
      r ^ Fintype.card ι * ‖f p‖ ≤ C * (1 + ‖x p‖ + M) ^ N

/-- Intermediate goal for a fixed fiber interpolation problem.

`Bound k f B` will mean `f` smooth with some unweighted L² estimates implied
by squared norm ≤ `B` with weight `H^{-k}`; see `Bound` in Solve and Mean.
-/
public structure Device (S : Set X) (g : X → ℂ) where
  H : X → ℝ
  pos (p) : 0 < H p
  cont : Continuous H
  poly : ∃ C : ℝ, 0 < C ∧ ∀ p, H p ≤ C * (1 + ‖x p‖ + ‖w p‖)^2
  Bound : ℕ → (X → ℂ) → ℝ → Prop
  estimate : ∃ C, 0 < C ∧ ∀ k f B, Bound k f B →
    ∀ p r ψ, Plaque x p r ψ → DifferentiableOn ℂ (f ∘ ψ) (ball (x p) r) →
      ∀ U, (∀ z ∈ ball (x p) r, H (ψ z) ≤ U) →
      (r ^ Fintype.card ι * ‖f p‖)^2 ≤ C * B * U^k
  seed : ∃ (v : X → ℂ), (∀ p ∈ S, v =ᶠ[𝓝 p] (fun _ ↦ g p)) ∧
    ∃ A L : ℝ, (∀ p ∈ S, H p < L) ∧ ∀ k : ℕ, 0 < k →
      ∃ f : X → ℂ, Hol x f ∧ (∃ B, 0 ≤ B ∧ Bound k f B) ∧ Bound k (f - v) (A / L^k)

variable {x w}

public lemma Plaque.differentiable {p r ψ} (h : Plaque x p r ψ)
    {f} (hf : Hol x f) : DifferentiableOn ℂ (f ∘ ψ) (ball (x p) r) := by
  intro z hz
  exact (hf z ψ (h.2.2.2.1.continuousAt (isOpen_ball.mem_nhds hz))
    (Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) (fun y hy ↦ h.2.2.2.2 _ hy))).differentiableWithinAt

private lemma plaque_small (hx : IsLocalHomeomorph x) {p} {P : X → Prop}
    (hp : ∀ᶠ q in 𝓝 p, P q) :
    ∃ r ψ, Plaque x p r ψ ∧ ∀ z ∈ ball (x p) r, P (ψ z) := by
  obtain ⟨e,hp',rfl⟩ := hx p
  have t := e.map_source hp'
  have hc : Tendsto e.symm (𝓝 (e p)) (𝓝 p) := e.tendsto_symm hp'
  obtain ⟨R,hR,b⟩ := Metric.mem_nhds_iff.mp <|
    (hc.eventually hp).and (show ∀ᶠ z in 𝓝 (e p), z ∈ e.target from e.open_target.mem_nhds t)
  have sub := ball_subset_ball (x:=e p) (min_le_left R 1)
  exact ⟨min R 1,e.symm, ⟨by positivity,min_le_right _ _,e.left_inv hp',
    e.symm.continuousOn.mono (fun _ hz ↦ (b (sub hz)).2),
    fun _ hz ↦ e.right_inv (b (sub hz)).2⟩,
    fun _ hz ↦ (b (sub hz)).1⟩

variable {S : Set X} {g : X → ℂ} (d : Device x w S g)

private lemma grows {k f B} (hf : Hol x f) (b : 0 ≤ B) (hf' : d.Bound k f B) :
    Grows x w f := by
  obtain ⟨C,hC,poly⟩ := d.poly
  obtain ⟨A,hA,est⟩ := d.estimate
  refine ⟨√(A * B * (4*C)^k),k,by positivity, fun p r ψ h M hM ↦ ?_⟩
  have m : 0 ≤ M := (norm_nonneg _).trans (hM _ (mem_ball_self h.1))
  let t := 1 + ‖x p‖ + M
  have key (z) (hz : z ∈ ball (x p) r) : d.H (ψ z) ≤ (4*C)*t^2 := by
    rw [show 4*C*t^2 = C * (2*t)^2 by ring]
    apply (poly _).trans
    rw [h.2.2.2.2 _ hz]
    gcongr
    have q : ‖z‖ ≤ dist z (x p) + ‖x p‖ := by simpa using dist_triangle z (x p) 0
    dsimp [t]
    linarith [norm_nonneg (x p),hM _ hz,mem_ball.mp hz,h.2.1]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow _ (_^k),Real.sq_sqrt (by positivity),mul_assoc (A*B),pow_right_comm _ k,
      ← mul_pow]
  exact est _ _ _ hf' _ _ _ h (h.differentiable hf) _ key

private def space (x : X → (ι → ℂ)) (w : X → ℂ) : Submodule ℂ (X → ℂ) where
  carrier := {f | Hol x f ∧ Grows x w f}
  zero_mem' := ⟨fun _ _ _ _ ↦ differentiableAt_const _,0,0,le_rfl,
    fun p _ _ _ _ _ ↦ by simp⟩
  add_mem' := by
    rintro f h ⟨hf,A,i,a,bf⟩ ⟨hh,B,j,b,bh⟩
    refine ⟨fun z ψ c e ↦ (hf z ψ c e).add (hh z ψ c e),
      A+B,max i j,add_nonneg a b, fun p r ψ hψ M m ↦ ?_⟩
    have one : 1 ≤ 1 + ‖x p‖ + M :=
      (le_add_of_nonneg_right (norm_nonneg _)).trans <| le_add_of_nonneg_right
        ((norm_nonneg _).trans (m _ (mem_ball_self hψ.1)))
    rw [Pi.add_apply,add_mul]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg hψ.1.le _)).trans ?_
    rw [mul_add]
    exact add_le_add
      ((bf p r ψ hψ M m).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one (le_max_left ..)) a))
      ((bh p r ψ hψ M m).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one (le_max_right ..)) b))
  smul_mem' := by
    rintro c f ⟨hf,A,i,a,bf⟩
    exact ⟨fun z ψ k e ↦ (hf z ψ k e).const_smul c, ‖c‖*A,i,by positivity, fun p r ψ h M m ↦ by
      rw [Pi.smul_apply,norm_smul,mul_left_comm,mul_assoc]
      exact mul_le_mul_of_nonneg_left (bf p r ψ h M m) (norm_nonneg _)⟩

include d in
public lemma finish (hx : IsLocalHomeomorph x) (hS : S.Finite) :
    ∃ f, Hol x f ∧ Grows x w f ∧ Set.EqOn f g S := by
  let := hS.fintype
  let res : space x w →ₗ[ℂ] (S → ℂ) :=
    { toFun := fun f p ↦ f.val p
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  suffices (fun p ↦ g p.val) ∈ LinearMap.range res by
    obtain ⟨f,hf⟩ := this
    exact ⟨f.val,f.property.1,f.property.2,fun p hp ↦ congrFun hf ⟨p,hp⟩⟩
  obtain ⟨v,hv,A,L,hL,seed⟩ := d.seed
  choose f hol bnd err using fun k ↦ seed (k+1) (Nat.succ_pos k)
  have mem k : (fun p ↦ f k p.val) ∈ LinearMap.range res := by
    obtain ⟨B,hB,hf⟩ := bnd k
    exact ⟨⟨f k, hol k,grows d (hol _) hB hf⟩,rfl⟩
  refine (LinearMap.range res).closed_of_finiteDimensional.mem_of_tendsto
    (f:=fun k p ↦ f k p.val)
    (tendsto_pi_nhds.mpr ?_ : Tendsto _ atTop _) (Eventually.of_forall mem)
  rintro ⟨p,hp⟩
  obtain ⟨M,mp,lt⟩ := exists_between (hL p hp)
  have pm := (d.pos p).trans mp
  obtain ⟨r,ψ,h,small⟩ := plaque_small hx
    ((hv p hp).and ((d.cont.tendsto p).eventually (gt_mem_nhds mp)))
  have diff k : DifferentiableOn ℂ ((f k - v) ∘ ψ) (ball (x p) r) :=
    ((h.differentiable (hol k)).sub_const (g p)).congr (fun z hz ↦
      congrArg (f k (ψ z) - ·) (small z hz).1)
  obtain ⟨C,hC,est⟩ := d.estimate
  have key k :
      dist (f k p) (g p) ^ 2 ≤ C*A*(M/L)^(k+1) / (r^Fintype.card ι)^2 := by
    have posR := h.1
    rw [dist_eq_norm,← show v p = g p from (hv p hp).self_of_nhds,le_div_iff₀' (by positivity), ← mul_pow]
    apply (est _ _ _ (err k) _ _ _ h (diff k) _ (fun z hz ↦ ((small z hz).2).le)).trans
    rw [div_pow]
    exact le_of_eq (by ring)
  have t : Tendsto (fun k : ℕ ↦ (M/L)^(k+1)) atTop (𝓝 0) := by
    have l := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg pm.le (pm.trans lt).le)
      ((div_lt_one (pm.trans lt)).mpr lt)
    exact l.comp (tendsto_add_atTop_nat 1)
  have sq : Tendsto (fun k ↦ dist (f k p) (g p)^2) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ ↦ sq_nonneg _) key
    simpa using (t.const_mul (C*A)).div_const ((r^Fintype.card ι)^2)
  change Tendsto (fun k ↦ f k p) _ (𝓝 (g p))
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa using sq.sqrt

/-! Concrete height, minimum locus, proper exhaustion. -/

variable {κ : Type} [Fintype κ]

@[expose] public def mass (z : κ → ℂ) : ℝ := 1 + ∑ i, ‖z i‖^2

@[expose] public def thick (z : κ → ℂ) : ℝ := 2 + Real.log (mass z)

@[expose] public def phi (z : κ → ℂ) : ℝ := thick z - Real.log (thick z)

@[expose] public def height (z : κ → ℂ) : ℝ := Real.exp (phi z)

public lemma mass_one (z : κ → ℂ) : 1 ≤ mass z := by
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))

public lemma thick_two (z : κ → ℂ) : 2 ≤ thick z :=
  le_add_of_nonneg_right (Real.log_nonneg (mass_one z))

public lemma phi_one (z : κ → ℂ) : 1 ≤ phi z :=
  le_sub_comm.mp (Real.log_le_sub_one_of_pos ((by norm_num : (0:ℝ)<2).trans_le (thick_two z)))

public lemma height_one (z : κ → ℂ) : 1 ≤ height z :=
  Real.one_le_exp (zero_le_one.trans (phi_one z))

private lemma coord_mass (z : κ → ℂ) (j : κ) : ‖z j‖^2 ≤ mass z - 1 := by
  rw [mass, add_sub_cancel_left]
  exact Finset.single_le_sum (f:=fun i ↦ ‖z i‖^2) (fun i _ ↦ sq_nonneg _) (Finset.mem_univ j)

public lemma height_min {z : κ → ℂ} (hz : z ≠ 0) : height (0 : κ → ℂ) < height z := by
  have sm : 1 < mass z := by
    by_contra! h
    apply hz
    funext j
    apply norm_eq_zero.mp
    nlinarith [coord_mass z j]
  have t : 2 < thick z := lt_add_of_pos_right _ (Real.log_pos sm)
  have tp : 0 < thick z := by linarith
  have u := Real.log_le_sub_one_of_pos (by positivity : 0 < thick z /2)
  rw [Real.log_div tp.ne' (by norm_num)] at u
  apply Real.exp_lt_exp.mpr
  have t0 : thick (0:κ → ℂ) = 2 := by simp [thick,mass]
  rw [phi,phi,t0]
  linarith

public lemma log_thick_cont : Continuous (fun z : κ → ℂ ↦ Real.log (thick z)) := by
  have cm : Continuous (mass (κ:=κ)) := by unfold mass; fun_prop
  have ct : Continuous (thick (κ:=κ)) := continuous_const.add
    (cm.log fun z ↦ (zero_lt_one.trans_le (mass_one z)).ne')
  exact ct.log fun z ↦ ((by norm_num : (0:ℝ)<2).trans_le (thick_two z)).ne'

@[expose] public def coords (t : (ι → ℂ) × ℂ) (a : ι → ℂ) (b : ℂ) : Option ι → ℂ
  | none => b - t.2
  | some i => a i - t.1 i

omit [Fintype ι] in
public lemma coords_zero (t : (ι → ℂ) × ℂ) (a : ι → ℂ) (b : ℂ) :
    coords t a b = 0 ↔ (a,b) = t := by
  constructor
  · intro h
    exact Prod.ext (funext fun i ↦ sub_eq_zero.mp (congrFun h (some i)))
      (sub_eq_zero.mp (congrFun h none))
  · rintro rfl; funext j; cases j <;> exact sub_self _

private lemma small {z : κ → ℂ} {u : ℝ} (h : Real.log (thick z) ≤ u)
    (j : κ) : ‖z j‖ ≤ Real.exp (Real.exp u - 2) := by
  have t : 0 < thick z := (by norm_num : (0:ℝ)<2).trans_le (thick_two z)
  have m : 0 < mass z := zero_lt_one.trans_le (mass_one z)
  rw [Real.log_le_iff_le_exp t,thick] at h
  have : ‖z j‖ ≤ mass z := by nlinarith [coord_mass z j]
  apply this.trans
  rw [← Real.log_le_iff_le_exp m]
  linarith

public lemma exhaust (t : (ι → ℂ) × ℂ) (proper : IsProperMap (fun p ↦ (x p,w p))) (u : ℝ) :
    IsCompact {p | Real.log (thick (coords t (x p) (w p))) ≤ u} := by
  have cx : Continuous x := continuous_fst.comp proper.continuous
  have cw : Continuous w := continuous_snd.comp proper.continuous
  have cz : Continuous (fun p ↦ coords t (x p) (w p)) := by
    apply continuous_pi
    rintro (_|i)
    · exact cw.sub continuous_const
    · exact ((continuous_apply i).comp cx).sub continuous_const
  apply (proper.isCompact_preimage (isCompact_closedBall t (Real.exp (Real.exp u - 2)))).of_isClosed_subset
    (isClosed_le (log_thick_cont.comp cz) continuous_const)
  intro p hp
  rw [Set.mem_preimage,mem_closedBall,dist_eq_norm,Prod.norm_def,max_le_iff,
    pi_norm_le_iff_of_nonneg (Real.exp_pos _).le]
  exact ⟨fun i ↦ small hp (some i),small hp none⟩

public lemma poly_height (t : (ι → ℂ) × ℂ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b,
      height (coords t a b) ≤ C * (1 + ‖a‖ + ‖b‖)^2 := by
  let N : ℝ := Fintype.card (Option ι)
  have n : 0 ≤ N := Nat.cast_nonneg _
  let D := 1 + ‖t.1‖ + ‖t.2‖
  refine ⟨Real.exp 2 * (1 + N * D^2), by positivity, fun a b ↦ ?_⟩
  let r := 1 + ‖a‖ + ‖b‖
  have one : 1 ≤ r := by dsimp [r]; linarith [norm_nonneg a,norm_nonneg b]
  let z := coords t a b
  have bd (j) : ‖z j‖ ≤ D * r := by
    have e : r + (‖t.1‖ + ‖t.2‖) ≤ D * r := by
      dsimp [D]
      nlinarith [norm_nonneg t.1,norm_nonneg t.2]
    apply le_trans _ e
    cases j with
    | none =>
      exact (norm_sub_le b t.2).trans (by dsimp [r]; linarith [norm_nonneg a,norm_nonneg t.1])
    | some i =>
      exact (norm_sub_le (a i) (t.1 i)).trans <| (add_le_add
        (norm_le_pi_norm a i) (norm_le_pi_norm t.1 i)).trans (by
          dsimp [r]; linarith [norm_nonneg b,norm_nonneg t.2])
  have m : mass z ≤ (1 + N * D^2) * r^2 := by
    calc
      _ ≤ r^2 + ∑ _j : Option ι, (D*r)^2 := add_le_add (one_le_pow₀ one) <|
        Finset.sum_le_sum (fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (bd j) _)
      _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; dsimp only [N]; ring
  calc
    _ ≤ Real.exp (thick z) :=
      Real.exp_le_exp.mpr (sub_le_self _ (Real.log_nonneg ((by norm_num : (1:ℝ) ≤ 2).trans (thick_two z))))
    _ ≤ _ := by
      rw [thick,Real.exp_add,Real.exp_log (zero_lt_one.trans_le (mass_one z)),mul_assoc]
      exact mul_le_mul_of_nonneg_left m (Real.exp_pos _).le

end Peak
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.VK
