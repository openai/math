module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Depot.Means
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF.Convex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Proto
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.MeasureTheory.Group.Integral

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Depot

open _root_.Filter Filter Topology
open scoped Classical

/-! Geometry of the frame embedding, rotation mean, and concentration
of real prices. -/

open Flat

section
open MeasureTheory
variable {G : Type} [Group G] [MetricSpace G] [CompactSpace G] [IsTopologicalGroup G]

def RI (m : Mean G) : Prop :=
  ∀ f : G → ℝ, Continuous f → ∀ g, m (fun x => f (x*g)) = m f
lemma exists_RI : ∃ m : Mean G, RI m := by
  borelize G
  let K : TopologicalSpace.PositiveCompacts G :=
    ⟨⟨_,isCompact_univ⟩, by simp⟩
  let μ := (Measure.haarMeasure K).inv
  have : IsProbabilityMeasure μ := ⟨by
    rw [show μ Set.univ = Measure.haarMeasure K K by
      simp [μ,Measure.inv_apply,K], Measure.haarMeasure_self]⟩
  let Z (f : G → ℝ) := Continuous f ∧ ∫ x, f x ∂μ = 0
  have ig {f : G → ℝ} (c : Continuous f) : Integrable f μ :=
    c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨m,hm⟩ := positive (fun f : Subtype Z => f.val) (fun f => continuous_dom f.2.1)
    (by
      rintro ⟨f,c,h⟩ ⟨g,d,j⟩
      exact ⟨⟨f+g,c.add d,by rw [integral_add' (ig c) (ig d),h,j,add_zero]⟩,le_rfl⟩)
    (by
      rintro ⟨f,c,h⟩ ε he
      by_contra! hn
      have := integral_mono (ig c) (integrable_const (-ε)) (fun x => (hn x).le)
      simp [h,he.not_ge] at this)
  have null {f} (c : Continuous f) (h : ∫ x, f x ∂μ = 0) : m f = 0 :=
    le_antisymm (by simpa using hm ⟨-f,c.neg,by simp [integral_neg,h]⟩) (hm ⟨f,c,h⟩)
  refine ⟨m,fun f c g => sub_eq_zero.mp ?_⟩
  have d : Continuous (fun x => f (x*g)) := by fun_prop
  rw [← map_sub]
  apply null (d.sub c)
  rw [integral_sub' (ig d) (ig c),integral_mul_right_eq_self,sub_self]

omit [IsTopologicalGroup G] in
lemma spins_invariant {m : Mean G} (hm : RI m) (g : G) {k} (f : (Fin k → G) → ℝ)
    (hf : Continuous f) :
    spins m k (fun x => f (fun i => x i * g)) = spins m k f := by
  induction k with
  | zero => exact congrArg f (Subsingleton.elim ..)
  | succ k ih =>
    let h x (y : Fin k → G) := f (Fin.cons x y)
    have c : Continuous (Function.uncurry h) := by
      unfold h Function.uncurry
      apply hf.comp
      exact continuous_pi fun i => by
        cases i using Fin.cases <;> simp <;> fun_prop
    have avg : Continuous (fun x => spins m k (h x)) := by
      refine Metric.continuous_iff.mpr fun x ε he => ?_
      obtain ⟨δ,hd,j⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous c)
        _ (half_pos he)
      refine ⟨δ,hd,fun {a} ha => ?_⟩
      rw [Real.dist_eq]
      refine lt_of_le_of_lt (abs_diff _ (fun y => ?_)) (half_lt_self he)
      exact (j (show dist (a,y) (x,y) < δ by simpa [Prod.dist_eq,hd] using ha)).le
    rw [spins_succ,spins_succ]
    refine Eq.trans ?_ (hm _ avg g)
    congr 1
    ext x
    rw [← ih (h (x*g)) (c.comp (by fun_prop : Continuous ((x*g),·)))]
    congr 1
    ext y
    exact congrArg f (funext fun i => by cases i using Fin.cases <;> simp)

end

abbrev Rot : Type := unitary (Base →L[ℝ] Base)

def act : Rot ≃* (Base ≃ₗᵢ[ℝ] Base) := Unitary.linearIsometryEquiv

local instance rotStar : ContinuousStar (Base →L[ℝ] Base) := ⟨ContinuousLinearMap.adjoint.continuous⟩

-- local instance to avoid public impact
lemma compactRot : CompactSpace Rot := by
  apply isCompact_iff_compactSpace.mp
  refine (isCompact_closedBall (0 : Base →L[ℝ] Base) 1).of_isClosed_subset
    isClosed_unitary (fun g hg => ?_)
  rw [Metric.mem_closedBall, dist_zero_right]
  refine g.opNorm_le_bound zero_le_one (fun x => ?_)
  rw [one_mul]
  exact ((act ⟨g,hg⟩).norm_map _).le

attribute [local instance] compactRot

def haar : Mean Rot := exists_RI.choose

abbrev Frame (n : ℕ) := Fin (n+1) → Rot

def average (n : ℕ) : Mean (Frame n) := spins haar (n+1)

lemma rotate {n} {f : Frame n → ℝ} (c : Continuous f) (g : Rot) :
    average n (fun x => f (fun i => x i * g)) = average n f :=
  spins_invariant (m := haar) exists_RI.choose_spec g f c


open WithLp

abbrev Big (n : ℕ) := Space (ProtoBase n) (ProtoD n)
abbrev Here (d : Type) := Space Base d

variable {d : Type} [Fintype d] {n : ℕ}

def block (x : Frame n) (a : Base) : ProtoBase n :=
  toLp 2 (fun i => (√↑(n+1 : ℕ))⁻¹ • act (x i) a)

lemma block_dist_sq (x y : Frame n) (a b : Base) :
    dist (block x a) (block y b)^2 =
      (∑ i, dist (act (x i) a) (act (y i) b)^2) / ↑(n+1 : ℕ) := by
  rw [PiLp.dist_sq_eq_of_L2, Finset.sum_div]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  unfold block
  rw [ofLp_toLp,ofLp_toLp,dist_smul₀,mul_pow,Real.norm_eq_abs,sq_abs, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  ring

lemma block_dist (x : Frame n) (a b : Base) :
    dist (block x a) (block x b) = dist a b := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [block_dist_sq]
  simp
  field_simp

lemma block_changes (x y : Frame n) (a : Base) :
    dist (block x a) (block y a) ≤ (2*‖a‖) * √(changes x y / ↑(n+1 : ℕ)) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [block_dist_sq,mul_pow, Real.sq_sqrt (div_nonneg (changes_nonneg ..) (Nat.cast_nonneg _)),
    ← mul_div_assoc, changes, Finset.mul_sum]
  gcongr with i
  split
  · simp [‹x i = y i›]
  rw [mul_one]
  gcongr
  simpa [two_mul] using dist_le_norm_add_norm (act (x i) a) (act (y i) a)

lemma cont_block (a : Base) : Continuous (fun x : Frame n => block x a) := by
  have h (i : Fin (n+1)) : Continuous (fun x : Frame n => act (x i) a) :=
    show Continuous (fun x : Frame n => (x i).val a) from
      (continuous_subtype_val.comp (continuous_apply i)).clm_apply continuous_const
  unfold block
  fun_prop

def tri (n : ℕ) (a : d → Tripod) : ProtoD n → Tripod :=
  if h : Nonempty (d ↪ ProtoD n) then Function.extend h.some a (fun _ => 0) else fun _ => 0

omit [Fintype d] in
lemma tri_map (a : d → Tripod) (g : Tripod → Tripod) (hg : g 0 = 0) (i : ProtoD n) :
    tri n (g ∘ a) i = g (tri n a i) := by
  unfold tri
  split
  · unfold Function.extend
    split
    · rfl
    · exact hg.symm
  · exact hg.symm

def place (x : Frame n) (a : Here d) : Big n :=
  toLp 2 (block x a.fst,toLp 2 (tri n a.snd))

lemma iso_place (d : Type) [Fintype d] :
    ∀ᶠ n in atTop, ∀ x : Frame n, Isometry (place (d:=d) x) := by
  filter_upwards [eventually_ge_atTop (Fintype.card d)] with n hn x
  have h : Nonempty (d ↪ ProtoD n) :=
    Function.Embedding.nonempty_of_card_le (by simp [ProtoD]; omega)
  refine Isometry.of_dist_eq fun a b => ?_
  have snd : dist (place x a).snd (place x b).snd = dist a.snd b.snd := by
    simp only [PiLp.dist_eq_sum (p := 2) (by norm_num)]
    congr 1
    symm
    unfold place tri
    simp only [_root_.dite_eq_left h]
    refine Fintype.sum_of_injective h.some h.some.injective _ _ ?_ ?_
    · intro i hi
      simp [Function.extend, show ¬∃ j, h.some j = i from hi]
    intro i
    simp [h.some.injective.extend_apply]
  simp only [prod_dist_eq_add (p := 2) (by norm_num),snd,
    show dist (place x a).fst (place x b).fst = _ from block_dist x a.fst b.fst]

omit [Fintype d] in
lemma base_place (x : Frame n) :
    place x ∘ Space.ofBase d = Space.ofBase (ProtoD n) ∘ block x := by
  funext a
  refine Space.ext rfl ?_
  refine PiLp.ext (fun i => ?_)
  exact tri_map (fun _ : d => 0) (fun _ => 0) rfl i

omit [Fintype d] in
lemma dil_place (x : Frame n) (t : ℝ) :
    place (d:=d) x ∘ Space.dilate t = Space.dilate t ∘ place x := by
  funext a
  apply Space.ext
  · apply PiLp.ext
    intro i
    simp [place,block,smul_comm _ t]
  · apply PiLp.ext
    intro i
    exact tri_map _ _ (Tripod.dilate_zero t) i

omit [Fintype d] in
lemma rot_place (x : Frame n) (g : Rot) :
    place (d:=d) x ∘ Space.map (act g) = place (fun i => x i * g) := by
  funext a
  refine Space.ext ?_ rfl
  apply PiLp.ext; intro i
  simp [place,block]

lemma fst_dist {E W : Type} [MetricSpace E] [MetricSpace W]
    (x y : WithLp 2 (E × W)) (h : x.snd = y.snd) : dist x y = dist x.fst y.fst := by
  rw [prod_dist_eq_add (p := 2) (by norm_num),h]
  norm_num [←Real.sqrt_eq_rpow]

variable {K : Type} [Field K]

def charge (q : TF (Big n) K) (a : Ten (Here d) K) (x : Frame n) :=
  q.real (a.push (place x))

section
omit [Fintype d]
lemma charge_lip {q : TF (Big n) K} (h : q.Realizes) (a : Ten (Here d) K)
    (x y : Frame n) :
    |charge q a x - charge q a y| ≤
      ∑ b ∈ a.support, dist (block x b.fst) (block y b.fst) * a.rate b := by
  refine (q.abs_real_push_sub a a.on_support (place x) (place y)).trans (le_of_eq ?_)
  exact Finset.sum_congr rfl (fun b _ => by rw [h,fst_dist (place x b) (place y b) rfl]; rfl)

lemma charge_equi (a : Ten (Here d) K) (x : Frame n) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ∀ q : TF (Big n) K, q.Realizes → |charge q a y - charge q a x| < ε := by
  have t : Tendsto (fun y => ∑ b ∈ a.support, dist (block y b.fst) (block x b.fst) * a.rate b)
      (𝓝 x) (𝓝 0) := by
    simpa using tendsto_finsetSum a.support (fun b _ =>
      (((cont_block b.fst).tendsto x).dist (tendsto_const_nhds (x := block x b.fst))).mul_const
        (a.rate b))
  filter_upwards [t.eventually (gt_mem_nhds he)] with y hy q hq
  exact (charge_lip hq a y x).trans_lt hy

lemma charge_cont {q : TF (Big n) K} (h : q.Realizes) (a : Ten (Here d) K) :
    Continuous (charge q a) :=
  continuous_iff_continuousAt.mpr fun x => Metric.tendsto_nhds.mpr fun _ he =>
    (charge_equi a x he).mono fun _ hy => hy q h

lemma charge_vanish {q : ∀ n, TF (Big n) K} (h : ∀ n, (q n).Realizes)
    (a : Ten (Here d) K) :
    Tendsto (fun n => variance (average n) (charge (q n) a)) atTop (𝓝 0) := by
  refine vanish haar (fun n => continuous_dom (charge_cont (h n) a))
    (C := ∑ b ∈ a.support, 2*‖b.fst‖ * a.rate b) (fun n x y => ?_)
  rw [Finset.sum_mul]
  refine (charge_lip (h n) a x y).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [mul_right_comm (2*_)]
  exact mul_le_mul_of_nonneg_right (block_changes ..) (a.rate_nonneg _)

end

section
variable {P : Type} [MetricSpace P] {τ : K → WithBot ℝ}

def Sound (τ : K → WithBot ℝ) (p : TF P K) : Prop :=
  p.Realizes ∧ ∀ x, p.logVal x = τ x

lemma Sound.pull {p : TF P K} (hp : Sound τ p) {Q : Type} [MetricSpace Q]
    {g : Q → P} (h : Isometry g) :
    Sound τ (p.pull g) :=
  ⟨fun x y => by rw [TF.pull_dist,hp.1,h.dist_eq],by rw [TF.pull_logVal]; exact hp.2⟩

lemma compact (τ : K → WithBot ℝ) : IsCompact {p : TF P K | Sound τ p} := by
  rcases Set.eq_empty_or_nonempty {p : TF P K | Sound τ p} with h|⟨p,-,h⟩
  · rw [h]; exact isCompact_empty
  convert TF.isCompact_fiber p.logVal (dist (α:=P)) using 1
  ext q
  simp only [_root_.Set.mem_ofPred_eq, Sound]
  exact ⟨fun ⟨r,t⟩ => ⟨LogVal.ext (fun x => (t x).trans (h x).symm),
    funext fun x => funext (r x)⟩, fun ⟨a,b⟩ => ⟨fun x y => by rw [b],by rw [a]; exact h⟩⟩

lemma cap (τ : K → WithBot ℝ) (a : Ten P K) :
    ∃ C, ∀ p, Sound τ p → |p.real a| ≤ C :=
  compact_abs (compact τ) (TF.continuous_real a)

lemma dom_sound {X : Type*} {p : X → TF P K} (h : ∀ x, Sound τ (p x)) (a : Ten P K) :
    Dom (fun x => (p x).real a) := by
  obtain ⟨_,hc⟩ := cap τ a
  exact ⟨_,fun x => hc _ (h x)⟩

end

lemma translate {τ : K → WithBot ℝ} {p : TF (Here d) K} (hp : Sound τ p)
    (a : Ten (Here d) K) (z : Base) :
    p.real (a.push (Space.map (·+z))) = p.real a := by
  let t x : Here d → Here d := Space.map (·+x)
  let f x := p.real (a.push (t x))
  have bdd : BddAbove (Set.range f) := by
    obtain ⟨_,hc⟩ := cap τ a
    exact ⟨_,Set.forall_mem_range.mpr fun x => (le_abs_self _).trans
      (hc _ (hp.pull (Space.isometry_map (isometry_add_right x))))⟩
  have D b x y : p.dist (t x b) (t y b) = ‖y-x‖ := by
    rw [hp.1,fst_dist (t x b) (t y b) rfl]
    exact (dist_add_left _ x y).trans (dist_eq_norm_sub' _ _)
  have eq x : f x = ⨆ y, f y := by
    have h : (⨆ y, f y) ≤ (1-1/2) * f x + 1/2 * ⨆ y, f y := by
      refine ciSup_le fun y => ?_
      let w := y + (y-x)
      refine le_trans (b := (1-1/2) * f x + 1/2 * f w)
        (p.convex_of_between a (by constructor <;> norm_num) (fun b => ?_))
        (by gcongr; exact le_ciSup bdd w)
      unfold TF.Between
      rw [D,D,D,show w-y = y-x by unfold w; abel,
        show w-x = (2:ℝ) • (y-x) by unfold w; rw [two_smul]; abel,
        norm_smul, Real.norm_of_nonneg (by norm_num)]
      constructor <;> linarith
    linarith [le_ciSup bdd x]
  change f z = _
  rw [eq, ← eq 0]
  unfold f
  rw [show t 0 = id by funext b; exact Space.ext (add_zero _) rfl, Ten.push_id]

lemma isometry_rot {g : Base → Base} (h : Isometry g) :
    ∃ r : Rot, ∀ x, g x = act r x + g 0 := by
  let f := h.affineIsometryOfStrictConvexSpace
  let L := f.linearIsometry
  refine ⟨act.symm (LinearIsometryEquiv.ofSurjective L
    (LinearMap.surjective_of_injective (f := L.toLinearMap) L.injective)), fun x => ?_⟩
  rw [act.apply_symm_apply]
  change f x = f.linear x + f 0
  simpa using f.map_vadd (0:Base) x

def u : Ultrafilter ℕ := Ultrafilter.of atTop

lemma eventual_iso (d : Type) [Fintype d] :
    ∀ᶠ n in u, ∀ x : Frame n, Isometry (place (d:=d) x) :=
  Ultrafilter.of_le _ (iso_place d)

/-- Concentrated tensor functional and limiting property. -/
structure Focus (d : Type) [Fintype d] (τ : K → WithBot ℝ) (q : ∀ n, TF (Big n) K) where
  p : TF (Here d) K
  src : ∀ n, Sound τ (q n)
  dst : Sound τ p
  lim : ∀ a, Tendsto (fun n => average n (charge (q n) a)) u (𝓝 (p.real a))

namespace Focus

variable {τ : K → WithBot ℝ} {q : ∀ n, TF (Big n) K}

lemma exists_focus (d : Type) [Fintype d] (h : ∀ n, Sound τ (q n)) :
    Nonempty (Focus d τ q) := by
  obtain ⟨p,hp,t⟩ := concentrate (compact (P := Here d) τ) TF.continuous_real average
    (fun n x => (q n).pull (place x)) u
    ((eventual_iso d).mono (fun n hn x => (h n).pull (hn x)))
    (fun a => (charge_vanish (fun n => (h n).1) a).mono_left (Ultrafilter.of_le _))
  exact ⟨⟨p,h,hp,t⟩⟩

variable (f : Focus d τ q)

omit [Fintype d] in
lemma charge_seq {P : Type} (a : Ten P K) (g : P → Here d) (n) (x : Frame n) :
    charge (q n) (a.push g) x = (q n).real (a.push (place x ∘ g)) := by
  rw [charge,Ten.push_push]; rfl

lemma inv (g : Base → Base) (hg : Isometry g) : f.p.Invariant (Space.map g) := by
  obtain ⟨r,e⟩ := isometry_rot hg
  intro a
  suffices f.p.real (a.push (Space.map g)) = f.p.real a by
    by_cases h : a.NZ
    · rw [← f.p.coe_real h,← f.p.coe_real ((Ten.push_nz ..).mpr h),this]
    · rw [(f.p.eq_bot_iff a).mpr h,f.p.eq_bot_iff,Ten.push_nz]; exact h
  have form : a.push (Space.map g) =
      (a.push (Space.map (act r))).push (Space.map (·+g 0)) := by
    rw [Ten.push_push]
    exact congrArg a.push (funext fun x => Space.ext (e x.fst) rfl)
  rw [form, translate f.dst]
  refine tendsto_nhds_unique (f.lim _) ((f.lim a).congr' (Eventually.of_forall fun n => ?_))
  rw [← rotate (charge_cont (f.src n).1 a) r]
  congr 1
  funext x
  rw [charge_seq, rot_place, charge]

lemma agree {d' : Type} [Fintype d'] (f' : Focus d' τ q) (a : Ten Base K) :
    f.p (a.push (Space.ofBase d)) = f'.p (a.push (Space.ofBase d')) := by
  by_cases h : a.NZ
  · rw [← f.p.coe_real ((Ten.push_nz ..).mpr h),← f'.p.coe_real ((Ten.push_nz ..).mpr h)]
    congr 1
    refine tendsto_nhds_unique (f.lim _) ((f'.lim _).congr' (Eventually.of_forall fun n => ?_))
    congr 1
    funext x
    rw [charge_seq,charge_seq,base_place,base_place]
  · apply Eq.trans (b := ⊥)
    · simpa using h
    · symm; simpa using h

lemma homogeneous (h : ∀ n, (q n).Homogeneous Space.dilate) :
    f.p.Homogeneous Space.dilate := by
  intro t ht a
  refine tendsto_nhds_unique (f.lim _) (((f.lim a).const_mul t).congr'
    (Eventually.of_forall fun n => ?_))
  rw [← m_mul]
  congr 1
  funext x
  rw [charge_seq,dil_place,charge,← h n ht,Ten.push_push]
  rfl

end Focus
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Depot
