module
public import Mathlib.Topology.Algebra.Group.Units
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldProduct
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Below
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT.RP.Restricted


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT

open Topology Filter RestrictedProduct

variable {K : Type} [Field K] [NumberField K] [Places K]

/-- Distinguished subring (whole field at infinity). -/
def O : (v : Place K) → Subring v.Completion
  | .finite w => (localSubring w.Completion).toSubring
  | .infinite _ => ⊤

def U (v : Place K) : Subgroup v.Completionˣ where
  carrier := {x | (x : v.Completion) ∈ O v ∧ ((x⁻¹ : _ˣ) : v.Completion) ∈ O v}
  one_mem' := by simp
  mul_mem' := by
    rintro x y ⟨a,b⟩ ⟨c,d⟩
    exact ⟨(O v).mul_mem a c, by rw [mul_inv_rev]; exact (O v).mul_mem d b⟩
  inv_mem' := by
    rintro x ⟨a,b⟩
    exact ⟨b, by rw [inv_inv]; exact a⟩

lemma U_finite (w : FPlace K) (x : w.Completionˣ) :
    x ∈ U (.finite w) ↔ ‖(x : w.Completion)‖ = 1 := by
  change (‖(x : w.Completion)‖ ≤ 1 ∧ ‖(↑(x⁻¹) : w.Completion)‖ ≤ 1) ↔ _
  rw [Units.val_inv_eq_inv_val,norm_inv,inv_le_one₀ (norm_pos_iff.mpr x.ne_zero)]
  exact le_antisymm_iff.symm

lemma U_infinite (w : IPlace K) (x : w.Completionˣ) : x ∈ U (.infinite w) := ⟨trivial,trivial⟩

lemma O_finite (w : FPlace K) :
    (O (.finite w) : Set w.Completion) = Metric.closedBall 0 1 :=
  Set.ext fun x => by rw [Metric.mem_closedBall,dist_zero_right]; rfl

lemma O_open (v : Place K) : IsOpen (O v : Set v.Completion) := by
  cases v with
  | infinite => exact isOpen_univ
  | finite w =>
    change IsOpen (O (.finite w) : Set w.Completion)
    rw [O_finite]
    exact IsUltrametricDist.isOpen_closedBall _ one_ne_zero

lemma U_open (v : Place K) : IsOpen (U v : Set v.Completionˣ) :=
  ((O_open v).preimage Units.continuous_val).inter
    ((O_open v).preimage (Units.continuous_val.comp continuous_inv))

lemma O_compact (w : FPlace K) : IsCompact (O (.finite w) : Set w.Completion) := by
  rw [O_finite]; exact isCompact_closedBall _ _

lemma U_compact (w : FPlace K) : IsCompact (U (.finite w) : Set w.Completionˣ) := by
  rw [Units.isOpenEmbedding_val.isEmbedding.isCompact_iff]
  suffices Units.val '' (U (.finite w) : Set w.Completionˣ) = Metric.sphere 0 1 by
    rw [this]
    exact isCompact_sphere _ _
  ext x
  rw [Metric.mem_sphere,dist_zero_right]
  exact ⟨by rintro ⟨y,h,rfl⟩; exact (U_finite _ _).mp h,
    fun h => ⟨Units.mk0 x (by rintro rfl; simp at h), (U_finite _ _).mpr h, rfl⟩⟩

variable (K)

abbrev Ade := Πʳ v : Place K, [v.Completion, O v]
abbrev Ide := Πʳ v : Place K, [v.Completionˣ, U v]

instance : Fact (∀ v : Place K, IsOpen (O v : Set v.Completion)) := ⟨O_open⟩
instance : Fact (∀ v : Place K, IsOpen (U v : Set v.Completionˣ)) := ⟨U_open⟩

instance : SecondCountableTopology (Ade K) := RP.second_countable O_open
scoped instance {R : Type} [NontriviallyNormedField R] [ProperSpace R] :
    SecondCountableTopology Rˣ := Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology
instance : SecondCountableTopology (Ide K) := RP.second_countable U_open

instance : LocallyCompactSpace (Ade K) :=
  locallyCompactSpace_of_addGroup _ (Place.eventually_cofinite_iff.mpr
    (Eventually.of_forall O_compact))

instance : LocallyCompactSpace (Ide K) :=
  locallyCompactSpace_of_group _ (Place.eventually_cofinite_iff.mpr
    (Eventually.of_forall U_compact))

def diag : K →+* Ade K where
  toFun x := ⟨fun _ => algebraMap K _ x, Place.eventually_cofinite_iff.mpr
    (FPlace.eventually_norm_le_one x)⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_one' := Subtype.ext (funext fun _ => map_one _)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _)
  map_mul' _ _ := Subtype.ext (funext fun _ => map_mul _ _ _)

variable {K}

@[simp] lemma diag_apply (x) (v) : diag K x v = algebraMap K _ x := rfl

def atPlace (v : Place K) : Kˣ →* v.Completionˣ :=
  Units.map (algebraMap K v.Completion).toMonoidHom

def principal (K : Type) [Field K] [NumberField K] [Places K] : Kˣ →* Ide K where
  toFun x := ⟨fun v => atPlace v x, Place.eventually_cofinite_iff.mpr
    ((FPlace.eventually_norm_eq_one x.ne_zero).mono fun w => (U_finite w (atPlace (.finite w) x)).mpr)⟩
  map_one' := Subtype.ext (funext fun v => map_one (atPlace v))
  map_mul' x y := Subtype.ext (funext fun v => map_mul (atPlace v) x y)

@[simp] lemma principal_apply (x) (v) : principal K x v = atPlace v x := rfl

/-- Forget invertibility. -/
def forget : Ide K →* Ade K where
  toFun x := ⟨fun v => x v,x.2.mono fun _ h => h.1⟩
  map_one' := rfl
  map_mul' _ _ := rfl

lemma continuous_forget : Continuous (forget : Ide K → Ade K) := by
  refine continuous_iff_continuousAt.mpr fun x =>
    RP.tendsto O_open (fun v => (Units.continuous_val.comp (continuous_eval v)).continuousAt) x.2 ?_
  have : {y : Ide K | ∀ v, x v ∈ U v → y v ∈ U v} ∈ 𝓝 x :=
    (isOpen_forall_imp_mem U_open).mem_nhds fun _ => id
  filter_upwards [this] with y hy v hx
  exact (hy v hx).1

lemma diag_discrete : ∃ B ∈ 𝓝 0, ∀ x, diag K x ∈ B → x = 0 := by
  let v : Place K := Place.infinite (Classical.ofNonempty)
  refine ⟨(RP.box (fun v => Metric.closedBall 0 1)) ∩
    (fun x : Ade K => x v) ⁻¹' Metric.ball 0 1, inter_mem ?_ ?_, ?_⟩
  · exact RP.box_nhds O_open (fun _ => Metric.closedBall_mem_nhds _ zero_lt_one)
      (Place.eventually_cofinite_iff.mpr (Eventually.of_forall fun w => (O_finite w).le))
  · exact (continuous_eval v).continuousAt (Metric.ball_mem_nhds _ zero_lt_one)
  rintro x ⟨hx,hv⟩
  by_contra nz
  have e := Place.product_formula nz
  let f := fun w : Place K => ‖algebraMap K w.Completion x‖ ^ w.localDegree
  have p (w) : 0 < f w := w.modulus_pos ((map_ne_zero _).mpr nz)
  have q (w) : f w ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) (by simpa using hx w)
  have j : f v < 1 := pow_lt_one₀ (norm_nonneg _) (by simpa using hv) v.localDegree_pos.ne'
  have h : (Function.mulSupport f).Finite := Place.eventually_modulus_eq_one nz
  have := Finset.prod_lt_prod₀ (s:=h.toFinset) (fun w _ => p w)
    (fun w _ => q w) ⟨v,h.mem_toFinset.mpr j.ne,j⟩
  rw [Finset.prod_const_one, ← finprod_eq_prod_of_mulSupport_subset _ (by simp)] at this
  exact this.ne e

lemma principal_discrete : ∃ B ∈ 𝓝 1, ∀ x, principal K x ∈ B → x = 1 := by
  obtain ⟨B,n,h⟩ := diag_discrete (K:=K)
  refine ⟨(fun x => forget x - 1) ⁻¹' B, (continuous_forget.sub continuous_const).continuousAt
    (show B ∈ 𝓝 (forget 1 - 1) by simpa), ?_⟩
  intro x hx
  have := h (↑x - 1) (by rw [map_sub,map_one]; exact hx)
  exact Units.ext (sub_eq_zero.mp this)

variable (K)

abbrev AQ := Ade K ⧸ (diag K).toAddMonoidHom.range
abbrev Classes := Ide K ⧸ (principal K).range

instance : DiscreteTopology ((diag K).toAddMonoidHom.range) := by
  obtain ⟨B,n,h⟩ := diag_discrete (K:=K)
  apply discreteTopology_of_isOpen_singleton_zero
  apply isOpen_iff_mem_nhds.mpr; rintro _ rfl
  refine mem_of_superset (continuous_subtype_val.continuousAt n) ?_
  rintro ⟨_,x,rfl⟩ hx
  exact Subtype.ext (show diag K x = 0 by rw [h x hx,map_zero])

instance : DiscreteTopology (principal K).range := by
  obtain ⟨B,n,h⟩ := principal_discrete (K:=K)
  apply discreteTopology_of_isOpen_singleton_one
  apply isOpen_iff_mem_nhds.mpr; rintro _ rfl
  refine mem_of_superset (continuous_subtype_val.continuousAt n) ?_
  rintro ⟨_,x,rfl⟩ hx
  exact Subtype.ext (show principal K x = 1 by rw [h x hx,map_one])

instance : IsClosed ((diag K).toAddMonoidHom.range : Set (Ade K)) :=
  _root_.AddSubgroup.isClosed_of_discreteTopology

instance : IsClosed ((principal K).range : Set (Ide K)) :=
  _root_.Subgroup.isClosed_of_discreteTopology

variable {K}

abbrev q : Ide K →* Classes K := QuotientGroup.mk' _
abbrev qa : Ade K →+ AQ K := QuotientAddGroup.mk' _

theorem open_q : IsOpenQuotientMap (q (K:=K)) := QuotientGroup.isOpenQuotientMap_mk
theorem open_qa : IsOpenQuotientMap (qa (K:=K)) := QuotientAddGroup.isOpenQuotientMap_mk

lemma q_one (x) : q (principal K x) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr ⟨_,rfl⟩

lemma qa_zero (x) : qa (diag K x) = 0 :=
  (QuotientAddGroup.eq_zero_iff _).mpr ⟨_,rfl⟩

open Classical in
def inject (v : Place K) : v.Completionˣ →* Ide K where
  toFun := mulSingle U v
  map_one' := mulSingle_one ..
  map_mul' := mulSingle_mul U v

open Classical in
@[simp] lemma inject_same (v : Place K) (x) : inject v x v = x := mulSingle_eq_same (G := fun v : Place K => v.Completionˣ) U v x

open Classical in
@[simp] lemma inject_ne (v : Place K) (x) (w) (h : w ≠ v) : inject v x w = 1 :=
  mulSingle_eq_of_ne (G := fun v : Place K => v.Completionˣ) U x h

lemma continuous_inject (v : Place K) : Continuous (inject v) := by
  refine continuous_iff_continuousAt.mpr fun _ =>
    RP.tendsto U_open (fun w => ?_) (eventually_cofinite_ne v)
      (Eventually.of_forall fun _ _ h => by simp [h])
  by_cases h : w = v
  · subst w; simp_rw [inject_same]; exact tendsto_id
  · simp [h]

lemma hasProd_inject (x : Ide K) : HasProd (fun v => inject v (x v)) x := by
  let f v := inject v (x v)
  let g (v : Place K) : Ide K →* v.Completionˣ :=
    ⟨⟨fun y => y v,rfl⟩, fun _ _ => rfl⟩
  have k (s : Finset (Place K)) (v) : (∏ w ∈ s, f w) v = ∏ w ∈ s, f w v :=
    map_prod (g v) f s
  change Tendsto (fun s => ∏ w ∈ s, f w) atTop (𝓝 x)
  refine RP.tendsto U_open (fun v => ?_) x.2 (Eventually.of_forall fun s v h => ?_)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_finset_mem_atTop v] with s h
    rw [k,Finset.prod_eq_single_of_mem v h (fun w _ e => inject_ne _ _ _ e.symm)]
    exact (inject_same ..).symm
  · rw [k]
    apply (U v).prod_mem
    intro w _
    by_cases e : v = w
    · subst w; simpa [f]
    · simp [f,e]

section assemble
variable {G : Type*} [CommMonoid G] [TopologicalSpace G]

lemma classes_ext [T2Space G] (m n : Classes K →* G)
    (cm : Continuous m) (cn : Continuous n)
    (h : ∀ v x, m (q (inject v x)) = n (q (inject v x))) : m = n := by
  apply DFunLike.ext; intro z
  obtain ⟨x,rfl⟩ := open_q.surjective z
  apply (((hasProd_inject x).map q open_q.continuous).map m cm).unique
  simp only [Function.comp_def,h]
  exact ((hasProd_inject x).map q open_q.continuous).map n cn

theorem assemble [ContinuousMul G]
    (f : ∀ v : Place K, v.Completionˣ →* G) (cf : ∀ v, Continuous (f v))
    (tail : ∀ᶠ v in cofinite, ∀ x ∈ U v, f v x = 1)
    (pr : ∀ x, ∏ᶠ v, f v (atPlace v x) = 1) :
    ∃ m : Classes K →* G, Continuous m ∧
      (∀ x, m (q x) = ∏ᶠ v, f v (x v)) ∧
      (∀ v x, m (q (inject v x)) = f v x) := by
  have fs (x : Ide K) : Function.HasFiniteMulSupport (fun v => f v (x v)) := by
    change ∀ᶠ v in cofinite, f v (x v) = 1
    filter_upwards [tail,x.2] with v hv hx
    exact hv _ hx
  let g : Ide K →* G := {
    toFun x := ∏ᶠ v, f v (x v)
    map_one' := by simp
    map_mul' x y := by
      simp only [RestrictedProduct.mul_apply,map_mul]
      exact finprod_mul_distrib (fs _) (fs _)
  }
  refine ⟨QuotientGroup.lift _ g (by rintro _ ⟨x,rfl⟩; exact pr x), ?_, fun _ => rfl, ?_⟩
  · exact open_q.isQuotientMap.continuous_iff.mpr (RP.continuous_finprod U_open tail cf)
  · intro v x
    change (∏ᶠ w, f w (inject v x w)) = _
    rw [finprod_eq_single _ v, inject_same]
    intro w h
    rw [inject_ne _ _ _ h,map_one]
end assemble

def modAt (v : Place K) : v.Completionˣ →* ℝ where
  toFun x := v.modulus x
  map_mul' _ _ := v.modulus_mul ..
  map_one' := by simp [Place.modulus]

lemma modAt_pos (v : Place K) (x) : 0 < modAt v x := v.modulus_pos x.ne_zero

lemma modAt_cont (v : Place K) : Continuous (modAt v) :=
  Units.continuous_val.norm.pow _

lemma modAt_tail : ∀ᶠ v : Place K in cofinite, ∀ x ∈ U v, modAt v x = 1 :=
  Place.eventually_cofinite_iff.mpr (Eventually.of_forall fun w x h =>
    show ‖(x : w.Completion)‖ ^ w.localDegree = _ by rw [(U_finite w x).mp h,one_pow])

lemma modAt_finite (x : Ide K) : Function.HasFiniteMulSupport (fun v => modAt v (x v)) := by
  change ∀ᶠ v in cofinite, _
  filter_upwards [modAt_tail,x.2] with v hv hx
  exact hv _ hx

lemma modulus_exists : ∃ m : Classes K →* ℝ, Continuous m ∧
      (∀ x, m (q x) = ∏ᶠ v, modAt v (x v)) ∧
      (∀ v x, m (q (inject v x)) = modAt v x) :=
  assemble modAt modAt_cont modAt_tail (fun x => Place.product_formula_modulus x.ne_zero)

@[no_expose] def modulus : Classes K →* ℝ := modulus_exists.choose

lemma modulus_cont : Continuous (modulus (K:=K)) := modulus_exists.choose_spec.1
lemma modulus_q (x : Ide K) : modulus (q x) = ∏ᶠ v, modAt v (x v) :=
  modulus_exists.choose_spec.2.1 _
lemma modulus_inject (v : Place K) (x) : modulus (q (inject v x)) = modAt v x :=
  modulus_exists.choose_spec.2.2 _ _

lemma modulus_pos (z : Classes K) : 0 < modulus z := by
  obtain ⟨x,rfl⟩ := open_q.surjective z
  rw [modulus_q]
  have h : (Function.mulSupport (fun v => modAt v (x v))).Finite := modAt_finite x
  rw [finprod_eq_prod_of_mulSupport_subset (s:=h.toFinset) _ (by simp)]
  exact Finset.prod_pos fun _ _ => modAt_pos _ _

def logSize (z : Classes K) : ℝ := Real.log (modulus z)

lemma logSize_mul (x y : Classes K) : logSize (x*y) = logSize x + logSize y := by
  rw [logSize,map_mul,Real.log_mul (modulus_pos _).ne' (modulus_pos _).ne']
  rfl

lemma logSize_cont : Continuous (logSize (K:=K)) :=
  modulus_cont.log (fun _ => (modulus_pos _).ne')

lemma logSize_surj : Function.Surjective (logSize (K:=K)) := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (IPlace K))
  intro t
  let x : w.Completionˣ := Units.mk0
    (algebraMap ℝ _ (Real.exp (t / w.localDegree))) ((map_ne_zero _).mpr (Real.exp_pos _).ne')
  refine ⟨q (inject (.infinite w) x), ?_⟩
  rw [logSize,modulus_inject]
  change Real.log (‖(x : w.Completion)‖ ^ w.localDegree) = _
  rw [Real.log_pow]
  dsimp [x]
  rw [norm_algebraMap',Real.norm_of_nonneg (Real.exp_pos _).le,Real.log_exp,mul_div_cancel₀]
  exact_mod_cast w.localDegree_pos.ne'

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT
