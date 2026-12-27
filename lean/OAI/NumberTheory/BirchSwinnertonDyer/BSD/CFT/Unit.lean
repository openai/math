module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT.Herbrand
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldAbsolute
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT.GlobalWave
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT.LocalLattice
import Mathlib.LinearAlgebra.Matrix.Gershgorin

/-!
# S-units

For equivariance, adjoin to the S-units the free group on a scale,
embedded into the ideles by archimedean dilation. Compactness gives
recurrence modulo this extended lattice. Applied to a single place,
it yields a strictly diagonally dominant log vector. This property is
stable under averaging so we can make the lattice equivariant without
a representation-theoretic descent argument.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT

open Topology Filter RestrictedProduct

open Multiplicative

namespace Peak

variable {G I X : Type} [Group G] [MulAction G I] [Fintype I] [CommGroup X]

/-- Equivariant lattice construction. -/
private theorem lattice [Fintype G] (a : Act G X) (L : I → X →* Multiplicative ℝ)
    (fin : ∀ R : I → ℝ, {x | ∀ i, |(L i x).toAdd| ≤ R i}.Finite)
    (eqv : ∀ i g x, L i (a g x) = L (g⁻¹ • i) x)
    (high : ∀ i, ∃ x, Fintype.card I < (L i x).toAdd ∧ ∀ j, j ≠ i → |(L j x).toAdd| ≤ 1) :
    ∃ e : (I → Multiplicative ℤ) →* X, Function.Injective e ∧ e.range.index ≠ 0 ∧
      ∀ g y, e (fun i => y (g⁻¹ • i)) = a g (e y) := by
  classical
  choose f hf using high
  let v i := ∏ g, a g (f (g⁻¹ • i))
  have perm (i) (g) : v (g • i) = a g (v i) := by
    unfold v
    rw [map_prod, ← Equiv.prod_comp (Equiv.mulLeft g)]
    refine Finset.prod_congr rfl (fun h _ => ?_)
    simp [mul_smul]
  let A : Matrix I I ℝ := Matrix.of fun i j => (L i (v j)).toAdd
  have entry (i j) : A i j = ∑ g : G, (L (g⁻¹ • i) (f (g⁻¹ • j))).toAdd := by
    simp [A,v,map_prod,eqv]
  have u : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
    apply det_ne_zero_of_sum_col_lt_diag
    intro k
    have b : Fintype.card I * (Fintype.card G:ℝ) < ‖A k k‖ := by
      rw [entry,Real.norm_eq_abs,mul_comm]
      apply lt_of_lt_of_le _ (le_abs_self _)
      simpa using (Finset.sum_lt_sum_of_nonempty (s := Finset.univ) Finset.univ_nonempty
        (fun (g : G) _ => (hf (g⁻¹ • k)).1))
    refine lt_of_le_of_lt (Finset.sum_le_card_nsmul _ _ (Fintype.card G:ℝ) ?_ |>.trans ?_) b
    · intro i hi; rw [entry]
      rw [show (Fintype.card G:ℝ) = ∑ _ : G, (1:ℝ) by simp]
      exact norm_sum_le_of_le _ (fun g _ => (hf _).2 _ ((MulAction.injective (g⁻¹)).ne (Finset.mem_erase.mp hi).1))
    · rw [nsmul_eq_mul]
      gcongr
      exact Finset.card_le_univ _
  let e : (I → Multiplicative ℤ) →* X :=
    { toFun := fun y => ∏ i, v i ^ (y i).toAdd
      map_one' := by simp
      map_mul' := by simp [zpow_add,Finset.prod_mul_distrib] }
  let c (y : I → Multiplicative ℤ) (i) : ℝ := (y i).toAdd
  have mat y i : A.mulVec (c y) i = (L i (e y)).toAdd := by
    simp [Matrix.mulVec,dotProduct,e,A,c,map_prod,mul_comm]
  refine ⟨e,?_,?_,?_⟩
  · intro y z h
    have b : c y = c z := Matrix.mulVec_injective_of_isUnit u
      (by ext i; rw [mat,mat,h])
    exact funext fun i => toAdd.injective (Int.cast_injective (α:=ℝ) (congrFun b i))
  · refine @Subgroup.index_ne_zero_of_finite _ _ _ ?_
    refine Set.finite_univ_iff.mp (((fin (fun i => ∑ j, |A i j|)).image
      (QuotientGroup.mk (s:=e.range))).subset fun t _ => ?_)
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective t
    obtain ⟨r,eq⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr u (fun i => (L i x).toAdd)
    let y i := ofAdd ⌊r i⌋
    refine ⟨x / e y, fun i => ?_, Eq.symm (QuotientGroup.eq_iff_div_mem.mpr (by
      rw [div_div_cancel]; exact ⟨_,rfl⟩))⟩
    rw [map_div,toAdd_div, ← mat,← congrFun eq i,← Pi.sub_apply, ← A.mulVec_sub]
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (show |Int.fract (r j)| ≤ 1 by rw [abs_of_nonneg (Int.fract_nonneg _)]; exact (Int.fract_lt_one _).le)
  · intro g y
    simp only [e,MonoidHom.coe_mk,OneHom.coe_mk,map_prod]
    rw [← Equiv.prod_comp (MulAction.toPerm g)]
    simp [perm]

end Peak

variable {K : Type} [Field K] [NumberField K] [Places K]

lemma size_div (x y : Classes K) : logSize (x/y) = logSize x - logSize y :=
  eq_sub_of_add_eq ((logSize_mul _ _).symm.trans (by rw [div_mul_cancel]))

lemma compact_slab (a b : ℝ) :
    IsCompact {x : Classes K | logSize x ∈ Set.Icc a b} := by
  let w : IPlace K := Classical.arbitrary _
  let f (t : ℝ) : w.Completionˣ := Units.mk0
    (algebraMap ℝ _ (Real.exp (t / w.localDegree))) ((map_ne_zero _).mpr (Real.exp_pos _).ne')
  have cf : Continuous f := Units.isOpenEmbedding_val.isInducing.continuous_iff.mpr
    ((continuous_algebraMap ℝ _).comp
      (continuous_id'.div_const _).rexp)
  let g t := q (inject (.infinite w) (f t))
  have cg : Continuous g := open_q.continuous.comp ((continuous_inject _).comp cf)
  have eq (t) : logSize (g t) = t := by
    unfold g; rw [logSize,modulus_inject]
    change Real.log (‖(f t : w.Completion)‖ ^ w.localDegree) = t
    rw [Real.log_pow]
    dsimp [f]
    rw [norm_algebraMap',Real.norm_of_nonneg (Real.exp_pos _).le,Real.log_exp,mul_div_cancel₀]
    exact_mod_cast w.localDegree_pos.ne'
  apply ((compact_kernel (K:=K)).mul (isCompact_Icc (a:=a) (b:=b) |>.image cg)).of_isClosed_subset
    (isClosed_Icc.preimage logSize_cont)
  intro x hx
  exact ⟨x / g (logSize x), by simp [size_div,eq], _, ⟨_,hx,rfl⟩, div_mul_cancel ..⟩

/-- Adjust into a bounded slab. -/
lemma into_slab {a : Classes K} (p : 0 < logSize a) (x : Classes K) :
    ∃ z : ℤ, logSize (x / a^z) ∈ Set.Icc 0 (logSize a) := by
  refine ⟨⌊logSize x / logSize a⌋, ?_⟩
  rw [size_div]
  have e (z : ℤ) : logSize (a^z) = z * logSize a := by
    rw [logSize,map_zpow,Real.log_zpow]; rfl
  rw [e]
  constructor
  · exact sub_nonneg.mpr ((le_div_iff₀ p).mp (Int.floor_le _))
  · linarith [(div_lt_iff₀ p).mp (Int.lt_floor_add_one (logSize x / logSize a))]

/-- Power recurrence modulo a scale. -/
lemma recurrent {a : Classes K} (p : 0 < logSize a) (x : Classes K)
    {V : Set (Classes K)} (h : V ∈ 𝓝 1) :
    ∃ (n : ℕ) (z : ℤ), 0 < n ∧ x^n / a^z ∈ V := by
  choose f hf using fun n : ℕ => into_slab p (x^n)
  obtain ⟨y,_,φ,s,t⟩ := (compact_slab (K:=K) 0 (logSize a)).tendsto_subseq hf
  have t' := (t.comp (tendsto_add_atTop_nat 1)).div' t
  rw [div_self'] at t'
  obtain ⟨n,hn⟩ := (t'.eventually (show ∀ᶠ z in 𝓝 1, z ∈ V from h)).exists
  have pos : φ n < φ (n+1) := s n.lt_succ_self
  refine ⟨_, f (φ (n+1)) - f (φ n), Nat.sub_pos_of_lt pos, ?_⟩
  rw [zpow_sub,pow_sub _ pos.le, ← div_eq_mul_inv, ← div_eq_mul_inv]
  erw [div_div_div_comm (x^_) (x^_) (a^_) (a^_)]
  exact hn

def restricted (S : Set (Place K)) : Subgroup (Ide K) where
  carrier := {x | ∀ v ∉ S, x v ∈ U v}
  one_mem' _ _ := (U _).one_mem
  mul_mem' h g _ v := (U _).mul_mem (h _ v) (g _ v)
  inv_mem' h _ v := (U _).inv_mem (h _ v)

lemma restricted_mono {S T : Set (Place K)} (h : S ⊆ T) : restricted S ≤ restricted T :=
  fun _ hx v hv => hx v (mt (@h _) hv)

lemma inject_restricted {S : Set (Place K)} {v} (hv : v ∈ S) (x) :
    inject v x ∈ restricted S := by
  intro w hw
  rw [inject_ne _ _ _ (by rintro rfl; contradiction)]
  exact (U _).one_mem

lemma restricted_open (S : Set (Place K)) : IsOpen (restricted S : Set (Ide K)) :=
  isOpen_forall_imp_mem U_open

/-- S-units. -/
def units (S : Set (Place K)) : Subgroup Kˣ := (restricted S).comap (principal K)

def logAt (v : Place K) : Ide K →* Multiplicative ℝ where
  toFun x := ofAdd (Real.log ‖(x v : v.Completion)‖)
  map_one' := by simp
  map_mul' x y := by
    change ofAdd (Real.log ‖↑(x v) * (y v : v.Completion)‖) = _
    rw [norm_mul,Real.log_mul (by simp) (by simp)]
    rfl

lemma logAt_cont (v : Place K) : Continuous (fun x => (logAt v x).toAdd) :=
  (Units.continuous_val.comp (RestrictedProduct.continuous_eval v)).norm.log (fun x => by simp)

def scaleLocal : ∀ v : Place K, v.Completionˣ
  | .finite _ => 1
  | .infinite v => Units.mk0 (algebraMap ℝ _ 2) ((map_ne_zero _).mpr (by norm_num))

def scale (K : Type) [Field K] [NumberField K] [Places K] : Ide K :=
  ⟨scaleLocal, Place.eventually_cofinite_iff.mpr (.of_forall fun _ => (U _).one_mem)⟩

lemma scale_in (S : Set (Place K)) : scale K ∈ restricted S := by
  rintro (v|v) _
  · exact (U _).one_mem
  · exact U_infinite ..

lemma scale_pos : 0 < logSize (q (scale K)) := by
  unfold logSize
  rw [modulus_q,Place.finprod_split _ (modAt_finite _),
    finprod_eq_one_of_forall_eq_one (fun _ => show modAt (.finite _) ((scale K) _) = _ from map_one _),
    one_mul]
  let := Fintype.ofFinite (IPlace K)
  rw [finprod_eq_prod_of_fintype]
  rw [Real.log_prod (fun _ _ => (modAt_pos _ _).ne')]
  refine Finset.sum_pos (fun v _ => Real.log_pos ?_) Finset.univ_nonempty
  change 1 < ‖algebraMap ℝ v.Completion 2‖ ^ v.localDegree
  rw [norm_algebraMap']
  exact one_lt_pow₀ (by norm_num) v.localDegree_pos.ne'

variable (S : Set (Place K))

def extend : (units S × Multiplicative ℤ) →* Ide K where
  toFun x := principal K x.1 * scale K ^ x.2.toAdd
  map_one' := by simp
  map_mul' := by intros; simp only [Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul,map_mul,
    toAdd_mul,zpow_add]; exact mul_mul_mul_comm ..

lemma extend_in (x) : extend S x ∈ restricted S :=
  (restricted S).mul_mem x.1.property ((restricted S).zpow_mem (scale_in S) _)

lemma extend_discrete :
    ∃ V ∈ 𝓝 1, ∀ x, extend S x ∈ V → x = 1 := by
  let f (x : Ide K) := |logSize (q x)|
  have c : Continuous f := (logSize_cont.comp open_q.continuous).abs
  have e : f 1 = 0 := by unfold f logSize; rw [map_one,map_one,Real.log_one,abs_zero]
  obtain ⟨B,hb,h⟩ := principal_discrete (K:=K)
  have r : 0 < logSize (q (scale K)) := scale_pos
  refine ⟨_, inter_mem hb (c.continuousAt (gt_mem_nhds (e.trans_lt r))), ?_⟩
  rintro ⟨x,z⟩ ⟨hx,hz⟩
  change principal K x * scale K ^ z.toAdd ∈ B at hx
  change |logSize (q (principal K x * scale K ^ z.toAdd))| < _ at hz
  rw [map_mul,q_one] at hz
  erw [one_mul (q (scale K ^ z.toAdd)),map_zpow] at hz
  unfold logSize at hz r
  rw [map_zpow,Real.log_zpow,abs_mul,abs_of_pos r] at hz
  have b : |z.toAdd| < 1 := by
    have : |(z.toAdd:ℝ)| < 1 := lt_of_mul_lt_mul_right (by simpa only [one_mul] using hz) r.le
    exact_mod_cast this
  have vz : z.toAdd = 0 := by rw [abs_lt] at b; omega
  rw [vz,zpow_zero,mul_one] at hx
  exact Prod.ext (Subtype.ext (h _ hx)) (toAdd.injective vz)

lemma extend_compact {B} (h : IsCompact B) : (extend S ⁻¹' B).Finite := by
  by_contra inf
  let j := Set.Infinite.natEmbedding _ inf
  obtain ⟨y,_,φ,s,t⟩ := h.tendsto_subseq (x:=fun n => extend S (j n)) (fun n => (j n).property)
  obtain ⟨V,v,g⟩ := extend_discrete S
  have t' := (t.comp (tendsto_add_atTop_nat 1)).div' t
  rw [div_self'] at t'
  obtain ⟨n,hn⟩ := (t'.eventually (show ∀ᶠ x in 𝓝 1, x ∈ V from v)).exists
  exact (s n.lt_succ_self).ne' (j.injective (Subtype.ext (div_eq_one.mp (g _ (by rw [map_div]; exact hn)))))

lemma extend_fin (s : S.Finite) (all : ∀ v, Place.infinite v ∈ S) (R : S → ℝ) :
    {x | ∀ i : S, |(logAt i.1 (extend S x)).toAdd| ≤ R i}.Finite := by
  classical
  let B (v : Place K) : Set v.Completionˣ :=
    if h : v ∈ S then
      {x | ‖(x : v.Completion)‖ ∈ Set.Icc (Real.exp (-R ⟨v,h⟩)) (Real.exp (R ⟨v,h⟩))}
    else U v
  have c : IsCompact (RP.box B : Set (Ide K)) := by
    apply RP.isCompact_box U_open
    · intro v; unfold B; split
      · exact compact_annulus _ (Real.exp_pos _) _
      · rename_i h; cases v with
        | finite _ => exact U_compact _
        | infinite _ => exact (h (all _)).elim
    · filter_upwards [s.compl_mem_cofinite] with v hv
      unfold B; rw [_root_.dite_eq_right hv]
  refine (extend_compact S c).subset (fun x hx v => ?_)
  unfold B; split
  · rename_i h
    rw [_root_.Set.mem_ofPred,Set.mem_Icc, ← Real.le_log_iff_exp_le (by simp),
      ← Real.log_le_iff_le_exp (by simp)]
    exact abs_le.mp (hx ⟨v,h⟩)
  · exact extend_in S x v ‹_›

lemma extend_high [Fintype S] (i : S) :
    ∃ x, Fintype.card S < (logAt i.1 (extend S x)).toAdd ∧
      ∀ j : S, j ≠ i → |(logAt j.1 (extend S x)).toAdd| ≤ 1 := by
  let V := {y | y ∈ restricted S ∧ ∀ j : S, |(logAt j.1 y).toAdd| < 1}
  have v : V ∈ 𝓝 1 := by
    change ∀ᶠ y in 𝓝 1, y ∈ restricted S ∧ _
    refine Eventually.and ((restricted_open S).mem_nhds (restricted S).one_mem)
      (eventually_all.mpr fun j => ?_)
    exact (logAt_cont _).abs.continuousAt (gt_mem_nhds (by simp))
  have w : q '' V ∈ 𝓝 1 := by
    simpa using open_q.isOpenMap.image_mem_nhds v
  obtain ⟨a,r⟩ := NormedField.exists_lt_norm i.1.Completion (Real.exp (Fintype.card S + 1))
  have p := (Real.exp_pos _).trans r
  let b := Units.mk0 a (norm_pos_iff.mp p)
  let t := inject i.1 b
  obtain ⟨n,z,hn,y,⟨hy,g⟩,e⟩ := recurrent (scale_pos (K:=K)) (q t) w
  have u : q (t^n / y) = q (scale K ^ z) := by
    erw [map_div q (t^n) y,map_pow,map_zpow,e]
    exact div_div_cancel (q t ^ n) (q (scale K)^z)
  obtain ⟨k,hk⟩ := (QuotientGroup.eq_iff_div_mem (N:=(principal K).range)).mp u
  have hk' : k ∈ units S := by
    change principal K k ∈ restricted S
    rw [hk]
    exact (restricted S).div_mem ((restricted S).div_mem
      ((restricted S).pow_mem (inject_restricted i.property b) _) hy)
      ((restricted S).zpow_mem (scale_in S) _)
  let x : units S × Multiplicative ℤ := (⟨k,hk'⟩,ofAdd z)
  have log (j) :
      (logAt j (extend S x)).toAdd = n * (logAt j t).toAdd - (logAt j y).toAdd := by
    rw [show extend S x = principal K k * scale K ^ z from rfl,hk,div_mul_cancel,map_div,map_pow]
    simp
  refine ⟨x,?_,fun j h => ?_⟩
  · have l : Fintype.card S + 1 < (logAt i.1 t).toAdd := by
      change _ < Real.log ‖(inject i.1 b i.1 : i.1.Completion)‖
      rw [inject_same]
      exact (Real.lt_log_iff_exp_lt p).mpr r
    have : (1:ℝ) ≤ n := by exact_mod_cast hn
    rw [log]
    nlinarith [(abs_lt.mp (g i)).2]
  · have l : (logAt j.1 t).toAdd = 0 := by
      change Real.log ‖(inject i.1 b j.1 : j.1.Completion)‖ = 0
      rw [inject_ne _ _ _ (fun e => h (Subtype.ext e)),Units.val_one,norm_one,Real.log_one]
    rw [log,l,mul_zero,zero_sub,abs_neg]
    exact (g j).le

lemma mem_units (all : ∀ v, Place.infinite v ∈ S) (x) :
    x ∈ units S ↔ ∀ v ∉ S, v.abs (x : K) = 1 := by
  refine forall_congr' fun v => forall_congr' fun h => ?_
  cases v with
  | finite v => exact U_finite ..
  | infinite v => exact (h (all _)).elim

section equivariance
variable (k : Type) [Field k] [NumberField k] [Algebra k K]

structure Good : Prop where
  fin : S.Finite
  all : ∀ v, Place.infinite v ∈ S
  stable : ∀ (g : Gal(K/k)), ∀ v ∈ S, g • v ∈ S

variable {S k}

abbrev Good.action (h : Good S k) : MulAction Gal(K/k) S where
  smul g v := ⟨_,h.stable g _ v.property⟩
  one_smul _ := Subtype.ext (one_smul ..)
  mul_smul _ _ _ := Subtype.ext (mul_smul ..)

omit [NumberField k] in
lemma abs_act (g : Gal(K/k)) (v : Place K) (x : Kˣ) :
    v.abs (↑(g • x)) = (g⁻¹ • v).abs x := (Place.abs_smul v g⁻¹ x).symm

def Good.unitAct (h : Good S k) : Act Gal(K/k) (units S) :=
  Act.sub (MulDistribMulAction.toMonoidEnd _ _) _ (by
    intro g x hx
    refine (mem_units S h.all (g • x)).mpr (fun v hv => ?_)
    rw [abs_act]
    exact (mem_units S h.all x).mp hx _ (fun e => hv (by simpa using h.stable g _ e)))

private lemma scale_inf (v : IPlace K) :
    logAt (.infinite v) (scale K) = ofAdd (Real.log ‖(2:ℝ)‖) := by
  change ofAdd (Real.log ‖algebraMap ℝ v.Completion 2‖) = _
  rw [norm_algebraMap']

lemma Good.lattice (h : Good S k) :
    letI := h.action
    ∃ e : (S → Multiplicative ℤ) →* units S × Multiplicative ℤ,
      Function.Injective e ∧ e.range.index ≠ 0 ∧
      ∀ (g : Gal(K/k)) y, e (fun i => y (g⁻¹ • i)) =
        (Act.prod h.unitAct (Act.trivial _ _)) g (e y) := by
  let := h.action
  let := h.fin.fintype
  refine Peak.lattice _ (fun i => (logAt i.1).comp (extend S)) (extend_fin S h.fin h.all)
    ?_ (extend_high S)
  rintro ⟨v,hv⟩ g ⟨x,z⟩
  change logAt v (principal K (g • x.val) * scale K ^ z.toAdd) =
    logAt (g⁻¹ • v) (principal K x.val * scale K ^ z.toAdd)
  have p : logAt v (principal K (g • x.val)) = logAt (g⁻¹ • v) (principal K x.val) :=
    congrArg (fun r => ofAdd (Real.log r)) (abs_act g v x.val)
  have s : logAt v (scale K) = logAt (g⁻¹ • v) (scale K) := by
    cases v with
    | finite v =>
      change ofAdd (Real.log ‖(1 : v.Completion)‖) =
        ofAdd (Real.log ‖(1 : (g⁻¹ • v).Completion)‖); rw [norm_one,norm_one]
    | infinite v => rw [Place.smul_infinite,scale_inf,scale_inf]
  rw [map_mul,map_mul,map_zpow,map_zpow,p,s]

end equivariance

/-- Every idele has the same valuations outside S as some principal. -/
def Clears : Prop := ∀ x : Ide K, ∃ k, x / principal K k ∈ restricted S

lemma Clears.mono {S T : Set (Place K)} (c : Clears S) (h : S ⊆ T) : Clears T := by
  intro x; obtain ⟨k,hk⟩ := c x
  exact ⟨k,restricted_mono h hk⟩

lemma clears_exists : ∃ S : Set (Place K), S.Finite ∧ Clears S := by
  classical
  let V (T : Finset (Place K)) := q '' (restricted (T:Set (Place K)) : Set (Ide K))
  have c : ∀ x, ∃ T, x ∈ V T := by
    intro x; obtain ⟨x,rfl⟩ := open_q.surjective x
    have fs : {v | x v ∉ U v}.Finite := x.2
    exact ⟨fs.toFinset,x,fun v hv => by_contra fun h => hv (fs.mem_toFinset.mpr h),rfl⟩
  have m : Monotone V := fun _ _ h => Set.image_mono (restricted_mono h)
  obtain ⟨T,h⟩ := (compact_slab 0 (logSize (q (scale K)))).elim_directed_cover V
    (fun _ => open_q.isOpenMap _ (restricted_open _))
    (fun x _ => Set.mem_iUnion.mpr (c x)) m.directed_le
  refine ⟨_,T.finite_toSet,fun x => ?_⟩
  obtain ⟨z,hz⟩ := into_slab scale_pos (q x)
  obtain ⟨y,hy,e⟩ := h hz
  have d : q x = q (y * scale K ^ z) := by
    rw [map_mul,map_zpow,e]
    exact (div_mul_cancel ..).symm
  obtain ⟨k,hk⟩ := (QuotientGroup.eq_iff_div_mem (N:=(principal K).range)).mp d
  refine ⟨k,?_⟩
  rw [hk,div_div_cancel]
  exact (restricted _).mul_mem hy ((restricted _).zpow_mem (scale_in _) _)

theorem exists_global_units_lattice
    (K : Type) [Field K] [NumberField K]
    {L : Type} [Field L] [NumberField L] [Places L] [Algebra K L]
    (S : Set (Place L)) (hS : S.Finite) (hinf : ∀ v, Place.infinite v ∈ S)
    (hact : ∀ (g : Gal(L/K)), ∀ v ∈ S, g • v ∈ S)
    (U : AddSubgroup (Additive Lˣ))
    (hU : ∀ x, x ∈ U ↔ ∀ v : FPlace L, Place.finite v ∉ S →
      ‖algebraMap L v.Completion (x.toMul : L)‖ = 1) :
    ∃ e : (S → ℤ) →+ U × ℤ,
    Function.Injective e ∧ e.range.index ≠ 0 ∧
    ∀ (g : Gal(L/K)) (x : S → ℤ),
      let y := e (fun v => x ⟨_, hact g⁻¹ _ v.property⟩)
      y.1.1.toMul = g • (e x).1.1.toMul ∧ y.2 = (e x).2 := by
  have h : Good S K := ⟨hS,hinf,hact⟩
  have eq : U = (units S).toAddSubgroup := by
    ext x; rw [hU]
    change _ ↔ x.toMul ∈ units S
    rw [mem_units S hinf]
    refine ⟨?_,fun g v => g _⟩
    rintro g (v|v) hv
    · exact g v hv
    · exact (hv (hinf v)).elim
  subst U
  obtain ⟨e,i,f,g⟩ := h.lattice
  exact ⟨⟨⟨e,map_one e⟩,map_mul e⟩,i,f,
    fun σ x => ⟨congrArg (fun p => p.1.val) (g σ x), by have a := congrArg Prod.snd (g σ x); exact a⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT
