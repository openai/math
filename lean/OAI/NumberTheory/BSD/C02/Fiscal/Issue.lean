module
public import OAI.NumberTheory.BSD.C02.Fiscal.Premium
public import OAI.NumberTheory.BSD.C02.Fiscal.Echo
public import OAI.NumberTheory.BSD.C02.Fiscal.Quote
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Issuance

Interpret a configuration as the set of ledger elements obtained
with some nonnegative penalty per sensor. This is compatible with
paths, held stamps, and label pullback. We also give the sharp estimate
for issuance of a final test: scale s versus scale r*s via a path of
plain, rather than actual, invoice booking.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C02.Mill.Sun
open RankCircuits hiding Config
open Config Filter NumberField
open scoped Pointwise Classical

abbrev Spec (K : Type) [Field K] (α : Type) := Config (.cash K) scene K α

variable {K α β : Type} [Field K] [Finite α] {σ : Arch K}

/-- Interpretation of a configuration, as a set. -/
def issue (σ : Arch K) : Spec K α →+ Set (Ledger α) where
  toFun x :=
    (x.records.map fun p => ({stamp p.site (Quotient.mk p.eqv)} : Set (Ledger α))).sum +
    (x.sensors.map fun z => Echo.net σ z '' Set.Ici 0).sum +
    (x.matrices.map fun q => ({Audit.actual q.val σ q.read q.center q.size} : Set (Ledger α))).sum
  map_zero' := by simp
  map_add' _ _ := by
    simp only [records_add, sensors_add, matrices_add, Multiset.map_add, Multiset.sum_add]
    ac_rfl

def Issued (σ : Arch K) (x : Spec K α) (v : Ledger α) : Prop :=
  v ∈ issue σ x

namespace Issued

variable {x y : Spec K α} {v w : Ledger α}

lemma zero_iff : Issued σ (0 : Spec K α) v ↔ v = 0 := by simp [Issued]

lemma zero (σ : Arch K) : Issued σ (0 : Spec K α) 0 := zero_iff.mpr rfl

lemma split (h : Issued σ (x+y) v) :
    ∃ v₁ v₂, Issued σ x v₁ ∧ Issued σ y v₂ ∧ v = v₁ + v₂ := by
  rw [Issued, map_add] at h
  obtain ⟨_,h₁,_,h₂,rfl⟩ := h
  exact ⟨_,_,h₁,h₂,rfl⟩

lemma add (h : Issued σ x v) (g : Issued σ y w) : Issued σ (x+y) (v+w) := by
  rw [Issued, map_add]
  exact ⟨_,h,_,g,rfl⟩

lemma sum {I : Type} [Fintype I] {x : I → Spec K α} {v : I → Ledger α}
    (h : ∀ i, Issued σ (x i) (v i)) : Issued σ (∑ i, x i) (∑ i, v i) := by
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact zero _
  | insert i _ hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact add (h i) ih

lemma record_iff {p : Site} {f : α → β} :
    Issued σ (record p f) v ↔ v = stamp p f := by
  have e : stamp p (Quotient.mk (Setoid.ker f)) = stamp p f :=
    stamp_eq _ (fun _ _ => Quotient.eq)
  simp [Issued, issue, e]

lemma record (σ : Arch K) (p : Site) (f : α → β) :
    Issued σ (record p f) (stamp p f) := record_iff.mpr rfl

lemma sensor_iff {z : Sensor K α} :
    Issued σ (sensor z) v ↔ ∃ lam, 0 ≤ lam ∧ v = Echo.net σ z lam := by
  simp [Issued, issue, eq_comm (a := v)]

lemma sensor (σ : Arch K) (z : Sensor K α) {lam : ℝ} (hl : 0 ≤ lam) :
    Issued σ (sensor z) (Echo.net σ z lam) := sensor_iff.mpr ⟨_,hl,rfl⟩

lemma matrix_iff {q : Cash K} {f : α → q.X} {c s : ℝ} :
    Issued σ (matrix q f c s) v ↔ v = Audit.actual q σ f c s := by
  simp [matrix, Issued, issue]

lemma matrix (σ : Arch K) (q : Cash K) (f : α → q.X) (c s : ℝ) :
    Issued σ (matrix q f c s) (Audit.actual q σ f c s) := matrix_iff.mpr rfl

lemma exists_issued (σ : Arch K) (x : Spec K α) : ∃ v, Issued σ x v := by
  induction x using Config.induction_on with
  | zero => exact ⟨_,zero _⟩
  | add _ _ ix iy =>
    obtain ⟨_,ix⟩ := ix
    obtain ⟨_,iy⟩ := iy
    exact ⟨_,ix.add iy⟩
  | record => exact ⟨_,record ..⟩
  | mask => exact ⟨_,sensor _ _ le_rfl⟩
  | matrix => exact ⟨_,matrix ..⟩

lemma nonneg (h : Issued σ x v) (hx : x.Good) : 0 ≤ v := by
  induction x using Config.induction_on generalizing v with
  | zero => rw [zero_iff.mp h]
  | add x y ix iy =>
    obtain ⟨_,_,ha,ga,rfl⟩ := h.split
    rw [good_add] at hx
    exact add_nonneg (ix ha hx.1) (iy ga hx.2)
  | record => rw [record_iff.mp h]; exact stamp_nonneg ..
  | mask =>
    obtain ⟨_,hl,rfl⟩ := sensor_iff.mp h
    exact Echo.net_nonneg _ _ _ (good_mask.mp hx) hl
  | matrix =>
    rw [matrix_iff.mp h]
    exact Audit.actual_nonneg _ _ _ _ (good_matrix.mp hx)

section Pull

variable [Finite β] (f : β → α) (hf : Function.Surjective f)
include hf

lemma pull (h : Issued σ x v) : Issued σ (pull f x) (pre f v) := by
  induction x using Config.induction_on generalizing v with
  | zero =>
    rw [zero_iff.mp h, map_zero, map_zero]
    exact zero _
  | add _ _ ix iy =>
    obtain ⟨_,_,ha,ga,rfl⟩ := h.split
    rw [map_add, map_add]; exact add (ix ha) (iy ga)
  | record =>
    rw [record_iff.mp h, pull_record, pre_stamp]
    exact record ..
  | mask =>
    obtain ⟨_,hl,rfl⟩ := sensor_iff.mp h
    rw [pull_mask, Echo.pre_net _ _ _ f hf]
    exact sensor _ _ hl
  | matrix =>
    rw [matrix_iff.mp h, pull_matrix, Audit.pre_actual]
    exact matrix ..

lemma pull_split {w : Ledger β} (h : Issued σ (Config.pull f x) w) :
    ∃ v, Issued σ x v ∧ w = pre f v := by
  induction x using Config.induction_on generalizing w with
  | zero =>
    rw [map_zero, zero_iff] at h
    exact ⟨_,zero _,by rwa [map_zero]⟩
  | add _ _ ix iy =>
    rw [map_add] at h
    obtain ⟨_,_,ha,ga,rfl⟩ := h.split
    obtain ⟨_,hb,rfl⟩ := ix ha
    obtain ⟨_,g,rfl⟩ := iy ga
    exact ⟨_,hb.add g,(map_add ..).symm⟩
  | record =>
    rw [pull_record, record_iff] at h
    exact ⟨_,record ..,by rwa [pre_stamp]⟩
  | mask =>
    rw [pull_mask] at h
    obtain ⟨_,hl,rfl⟩ := sensor_iff.mp h
    exact ⟨_,sensor _ _ hl,by rw [Echo.pre_net _ _ _ f hf]⟩
  | matrix =>
    rw [pull_matrix, matrix_iff] at h
    exact ⟨_,matrix ..,by rwa [Audit.pre_actual]⟩

end Pull

private lemma bundle (h : Issued σ x v) (p : Site) :
    ∃ (B : Type) (f : α → B), v + stamp p f = v ∧
      ∀ a b, f a = f b → ∀ r ∈ x.records, r.site = p → r.eqv.r a b := by
  induction x using Config.induction_on generalizing v with
  | add _ _ ix iy =>
    obtain ⟨_,_,ha,ga,rfl⟩ := h.split
    obtain ⟨_,f,hf,h⟩ := ix ha
    obtain ⟨_,f',hf',g⟩ := iy ga
    refine ⟨_,fun a => (f a, f' a),by rw [← stamp_pair, add_add_add_comm, hf, hf'],?_⟩
    intro a b e r hr
    rcases Multiset.mem_add.mp hr with hr|hr
    · exact h _ _ (Prod.mk.inj e).1 _ hr
    · exact g _ _ (Prod.mk.inj e).2 _ hr
  | record q f =>
    by_cases e : q = p
    · subst q
      rw [record_iff.mp h]
      exact ⟨_,f,stamp_absorb _ (fun _ _ => id), by simp⟩
    · exact ⟨_,fun _ => (), by simp [stamp_unit], by simp [e]⟩
  | zero | mask | matrix =>
    exact ⟨_,fun _ => (), by simp [stamp_unit], by simp [Config.matrix, Config.mask]⟩

lemma absorb (h : Issued σ x v) {p : Site} {f : α → β} (hh : x.Holds p f) :
    v + stamp p f = v := by
  obtain ⟨_,g,hg,he⟩ := bundle h p
  rw [← hg, add_assoc, stamp_absorb _ (fun a b e => hh (he a b e))]

end Issued

section

variable {r : ℝ} {x y z : Spec K α}

private def Stable (σ : Arch K) (r : ℝ) (x y z : Spec K α) : Prop :=
  ∀ ⦃u v⦄, Issued σ x u → Issued σ y v → ∃ w, Issued σ z w ∧ Path r u v w

private lemma Stable.add {x' y' z' : Spec K α}
    (h : Stable σ r x y z) (g : Stable σ r x' y' z') :
    Stable σ r (x+x') (y+y') (z+z') := by
  intro u v hu hv
  obtain ⟨_,_,hx,hx',rfl⟩ := hu.split
  obtain ⟨_,_,hy,hy',rfl⟩ := hv.split
  obtain ⟨_,hz,hp⟩ := h hx hy
  obtain ⟨_,hz',hp'⟩ := g hx' hy'
  exact ⟨_,hz.add hz',hp.add hp'⟩

private lemma Stable.mask (hr : r ∈ Set.Icc 0 1)
    (b : Band) (f : α → 𝓞 K) (c s c' s' : ℝ) :
    Stable σ r (mask b f c s) (mask b f c' s')
      (mask b f (blend r c c') (blend r s s')) := by
  intro _ _ h g
  obtain ⟨_,hh,rfl⟩ := Issued.sensor_iff.mp h
  obtain ⟨_,hg,rfl⟩ := Issued.sensor_iff.mp g
  have hp := blend_mono hr hh hg
  rw [blend_self] at hp
  exact ⟨_,.sensor _ _ hp,Echo.path_net ..⟩

private lemma Stable.matrix (q : Cash K) (f : α → q.X) (c s c' s' : ℝ) :
    Stable σ r (matrix q f c s) (matrix q f c' s')
      (matrix q f (blend r c c') (blend r s s')) := by
  intro _ _ h g
  rw [Issued.matrix_iff.mp h, Issued.matrix_iff.mp g]
  exact ⟨_,.matrix ..,Audit.path_actual ..⟩

variable [Nonempty α]

private lemma Stable.record (f : α → β) {p q m : Site} (h : Scene.Mix r p q m) :
    Stable σ r (record p f) (record q f) (record m f) := by
  intro _ _ hx hy
  rw [Issued.record_iff.mp hx, Issued.record_iff.mp hy]
  exact ⟨_,.record ..,.stamp f h⟩

private lemma reflex (hr : r ∈ Set.Icc 0 1) (x : Spec K α) : Stable σ r x x x := by
  induction x using Config.induction_on with
  | zero =>
    intro _ _ hx hy
    rw [Issued.zero_iff.mp hx, Issued.zero_iff.mp hy]
    exact ⟨_,.zero _,.zero _⟩
  | add _ _ ix iy => exact ix.add iy
  | record => exact .record _ (.refl ..)
  | mask b f c s => simpa using Stable.mask (σ := σ) hr b f c s c s
  | matrix q f c s => simpa using Stable.matrix (σ := σ) (r := r) q f c s c s

lemma mix_issued (hr : r ∈ Set.Icc 0 1) (hz : Mix r x y z) {u v}
    (hx : Issued σ x u) (hy : Issued σ y v) :
    ∃ w, Issued σ z w ∧ Path r u v w := by
  suffices Stable σ r x y z from this hx hy
  clear hx hy
  induction hz with
  | refl => exact reflex hr _
  | add _ _ ix iy => exact ix.add iy
  | record f h => exact .record f h
  | mask => exact .mask hr _ _ _ _ _ _
  | matrix => exact .matrix _ _ _ _ _ _

end

lemma stamp_double (p : Site) (f : α → β) : stamp p f + stamp p f = stamp p f :=
  stamp_absorb _ fun _ _ => id

lemma stamp_factor {γ : Type} (p : Site) (f : α → β) (g : β → γ) :
    stamp p (g ∘ f) ≤ stamp p f := by
  apply le_trans (le_add_of_nonneg_left (stamp_nonneg p f))
  exact (stamp_absorb p (fun _ _ => congrArg g)).le

private lemma ray_mix (p : Site) {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    Scene.Mix r⁻¹ 0 ((r*s) • p) (s • p) := by
  obtain ⟨a,v,rfl⟩ := Scene.exists_site p
  rw [← a.site_smul (mul_pos hr hs).le, ← a.site_smul hs.le]
  simpa only [a.site_zero, smul_zero, zero_add, smul_smul, inv_mul_cancel_left₀ hr.ne']
    using Scene.Mix.apt (t := r⁻¹) a 0 ((r*s) • v)

/-- The path of plain booked invoices for a final test. Uniform in
the installed label set and label map. -/
lemma final_issued (σ : Arch K) (T : Spec K β) (h : T.Final) :
    ∃ C : ℝ, ∀ᶠ s in atTop, ∀ ⦃r : ℝ⦄, 0 < r →
      ∀ {δ : Type} [Finite δ] [Nonempty δ] (f : δ → β) ⦃v⦄,
        Issued σ (pull f (scale (r*s) T)) v →
        ∃ o a b w, Path r⁻¹ o a b ∧ 0 ≤ o ∧ 0 ≤ a ∧ 0 ≤ b ∧
          o ≤ stamp 0 f ∧ a ≤ v + coin C ∧
          Issued σ (pull f (scale s T)) w ∧ w ≤ b + coin (charge σ T) := by
  induction T using Config.induction_on with
  | zero =>
    refine ⟨0, .of_forall fun s r _ δ _ _ f v hv => ?_⟩
    rw [map_zero, map_zero, Issued.zero_iff] at hv
    subst v
    simp only [map_zero, add_zero]
    exact ⟨_,_,_,_, .zero _,le_rfl,le_rfl,le_rfl,stamp_nonneg ..,le_rfl,.zero _,le_rfl⟩
  | add x y ix iy =>
    rw [final_add] at h
    obtain ⟨C,hC⟩ := ix h.1
    obtain ⟨D,hD⟩ := iy h.2
    refine ⟨C+D, ?_⟩
    filter_upwards [hC,hD] with s hx hy r hr δ _ _ f v hv
    simp only [map_add] at hv ⊢
    obtain ⟨_,_,hv₁,hv₂,rfl⟩ := hv.split
    obtain ⟨_,_,_,_,p,i,j,k,e,l,u,m⟩ := hx hr f hv₁
    obtain ⟨_,_,_,_,p',i',j',k',e',l',u',m'⟩ := hy hr f hv₂
    exact ⟨_,_,_,_,p.add p',add_nonneg i i',add_nonneg j j',add_nonneg k k',
      (add_le_add e e').trans_eq (stamp_double ..),
      (add_le_add l l').trans_eq (add_add_add_comm ..),
      u.add u',(add_le_add m m').trans_eq (add_add_add_comm ..)⟩
  | mask => simp [Final,mask] at h
  | record p g =>
    refine ⟨0, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs r hr δ _ _ f v hv
    rw [scale_record, pull_record, Issued.record_iff] at hv
    subst v
    simp only [scale_record, pull_record, charge_record, map_zero, add_zero]
    exact ⟨_,_,_,_, .stamp (g ∘ f) (ray_mix p hs hr),stamp_nonneg ..,stamp_nonneg ..,
      stamp_nonneg ..,stamp_factor ..,le_rfl,.record ..,le_rfl⟩
  | matrix q g c t =>
    change Cash K at q
    have ht := final_matrix.mp h
    have hi : Tendsto (fun s => s * t) atTop atTop := tendsto_id.atTop_mul_const ht
    refine ⟨q.B, ?_⟩
    filter_upwards [hi.eventually (Audit.sharp q σ), eventually_gt_atTop (0 : ℝ)]
      with s hpay hs r hr δ _ _ f v hv
    rw [scale_matrix, pull_matrix, Issued.matrix_iff] at hv
    subst v
    rw [scale_matrix, pull_matrix, charge_matrix]
    have path := Audit.path_plain q σ (g ∘ f) 0 0 (r*s*c) (r*s*t) r⁻¹
    have mix (a) : blend r⁻¹ 0 (r*s*a) = s*a := by unfold blend; cash only [hr]
    rw [mix, mix, Audit.plain_zero, Scene.core_zero] at path
    exact ⟨_,_,_,_,path,stamp_nonneg ..,
      Audit.plain_nonneg _ _ _ _ (by positivity),Audit.plain_nonneg _ _ _ _ (by positivity),
      stamp_factor ..,Audit.plain_le _ _ _ _ (by positivity),.matrix ..,hpay ..⟩

end OAI.NumberTheory.BSD.C02.Mill.Sun
