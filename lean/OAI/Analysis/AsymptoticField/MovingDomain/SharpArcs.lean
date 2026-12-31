module

public import OAI.Analysis.AsymptoticField.SpacetimeDerivativeBounds
public import OAI.Analysis.AsymptoticField.SmoothRepresentative.Open
public import OAI.Analysis.AsymptoticField.DirectionalDerivative
public import OAI.Analysis.AsymptoticField.Representatives


open OAI.Analysis.AsymptoticField.SmoothRepresentative
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section
namespace AsymptoticField.MovingDomain

open AsymptoticField Set
open scoped FastCol

variable [Scale]

/-! ## The real slit and disk -/

section Slit

variable {x y : 𝓡} {z w : 𝓒}

@[simp] theorem zero_mem_slit : (0 : 𝓡) ∈ slit := ⟨0, zero_lt_one, by simp⟩

theorem slit_down (hx : x ∈ slit) (h : |y| ≤ |x|) : y ∈ slit :=
  let ⟨_, hr, hx'⟩ := hx; ⟨_, hr, h.trans hx'⟩

@[simp] theorem abs_mem_slit : |x| ∈ slit ↔ x ∈ slit := by simp [slit]

theorem abs_lt_of_slit (hx : x ∈ slit) : |x| < 1 := by
  obtain ⟨r, hr, hx'⟩ := hx
  exact lt_of_le_of_lt hx' ((fixed_lt.mpr hr).trans_eq fixed_one)

theorem norm_le_of_slit (hx : x ∈ slit) : ‖x‖ ≤ 1 :=
  (norm_le_of_abs_le (abs_lt_of_slit hx).le).trans_eq norm_one

theorem slit_of_norm_lt (h : ‖x‖ < 1) : x ∈ slit := by
  obtain ⟨r, hr, hr'⟩ := exists_between (show (0 : ℝ) < 1 from zero_lt_one)
  exact ⟨r, hr', (col_abs_lt (fixed_pos_iff.mpr hr).le (by rwa [norm_fixed hr.ne'])).le⟩

theorem slit_mul (hx : x ∈ slit) (hy : |y| ≤ 1) : x * y ∈ slit := by
  apply slit_down hx
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) hy

theorem ordConnected_slit : slit.OrdConnected := .mk fun _ hx _ hy _ hz =>
  (le_max_iff.mp (abs_le_max_abs_abs hz.1 hz.2)).elim (slit_down hx) (slit_down hy)

abbrev ArcRadii := {q : ℚ // (q : ℝ) ∈ Ioo (0 : ℝ) 1}

theorem mem_slit_rat : x ∈ slit ↔ ∃ q : ArcRadii, |x| < fixed (q : ℝ) := by
  constructor
  · rintro ⟨r, hr, hx⟩
    obtain ⟨q, hrq, hq⟩ := exists_rat_btwn hr
    have h := hx.trans_lt (fixed_lt.mpr hrq)
    exact ⟨⟨q, fixed_pos_iff.mp ((abs_nonneg _).trans_lt h), hq⟩, h⟩
  · rintro ⟨q, h⟩; exact ⟨_, q.property.2, h.le⟩

theorem openRep_slit : OpenRep slit := by
  have e : slit = ⋃ q : ArcRadii, Ioo (-fixed (q : ℝ)) (fixed (q : ℝ)) := by
    ext; simp only [mem_slit_rat, abs_lt, mem_iUnion, mem_Ioo]
  rw [e]
  exact OpenRep.iUnion fun _ => .Ioo _ _

theorem isOpen_slit : IsOpen slit := openRep_slit.isOpen

theorem mem_disk : z ∈ disk ↔ cabs z ∈ slit := Iff.rfl

@[simp] theorem zero_mem_disk : (0 : 𝓒) ∈ disk := by simp [mem_disk]

@[simp] theorem ofReal_mem_disk : (x : 𝓒) ∈ disk ↔ x ∈ slit := by simp [mem_disk]

theorem norm_le_of_disk (hz : z ∈ disk) : ‖z‖ ≤ 1 := by
  simpa only [norm_cabs] using norm_le_of_slit (mem_disk.mp hz)

theorem cabs_lt_of_disk (hz : z ∈ disk) : cabs z < 1 :=
  (le_abs_self _).trans_lt (abs_lt_of_slit (mem_disk.mp hz))

theorem disk_down (hz : z ∈ disk) (h : cabs w ≤ cabs z) : w ∈ disk :=
  slit_down (mem_disk.mp hz) (((abs_of_nonneg (cabs_nonneg _)).trans_le h).trans (le_abs_self _))

theorem disk_mul (hz : z ∈ disk) (hw : cabs w ≤ 1) : z * w ∈ disk :=
  disk_down hz (by rw [cabs_mul]; exact mul_le_of_le_one_right (cabs_nonneg _) hw)

theorem disk_of_norm_lt (h : ‖z‖ < 1) : z ∈ disk := slit_of_norm_lt (by rw [norm_cabs]; exact h)

theorem openRep_disk : OpenRep disk := openRep_slit.preimage ni_cabs

theorem isOpen_disk : IsOpen disk := openRep_disk.isOpen

end Slit

/-! ## Arc and Loan API -/

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]

section Arc

variable {f g : 𝓡 → X} {F : 𝓒 → X × X}

theorem HolPair.const (p : X × X) (D : Set 𝓒) : HolPair (fun _ => p) D :=
  ⟨.const _, fun _ _ => by simp [dirDerivWithin_const]; rfl⟩

theorem Arc.const (a : X) : Arc (fun _ => a) (fun _ => (a, 0)) :=
  ⟨.const .., fun _ _ => rfl⟩

theorem Arc.congr (h : Arc f F) (e : EqOn g f slit) : Arc g F :=
  ⟨h.hol, fun x hx => (h.real _ hx).trans (by rw [e hx])⟩

theorem Arc.arc (h : Arc f F) : Arc f (arc f) := Classical.epsilon_spec ⟨_, h⟩

theorem Arc.reg (h : Arc f F) : RegularOn f slit :=
  (h.hol.reg.fst.comp RegularOn.id.ofReal (fun _ hx => ofReal_mem_disk.mpr hx)).congr
    fun x hx => (congrArg Prod.fst (h.real x hx)).symm

theorem Arc.norm (h : Arc f F) {x : 𝓡} (hx : x ∈ slit) : ‖F x‖ = ‖f x‖ := by
  rw [h.real x hx]
  simp [Prod.norm_def]

end Arc

variable {S : Sheet X} {x v : X}

omit [Model X X₀] in
theorem Ray.mem (h : Ray S x v) : x ∈ S.dom := by simpa using h.stays 0 zero_mem_slit

omit [Model X X₀] in
theorem Ray.zero (hx : x ∈ S.dom) : Ray S x 0 := ⟨.inr rfl, fun _ _ => by simpa⟩

theorem solo_ray : Ray solo (0 : 𝓡) 1 := ⟨.inl ⟨rfl, rfl⟩, fun _ ht => by simpa⟩

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

variable {f g : X → Y} {A B : ℝ}

theorem LineExtensionBound.bound (h : LineExtensionBound S f A) (hx : x ∈ S.dom) : ‖f x‖ ≤ A := by
  obtain ⟨F, hf, hb⟩ := h.extends' (.zero hx)
  simpa only [zero_smul, add_zero] using
    (hf.norm zero_mem_slit).symm.trans_le (hb _ (ofReal_mem_disk.mpr zero_mem_slit))

theorem LineExtensionBound.mono (h : LineExtensionBound S f A)
    (hAB : A ≤ B) : LineExtensionBound S f B :=
  ⟨h.nonneg.trans hAB, h.ni, fun _ _ hr =>
    let ⟨_, hf, hb⟩ := h.extends' hr; ⟨_, hf, fun z hz => (hb z hz).trans hAB⟩⟩

theorem LineExtensionBound.filed (h : LineExtensionBound S f A) : HasLineExtensionBound S f := ⟨_, h⟩

theorem LineExtensionBound.congr (h : LineExtensionBound S f A)
    (e : EqOn g f S.dom) : LineExtensionBound S g A :=
  ⟨h.nonneg, h.ni.congr e, fun _ _ hr =>
    let ⟨_, hf, hb⟩ := h.extends' hr
    ⟨_, hf.congr (fun t ht => e (hr.stays t ht)), hb⟩⟩

theorem LineExtensionBound.const (S : Sheet X) (a : Y) : LineExtensionBound S (fun _ => a) ‖a‖ :=
  ⟨norm_nonneg _, .const _, fun _ _ _ => ⟨_, .const _, fun _ _ => by simp [Prod.norm_def]⟩⟩

theorem LineExtensionBound.zero (S : Sheet X) : LineExtensionBound S
    (fun _ => (0 : Y)) 0 := (LineExtensionBound.const S 0).mono (by simp)

theorem HasLineExtensionBound.ni (h : HasLineExtensionBound S f) :
    NearlyInternalOn f S.dom := let ⟨_, hf⟩ := h; hf.ni

theorem HasLineExtensionBound.congr (h : HasLineExtensionBound S f)
    (e : EqOn g f S.dom) : HasLineExtensionBound S g :=
  let ⟨_, hf⟩ := h; (hf.congr e).filed

/-! ## Relating Loan and Fare; pullbacks -/

section

variable {f : 𝓡 → Y} {F : 𝓒 → Y × Y}

theorem LineExtensionBound.extends (h : Fare f A) : ∃ G, Arc f G ∧ ∀ z ∈ disk, ‖G z‖ ≤ A := by
  simpa using h.extends' solo_ray

theorem LineExtensionBound.arc (h : Fare f A) : Arc f (arc f) :=
  let ⟨_, hf, _⟩ := h.extends; hf.arc

theorem LineExtensionBound.reg_slit (h : Fare f A) : RegularOn f slit := h.arc.reg

theorem Arc.fare (h : Arc f F) (hb : ∀ z ∈ disk, ‖F z‖ ≤ A) : Fare f A := by
  refine ⟨(norm_nonneg _).trans (hb _ zero_mem_disk), h.reg.ni, ?_⟩
  intro x v hr
  rcases hr.dir with ⟨rfl, rfl⟩ | rfl
  · simpa using (show ∃ G, Arc f G ∧ ∀ z ∈ disk, ‖G z‖ ≤ A from ⟨_, h, hb⟩)
  · have hx := (h.norm hr.mem).symm.trans_le (hb _ (ofReal_mem_disk.mpr hr.mem))
    simpa only [smul_zero, add_zero] using ((LineExtensionBound.const solo (f x)).mono hx).extends

end

theorem LineExtensionBound.fare (h : LineExtensionBound S f A)
    (hr : Ray S x v) : Fare (fun t => f (x + t • v)) A :=
  let ⟨_, hf, hb⟩ := h.extends' hr; hf.fare hb

theorem LineExtensionBound.mk' (ha : 0 ≤ A) (hf : NearlyInternalOn f S.dom)
    (h : ∀ ⦃x v⦄, Ray S x v → Fare (fun t => f (x + t • v)) A) :
    LineExtensionBound S f A :=
  ⟨ha, hf, fun _ _ hr => (h hr).extends⟩

variable {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀] [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]

/-- Morphism preserving ray tests; maps each ray to a ray. -/
structure Sheet.Maps (S : Sheet X) (T : Sheet Y) (φ : X → Y) : Prop where
  ni : NearlyInternalOn φ S.dom
  maps : MapsTo φ S.dom T.dom
  dir : ∀ ⦃x v⦄, Ray S x v → ∃ w, (w ∈ T.dir (φ x) ∨ w = 0) ∧
    ∀ t ∈ slit, φ (x + t • v) = φ x + t • w

theorem LineExtensionBound.comp {T : Sheet Y} {φ : X → Y} {g : Y → Z}
    (h : LineExtensionBound T g A) (hφ : S.Maps T φ) :
    LineExtensionBound S (fun x => g (φ x)) A := by
  apply mk' h.nonneg (h.ni.comp hφ.ni hφ.maps)
  intro x v hr
  obtain ⟨w, hw, he⟩ := hφ.dir hr
  have hr' : Ray T (φ x) w :=
    ⟨hw, fun t ht => he t ht ▸ hφ.maps (hr.stays t ht)⟩
  exact (h.fare hr').congr (fun t ht => congrArg g (he t ht))

theorem HasLineExtensionBound.comp {T : Sheet Y} {φ : X → Y} {g : Y → Z}
    (h : HasLineExtensionBound T g) (hφ : S.Maps T φ) :
    HasLineExtensionBound S (fun x => g (φ x)) :=
  let ⟨_, hg⟩ := h; (hg.comp hφ).filed

/-! ## Arithmetic -/

namespace HolPair

variable {D : Set 𝓒} {z : 𝓒} {F G : 𝓒 → Y × Y}

theorem regAt (hf : HolPair F D) (ho : IsOpen D) (hz : z ∈ D) : RegularAt F z :=
  hf.reg.regAt (ho.mem_nhds hz)

theorem cr_of_cdat {p q : Y × Y} (hp : HasRegularDerivAlongAt z 1 F p)
    (hq : HasRegularDerivAlongAt z cI F q)
    (e : q = (-p.2, p.1)) :
    dirDerivWithin univ cI F z = (-(dirDerivWithin univ 1 F z).2, (dirDerivWithin univ 1 F z).1) := by
  rw [hp.eqn, hq.eqn]
  exact e

variable [ModelVectorSpace Y Y₀]

theorem add (hf : HolPair F D) (hg : HolPair G D) (ho : IsOpen D) :
    HolPair (fun z => F z + G z) D := by
  refine ⟨hf.reg.add hg.reg, fun z hz => ?_⟩
  simp only [(hf.regAt ho hz).cdr.dirDerivWithin_add (hg.regAt ho hz).cdr, hf.cr z hz, hg.cr z hz]
  exact Prod.ext (neg_add _ _).symm rfl

theorem neg (hf : HolPair F D) (ho : IsOpen D) :
    HolPair (fun z => -F z) D := by
  refine ⟨hf.reg.neg, fun z hz => ?_⟩
  simp only [(hf.regAt ho hz).cdr.dirDerivWithin_neg, hf.cr z hz]
  rfl

variable [FiniteDimensional 𝓡 Y] [ModelVectorSpace Z Z₀]

theorem clm (hf : HolPair F D) (ho : IsOpen D) (L : Y →L[𝓡] Z) :
    HolPair (fun z => (L (F z).1, L (F z).2)) D := by
  refine ⟨(hf.reg.fst.clm L).prod (hf.reg.snd.clm L), fun z hz => ?_⟩
  have h := hf.regAt ho hz
  apply cr_of_cdat
  · jets [h.cdat]
  · jets [h.cdat]
  rw [hf.cr z hz]
  exact Prod.ext (map_neg _ _) rfl

end HolPair

attribute [jet_pred f] LineExtensionBound
attribute [jet_mono] LineExtensionBound.mono
attribute [jet_rule 1100] LineExtensionBound.const

variable [ModelVectorSpace Y Y₀]

theorem Arc.add {f g : 𝓡 → Y} {F G : 𝓒 → Y × Y} (hf : Arc f F) (hg : Arc g G) :
    Arc (fun x => f x + g x) (fun z => F z + G z) :=
  ⟨hf.hol.add hg.hol isOpen_disk, fun x hx => by rw [hf.real _ hx, hg.real _ hx]; simp⟩

theorem Arc.neg {f : 𝓡 → Y} {F : 𝓒 → Y × Y} (hf : Arc f F) :
    Arc (fun x => -f x) (fun z => -F z) :=
  ⟨hf.hol.neg isOpen_disk, fun x hx => by rw [hf.real _ hx]; simp⟩

@[jet_rule]
theorem LineExtensionBound.add (hf : LineExtensionBound S f A) (hg : LineExtensionBound S g B) :
    LineExtensionBound S (fun x => f x + g x) (max A B) := by
  refine ⟨le_max_of_le_left hf.nonneg, hf.ni.add hg.ni, fun x v hr => ?_⟩
  obtain ⟨_, af, bf⟩ := hf.extends' hr
  obtain ⟨_, ag, bg⟩ := hg.extends' hr
  have : IsUltrametricDist (Y × Y) := ModelVectorSpace.ultraDist
  exact ⟨_, af.add ag, fun z hz => um_add' (bf z hz) (bg z hz)⟩

@[jet_rule]
theorem LineExtensionBound.neg (hf : LineExtensionBound S f A) :
    LineExtensionBound S (fun x => -f x) A :=
  ⟨hf.nonneg, hf.ni.neg, fun _ _ hr =>
    let ⟨_, af, bf⟩ := hf.extends' hr; ⟨_, af.neg, by simpa⟩⟩

@[jet_rule]
theorem LineExtensionBound.sub (hf : LineExtensionBound S f A) (hg : LineExtensionBound S g B) :
    LineExtensionBound S (fun x => f x - g x) (max A B) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem LineExtensionBound.add_same (hf : LineExtensionBound S f A)
    (hg : LineExtensionBound S g A) : LineExtensionBound S (fun x => f x + g x) A :=
  (hf.add hg).mono (max_le le_rfl le_rfl)

theorem LineExtensionBound.sub_same (hf : LineExtensionBound S f A)
    (hg : LineExtensionBound S g A) : LineExtensionBound S (fun x => f x - g x) A :=
  (hf.sub hg).mono (max_le le_rfl le_rfl)

theorem LineExtensionBound.sum {ι : Type*} {s : Finset ι} {F : ι → X → Y} (ha : 0 ≤ A)
    (hf : ∀ i ∈ s, LineExtensionBound S (F i) A) :
      LineExtensionBound S (fun x => ∑ i ∈ s, F i x) A := by
  simpa only [← Finset.sum_apply] using Finset.sum_induction F (LineExtensionBound S · A)
    (fun _ _ => LineExtensionBound.add_same) ((LineExtensionBound.zero S).mono ha) hf

variable [FiniteDimensional 𝓡 Y] [ModelVectorSpace Z Z₀]

theorem Arc.clm {f : 𝓡 → Y} {F : 𝓒 → Y × Y} (hf : Arc f F) (L : Y →L[𝓡] Z) :
    Arc (fun x => L (f x)) (fun z => (L (F z).1, L (F z).2)) :=
  ⟨hf.hol.clm isOpen_disk L, fun x hx => by rw [hf.real _ hx]; simp⟩

theorem LineExtensionBound.clm_of (hf : LineExtensionBound S f A) (L : Y →L[𝓡] Z)
    (h : ∀ y, ‖y‖ ≤ A → ‖L y‖ ≤ B) : LineExtensionBound S (fun x => L (f x)) B := by
  refine ⟨(norm_nonneg _).trans (h 0 (by simpa using hf.nonneg)), hf.ni.clm _,
    fun _ _ hr => ?_⟩
  obtain ⟨F, af, bf⟩ := hf.extends' hr
  refine ⟨_, af.clm L, fun z hz => ?_⟩
  simp only [Prod.norm_def, max_le_iff] at bf ⊢
  exact ⟨h _ (bf z hz).1, h _ (bf z hz).2⟩

@[jet_rule]
theorem LineExtensionBound.clm (hf : LineExtensionBound S f A) (L : Y →L[𝓡] Z) :
    LineExtensionBound S (fun x => L (f x)) (‖L‖ * A) :=
  hf.clm_of L (fun y hy => (L.le_opNorm y).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _)))

theorem LineExtensionBound.linear_of (hf : LineExtensionBound S f A)
    {L : Y → Z} (hl : IsLinearMap 𝓡 L)
    (h : ∀ y, ‖y‖ ≤ A → ‖L y‖ ≤ B) : LineExtensionBound S (fun x => L (f x)) B :=
  hf.clm_of hl.mk'.toContinuousLinearMap h

theorem HasLineExtensionBound.clm (hf : HasLineExtensionBound S f)
    (L : Y →L[𝓡] Z) : HasLineExtensionBound S (fun x => L (f x)) :=
  let ⟨_, h⟩ := hf; (h.clm L).filed

end AsymptoticField.MovingDomain

end

end OAI.Analysis
