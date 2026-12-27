module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.WeilDefs
public import Mathlib.Topology.LocallyConstant.Basic


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3

open Set TopologicalSpace MeasureTheory

structure EdgeProfile (p : Nat.Primes) where
  toFun : WeilGroup p → ℝ
  nonneg' : ∀ g, 0 ≤ toFun g
  loc' : IsLocallyConstant toFun
  compact' : IsCompact (Function.support toFun)

namespace EdgeProfile
variable {p : Nat.Primes} {h k : EdgeProfile p}

instance : FunLike (EdgeProfile p) (WeilGroup p) ℝ where
  coe := toFun
  coe_injective := by rintro ⟨⟩ ⟨⟩ rfl; rfl

@[simp] lemma toFun_eq_coe (h : EdgeProfile p) : h.toFun = h := rfl

@[ext] lemma ext (H : ∀ g, h g = k g) : h = k := DFunLike.ext _ _ H

instance : PartialOrder (EdgeProfile p) := PartialOrder.lift _ DFunLike.coe_injective

lemma le_def : h ≤ k ↔ ∀ g, h g ≤ k g := Iff.rfl

instance : Zero (EdgeProfile p) :=
  ⟨⟨0, fun _ ↦ le_rfl, .zero, by simp⟩⟩

@[simp] lemma zero_apply (g : WeilGroup p) : (0 : EdgeProfile p) g = 0 := rfl

variable (h) in
@[simp] lemma nonneg (g : WeilGroup p) : 0 ≤ h g := h.nonneg' g

@[simp] lemma zero_le (h : EdgeProfile p) : 0 ≤ h := h.nonneg

variable (h)

lemma loc : IsLocallyConstant h := h.loc'

@[fun_prop] lemma continuous : Continuous h := h.loc.continuous

def support : Set (WeilGroup p) := Function.support h

variable {g : WeilGroup p}

lemma mem_support : g ∈ h.support ↔ 0 < h g := (h.nonneg g).lt_iff_ne'.symm

@[simp] lemma notMem_support : g ∉ h.support ↔ h g = 0 := not_not

lemma compact : IsCompact h.support := h.compact'

lemma clopen : IsClopen h.support := (h.loc.isClopen_fiber 0).compl

lemma integrable : Integrable h :=
  h.continuous.integrable_of_hasCompactSupport (.of_support_subset_isCompact h.compact .rfl)

def mass : ℝ := ∫ g, h g

lemma mass_nonneg : 0 ≤ h.mass := integral_nonneg h.nonneg

@[simp] lemma mass_zero : (0 : EdgeProfile p).mass = 0 := by simp [mass]

lemma mass_mono {h k : EdgeProfile p} (H : h ≤ k) : h.mass ≤ k.mass :=
  integral_mono h.integrable k.integrable H

lemma finite_range : (range h).Finite := by
  let : CompactSpace h.support := isCompact_iff_compactSpace.mp h.compact
  refine ((h.loc.comp_continuous (continuous_subtype_val (p := (· ∈ h.support)))).range_finite.insert 0).subset ?_
  rintro _ ⟨g, rfl⟩
  by_cases m : g ∈ h.support
  · exact Or.inr ⟨⟨_, m⟩, rfl⟩
  · exact Or.inl (h.notMem_support.mp m)

lemma support_mono {h k : EdgeProfile p} (H : h ≤ k) : h.support ⊆ k.support :=
  fun _ m ↦ k.mem_support.mpr <| (h.mem_support.mp m).trans_le (H _)

@[simp] lemma support_zero : (0 : EdgeProfile p).support = ∅ := by
  ext; simp [mem_support]

lemma support_nonempty : h.support.Nonempty ↔ h ≠ 0 :=
  ⟨by rintro ⟨_, m⟩ rfl; simp at m, fun H ↦ by
    by_contra! n
    exact H (ext fun _ ↦ h.notMem_support.mp (by simp [n]))⟩

/-- Active degrees. -/
def degrees : Finset ℤ :=
  (h.compact.image WeilGroup.continuous_deg).finite_of_discrete.toFinset

lemma mem_degrees {d : ℤ} :
    d ∈ h.degrees ↔ ∃ g ∈ h.support, g.deg = d := Finite.mem_toFinset _

private lemma ex_height (d : ℤ) :
    ∃ g ∈ {g : WeilGroup p | g.deg = d}, IsMaxOn h {g | g.deg = d} g :=
  (WeilGroup.isCompact_deg d).exists_isMaxOn (WeilGroup.deg_surjective d) h.continuous.continuousOn

/-- Maximum thickness at a degree. -/
@[no_expose] def height (d : ℤ) : ℝ := h (h.ex_height d).choose

@[simp] lemma height_nonneg (d : ℤ) : 0 ≤ h.height d := h.nonneg _

lemma height_hit (d : ℤ) : ∃ g, g.deg = d ∧ h g = h.height d :=
  ⟨_, (h.ex_height d).choose_spec.1, rfl⟩

lemma le_height (g : WeilGroup p) : h g ≤ h.height g.deg :=
  (h.ex_height g.deg).choose_spec.2 rfl

lemma height_le {d : ℤ} {r : ℝ} :
    h.height d ≤ r ↔ ∀ g : WeilGroup p, g.deg = d → h g ≤ r := by
  refine ⟨fun H g e ↦ (h.le_height g).trans (e ▸ H), fun H ↦ ?_⟩
  obtain ⟨g, rfl, e⟩ := h.height_hit d
  exact e ▸ H g rfl

lemma height_mono {h k : EdgeProfile p} (H : h ≤ k) (d : ℤ) :
    h.height d ≤ k.height d :=
  h.height_le.mpr fun g e ↦ (H g).trans (e ▸ k.le_height g)

lemma height_pos {d : ℤ} : 0 < h.height d ↔ d ∈ h.degrees := by
  rw [mem_degrees]
  constructor
  · obtain ⟨g, rfl, e⟩ := h.height_hit d
    exact fun H ↦ ⟨g, h.mem_support.mpr (e ▸ H), rfl⟩
  · rintro ⟨g, m, rfl⟩
    exact (h.mem_support.mp m).trans_le (h.le_height g)

def OnDegree (d : ℤ) : Prop := ∀ g ∈ h.support, g.deg = d

variable {d : ℤ}
lemma OnDegree.mono {h k : EdgeProfile p} (hd : h.OnDegree d) (le : k ≤ h) : k.OnDegree d :=
  fun g m ↦ hd g (support_mono le m)

lemma OnDegree.le_height {h : EdgeProfile p} (hd : h.OnDegree d) (g : WeilGroup p) :
    h g ≤ h.height d := by
  by_cases m : g ∈ h.support
  · exact hd g m ▸ h.le_height g
  simp [h.notMem_support.mp m]

lemma loc_indicator {f : WeilGroup p → ℝ} (hf : IsLocallyConstant f)
    {U : Set (WeilGroup p)} (hu : IsClopen U) : IsLocallyConstant (U.indicator f) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun g ↦ ?_
  by_cases m : g ∈ U
  · filter_upwards [hu.isOpen.mem_nhds m, hf.eventually_eq g] with g' m' e
    simpa [m, m']
  · filter_upwards [hu.isClosed.isOpen_compl.mem_nhds (mem_compl m)] with g' m'
    simp [m, show g' ∉ U from m']

variable (U : Clopens (WeilGroup p))

def restrict : EdgeProfile p where
  toFun := (U : Set _).indicator h
  nonneg' := indicator_nonneg (fun g _ ↦ h.nonneg g)
  loc' := loc_indicator h.loc U.isClopen
  compact' := by
    rw [support_indicator]
    exact h.compact.inter_left U.isClopen.isClosed

open Classical in
lemma restrict_apply (g : WeilGroup p) : h.restrict U g = if g ∈ U then h g else 0 := rfl

lemma support_restrict : (h.restrict U).support = (U : Set _) ∩ h.support :=
  support_indicator

lemma restrict_le : h.restrict U ≤ h := by
  intro g; rw [restrict_apply]; split <;> simp

lemma mass_restrict : (h.restrict U).mass = ∫ g in U, h g :=
  integral_indicator U.isClopen.isOpen.measurableSet

variable {U} {V : Clopens (WeilGroup p)}

@[simp] lemma restrict_mem (m : g ∈ U) : h.restrict U g = h g := indicator_of_mem m _
@[simp] lemma restrict_notMem (m : g ∉ U) : h.restrict U g = 0 := indicator_of_notMem m _

lemma le_restrict {h k : EdgeProfile p} :
    k ≤ h.restrict U ↔ k ≤ h ∧ k.support ⊆ U := by
  refine ⟨fun H ↦ ⟨H.trans (restrict_le _ _), (support_mono H).trans ?_⟩, fun ⟨H, s⟩ g ↦ ?_⟩
  · rw [support_restrict]; exact inter_subset_left
  · by_cases m : g ∈ k.support
    · rw [restrict_mem h (s m)]; exact H g
    simp [k.notMem_support.mp m]

lemma restrict_mono {h k : EdgeProfile p} (le : h ≤ k) (s : U ≤ V) :
    h.restrict U ≤ k.restrict V := by
  rw [le_restrict, support_restrict]
  exact ⟨(restrict_le _ _).trans le, inter_subset_left.trans s⟩

lemma restrict_eq_self (s : h.support ⊆ U) : h.restrict U = h :=
  le_antisymm (restrict_le _ _) (le_restrict.mpr ⟨le_rfl, s⟩)

def fiber (p : Nat.Primes) (d : ℤ) : Clopens (WeilGroup p) :=
  ⟨{g | g.deg = d}, (isClopen_discrete {d}).preimage WeilGroup.continuous_deg⟩

@[simp] lemma mem_fiber : g ∈ fiber p d ↔ g.deg = d := Iff.rfl

variable (d)

/-- The degree-`d` piece of a profile. -/
def piece : EdgeProfile p := h.restrict (fiber p d)

lemma piece_le : h.piece d ≤ h := h.restrict_le _

lemma piece_apply (g : WeilGroup p) : h.piece d g = if g.deg = d then h g else 0 := by
  simp [piece, restrict_apply]

@[simp] lemma piece_deg (g : WeilGroup p) : h.piece g.deg g = h g := by simp [piece_apply]

lemma piece_onDegree : (h.piece d).OnDegree d :=
  fun _ m ↦ ((support_restrict h _).subset m).1

@[simp] lemma height_piece : (h.piece d).height d = h.height d :=
  le_antisymm (height_mono (piece_le _ _) _) <| h.height_le.mpr (by
    rintro g rfl
    simpa using le_height (h.piece g.deg) g)

lemma le_piece {d : ℤ} {h k : EdgeProfile p} :
    k ≤ h.piece d ↔ k ≤ h ∧ k.OnDegree d := by
  rw [piece, le_restrict]; rfl

/-- Profile constant on a given degree and zero elsewhere. -/
def constant (p : Nat.Primes) (d : ℤ) (s : ℝ) : EdgeProfile p where
  toFun := {g : WeilGroup p | g.deg = d}.indicator fun _ ↦ max s 0
  nonneg' := indicator_nonneg (fun _ _ ↦ le_max_right ..)
  loc' := loc_indicator (.const _) (fiber p d).isClopen
  compact' := by
    rw [support_indicator]
    exact (WeilGroup.isCompact_deg d).inter_right
      (IsLocallyConstant.isOpen_fiber (.const _) 0).isClosed_compl

lemma constant_apply (s : ℝ) (g : WeilGroup p) :
    constant p d s g = if g.deg = d then max s 0 else 0 := by
  simp [constant, ← toFun_eq_coe, Set.indicator]

lemma constant_onDegree (s : ℝ) : (constant p d s).OnDegree d := by
  intro g m; by_contra ne
  rw [mem_support, constant_apply, _root_.ite_eq_right ne] at m
  exact lt_irrefl _ m

@[simp] lemma height_constant (s : ℝ) : (constant p d s).height d = max s 0 := by
  obtain ⟨g, rfl, e⟩ := (constant p d s).height_hit d
  rw [← e, constant_apply, _root_.ite_eq_left rfl]

@[simp] lemma mass_constant (s : ℝ) : (constant p d s).mass = max s 0 := by
  unfold mass
  refine (integral_indicator (WeilGroup.isOpen_deg d).measurableSet).trans ?_
  simp [measureReal_def, WeilGroup.volume_deg]

lemma OnDegree.le_constant {d : ℤ} {h : EdgeProfile p} (hd : h.OnDegree d) :
    h ≤ constant p d (h.height d) := by
  intro g
  by_cases m : g ∈ h.support
  · simpa [constant_apply, hd _ m] using h.le_height g
  simp [h.notMem_support.mp m]

lemma mass_piece_le : (h.piece d).mass ≤ h.height d := by
  simpa using mass_mono (h.piece_onDegree d).le_constant

lemma mass_sum : h.mass = ∑ d ∈ h.degrees, (h.piece d).mass := by
  simp only [mass]
  rw [← integral_finsetSum _ (fun _ _ ↦ integrable _)]
  congr; ext g
  rw [Finset.sum_eq_single g.deg]
  · simp
  · intro b _ ne; simp [piece_apply, Ne.symm ne]
  · simp
    exact fun n ↦ h.notMem_support.mp fun m ↦ n (h.mem_degrees.mpr ⟨g,m,rfl⟩)

lemma mass_le : h.mass ≤ ∑ d ∈ h.degrees, h.height d :=
  h.mass_sum.trans_le (Finset.sum_le_sum fun _ _ ↦ mass_piece_le ..)

def scale (s : ℝ) : EdgeProfile p where
  toFun g := max s 0 * h g
  nonneg' _ := mul_nonneg (le_max_right ..) (h.nonneg _)
  loc' := h.loc.comp (max s 0 * ·)
  compact' := by
    by_cases pos : 0 < s
    · convert h.compact using 1
      ext; simp [max_eq_left pos.le, pos.ne', support]
    · simp [max_eq_right (le_of_not_gt pos), Function.support]

lemma scale_apply {s : ℝ} (hs : 0 ≤ s) (g : WeilGroup p) : h.scale s g = s * h g := by
  simp [scale, ← toFun_eq_coe, hs]

lemma scale_mono {h k : EdgeProfile p} (le : h ≤ k) {s t : ℝ} (st : s ≤ t) :
    h.scale s ≤ k.scale t :=
  fun g ↦ mul_le_mul (max_le_max st le_rfl) (le g) (h.nonneg _) (le_max_right ..)

@[simp] lemma scale_one : h.scale 1 = h := ext fun g ↦ by simp [scale_apply]

lemma scale_le {s : ℝ} (hs : s ≤ 1) : h.scale s ≤ h :=
  (scale_mono (le_refl h) hs).trans_eq h.scale_one

lemma support_scale {s : ℝ} (hs : 0 < s) : (h.scale s).support = h.support := by
  ext; simp [mem_support, scale_apply h hs.le, hs]

def align (σ : WeilGroup p) : EdgeProfile p where
  toFun g := h (g * σ⁻¹)
  nonneg' _ := h.nonneg _
  loc' := h.loc.comp_continuous (continuous_id.mul continuous_const)
  compact' := (Homeomorph.mulRight σ⁻¹).isCompact_preimage.mpr h.compact

@[simp] lemma align_apply (σ g : WeilGroup p) : h.align σ g = h (g * σ⁻¹) := rfl

lemma align_mono {h k : EdgeProfile p} (le : h ≤ k) (σ : WeilGroup p) :
    h.align σ ≤ k.align σ := fun _ ↦ le _

@[simp] lemma align_one : h.align 1 = h := ext fun _ ↦ by simp

lemma align_mul (σ τ : WeilGroup p) : h.align (σ * τ) = (h.align σ).align τ :=
  ext fun _ ↦ by simp [mul_assoc]

lemma OnDegree.align {h : EdgeProfile p} {d : ℤ} (hd : h.OnDegree d)
    {σ : WeilGroup p} (e : σ.deg = -d) : (h.align σ).OnDegree 0 := by
  intro g m
  have := hd (g * σ⁻¹) m
  simp [e] at this
  exact this

lemma height_align (σ : WeilGroup p) : (h.align σ).height d = h.height (d - σ.deg) := by
  apply le_antisymm
  · refine (height_le _).mpr fun g eg ↦ ?_
    simpa [align_apply, eg, sub_eq_add_neg] using h.le_height (g * σ⁻¹)
  · refine (height_le _).mpr fun g eg ↦ ?_
    simpa [eg] using (h.align σ).le_height (g * σ)

end EdgeProfile
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3
