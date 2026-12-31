module

public import OAI.NumberTheory.Langlands.Digit.API

/-!
# Graph lattices and row tests
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Digit



open Function
open AddMonoidHom (inl inr fst snd)

variable {p : ℕ} [Fact p.Prime]
variable {D E F : Type} [AddCommGroup D] [AddCommGroup E] [AddCommGroup F]


section
variable (f : DA p D →ₗ[AinfC p] DA p E)

private lemma fst_inr :
    DA.map p (fst D E) ∘ₗ DA.map p (inr D E) = 0 := by
  rw [← DA.map_comp, show (fst D E).comp (inr D E) = 0 from rfl, DA.map_zero']

/-- Integral shear (x,y) ↦ (x,y-fx). -/
def shearEquiv : DA p (D × E) ≃ₗ[AinfC p] DA p (D × E) :=
  let L := DA.map p (inr D E) ∘ₗ f ∘ₗ DA.map p (fst D E)
  have h (x) : L (L x) = 0 := by
    simp only [L, LinearMap.comp_apply]
    rw [← LinearMap.comp_apply (DA.map p (fst D E)), fst_inr,
      LinearMap.zero_apply, map_zero, map_zero]
  LinearEquiv.ofLinearMap (LinearMap.id - L) (LinearMap.id + L)
    (LinearMap.ext fun x => by
      change (x + L x) - L (x + L x) = x
      rw [map_add, h, add_zero, add_sub_cancel_right])
    (LinearMap.ext fun x => by
      change (x - L x) + L (x - L x) = x
      rw [map_sub, h, sub_zero, sub_add_cancel])

lemma shearEquiv_apply (x : DA p (D × E)) :
    shearEquiv f x = x - DA.map p (inr D E) (f (DA.map p (fst D E) x)) := rfl

lemma shearEquiv_symm_apply (x : DA p (D × E)) :
    (shearEquiv f).symm x = x + DA.map p (inr D E) (f (DA.map p (fst D E) x)) := rfl

lemma locMap_shearEquiv (x : DLoc p (D × E)) :
    locMap (shearEquiv f).toLinearMap x =
      x - DA.loc p (inr D E) (locMap f (DA.loc p (fst D E) x)) := by
  rw [show (shearEquiv f).toLinearMap =
    LinearMap.id - DA.map p (inr D E) ∘ₗ f ∘ₗ DA.map p (fst D E) from rfl,
    map_sub, locMap_comp, locMap_comp, locMap_id]
  rfl

end

variable (U : DShell p D) (V : DShell p E)
variable (f : ℝ → DA p D →ₗ[AinfC p] DA p E)

/-- Graph lattice over U, with vertical uncertainty V. -/
def graph : DShell p (D × E) :=
  twist (fun u => shearEquiv (f u)) (direct U V)

lemma mem_graph {u : ℝ} {x : DLoc p (D × E)} :
    x ∈ graph U V f u ↔
      DA.loc p (fst D E) x ∈ U u ∧
      DA.loc p (snd D E) x - locMap (f u) (DA.loc p (fst D E) x) ∈ V u := by
  rw [graph, twist, Submodule.mem_comap, locMap_shearEquiv, direct_apply,
    mem_dprod, map_sub, DA.loc_fst_inr, sub_zero, map_sub, DA.loc_snd_inr]

lemma left_graph (u : ℝ) :
    left (graph U V f) u = U u ⊓ (V u).comap (locMap (f u)) := by
  ext
  rw [left, restrict, Submodule.mem_comap, mem_graph, DA.loc_fst_inl, DA.loc_snd_inl,
    zero_sub, Submodule.neg_mem_iff, Submodule.mem_inf, Submodule.mem_comap]

lemma right_graph (u : ℝ) :
    right (graph U V f) u = V u ⊔ (U u).map (locMap (f u)) := by
  ext y
  rw [right, project, Submodule.mem_map, Submodule.mem_sup]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨hx, hy⟩ := (mem_graph ..).mp hx
    exact ⟨_, hy, _, ⟨_, hx, rfl⟩, sub_add_cancel ..⟩
  · rintro ⟨z, hz, _, ⟨x, hx, rfl⟩, hy⟩
    refine ⟨DA.loc p (inl D E) x + DA.loc p (inr D E) y, ?_, ?_⟩
    · rw [mem_graph, map_add, DA.loc_fst_inl, DA.loc_fst_inr, add_zero, map_add,
        DA.loc_snd_inl, DA.loc_snd_inr, zero_add, ← hy, add_sub_cancel_right]
      exact ⟨hx, hz⟩
    · rw [map_add, DA.loc_snd_inl, DA.loc_snd_inr, zero_add]

variable {U V f} {a b : ℝ}

lemma IsShellOn.graph [API] [Finite D] [PPower p D] [Finite E] [PPower p E]
    (hU : IsShellOn U a b) (hV : IsShellOn V a b) (hf : StepOn f (Set.Ioc a b)) :
    IsShellOn (graph U V f) a b :=
  (hU.direct hV).twist (hf.map shearEquiv)

/-! ## Single rows and lists -/

open Set MeasureTheory

lemma Row.shell [API] [Finite D] [PPower p D] (r : Row p D) {B : ℝ}
    (hm : AEMeasurable r.depth (volume.restrict (Ioc a b)))
    (hb : ∀ u ∈ Ioc a b, |r.depth u| ≤ B) :
    IsShellOn r.lat a b := by
  have hU : IsShellOn (fun _ => std p (DA p D)) a b := isShellOn_std
  have hV : IsShellOn (fun u => shift (r.depth u) (std p (DA p (ZMod (p^r.k))))) a b :=
    ShellFacts.shift_var isShellOn_std hm hb
  exact (hU.graph hV (StepOn.const r.f)).left.congr (fun _ _ => left_graph ..)

lemma Row.between (r : Row p D) {u t : ℝ} (ht : 0 ≤ t) (h : r.depth u ≤ t) :
    Between 0 t (r.lat u) := by
  rw [between_std_iff, Row.lat]
  refine ⟨le_inf (shift_le ht) (Submodule.map_le_iff_le_comap.mp ?_), inf_le_left⟩
  rw [map_shift]
  exact le_trans (shift_mono (map_std_le _)) (shift_anti h)

lemma Row.lat_of_nonpos (r : Row p D) {u : ℝ} (h : r.depth u ≤ 0) :
    r.lat u = std p _ := by
  have hb := r.between le_rfl h
  rw [Between, shift_zero] at hb
  exact le_antisymm hb.2 hb.1

lemma rows_nil : rows ([] : List (Row p D)) = (fun _ => std p _) := by
  funext u
  ext
  simp [mem_rows_iff]

lemma rows_cons (r : Row p D) (rs : List (Row p D)) :
    rows (r :: rs) = r.lat ⊓ rows rs := by
  funext u
  ext
  simp only [mem_rows_iff, Pi.inf_apply, Submodule.mem_inf, Row.lat, Submodule.mem_comap,
    List.forall_mem_cons]
  exact ⟨fun ⟨h, h', h''⟩ => ⟨⟨h,h'⟩, h,h''⟩, fun ⟨⟨h,h'⟩, _, h''⟩ => ⟨h, h', h''⟩⟩

variable {rs : List (Row p D)}

lemma rows_shell [API] [Finite D] [PPower p D]
    (h : ∀ r ∈ rs, IsShellOn r.lat a b) :
    IsShellOn (rows rs) a b := by
  induction rs with
  | nil => rw [rows_nil]; exact isShellOn_std
  | cons r rs ih =>
    rw [List.forall_mem_cons] at h
    rw [rows_cons]
    exact h.1.inf (ih h.2)

lemma rows_between {u t : ℝ} (ht : 0 ≤ t) (h : ∀ r ∈ rs, r.depth u ≤ t) :
    Between 0 t (rows rs u) := by
  induction rs with
  | nil => rw [rows_nil]; exact between_std le_rfl ht
  | cons r rs ih =>
    rw [List.forall_mem_cons] at h
    rw [rows_cons]
    exact (r.between ht h.1).inf (ih h.2)

/-- Compose a row with an integral linear map. -/
def Row.comp (r : Row p E) (f : DA p D →ₗ[AinfC p] DA p E) : Row p D where
  k := r.k
  depth := r.depth
  f := r.f ∘ₗ f

lemma twist_rows (e : ℝ → DA p D ≃ₗ[AinfC p] DA p E)
    (f : Row p E → (DA p D →ₗ[AinfC p] DA p E)) {rs : List (Row p E)} {u : ℝ}
    (h : ∀ r ∈ rs, 0 < r.depth u → f r = (e u).toLinearMap) :
    twist e (rows rs) u = rows (rs.map fun r => r.comp (f r)) u := by
  induction rs with
  | nil => rw [List.map_nil, rows_nil, rows_nil, twist_std]
  | cons r rs ih =>
    rw [List.forall_mem_cons] at h
    rw [List.map_cons, rows_cons, rows_cons, Pi.inf_apply, ← ih h.2]
    unfold twist
    rw [Pi.inf_apply, Submodule.comap_inf]
    congr 1
    rcases le_or_gt (r.depth u) 0 with hr | hr
    · rw [r.lat_of_nonpos hr, (r.comp (f r)).lat_of_nonpos hr, comap_std_equiv]
    rw [h.1 hr, Row.lat, Submodule.comap_inf, comap_std_equiv, ← Submodule.comap_comp,
      ← locMap_comp]
    rfl

/-! ## Density API -/

/-- A depth profile supported on a compact set inside (a,b), localized to
a single cell of c. -/
structure Profile (a b B : ℝ) (c : Set ℝ) (d : ℝ → ℝ) : Prop where
  lip : ∃ K, LipschitzWith K d
  nonneg : ∀ u, 0 ≤ d u
  bound : ∀ u, d u ≤ B
  support : ∃ s : Set ℝ, IsCompact s ∧ s ⊆ Ioo a b ∧ Function.support d ⊆ s
  localized : ∀ u ∈ Function.support d, ∀ v ∈ Function.support d, SameCell c u v

/-- Density of positive lattices cut out by a finite list of cyclic rows.
All rows can use digit length k when the label is killed by p^k. -/
class RowFacts (p : ℕ) [Fact p.Prime] (D : Type) [AddCommGroup D] : Prop where
  /-- Exact row description of a positive FG lattice in one fiber. -/
  fiber {k : ℕ} (hk : ∀ x : D, p^k • x = 0) {q : ℚ} (hq : 0 ≤ q) {X : DRaw p D}
      (hb : Between 0 (q * logP p) X) (hg : X.FG) :
    ∃ rs : List (Row p D), (∀ r ∈ rs, r.k = k ∧ ∀ u, r.depth u = q * logP p) ∧
      (∀ u, rows rs u = X)
  /-- Shell approximation, with each depth profile localized to a cell
  of a prescribed partition. -/
  dense {k : ℕ} (hk : ∀ x : D, p^k • x = 0) {q : ℚ} (hq : 0 ≤ q)
      {U : DShell p D} {a b : ℝ} (hU : IsShellOn U a b) (hb : BDepth 0 (q * logP p) U a b)
      {c : Set ℝ} (hc : c.Finite) {ε : ℝ} (hε : 0 < ε) :
    ∃ rs : List (Row p D),
      (∀ r ∈ rs, r.k = k ∧ Profile a b (q * logP p) c r.depth) ∧
      (shellOn p _ a b).rank (rows rs) U < ε

class RowAPI : Prop extends API where
  rowFacts (p : ℕ) [Fact p.Prime] (D : Type) [AddCommGroup D] [Finite D] [PPower p D] :
    RowFacts p D

attribute [instance] RowAPI.rowFacts

lemma Profile.row_shell [API] [Finite D] [PPower p D] {r : Row p D}
    {B : ℝ} {c : Set ℝ} (h : Profile a b B c r.depth) {a' b' : ℝ} :
    IsShellOn r.lat a' b' := by
  obtain ⟨_, hl⟩ := h.lip
  exact r.shell hl.continuous.measurable.aemeasurable
    (fun u _ => (abs_of_nonneg (h.nonneg u)).trans_le (h.bound u))

end OAI.NumberTheory.Langlands.Digit
