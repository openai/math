module

public import OAI.Analysis.AsymptoticField.Representatives
public import OAI.Analysis.AsymptoticField.Growth

/-! # Ordinary magnitude on Colombeau points; operator magnitudes; coordinates
-/

open OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section
namespace AsymptoticField

section

variable [Scale]
variable {X : Type} {E : ℕ → Type} [Model X E]
variable [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
variable [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelNorm X E]

/-- Magnitude (ordinary norm taken at each index). Only used with ModelNorm. -/
def cmag (z : X) : 𝓡 := DCol.lift (mag (reprSeq z))

variable {x : ∀ i, E i} {z : X}

theorem Represents.cmag (hx : Represents x z) : Represents (mag x) (cmag z) := by
  have hy := represents_reprSeq z
  apply (DCol.represents_lift hy.poly.mag).congr_rapid
  apply (hx.rapid_sub hy).mono
  exact holds_of_all fun _ => abs_norm_sub_norm_le ..

@[simp]
theorem norm_cmag (z : X) : ‖cmag z‖ = ‖z‖ := by
  have hx := represents_reprSeq z
  exact hx.cmag.norm_eq_norm_of_ev hx (holds_of_all fun i => norm_norm _)

theorem cmag_nonneg (z : X) : 0 ≤ cmag z :=
  Represents.zero.le (represents_reprSeq z).cmag (holds_of_all fun _ => norm_nonneg _)

@[simp]
theorem cmag_eq_zero : cmag z = 0 ↔ z = 0 := by
  simp only [← norm_eq_zero (a := cmag z), norm_cmag, norm_eq_zero]

@[simp]
theorem cmag_zero : cmag (0 : X) = 0 := cmag_eq_zero.mpr rfl

theorem cmag_pos : 0 < cmag z ↔ z ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (cmag_nonneg _), ne_comm]
  exact not_congr cmag_eq_zero

theorem cmag_add_le (z w : X) : cmag (z + w) ≤ cmag z + cmag w := by
  have hz := represents_reprSeq z
  have hw := represents_reprSeq w
  exact (hz.add hw).cmag.le (hz.cmag.add hw.cmag) (holds_of_all fun _ => norm_add_le ..)

@[simp]
theorem cmag_neg (z : X) : cmag (-z) = cmag z := by
  have hz := represents_reprSeq z
  exact hz.neg.cmag.eq_pt hz.cmag (fun _ => norm_neg _)

theorem cmag_sub_rev (x y : X) : cmag (x - y) = cmag (y - x) := by
  rw [← cmag_neg, neg_sub]

theorem cmag_sub_le (x y : X) : cmag (x - y) ≤ cmag x + cmag y := by
  simpa only [sub_eq_add_neg, cmag_neg] using cmag_add_le x (-y)

theorem cmag_smul (c : 𝓡) (z : X) : cmag (c • z) = |c| * cmag z := by
  have hc := represents_reprSeq c
  have hz := represents_reprSeq z
  exact (hc.smul hz).cmag.eq_pt (hc.abs.mul hz.cmag) (fun _ => norm_smul ..)

@[simp]
theorem cmag_real (z : 𝓡) : cmag z = |z| :=
  (represents_reprSeq z).cmag.eq (represents_reprSeq z).abs

theorem norm_mono_cmag {r : 𝓡} (h : cmag z ≤ r) : ‖z‖ ≤ ‖r‖ :=
  (norm_cmag z).symm.le.trans (norm_mono (cmag_nonneg z) h)

theorem ni_cmag : NearlyInternal (cmag : X → 𝓡) :=
  ⟨fun _ x => ‖x‖, fun _ _ _ hx => hx.cmag⟩

variable {Y : Type} {F : ℕ → Type} [Model Y F]
variable [∀ i, SeminormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelNorm Y F]

theorem cmag_prod (z : X × Y) : cmag z = max (cmag z.1) (cmag z.2) := by
  have hz := represents_reprSeq z
  exact hz.cmag.eq (hz.fst.cmag.max hz.snd.cmag)

/-! ### Descending continuous linear maps -/

/-- Realize a point given a representative (arbitrary value if not representing). -/
def realiz (X : Type) {E : ℕ → Type} [Model X E] [Nonempty X] (x : ∀ i, E i) : X :=
  Classical.epsilon (Represents x)

theorem represents_realiz (hx : PolyGrowth x) : Represents x (realiz X x) :=
  Classical.epsilon_spec ((poly_iff_represents (X := X)).mp hx)

variable (Y) in
theorem Represents.capture_norm
    {x : ∀ i, F i} {R : RepresentativeSequence ℝ} {r : 𝓡} (hr : Represents R r)
    (hx : Ev i, ‖x i‖ ≤ R i) :
    Represents x (realiz Y x) ∧ ‖realiz Y x‖ ≤ ‖r‖ := by
  have hz := represents_realiz (X := Y)
    (hr.poly.mono (hx.mono fun _ hi => hi.trans (le_abs_self _)))
  exact ⟨hz, hz.norm_le_of_ev hr hx⟩

local notation "Δ" => DCol (fun i => E i →L[ℝ] F i)

private def act (L : Δ) (z : X) : Y :=
  realiz Y (fun i => reprSeq L i (reprSeq z i))

private theorem represents_act {l : ∀ i, E i →L[ℝ] F i}
    {L : Δ} (hl : Represents l L) (hx : Represents x z) :
    Represents (fun i => l i (x i)) (act (Y := Y) L z) := by
  let l' := reprSeq L
  let x' := reprSeq z
  have hl' : Represents l' L := represents_reprSeq _
  have hx' : Represents x' z := represents_reprSeq _
  refine (represents_realiz ?_).congr_rapid ?_
  · exact hl'.poly.mul_bound hx'.poly (holds_of_all fun i => (l' i).le_opNorm _)
  · have h₁ : Rapid (fun i => (l i - l' i) (x i)) :=
      (hl.rapid_sub hl').mul_bound hx.poly (holds_of_all fun i => (l i - l' i).le_opNorm _)
    have h₂ : Rapid (fun i => l' i (x i - x' i)) :=
      hl'.poly.mul_bound_rapid (hx.rapid_sub hx') (holds_of_all fun i => (l' i).le_opNorm _)
    exact (h₁.add h₂).congr (holds_of_all fun i => by simp [l', x'])

private theorem cmag_act (L : Δ) (z : X) : cmag (act (Y := Y) L z) ≤ cmag L * cmag z := by
  have hz := represents_reprSeq z
  have hL := represents_reprSeq L
  exact (represents_act hL hz).cmag.le (hL.cmag.mul hz.cmag)
    (holds_of_all fun i => (reprSeq L i).le_opNorm _)

private theorem norm_act (L : Δ) (z : X) : ‖act (Y := Y) L z‖ ≤ ‖L‖ * ‖z‖ :=
  (norm_mono_cmag (cmag_act L z)).trans (by rw [norm_mul, norm_cmag, norm_cmag])

private def act' : Δ →ₗ[𝓡] X →ₗ[𝓡] Y := by
  refine .mk₂ 𝓡 act ?_ ?_ ?_ ?_
  all_goals
    intro a b c
    have A := represents_reprSeq a
    have B := represents_reprSeq b
    have C := represents_reprSeq c
  · exact (represents_act (A.add B) C).eq ((represents_act A C).add (represents_act B C))
  · exact (represents_act (A.smul B) C).eq (A.smul (represents_act B C))
  · exact (represents_act A (B.add C)).eq_pt ((represents_act A B).add (represents_act A C))
      fun _ => map_add ..
  · exact (represents_act B (A.smul C)).eq_pt (A.smul (represents_act B C))
      fun _ => map_smul ..

variable (X Y) in
/-- Descend a continuous linear map. Application is `Represents.actCLM`; it's
an isometry (`norm_actCLM`). -/
@[no_expose]
def actCLM : Δ →L[𝓡] X →L[𝓡] Y :=
  act'.mkContinuous₂ 1 fun L z => by
    rw [one_mul]
    exact norm_act ..

variable (Y) in
theorem Represents.actCLM {l : ∀ i, E i →L[ℝ] F i}
    {L : Δ} (hl : Represents l L) (hx : Represents x z) :
    Represents (fun i => l i (x i)) (actCLM X Y L z) :=
  represents_act hl hx

omit [Scale] in
private theorem at_least_half (i : ℕ) (m : E i →L[ℝ] F i) :
    ∃ v : E i, ‖v‖ ≤ 1 ∧ ‖m‖ ≤ 2 * ‖m v‖ := by
  by_contra! h
  have h0 := h 0 (by simp)
  have hle : ‖m‖ ≤ ‖m‖ / 2 :=
    ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) (fun v hv => by linarith [h v hv.le])
  simp only [map_zero, norm_zero, mul_zero] at h0
  linarith

variable (Y) in
theorem cmag_actCLM_le (L : Δ) (z : X) :
    cmag (actCLM X Y L z) ≤ cmag L * cmag z :=
  cmag_act ..

variable (Y) in
theorem norm_actCLM_le (L : Δ) (z : X) : ‖actCLM X Y L z‖ ≤ ‖L‖ * ‖z‖ :=
  norm_act ..

theorem exists_CLM_repOn {L : ∀ i, E i →L[ℝ] F i} (h : PolyGrowth L) :
    ∃ M : X →L[𝓡] Y, RepOn (fun i => L i) M Set.univ :=
  ⟨actCLM X Y _, fun _ _ _ hx => (DCol.represents_lift h).actCLM Y hx⟩

theorem norm_CLM_repOn {L : ∀ i, E i →L[ℝ] F i} {M : X →L[𝓡] Y}
    (h : RepOn (fun i => L i) M Set.univ) {a : ℝ} :
    ‖M‖ ≤ Real.exp a ↔ L ≼ scalePower a := by
  constructor
  · intro hm
    choose x hx hv using fun i => at_least_half i (L i)
    obtain ⟨hz, hn⟩ := Represents.one.capture_norm X (holds_of_all hx)
    rw [norm_one] at hn
    have hle := (M.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg M) hn)
    have hy := (h trivial hz).norm_le_exp_iff.mp (hle.trans hm)
    refine (BoundedBy.growth ?_).trans hy.mag
    exact ⟨2, by norm_num, holds_of_all fun i => by simpa using hv i⟩
  · intro hg
    have hl := DCol.represents_lift hg.polyGrowth
    apply M.opNorm_le_bound (Real.exp_pos _).le
    intro z
    have hz := represents_reprSeq z
    rw [(h trivial hz).eq (hl.actCLM Y hz)]
    exact (norm_actCLM_le ..).trans
      (mul_le_mul_of_nonneg_right (hl.norm_le_exp_iff.mpr hg) (norm_nonneg _))

variable (X Y) in
@[simp]
theorem norm_actCLM (L : Δ) : ‖actCLM X Y L‖ = ‖L‖ := by
  obtain ⟨l, hl⟩ := exists_represents L
  have h : RepOn (fun i => l i) (actCLM X Y L) Set.univ := fun _ _ _ hx => hl.actCLM Y hx
  exact le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (norm_actCLM_le Y L))
    (dc_le_by_exp (norm_nonneg _) fun _ he => hl.norm_le_exp_iff.mpr ((norm_CLM_repOn h).mp he))

end

section

/-!
## More on descending linear and bilinear maps with operator prices

`actCLM` descends a model point of type raw CLM. Here are convenience
versions starting from a formula on representatives. They also give a
certificate (`LinDesc`, `BiDesc`) with both raw formula and norm price.

Overview:

* `cLin` takes a raw function and signs up as a linear operator.
  Its certificates below apply to unbundled contractions
  (`LinDesc.contract`), or raw CLMs: e.g., in the fixed case the
  operator price is 1, or use a growth bound for varying CLMs.
* `cBi` takes bundled raw bilinear maps. It too acts through
  `cLin`, descending the maps in curried form and ending with
  `actCLM` on each output.

Tip: when applying, say, `cBi_desc_one` in a proof of `BiDesc`
with `cBi` on the left and an expanded pointwise formula on
the right, often best to leave arguments (including `f`) for
inference to avoid slow unification.
-/

variable [Scale]

section
variable {X Y Z : Type} {E F G : ℕ → Type}
  [Model X E] [Model Y F] [Model Z G]
  [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup Z]
  [NormedSpace 𝓡 X] [NormedSpace 𝓡 Y] [NormedSpace 𝓡 Z]

/-- Certificate for a linear map: concrete formula and sharp price. -/
structure LinDesc (f : X →L[𝓡] Y) (f₀ : ∀ i, E i → F i) (p : ℝ := by exact 1) : Prop where
  rep {x x₀} : Represents x₀ x → Represents (fun i => f₀ i (x₀ i)) (f x)
  norm : ‖f‖ ≤ p

/-- Certificate for a bilinear map. -/
structure BiDesc (f : X →L[𝓡] Y →L[𝓡] Z)
    (f₀ : ∀ i, E i → F i → G i) (p : ℝ := by exact 1) : Prop where
  rep {x y x₀ y₀} : Represents x₀ x → Represents y₀ y →
    Represents (fun i => f₀ i (x₀ i) (y₀ i)) (f x y)
  norm : ‖f‖ ≤ p

namespace LinDesc

variable {f : X →L[𝓡] Y} {f₀ : ∀ i, E i → F i} {p : ℝ}

lemma ni (h : LinDesc f f₀ p) : NearlyInternal f := ⟨f₀, fun _ _ _ hx => h.rep hx⟩

lemma bound (h : LinDesc f f₀) (x : X) : ‖f x‖ ≤ ‖x‖ := by
  simpa only [one_mul] using f.le_of_opNorm_le h.norm x

end LinDesc

namespace BiDesc

variable {f : X →L[𝓡] Y →L[𝓡] Z} {f₀ : ∀ i, E i → F i → G i} {p : ℝ}

lemma ni (h : BiDesc f f₀ p) : NearlyInternal (fun z : X × Y => f z.1 z.2) :=
  ⟨fun i z => f₀ i z.1 z.2, fun _ _ _ hx => h.rep hx.fst hx.snd⟩

lemma bound (h : BiDesc f f₀) (x : X) (y : Y) : ‖f x y‖ ≤ ‖x‖ * ‖y‖ := by
  simpa only [one_mul] using (f x).le_of_opNorm_le (f.le_of_opNorm_le h.norm x) y

end BiDesc

variable (X Y) in
/-- CLM given by a raw formula, when it exists. E.g., a sequence of real
CLMs of polynomial growth. -/
@[no_expose]
def cLin (f : ∀ i, E i → F i) : X →L[𝓡] Y :=
  Classical.epsilon fun L => RepOn f L Set.univ

lemma cLin_eq {f} {L : X →L[𝓡] Y} (h : RepOn f L Set.univ) : cLin X Y f = L := by
  have k : RepOn f (cLin X Y f) Set.univ :=
    Classical.epsilon_spec (show ∃ L : X →L[𝓡] Y, RepOn f L Set.univ from ⟨_, h⟩)
  exact ContinuousLinearMap.ext fun x => (k trivial (represents_reprSeq x)).eq
    (h trivial (represents_reprSeq x))

section
variable [∀ i, SeminormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)] [ModelNorm Y F]
variable (X Y)
variable [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [ModelNorm X E]

lemma cLin_desc_represents {f} {L : DCol (fun i => E i →L[ℝ] F i)} (hf : Represents f L)
    {p} (h : ‖L‖ ≤ p) : LinDesc (cLin X Y fun i => f i) (fun i => f i) p := by
  rw [cLin_eq (fun _ _ _ => hf.actCLM Y)]
  exact ⟨fun hx => hf.actCLM Y hx, (norm_actCLM ..).trans_le h⟩

lemma cLin_desc (f : ∀ i, E i →L[ℝ] F i) {p₀} {p : 𝓡} (hp : Represents p₀ p)
    (h : Ev i, ‖f i‖ ≤ p₀ i) :
    LinDesc (cLin X Y fun i => f i) (fun i => f i) ‖p‖ := by
  obtain ⟨r, e⟩ := hp.capture_norm (DCol (fun i => E i →L[ℝ] F i)) h
  exact cLin_desc_represents X Y r e

lemma cLin_desc_growth {f : ∀ i, E i →L[ℝ] F i} {a} (h : f ≼ scalePower a) :
    LinDesc (cLin X Y fun i => f i) (fun i => f i) (Real.exp a) := by
  have r := DCol.represents_lift h.polyGrowth
  exact cLin_desc_represents X Y r (r.norm_le_exp_iff.mpr h)

lemma cLin_desc_one (f : ∀ i, E i →L[ℝ] F i) (h : ∀ i, ‖f i‖ ≤ 1) :
    LinDesc (cLin X Y fun i => f i) (fun i => f i) := by
  simpa only [norm_one] using cLin_desc X Y f Represents.one (holds_of_all h)

variable {X Y} in
lemma LinDesc.contract {f : ∀ i, E i → F i}
    (ha : ∀ i x y, f i (x + y) = f i x + f i y)
    (hs : ∀ i (a : ℝ) x, f i (a • x) = a • f i x)
    (hn : ∀ i x, ‖f i x‖ ≤ ‖x‖) :
    LinDesc (cLin X Y f) f :=
  let L (i) := LinearMap.mkContinuous
    ({ toFun := f i, map_add' := ha i, map_smul' := hs i } : E i →ₗ[ℝ] F i) 1
    (fun x => (hn i x).trans_eq (one_mul _).symm)
  cLin_desc_one _ _ L fun _ => LinearMap.mkContinuous_norm_le _ zero_le_one _

variable [∀ i, SeminormedAddCommGroup (G i)] [∀ i, NormedSpace ℝ (G i)] [ModelNorm Z G]
variable (Z)

/-- Descend a raw bilinear map of polynomial growth. -/
@[no_expose]
def cBi (f : ∀ i, E i →L[ℝ] F i →L[ℝ] G i) : X →L[𝓡] Y →L[𝓡] Z :=
  actCLM Y Z ∘L cLin X _ fun i => f i

omit [ModelNorm X E] in
private lemma lin_to_bi (f : ∀ i, E i →L[ℝ] F i →L[ℝ] G i) {p}
    (d : LinDesc (cLin X (DCol fun i => F i →L[ℝ] G i) (fun i => f i)) (fun i => f i) p) :
    BiDesc (cBi X Y Z f) (fun i x y => f i x y) p := by
  refine ⟨fun hx hy => (d.rep hx).actCLM Z hy, ?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans d.norm)
  intro x
  exact (norm_actCLM ..).trans_le (ContinuousLinearMap.le_of_opNorm_le _ d.norm _)

lemma cBi_desc_of_le (f : ∀ i, E i →L[ℝ] F i →L[ℝ] G i) {p₀} {p : 𝓡}
    (hp : Represents p₀ p) (h : Ev i, ‖f i‖ ≤ p₀ i) :
    BiDesc (cBi X Y Z f) (fun i x y => f i x y) ‖p‖ :=
  lin_to_bi X Y Z f (cLin_desc _ _ f hp h)

lemma cBi_desc_one (f : ∀ i, E i →L[ℝ] F i →L[ℝ] G i) (h : ∀ i, ‖f i‖ ≤ 1) :
    BiDesc (cBi X Y Z f) (fun i x y => f i x y) :=
  lin_to_bi X Y Z f (cLin_desc_one _ _ f h)

end

end

variable (X Y Z : Type) {E F G : Type}
    [Model X (fun _ => E)] [Model Y (fun _ => F)]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [ModelNorm X (fun _ => E)]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] [ModelNorm Y (fun _ => F)]

lemma cLin_const (f : E →L[ℝ] F) :
    LinDesc (cLin X Y fun _ => f) (fun _ => f) :=
  cLin_desc_represents X Y (represents_fixed f) (norm_fixed_le _)

variable [Model Z (fun _ => G)] [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]
    [SeminormedAddCommGroup G] [NormedSpace ℝ G] [ModelNorm Z (fun _ => G)]

lemma cBi_const (f : E →L[ℝ] F →L[ℝ] G) :
    BiDesc (cBi X Y Z fun _ => f) (fun _ x y => f x y) :=
  lin_to_bi X Y Z _ (cLin_const _ _ f)

end

/-! ## Coordinates on a fixed finite-dimensional space lifted to Colombeau

Use a real basis (`key` vectors, `pull` functionals); its constants disappear
at the Colombeau level. In particular, expanding in coordinates costs nothing
in sharp estimates.
-/

namespace ColCoords

abbrev Idx (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  Fin (Module.finrank ℝ E)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def key (k : Idx E) : E := Module.finBasis ℝ E k

def pull (k : Idx E) : E →L[ℝ] ℝ :=
  ((Module.finBasis ℝ E).coord k).toContinuousLinearMap

lemma sum_pull (x : E) : ∑ k, pull k x • key k = x :=
  (Module.finBasis ℝ E).sum_repr x

variable [Scale]

def unit (k : Idx E) : Col E := fixed (key k)

def coord (k : Idx E) : Col E →L[𝓡] 𝓡 :=
  actCLM _ _ (fixed (pull k))

lemma norm_unit (k : Idx E) : ‖unit k‖ ≤ 1 :=
  norm_fixed_le _

lemma norm_coord (k : Idx E) : ‖coord k‖ ≤ 1 :=
  (norm_actCLM ..).trans_le (norm_fixed_le _)

lemma norm_coord_le (k : Idx E) (x : Col E) : ‖coord k x‖ ≤ ‖x‖ :=
  ((coord k).le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_coord k))

lemma represents_coord {z : ℕ → E} {x : Col E} (hx : Represents z x) (k : Idx E) :
    Represents (fun i => pull k (z i)) (coord k x) :=
  (represents_fixed (pull k)).actCLM _ hx

lemma sum_coord (x : Col E) : ∑ k, coord k x • unit k = x := by
  obtain ⟨z, hx⟩ := exists_represents x
  exact (Represents.sum (fun k => (represents_coord hx k).smul
    (represents_fixed (key k))) Finset.univ).eq_pt hx
    fun i => sum_pull (z i)

end ColCoords

open ColCoords Set

variable [Scale]

instance {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    FiniteDimensional 𝓡 (Col E) := by
  refine ⟨Submodule.fg_def.mpr ⟨_, finite_range unit, eq_top_iff.mpr fun x _ => ?_⟩⟩
  rw [← sum_coord x]
  exact Submodule.sum_mem _ fun k _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self k))

cached_instances high 𝓒 [] [FiniteDimensional 𝓡]

end AsymptoticField

end

end OAI.Analysis
