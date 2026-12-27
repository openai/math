module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Geo.Tube
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Geo.Tiles
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Moment
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Distance

/-!
# The sampled flag
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Finset
open scoped Classical BigOperators

namespace BSD.H.Restrict.Geo

variable {ι : Type} {r : Round ι}

open P2 SharedCat Primary

/-! ## Recording finitely many scores -/

section
variable {X : Type} [CompleteLattice X]

variable {α : Type} (U : α → X) (v : α → ℝ)

def burst (t : ℝ) : X := if t ≤ 0 then ⊤ else ⨆ x, ⨆ (_ : t ≤ v x), U x

lemma le_burst (x) {t} (h : t ≤ v x) : U x ≤ burst U v t := by
  unfold burst
  split
  · exact le_top
  · exact le_iSup₂_of_le x h le_rfl

lemma burst_anti : Antitone (burst U v) := by
  intro t u h
  by_cases l : u ≤ 0
  · simp [burst,l,h.trans l]
  · rw [burst,_root_.ite_eq_right l]; exact iSup₂_le fun x hx ↦ le_burst U v x (h.trans hx)

variable (hv : ∀ x, v x ≤ 1)
include hv

def record (hv : ∀ x, v x ≤ 1) : Score X :=
  .ofAnti (burst U v) (burst_anti U v)
    (top_unique (le_iSup_of_le 0 (by simp [burst])))
    (bot_unique (iInf_le_of_le 2 (by
      rw [burst,_root_.ite_eq_right (by norm_num)]
      exact iSup₂_le fun x hx ↦ False.elim (by linarith [hv x]))))

lemma record_strict {t} (ht : 0 ≤ t) :
    (record U v hv).strict t = ⨆ x : {x // t < v x}, U x := by
  rw [record,Score.strict_ofAnti]
  apply le_antisymm
  · refine iSup₂_le fun u hu ↦ ?_
    rw [burst,_root_.ite_eq_right (not_le.mpr (ht.trans_lt hu))]
    exact iSup₂_le fun x hx ↦ le_iSup_of_le ⟨x,hu.trans_le hx⟩ le_rfl
  · exact iSup_le fun x ↦ le_iSup₂_of_le (v x) x.property (le_burst U v x le_rfl)

lemma record_nonneg : 0 ≤ record U v hv := by
  rw [Score.le_iff_strict]
  intro t
  change (Score.const 0).strict t ≤ _
  rw [Score.strict_const]
  split
  · rw [record,Score.strict_ofAnti]
    exact le_iSup₂_of_le 0 ‹_› (by simp [burst])
  · exact bot_le

lemma record_level (x) : U x ≤ (record U v hv).level (v x) :=
  le_iInf₂ fun _ l ↦ le_burst U v x l.le

end

/-! ## Sampling in a witness -/

variable [LinearOrder ι] [Fintype ι]
  {I : Ink ι} {X : Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]

/-- A witness address. -/
structure Address (r : Round ι) where
  label : ∀ i, Label r i
  bin : r.Bin
  center : r.Cell

section
variable (V : Venue r I X) (s : Stage r) (a : Address r)

def Venue.blob : Blob I where
  B := Mesh.band s (a.label ⊥) a.bin a.center
  paint i := V.paint i (some (a.label i))
  tint := V.tint
  k i := (s.v i)⁻¹

def Venue.film := V.g.simplex (V.blob s a)

lemma Venue.film_nonneg : 0 ≤ V.film s a := V.g.simplex_nonneg _
lemma Venue.film_le : V.film s a ≤ Score.const 1 := V.g.simplex_le_one _
lemma Venue.film_bounded : (V.film s a).Bounded := ⟨0,1,V.film_nonneg s a,V.film_le s a⟩

end

namespace Mesh
variable (M : Mesh r) (V : Venue r I X) (s : Stage r) (a : Address r)

def corner (x : M.Ages) (i) := M.upper (x i) * extent s i

def rect (x : M.Ages) :=
  let b := V.blob s a
  V.g.jacket b.tint b.B b.paint (M.corner s x)

/-- Recording upper endpoints on the age mesh gives a
lower approximation to the witness. -/
def snapshot := record (M.rect V s a) M.ξ M.ξ_le

/-- Standardized sample. -/
def sample := (M.snapshot V s a).scale (M.σ s)⁻¹

def blur := (r.D : ℝ) * M.step

lemma blur_nonneg : 0 ≤ M.blur := mul_nonneg (by positivity) M.step_pos.le

lemma corner_cube (x) : Cube (M.corner s x) :=
  ⟨fun _ ↦ mul_nonneg (M.upper_pos _).le (M.extent_pos ..).le,
   fun _ ↦ (mul_le_of_le_one_left (M.extent_pos ..).le (M.upper_le _)).trans (M.extent_le ..)⟩

include M in
lemma blob_ok : (V.blob s a).OK r.W :=
  ⟨(M.band_placed ..).usable,fun _ ↦ inv_nonneg.mpr (M.ok.v_pos ..).le⟩

lemma snapshot_nonneg : 0 ≤ M.snapshot V s a := record_nonneg _ _ _

lemma rect_le (x) : M.rect V s a x ≤ (M.snapshot V s a).level (M.ξ x) := record_level ..

private lemma value_eq (y) : simplexValue (V.blob s a).k y =
    1 - ∑ i, y i / extent s i := by
  rw [simplexValue,sum_axis]
  simp [Venue.blob,extent_bot,extent_coe,div_eq_inv_mul,sub_sub]

lemma snapshot_le : M.snapshot V s a ≤ V.film s a := by
  rw [Score.le_iff_strict]
  intro t
  rcases lt_or_ge t 0 with lt|ge
  · exact le_trans (by rw [Score.strict_const,_root_.ite_eq_left lt]; exact le_top)
      (Score.strict_mono (show Score.const 0 ≤ V.film s a from V.film_nonneg s a) t)
  rw [snapshot,record_strict _ _ _ ge]
  refine iSup_le fun ⟨x,hx⟩ ↦
    (V.g.jacket_le_level (M.blob_ok V s a) (M.corner_cube s x)).trans
      ((V.film s a).level_le_strict ?_)
  rw [value_eq]
  simp_rw [corner,mul_div_cancel_right₀ _ (M.extent_pos s _).ne']
  exact (lt_max_iff.mp hx).resolve_right (not_lt.mpr ge)

lemma snapshot_one : M.snapshot V s a ≤ Score.const 1 :=
  (M.snapshot_le V s a).trans (V.film_le s a)

lemma snapshot_bounded : (M.snapshot V s a).Bounded :=
  ⟨0,1,M.snapshot_nonneg V s a,M.snapshot_one V s a⟩

private lemma pixelate {y} (hy : Cube y)
    (h : 0 ≤ simplexValue (V.blob s a).k y) :
    ∃ x : M.Ages, y ≤ M.corner s x ∧
      simplexValue (V.blob s a).k y ≤ M.ξ x + M.blur := by
  rw [value_eq] at *
  have l (i) : 0 ≤ y i / extent s i := div_nonneg (hy.1 _) (M.extent_pos ..).le
  have u (i) : y i / extent s i ≤ 1 :=
    le_trans (single_le_sum (fun j _ ↦ l j) (mem_univ i)) (sub_nonneg.mp h)
  choose x xl xu using fun i ↦ M.cover (l i) (u i)
  refine ⟨x,fun i ↦ (div_le_iff₀ (M.extent_pos ..)).mp (xu i),?_⟩
  refine le_trans ?_ (add_le_add_left (le_max_left _ _) M.blur)
  simp only [upper,sum_add_distrib,sum_const,card_univ,card_ax r,nsmul_eq_mul,blur]
  linarith [sum_le_sum (s:=univ) (fun i _ ↦ xl i)]

lemma le_snapshot : V.film s a ≤ (M.snapshot V s a).shift M.blur := by
  rw [Score.le_iff_strict]
  intro t
  rw [Score.strict_shift]
  rcases lt_or_ge (t-M.blur) 0 with lt|ge
  · exact le_trans (by rw [Score.strict_const,_root_.ite_eq_left lt]; exact le_top)
      (Score.strict_mono (show Score.const 0 ≤ _ from M.snapshot_nonneg V s a) _)
  have ht : 0 ≤ t := by linarith [M.blur_nonneg]
  rw [Venue.film,V.good.strict_eq (M.blob_ok V s a) ht]
  apply iSup_le; intro z
  have h : t < simplexValue (V.blob s a).k (Steps.pt z) := z.property.2
  obtain ⟨x,xc,xv⟩ := M.pixelate V s a z.property.1 (ht.trans h.le)
  exact le_trans
    (V.good.jacket_le (by rfl) le_rfl (M.blob_ok V s a).usable
      z.property.1.1 xc (M.corner_cube ..).2 (by simp))
    ((M.rect_le V s a x).trans ((M.snapshot V s a).level_le_strict
      (sub_lt_iff_lt_add.mpr (h.trans_le xv))))

end Mesh
end BSD.H.Restrict.Geo

/-!
# Sampled moments are finite sums
-/

namespace BSD.H.Restrict.Geo

variable {ι : Type} {r : Round ι}

open P2 SharedCat Primary MeasureTheory

namespace Mesh
variable [LinearOrder ι] [Fintype ι] (M : Mesh r) (s : Stage r)

private def squareCell (x : M.Ages) :=
  tile (fun i ↦ M.lower (x i) * extent s i) (M.corner s x)

private lemma square_volume (x : M.Ages) :
    Chart.μ.real (M.squareCell s x) =
      (∏ i, extent s i) / Fintype.card M.Ages := by
  have h i : M.corner s x i - M.lower (x i) * extent s i = extent s i / M.n := by
    rw [corner,upper,step]; ring
  rw [squareCell,tile_volume]
  · simp_rw [h]
    rw [prod_div_distrib,prod_const,card_univ,card_ax r,M.card_ages,Nat.cast_pow]
  · exact fun i ↦ mul_nonneg (M.lower_nonneg _) (M.extent_pos ..).le
  · intro i
    exact mul_le_mul_of_nonneg_right (M.lower_lt _).le (M.extent_pos ..).le
  · exact (M.corner_cube s x).2

private lemma square_le {x y} {p} (h : p ∈ M.squareCell s x)
    (k : p.2 ≤ M.corner s y) : x ≤ y := by
  intro i
  by_contra! ne
  exact (h.1 i).not_ge ((k i).trans
    (mul_le_mul_of_nonneg_right (M.upper_le_lower ne) (M.extent_pos ..).le))

private lemma square_disjoint {x y} (ne : x ≠ y) :
    Disjoint (M.squareCell s x) (M.squareCell s y) :=
  Set.disjoint_left.mpr fun _ hx hy ↦ ne
    (le_antisymm (M.square_le s hx hy.2) (M.square_le s hy hx.2))

omit [LinearOrder ι] in
private lemma unit_tile : ∀ᵐ p : Chart.Ω ι ∂Chart.μ, p ∈ tile 0 1 := by
  rw [ae_iff_prob_eq_one (measurableSet_tile 0 1).mem]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.one_ne_top).mp
  change Chart.μ.real (tile 0 1) = _
  rw [tile_volume le_rfl zero_le_one le_rfl]
  simp

private def cells (t : ℝ) : Finset M.Ages := {x | t < M.ξ x}

/-- The union of jackets in a tail corresponds to the
disjoint tiles of that same tail. -/
private lemma tiled (t : ℝ) : ∀ᵐ p : Chart.Ω ι ∂Chart.μ,
    p ∈ ⋃ x : {x // t < M.ξ x}, {q : Chart.Ω ι | q.2 ≤ M.corner s x} ↔
      p ∈ ⋃ x ∈ M.cells t, M.squareCell s x := by
  filter_upwards [unit_tile] with p hp
  simp only [Set.mem_iUnion,_root_.Set.mem_ofPred,cells,mem_filter,mem_univ,true_and,exists_prop]
  constructor
  · rintro ⟨⟨y,l⟩,k⟩
    have lo (i) : 0 < p.2 i / extent s i := div_pos (hp.1 i) (M.extent_pos ..)
    have hi (i) : p.2 i / extent s i ≤ 1 :=
      le_trans ((div_le_iff₀ (M.extent_pos ..)).mpr (k i)) (M.upper_le (y i))
    choose x l' u' using fun i ↦ M.cover_pos (lo i) (hi i)
    have m : p ∈ M.squareCell s x :=
      ⟨fun i ↦ (lt_div_iff₀ (M.extent_pos ..)).mp (l' i),
       fun i ↦ (div_le_iff₀ (M.extent_pos ..)).mp (u' i)⟩
    have le := M.square_le s m k
    exact ⟨x,l.trans_le (max_le_max (sub_le_sub_left
      (sum_le_sum (fun i _ ↦ M.upper_mono.monotone (le i))) _) le_rfl),m⟩
  · rintro ⟨x,h,m⟩; exact ⟨⟨x,h⟩,m.2⟩

end Mesh

namespace Mesh
variable [LinearOrder ι] [Fintype ι] {I : Ink ι} {X : Type}
  [CompleteLattice X] [MetricSpace X] [LengthLattice X]
  (M : Mesh r) (V : Venue r I X) (s : Stage r) (a : Address r)

include M in
private lemma shape : s.Shape (V.blob s a) where
  height := ((M.band_placed ..).h).trans (mul_one _)
  len := ((M.band_placed ..).len).trans (by rw [strip_len,one_mul])
  tint := V.tint_eq.symm
  slope := rfl

include M in
private lemma factor : size (V.g.pad V.tint (V.blob s a).B) * (∏ i, extent s i) =
    size (⊤:X) * s.V := by
  rw [prod_axis,← (M.shape V s a).volume M.ok V.good]
  simp [extent_bot,extent_coe,Venue.blob]

variable [CompleteSpace X]

private lemma tail (t : ℝ) (ht : 0 ≤ t) :
    (M.snapshot V s a).law.real (Set.Ioi t) =
      (size (⊤:X) * s.V / Fintype.card M.Ages) * (M.cells t).card := by
  let C := Chart.plain V.good (M.blob_ok V s a).usable V.tint (V.blob s a).paint
  have h : C.R ((M.snapshot V s a).strict t) (⋃ x ∈ M.cells t, M.squareCell s x) := by
    rw [snapshot,record_strict _ _ _ ht]
    exact (Chart.R.iSup fun x : {x // t < M.ξ x} ↦ C.R_here (M.corner_cube s x)).ae
      (M.tiled s t)
  rw [Score.law_Ioi,h.size_eq,measureReal_biUnion_finset]
  · simp_rw [M.square_volume]
    rw [sum_const,nsmul_eq_mul, ← M.factor V s a]; ring
  · exact fun _ _ _ _ ↦ M.square_disjoint s
  · exact fun _ _ ↦ measurableSet_tile ..

private lemma moment (n : ℕ) (hn : 0 < n) :
    (∫ x, x^n ∂(M.snapshot V s a).law) =
      (size (⊤:X) * s.V) * 𝔼 x, (M.ξ x)^n := by
  let c : NNReal := ⟨size (⊤:X) * s.V / Fintype.card M.Ages,
    div_nonneg (mul_nonneg (size_nonneg _) (M.ok.V_pos s).le) (by positivity)⟩
  let m := ∑ x, Measure.dirac (M.ξ x)
  have tailEq t (ht : 0 ≤ t) : (M.snapshot V s a).law.real (Set.Ioi t) =
      (c • m).real (Set.Ioi t) := by
    have e : m (Set.Ioi t) = (M.cells t).card := by
      rw [Measure.finsetSum_apply]
      simp [Measure.dirac_apply',Set.indicator,cells]
    rw [M.tail V s a t ht,Measure.real,Measure.smul_apply,e,ENNReal.smul_def,
      smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.coe_toReal]
    rfl
  calc
    _ = ∫ x, (max 0 x)^n ∂(M.snapshot V s a).law := by
      apply integral_congr_ae
      filter_upwards [((M.snapshot V s a).const_le_iff_ae 0).mp (M.snapshot_nonneg V s a)]
        with x hx
      rw [max_eq_right hx]
    _ = ∫ x, (max 0 x)^n ∂(c • m) := positiveMoment_congr _ _ tailEq n hn
    _ = _ := by
      rw [integral_smul_nnreal_measure,integral_finsetSum_measure]
      · simp_rw [integral_dirac,max_eq_right (M.ξ_nonneg _)]
        change (size (⊤:X) * s.V / Fintype.card M.Ages) * _ = _
        rw [expect_eq_sum_div_card,card_univ]; ring
      · exact fun _ _ ↦ integrable_dirac (by simp)

lemma snapshot_trace :
    (M.snapshot V s a).trace = size (⊤:X) * M.m s := by
  rw [Score.trace,m,μ,← mul_assoc]
  simpa only [pow_one] using M.moment V s a 1 (by decide)

lemma snapshot_inner :
    (M.snapshot V s a).inner (M.snapshot V s a) = size (⊤:X) * (M.σ s)^2 := by
  rw [Score.inner_self,M.moment V s a 2 (by decide),M.σ_sq,ν,mul_assoc]

include M in
lemma film_trace : (V.film s a).trace = size (⊤:X) * s.m :=
  (M.shape V s a).trace M.ok V.good

include M in
lemma film_inner : (V.film s a).inner (V.film s a) = size (⊤:X) * s.σ^2 :=
  (M.shape V s a).inner_self M.ok V.good

end Mesh
end BSD.H.Restrict.Geo

/-!
# A fine mesh for the issue
-/

namespace BSD.H.Restrict.Geo

variable {ι : Type} {r : Round ι}

open P2 SharedCat Primary
open Filter Topology

namespace Mesh
variable [LinearOrder ι] [Fintype ι] {I : Ink ι} {X : Type}
  [CompleteLattice X] [MetricSpace X] [LengthLattice X] [CompleteSpace X]
  (M : Mesh r) (V : Venue r I X) (s : Stage r) (a : Address r)

include M in
lemma address : Nonempty (Address r) := by
  have h (i) : 0 < r.A i := pow_pos (by exact_mod_cast M.ok.N_pos) _
  exact ⟨⟨fun i ↦ ⟨0,h i⟩,0,0⟩⟩

include V in
lemma mean_gap : s.m - M.m s ∈ Set.Icc 0 M.blur := by
  obtain ⟨a⟩ := M.address
  have f := (M.snapshot_bounded V s a).l1
  have g := (V.film_bounded s a).l1
  have l := Score.trace_mono f g (M.snapshot_le V s a)
  have u := Score.trace_mono g (f.shift _) (M.le_snapshot V s a)
  rw [Score.trace_shift f] at u
  rw [M.film_trace,M.snapshot_trace] at l u
  constructor <;> apply le_of_mul_le_mul_left _ V.good.mass <;> linarith

lemma cross :
    size (⊤:X) * (M.σ s)^2 ≤ (M.snapshot V s a).inner (V.film s a) := by
  rw [← M.snapshot_inner V s a,Score.inner_comm _ (V.film s a)]
  have f := (M.snapshot_bounded V s a).l2
  exact Score.inner_mono f (V.film_bounded s a).l2 f
    (M.snapshot_le V s a) (M.snapshot_nonneg V s a)

include V in
lemma square_gap : s.σ^2 - (M.σ s)^2 ∈ Set.Icc 0 (2*M.blur) := by
  obtain ⟨a⟩ := M.address
  have f := (M.snapshot_bounded V s a).l2
  have g := (V.film_bounded s a).l2
  have h := M.snapshot_le V s a
  constructor
  · rw [sub_nonneg]
    apply le_of_mul_le_mul_left _ V.good.mass
    rw [← M.film_inner V s a]
    exact (M.cross V s a).trans (Score.inner_mono f g g h (V.film_nonneg s a))
  · have x := Score.inner_sub_le_mul f g f h (M.snapshot_one V s a)
    have y := Score.inner_sub_le_mul f g g h (V.film_le s a)
    rw [M.film_trace,M.snapshot_trace] at x y
    rw [Score.inner_comm,M.snapshot_inner] at x
    rw [M.film_inner] at y
    apply le_of_mul_le_mul_left _ V.good.mass
    linarith [mul_le_mul_of_nonneg_left (M.mean_gap V s).2 V.good.mass.le]

include M in
lemma film_scaled :
    ((V.film s a).scale s.σ⁻¹).inner ((V.film s a).scale s.σ⁻¹) = size (⊤:X) := by
  have h := M.ok.σ_pos s
  rw [Score.inner_scale_sq _ (inv_nonneg.mpr h.le),M.film_inner]
  field_simp

section
variable [M.Sharp]

lemma sample_inner : (M.sample V s a).inner (M.sample V s a) = size (⊤:X) := by
  have h := M.σ_pos s
  rw [sample,Score.inner_scale_sq _ (inv_nonneg.mpr h.le),M.snapshot_inner]
  field_simp

lemma sample_gap {η : ℝ} (h : (1-η) * s.σ^2 ≤ (M.σ s)^2) :
    ((M.sample V s a).d₂ ((V.film s a).scale s.σ⁻¹))^2 ≤ 2 * size (⊤:X) * η := by
  have m := M.σ_pos s
  have p := M.ok.σ_pos s
  have f : (M.sample V s a).L2 := ((M.snapshot_bounded V s a).scale _).l2
  rw [Score.d₂_sq_inner f ((V.film_bounded s a).scale _).l2,M.sample_inner,M.film_scaled]
  rw [sample,Score.scale_inner _ _ (inv_nonneg.mpr m.le),Score.inner_scale _ _ (inv_nonneg.mpr p.le)]
  have l : (1-η) * s.σ ≤ M.σ s := by
    apply le_of_mul_le_mul_right _ p
    linarith [mul_le_mul_of_nonneg_left (M.σ_le s) m.le]
  field_simp
  linarith [M.cross V s a,
    mul_le_mul_of_nonneg_left l (mul_nonneg V.good.mass.le m.le)]

end

/-- One mesh working simultaneously for all stages. -/
lemma focused (ok : r.Ok) (hs : r.slack ≤ 1)
    (Accept : Stage r → Score X → Prop)
    (acc : ∀ s a, Accept s ((V.film s a).scale s.σ⁻¹))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ M : Mesh r, M.Sharp ∧ ∀ s a, Approximate (M.sample V s a) (Accept s) δ := by
  have pos := V.good.mass
  let η := min r.ε (δ^2 / (2 * size (⊤:X)))
  have hη : 0 < η := lt_min r.ε_pos (by positivity)
  have t : Tendsto (fun n : ℕ ↦ (r.D : ℝ)*(1/n)) atTop (𝓝 0) := by
    simpa using tendsto_one_div_atTop_nhds_zero_nat.const_mul (r.D : ℝ)
  have ev : ∀ᶠ n : ℕ in atTop, ∀ s : Stage r,
      (r.D : ℝ)*(1/n) ≤ r.ε * s.m ∧ (r.D : ℝ)*(1/n) ≤ η * s.σ^2 / 2 :=
    eventually_all.mpr fun s ↦
      (t.eventually (ge_mem_nhds (mul_pos r.ε_pos (ok.m_pos s)))).and
      (t.eventually (ge_mem_nhds (by have := ok.σ_pos s; positivity)))
  obtain ⟨n,h⟩ := eventually_atTop.mp ev
  obtain ⟨M,hm⟩ := mesh_exists ok hs n
  have b (s : Stage r) : M.blur ≤ r.ε * s.m ∧ M.blur ≤ η * s.σ^2 / 2 := h M.n hm s
  have gap (s : Stage r) : (1-η) * s.σ^2 ≤ (M.σ s)^2 := by
    linarith [(b s).2,(M.square_gap V s).2]
  have sharp : M.Sharp := by
    constructor
    · intro s
      obtain ⟨l,u⟩ := M.mean_gap V s
      constructor <;> linarith [(b s).1]
    · intro s
      refine ⟨le_trans ?_ (gap s),sub_nonneg.mp (M.square_gap V s).1⟩
      exact mul_le_mul_of_nonneg_right (sub_le_sub_left (min_le_left ..) _) (sq_nonneg _)
  refine ⟨M,sharp,fun s a ↦ ⟨(M.snapshot_bounded V s a).scale _,
    M.sample_inner V s a,_,acc s a,?_⟩⟩
  apply le_of_sq_le_sq _ hδ.le
  exact (M.sample_gap V s a (gap s)).trans
    ((le_div_iff₀' (by positivity)).mp (min_le_right ..))

end Mesh
end BSD.H.Restrict.Geo

end OAI.NumberTheory.BirchSwinnertonDyer
