module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Casting.Extension
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteAction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesBasic

/-!
# Measures on compatible pairs
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Casting
open MeasureTheory Set Filter Topology Displacement
open scoped ENNReal
open scoped Pointwise

variable {F L : Level}

structure Pair (F : Level) where
  D {L : Level} (h : F ≤ L) (x : Place L) : Measure L.G
  mass : ℝ≥0∞
  fin : mass ≠ ⊤
  total {L : Level} (h : F ≤ L) : ∑' x, D h x univ = mass
  consistent {L M : Level} (h : F ≤ L) (k : L ≤ M) (x : Place L) (s : Set L.G) :
    D h x s = ∑' y : {y | Level.below k y = x},
      D (h.trans k) y.val ((Level.restr k) ⁻¹' s)
  fixed {L : Level} (h : F ≤ L) (x : Place L) : D h x {g | g • x ≠ x} = 0
  nontrivial : ∃ L, ∃ h : F ≤ L, ∑' x, D h x {1} = 0

namespace Pair
variable (P : Pair F)

def cell (x : Place L) (s : Set L.G) : Set (GQ × AbsPlace) :=
  (L.res ⁻¹' s) ×ˢ {v | v.res L = x}

lemma cl_color (s : Set L.G) : IsClopen (L.res ⁻¹' s) :=
  (isClopen_discrete _).preimage L.continuous_res

lemma cl_cell (x : Place L) (s) : IsClopen (cell x s) :=
  (cl_color _).prod (AbsPlace.isClopen_res _ _)

lemma extend :
    ∃ π : Measure (GQ × AbsPlace), ∀ {L : Level} (h : F ≤ L) (x : Place L) (s),
      π (cell x s) = P.D h x s := by
  let lift (L : Level) (x : Place L) (g : L.G) := ((L.surjective_res g).choose, L.above x)
  let μ (i : Ici F) := Measure.sum fun x => (P.D i.property x).map (lift _ x)
  have hm i : μ i univ = P.mass := by
    simp only [μ, Measure.sum_apply _ MeasurableSet.univ, Measure.map_apply
      (measurable_of_countable _) MeasurableSet.univ, preimage_univ, P.total]
  obtain ⟨π,hπ⟩ := extension (l := atTop) P.fin hm
  refine ⟨π,fun {L} h x s => hπ (cell x s) ((cl_color _).isClosed.isCompact.prod
    (AbsPlace.isCompact_res _ _)) (cl_cell x s) _ ?_⟩
  filter_upwards [eventually_ge_atTop (⟨L,h⟩ : Ici F)] with i k
  obtain ⟨M,hM⟩ := i
  change L ≤ M at k
  rw [P.consistent h k, tsum_subtype _ (fun y => P.D hM y _),
    Measure.sum_apply _ (cl_cell _ _).isClosed.measurableSet]
  apply tsum_congr
  intro y
  rw [Measure.map_apply (measurable_of_countable _) (cl_cell _ _).isClosed.measurableSet]
  have eq : lift M y ⁻¹' cell x s =
      {g | Level.restr k g ∈ s ∧ Level.below k y = x} := by
    ext g
    simp only [cell, lift, mem_preimage, mem_prod, _root_.Set.mem_ofPred]
    rw [← Level.restr_res k, (M.surjective_res g).choose_spec, ← AbsPlace.below_res _ k,
      Level.res_above]
  rw [eq]
  by_cases e : Level.below k y = x
  · simp [e, preimage]
  · simp [e]

def π := P.extend.choose

lemma π_cell (h : F ≤ L) (x : Place L) (s) : P.π (cell x s) = P.D h x s :=
  P.extend.choose_spec h x s

lemma π_color (h : F ≤ L) (s : Set L.G) :
    P.π {p | L.res p.1 ∈ s} = ∑' x, P.D h x s := by
  rw [show {p : GQ × AbsPlace | L.res p.1 ∈ s} = ⋃ x, cell x s by ext; simp [cell],
    measure_iUnion _ (fun x => (cl_cell _ _).isClosed.measurableSet)]
  · exact tsum_congr fun x => P.π_cell h x s
  · rintro x y ne
    exact disjoint_left.mpr fun _ hx hy => ne (hx.2.symm.trans hy.2)

instance : IsFiniteMeasure P.π := ⟨by
  simpa [P.total, P.fin.lt_top] using (P.π_color le_rfl univ).trans_lt (by
    rw [P.total]; exact P.fin.lt_top)⟩

lemma π_nontrivial : ∀ᵐ p ∂P.π, p.1 ≠ 1 := by
  obtain ⟨L,h,hL⟩ := P.nontrivial
  rw [← P.π_color] at hL
  simp only [Ne, ae_iff, not_not]
  exact measure_mono_null (by rintro ⟨_,_⟩ (rfl : _ = (1 : GQ)); simp) hL

lemma abs_ext {x y : AbsPlace} (h : ∀ L, F ≤ L → x.res L = y.res L) : x = y := by
  refine AbsPlace.ext fun L => ?_
  obtain ⟨M,hM,k⟩ := exists_ge_ge F L
  rw [← AbsPlace.below_res x k, ← AbsPlace.below_res y k, h M hM]

lemma π_fixed : ∀ᵐ p ∂P.π, p.1 • p.2 = p.2 := by
  have h (L) (h : F ≤ L) (x : Place L) :
      ∀ᵐ p ∂P.π, p.2.res L = x → L.res p.1 • x = x := by
    rw [ae_iff]; push Not
    exact measure_mono_null (by exact fun _ hp => ⟨hp.2,hp.1⟩) ((P.π_cell h _ _).trans (P.fixed h x))
  simp only [← ae_all_iff] at h
  filter_upwards [h] with p hp
  exact abs_ext (F := F) fun L k => hp L k _ rfl

end Pair
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Casting
