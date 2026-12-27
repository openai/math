module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Line.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.ArenaCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.QParam
import Mathlib.Analysis.Convex.Contractible

/-! # The line arena -/
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
open Set Filter Topology Metric
namespace Line
open BSD.Common.TruncPath Function.Periodic

abbrev End (U : Set ℂ) := Option ↥(Uᶜ)

variable {U : Set ℂ}

def baseTube : End U → ℂ → ℂ
| none, w => (qParam 1 w)⁻¹
| some p, w => p + qParam 1 w

def zone : End U → ℝ → Set ℂ
| none, h => (closedBall 0 (rad 1 h)⁻¹)ᶜ
| some p, h => ball p (rad 1 h)

private def punct : End U → Set ℂ
| none => ∅
| some p => {(p:ℂ)}

private lemma image_baseTube (i : End U) (h : ℝ) :
    baseTube i '' high h = zone i h \ punct i := by
  cases i with
  | some p =>
    change (((p:ℂ) + ·) ∘ qParam 1) '' _ = _
    rw [image_comp,image_qParam zero_lt_one]
    ext w
    dsimp only [zone,punct]
    rw [mem_image_iff_of_inverse (g:=fun w ↦ w - (p:ℂ)) (by intro z; dsimp; abel)
      (by intro z; dsimp; abel)]
    simp [dist_eq_norm_sub,sub_eq_zero]
  | none =>
    change (Inv.inv ∘ qParam 1) '' _ = _
    rw [image_comp,image_qParam zero_lt_one]
    ext w

    rw [mem_image_iff_of_inverse inv_inv inv_inv]
    by_cases hw : w = 0
    · simp [hw,zone,punct,(inv_pos.mpr rad_pos).le]
    · simp [zone,punct,hw,inv_lt_comm₀ (norm_pos_iff.mpr hw) rad_pos]

private lemma open_zone (i : End U) (h : ℝ) : IsOpen (zone i h) := by
  cases i
  · exact isClosed_closedBall.isOpen_compl
  · exact isOpen_ball

lemma ét_baseTube (i : End U) (w : ℂ) : ÉtAt (baseTube i) w := by
  cases i with
  | some p =>
    have he : ÉtAt ((p:ℂ) + ·) (qParam 1 w) :=
      étAt_complex.mpr ⟨analyticAt_const.add analyticAt_id, by simp⟩
    exact he.comp (ét_qParam one_ne_zero w)
  | none =>
    have hne : qParam 1 w ≠ 0 := qParam_ne_zero _
    have he : ÉtAt (·⁻¹) (qParam 1 w) :=
      étAt_complex.mpr ⟨analyticAt_id.inv hne, by simp [hne]⟩
    exact he.comp (ét_qParam one_ne_zero w)

lemma baseTube_eq (i : End U) (w v : ℂ) :
    baseTube i w = baseTube i v ↔ ∃ n : ℤ, v = w + n := by
  cases i <;> simp [baseTube, qParam_eq one_ne_zero]


private lemma avoid (i : End U) {s : Set ℂ} (hs : IsCompact s) (hp : Disjoint s (punct i)) :
    ∀ᶠ h in atTop, Disjoint s (zone i h) := by
  cases i with
  | some p =>
    have : (p:ℂ) ∈ sᶜ := fun h ↦ disjoint_left.mp hp h rfl
    obtain ⟨r,hr,hr'⟩ := Metric.isOpen_iff.mp hs.isClosed.isOpen_compl _ this
    filter_upwards [(tendsto_rad zero_lt_one).eventually (ge_mem_nhds hr)] with h hh
    exact disjoint_right.mpr fun _ hw ↦ hr' (ball_subset_ball hh hw)
  | none =>
    obtain ⟨r,hr⟩ := hs.isBounded.subset_closedBall 0
    have ht : Tendsto (rad 1) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_rad zero_lt_one,Eventually.of_forall fun _ ↦ rad_pos⟩
    filter_upwards [(tendsto_inv_nhdsGT_zero.comp ht).eventually (eventually_ge_atTop r)] with h hh
    exact disjoint_left.mpr fun _ hw hn ↦ hn (closedBall_subset_closedBall hh (hr hw))


private lemma separate_some (p : ↥(Uᶜ)) (j : End U) (hp : some p ≠ j) :
    ∀ᶠ h in atTop, Disjoint (zone (some p) h) (zone j h) := by
  have ho : IsOpen (punct j)ᶜ := by
    cases j
    · exact isClosed_empty.isOpen_compl
    · exact isClosed_singleton.isOpen_compl
  have hn : (p:ℂ) ∈ (punct j)ᶜ := by
    cases j
    · exact fun h ↦ h
    · exact fun h ↦ hp (congrArg some (Subtype.ext h))
  obtain ⟨r,hr,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hn)
  filter_upwards [(tendsto_rad zero_lt_one).eventually (ge_mem_nhds hr),
    avoid j (isCompact_closedBall (p:ℂ) r) (disjoint_left.mpr fun _ hw ↦ h hw)] with t ht hd
  exact hd.mono_left ((ball_subset_ball ht).trans ball_subset_closedBall)

variable [Fact Uᶜ.Finite]

instance : Finite (End U) := by
  have : Finite ↥(Uᶜ) := (Fact.out (p:=Uᶜ.Finite)).to_subtype
  unfold End
  infer_instance

lemma exists_bottom (U : Set ℂ) [Fact Uᶜ.Finite] :
    ∃ h, 1 ≤ h ∧ Pairwise (fun i j : End U ↦ Disjoint (zone i h) (zone j h)) := by
  have he : ∀ᶠ h in atTop, ∀ i j : End U, i ≠ j → Disjoint (zone i h) (zone j h) := by
    refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ eventually_all.mpr fun hij ↦ ?_
    cases i with
    | some p => exact separate_some p j hij
    | none =>
      cases j with
      | some p => exact (separate_some p none hij.symm).mono fun _ hd ↦ hd.symm
      | none => exact False.elim (hij rfl)

  obtain ⟨h,hh,he⟩ := ((eventually_ge_atTop 1).and he).exists
  exact ⟨h,hh,fun _ _ ↦ he _ _⟩

def bottom (U : Set ℂ) [Fact Uᶜ.Finite] := (exists_bottom U).choose


private lemma zone_disjoint {i j : End U} (h : i ≠ j) :
    Disjoint (zone i (bottom U)) (zone j (bottom U)) :=
  (exists_bottom U).choose_spec.2 h

lemma baseTube_mem (i : End U) : MapsTo (baseTube i) (high (bottom U)) U := by
  intro w hw
  obtain ⟨hm,hp⟩ := (image_baseTube i _).subset (mem_image_of_mem _ hw)
  by_contra hn
  let p : ↥(Uᶜ) := ⟨_,hn⟩
  have hz : (p:ℂ) ∈ zone (some p) (bottom U) := mem_ball_self rad_pos
  have he : i = some p := by
    by_contra h
    exact disjoint_left.mp (zone_disjoint h) hm hz
  exact hp (by change (p:ℂ) ∈ punct i; rw [he]; exact rfl)

lemma simple_high (h : ℝ) : IsSimplyConnected (high h) := by
  have := (convex_high (h:=h)).contractibleSpace nonempty_high
  unfold IsSimplyConnected
  infer_instance

lemma exists_tube (a : U) (i : End U) :
    ∃ f : ℂ → Univ a, ÉtOn f (high (bottom U)) ∧
      EqOn (z ∘ f) (baseTube i) (high (bottom U)) := by
  have hc : Continuous (baseTube i) := continuous_iff_continuousAt.mpr fun w ↦
    (ét_baseTube i w).continuousAt
  obtain ⟨f,hf,h⟩ := exists_lift' a open_high (simple_high _) hc.continuousOn (baseTube_mem i)
  refine ⟨f,fun w hw ↦ ?_,h⟩
  rw [← (ét_z _).comp_étAt_iff (hf.continuousAt (open_high.mem_nhds hw))]
  exact (ét_baseTube i w).congr (h.symm.eventuallyEq_of_mem (open_high.mem_nhds hw))

variable (a : U)

def tube (i : End U) : ℂ → Univ a := (exists_tube a i).choose

lemma ét_tube (i : End U) : ÉtOn (tube a i) (high (bottom U)) :=
  (exists_tube a i).choose_spec.1
lemma z_tube (i : End U) {w} (hw : w ∈ high (bottom U)) :
    z (tube a i w) = baseTube i w :=
  (exists_tube a i).choose_spec.2 hw


lemma exists_delta (i : End U) : ∃ g : Loop a,
    ∀ w ∈ high (bottom U), g • tube a i w = tube a i (w+1) := by
  have hc := (ét_tube a i).holOn.continuousOn
  have hm : MapsTo (· + 1) (high (bottom U)) (high (bottom U)) := fun _ hw ↦ by simpa using hw
  exact (smul_lift connected_high hc (hc.comp (by fun_prop) hm)
    (by intro w hw
        dsimp
        rw [z_tube a i hw, z_tube a i (hm hw), baseTube_eq]
        exact ⟨1,by simp⟩)).exists

def delta (i : End U) : Loop a := (exists_delta a i).choose

lemma delta_tube (i : End U) {w} (hw : w ∈ high (bottom U)) :
    delta a i • tube a i w = tube a i (w+1) :=
  (exists_delta a i).choose_spec _ hw

lemma zpow_delta_tube (i : End U) {w} (hw : w ∈ high (bottom U)) (n : ℤ) :
    delta a i ^ n • tube a i w = tube a i (w+n) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [add_comm (n:ℤ), zpow_add, zpow_one, mul_smul, ih, delta_tube a i (by simpa using hw)]
    congr 1
    push_cast
    ring
  | pred n ih =>
    apply (MulAction.injective (delta a i))
    simp only
    rw [← mul_smul, ← zpow_one_add, add_comm (1:ℤ), sub_add_cancel, ih,
      delta_tube a i (by simpa using hw)]

    congr 1
    push_cast
    ring

lemma tube_eq (i j : End U) {w v} (hw : w ∈ high (bottom U)) (hv : v ∈ high (bottom U))
    (g : Loop a) :
    g • tube a i w = tube a j v ↔ i = j ∧ ∃ n : ℤ, v = w+n ∧ g = delta a i ^ n := by
  constructor
  · intro h
    have he := congrArg z h
    rw [z_smul,z_tube a i hw,z_tube a j hv] at he
    have hij : i = j := by
      by_contra hn
      have hi := (image_baseTube i _).subset (mem_image_of_mem _ hw)
      have hj := (image_baseTube j _).subset (mem_image_of_mem _ hv)
      rw [he] at hi
      exact disjoint_left.mp (zone_disjoint hn) hi.1 hj.1
    subst j
    obtain ⟨n,rfl⟩ := (baseTube_eq ..).mp he
    exact ⟨rfl,n,rfl, IsCancelSMul.right_cancel' _ _ _ (h.trans (zpow_delta_tube a i hw n).symm)⟩
  · rintro ⟨rfl,n,rfl,rfl⟩
    exact zpow_delta_tube a i hw n


omit [Fact Uᶜ.Finite] in
private lemma punct_disjoint (i : End U) : Disjoint U (punct i) := by
  cases i with
  | none => exact disjoint_empty _
  | some p =>
    refine disjoint_left.mpr ?_
    rintro w hw (he : w = p)
    subst w
    exact p.prop hw

lemma core {h : ℝ} (hh : bottom U < h) :
    ∃ s : Set (Univ a), IsCompact s ∧ ∀ x : Univ a, ∃ g : Loop a,
      g • x ∈ s ∨ ∃ i w, h < Complex.im w ∧ g • x = tube a i w := by
  let B := (⋃ i : End U, zone i h)ᶜ
  have hc : IsCompact B := by
    refine (isCompact_closedBall 0 (rad 1 h)⁻¹).of_isClosed_subset
      (isOpen_iUnion (fun i ↦ open_zone i h)).isClosed_compl ?_
    intro w hw
    by_contra hn
    exact hw (mem_iUnion.mpr ⟨none,hn⟩)
  have hu : B ⊆ U := by
    intro w hw
    by_contra hn
    exact hw (mem_iUnion.mpr ⟨some ⟨w,hn⟩,mem_ball_self rad_pos⟩)
  obtain ⟨s,hs,hB⟩ := compact_lift hc hu a
  refine ⟨s,hs,?_⟩
  intro x
  by_cases hx : z x ∈ B
  · obtain ⟨y,hy,he⟩ := hB hx
    obtain ⟨g,rfl⟩ := z_eq.mp he.symm
    exact ⟨g,.inl hy⟩

  · obtain ⟨i,hi⟩ := mem_iUnion.mp (not_not.mp hx)
    obtain ⟨w,hw,he⟩ := (image_baseTube i h).symm.subset
      ⟨hi,disjoint_left.mp (punct_disjoint i) (z_mem x)⟩
    obtain ⟨g,hg⟩ := z_eq.mp ((z_tube a i (high_subset hh.le hw)).trans he).symm
    exact ⟨g,.inr ⟨i,w,hw,hg⟩⟩

lemma escape (s : Set (Univ a)) (hs : IsCompact s) :
    ∃ h > bottom U, ∀ i w, h < Complex.im w → ∀ g : Loop a, g • tube a i w ∉ s := by
  have hd (i : End U) : Disjoint (z '' s) (punct i) := (punct_disjoint i).mono_left
    (image_subset_iff.mpr fun _ _ ↦ z_mem _)
  obtain ⟨h,hh,h'⟩ := ((eventually_gt_atTop (bottom U)).and
    (eventually_all.mpr (fun i ↦ avoid i (hs.image continuous_z) (hd i)))).exists
  refine ⟨h,hh,fun i w hw g hg ↦ disjoint_left.mp (h' i) (mem_image_of_mem _ hg) ?_⟩
  rw [z_smul, z_tube a i (high_subset hh.le hw)]
  exact ((image_baseTube i h).subset (mem_image_of_mem _ hw)).1


/-- The cofinite line arena.
Cusp index `End U = Option ↥(Uᶜ)`, none at infinity, widths 1.
`(arena a).tube` is `Line.tube a` (definitionally),
projecting to `baseTube` by `z_tube`. -/
def arena : Arena (Univ a) (Loop a) where
  hol g x := (ét_smul g x).holAt
  free x g h := IsCancelSMul.right_cancel' _ _ _ (h.trans (one_smul _ x).symm)
  proper := proper
  Cusp := End U
  width _ := 1
  width_pos _ := zero_lt_one
  bottom := bottom U
  one_le_bottom := (exists_bottom U).choose_spec.1
  tube := tube a
  ét_tube := ét_tube a
  delta := delta a
  tube_eq hz hw i j g := by simpa using tube_eq a i j hz hw g
  core := core a
  escape := escape a

lemma tube_lift (i : End U) {h : ℝ} {f : ℂ → Univ a}
    (hf : ContinuousOn f (high h)) (he : EqOn (z ∘ f) (baseTube i) (high h)) :
    ∃! g : Loop a, ∀ w ∈ high (max h (bottom U)), g • tube a i w = f w :=
  smul_lift connected_high
    ((ét_tube a i).holOn.continuousOn.mono (high_subset (le_max_right _ _)))
    (hf.mono (high_subset (le_max_left _ _)))
    (fun _ hw ↦ (z_tube a i (high_subset (le_max_right _ _) hw)).trans
      (he (high_subset (le_max_left _ _) hw)).symm)

end Line
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
