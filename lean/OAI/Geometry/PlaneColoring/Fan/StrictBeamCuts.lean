module

public import OAI.Geometry.PlaneColoring.Cover.BeamSigns

public import OAI.Geometry.PlaneColoring.Fan.RailClusters

/-! # Cells as strict cuts of a beam filter -/

@[expose] public section
noncomputable section
namespace OAI.Geometry.PlaneColoring.Fan
open Set Filter _root_.Topology
open scoped InnerProductSpace

private theorem nestedFibers {p : ℝ → ℝ → Prop}
    (hrow : ∀ r, IsPreconnected {s | p r s})
    (hcol : ∀ s, IsPreconnected {r | p r s})
    (cross : ∀ {r s t u}, p r s → p t u → p r u ∨ p t s) :
    IsPreconnected {z : ℝ × ℝ | p z.1 z.2} := by
  let K := {z : ℝ × ℝ | p z.1 z.2}
  have aux {r s t u} (h : p r s) (i : p t u) (j : p r u) :
      ∃ A ⊆ K, (r,s) ∈ A ∧ (t,u) ∈ A ∧ IsPreconnected A := by
    let R := ({r} : Set ℝ) ×ˢ {s | p r s}
    let C := {t | p t u} ×ˢ ({u} : Set ℝ)
    refine ⟨R ∪ C, union_subset ?_ ?_, .inl ⟨rfl,h⟩, .inr ⟨i,rfl⟩, ?_⟩
    · rintro ⟨_,_⟩ ⟨e,w⟩; obtain rfl := mem_singleton_iff.mp e; exact w
    · rintro ⟨_,_⟩ ⟨w,e⟩; obtain rfl := mem_singleton_iff.mp e; exact w
    · exact .union (r,u) ⟨rfl,j⟩ ⟨j,rfl⟩ (isPreconnected_singleton.prod (hrow r))
        ((hcol u).prod isPreconnected_singleton)
  apply isPreconnected_of_forall_pair
  rintro ⟨r,s⟩ h ⟨t,u⟩ i
  rcases cross h i with j|j
  · exact aux h i j
  obtain ⟨A,a,b,c,d⟩ := aux i h j
  exact ⟨A,a,c,b,d⟩

/-- Near (false) or far (true). -/
def Sign (u : Bool) (x y : ℂ) : Prop :=
  if u then 1 < dist x y else dist x y < 1

lemma Sign.symm {u x y} (h : Sign u x y) : Sign u y x := by
  rw [Sign,dist_comm]; exact h

lemma Sign.not_opposite {u x y} (h : Sign u x y) : ¬ Sign (!u) x y := by
  cases u <;> exact lt_asymm h

lemma sign_isOpen (u : Bool) (y : ℂ) : IsOpen {x | Sign u x y} := by
  cases u <;> simp only [Sign, Bool.false_eq_true, ↓reduceIte] <;>
    apply isOpen_lt <;> fun_prop

namespace Cut

variable {x y z : ℂ} {θ ε r s : ℝ} {t u : Bool}

/-- Cut center on unit normal, addressed by arrival sense. -/
def center (x : ℂ) (θ : ℝ) (t : Bool) : ℂ :=
  x + (if t then -ray θ else ray θ)

lemma dist_center (x θ t) : dist x (center x θ t) = 1 := by
  rw [dist_comm, dist_eq_norm, center, add_sub_cancel_left]
  split <;> simp

def side (x : ℂ) (θ : ℝ) (t u : Bool) : Set ℂ :=
  {y | Sign u y (center x θ t)}

lemma side_open (x θ t u) : IsOpen (side x θ t u) :=
  sign_isOpen _ _

private def q (θ : ℝ) (t : Bool) (s : ℝ) :=
  2 * ⟪ray s, (if t then -ray θ else ray θ)⟫_ℝ

private lemma polar (hr : 0 < r) :
    x + r • ray s ∈ side x θ t u ↔ (if u then q θ t s < r else r < q θ t s) := by
  let v := (if t then -ray θ else ray θ)
  have hv : ‖v‖ = 1 := by unfold v; split <;> simp
  have eq : dist (x + r • ray s) (x + v) ^ 2 = r * (r - q θ t s) + 1 := by
    rw [dist_add_left, dist_eq_norm, norm_sub_sq_real, hv, norm_smul,
      Real.norm_of_nonneg hr.le, norm_ray, real_inner_smul_left]
    unfold q v
    ring
  change Sign u _ (x + v) ↔ _
  unfold Sign
  split
  · rw [← sq_lt_sq₀ zero_le_one dist_nonneg, eq, one_pow, lt_add_iff_pos_left,
      mul_pos_iff_of_pos_left hr, sub_pos]
  · rw [← sq_lt_sq₀ dist_nonneg zero_le_one, eq, one_pow, add_lt_iff_neg_right,
      ← mul_zero r, mul_lt_mul_iff_right₀ hr, sub_neg]

private def I (θ ε : ℝ) := Ioo (θ + 3/2 - ε) (θ + 3/2 + ε)

private lemma anti (h : ε ≤ 1) :
    AntitoneOn (fun s => ⟪ray s, ray θ⟫_ℝ) (I θ ε) := by
  rintro a ⟨la,ra⟩ b ⟨lb,rb⟩ hab
  dsimp only
  rw [← not_lt, inner_ray_lt_iff, not_lt, abs_of_nonneg, abs_of_nonneg]
  · linarith
  · linarith
  · linarith
  · exact abs_le.mpr ⟨by linarith,by linarith⟩
  · exact abs_le.mpr ⟨by linarith,by linarith⟩

private lemma row_bound (h : ε ≤ 1) {a b} (ha : a ∈ I θ ε) (hb : b ∈ I θ ε)
    (hs : s ∈ I θ ε) (hab : s ∈ Icc a b)
    (la : if u then q θ t a < r else r < q θ t a)
    (lb : if u then q θ t b < r else r < q θ t b) :
    (if u then q θ t s < r else r < q θ t s) := by
  have f := anti h ha hs hab.1
  have g := anti h hs hb hab.2
  cases u <;> cases t <;> simp only [q, Bool.false_eq_true, ↓reduceIte, inner_neg_right] at la lb ⊢ <;>
    linarith only [la,lb,f,g]

/-- Simultaneous same-sign cuts. -/
def region (x : ℂ) (θ : ℝ) (w : Set Bool) (u : Bool) : Set ℂ :=
  ⋂ t ∈ w, side x θ t u

private lemma preconnected_sector_region (x θ w u) (h : ε ≤ 1) :
    IsPreconnected (sector x (θ+3/2) ε ∩ region x θ w u) := by
  let P := fun r s => ∀ t ∈ w, if u then q θ t s < r else r < q θ t s
  let B := fun r s => r ∈ Ioo 0 ε ∧ s ∈ I θ ε ∧ P r s
  let f := fun z : ℝ × ℝ => x + z.1 • ray z.2
  have eq : sector x (θ+3/2) ε ∩ region x θ w u = f '' {z | B z.1 z.2} := by
    ext y
    simp only [region,mem_inter_iff,mem_iInter]
    constructor
    · rintro ⟨⟨r,hr,s,hs,rfl⟩,hb⟩
      exact ⟨(r,s),⟨hr,hs,fun t ht => (polar hr.1).mp (hb t ht)⟩,rfl⟩
    · rintro ⟨⟨r,s⟩,⟨hr,hs,hb⟩,rfl⟩
      exact ⟨⟨r,hr,s,hs,rfl⟩,fun t ht => (polar hr.1).mpr (hb t ht)⟩
  rw [eq]
  suffices hc : IsPreconnected {z : ℝ × ℝ | B z.1 z.2} from hc.image _ (by unfold f; fun_prop)
  have mono {r r' s} (hr : P r s) (hle : if u then r ≤ r' else r' ≤ r) : P r' s := by
    intro t ht; specialize hr t ht
    cases u
    · exact lt_of_le_of_lt hle hr
    · exact lt_of_lt_of_le hr hle
  apply nestedFibers
  · intro r
    apply OrdConnected.isPreconnected
    constructor
    rintro a ⟨hr,ha,pa⟩ b ⟨-,hb,pb⟩ s hs
    have hi : s ∈ I θ ε := ordConnected_Ioo.out ha hb hs
    exact ⟨hr,hi,fun t ht => row_bound h ha hb hi hs (pa t ht) (pb t ht)⟩
  · intro s
    apply OrdConnected.isPreconnected
    constructor
    rintro a ⟨ha,hs,pa⟩ b ⟨hb,-,pb⟩ r hr
    refine ⟨ordConnected_Ioo.out ha hb hr, hs, ?_⟩
    cases u
    · exact mono pb hr.2
    · exact mono pa hr.1
  · rintro r s r' s' ⟨a,b,c⟩ ⟨a',b',c'⟩
    have : (if u then r ≤ r' else r' ≤ r) ∨ (if u then r' ≤ r else r ≤ r') := by
      cases u <;> exact le_total ..
    exact this.elim (fun h => .inr ⟨a',b,mono c h⟩) (fun h => .inl ⟨a,b',mono c' h⟩)

lemma region_open (x θ w u) : IsOpen (region x θ w u) :=
  isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ => side_open _ _ _ _

def half (x : ℂ) (θ : ℝ) (t u : Bool) : Filter ℂ :=
  beam x (θ+3/2) ⊓ 𝓟 (side x θ t u)

def thin (x : ℂ) (θ : ℝ) : Filter ℂ :=
  beam x (θ+3/2) ⊓ 𝓟 (region x θ univ true)

lemma half_le (x θ t u) : half x θ t u ≤ beam x (θ+3/2) := inf_le_left

lemma side_half (x θ t u) : side x θ t u ∈ half x θ t u :=
  mem_inf_of_right (mem_principal_self _)

lemma thin_eq (x θ t) :
    thin x θ = half x θ (!t) true ⊓ 𝓟 (side x θ t true) := by
  rw [thin,half,inf_assoc,inf_principal]
  have : region x θ univ true = side x θ (!t) true ∩ side x θ t true := by
    ext
    cases t <;> simp [region,Bool.forall_bool, and_comm]
  rw [this]

lemma thin_le_half (x θ t) : thin x θ ≤ half x θ t true := by
  rw [thin_eq x θ (!t),Bool.not_not]
  exact inf_le_left

lemma thin_le (x θ) : thin x θ ≤ beam x (θ+3/2) := inf_le_left

lemma side_thin (x θ t) : side x θ t true ∈ thin x θ :=
  thin_le_half x θ t (side_half ..)

end Cut

def Nice (l : Filter ℂ) :=
  ∀ s ∈ l, ∃ U ∈ l, U ⊆ s ∧ IsOpen U ∧ IsPreconnected U

lemma nice_beam (x θ) : Nice (beam x θ) := by
  intro s h
  obtain ⟨_,hr,hs⟩ := (beam_basis x θ).mem_iff.mp h
  exact ⟨_,sector_mem_beam x θ hr,hs,isOpen_sector _ _ _,isPreconnected_sector _ _ _⟩

/-- Every filter set contains a whole sector. -/
def Broad (x : ℂ) (l : Filter ℂ) :=
  ∀ s ∈ l, ∃ θ, s ∈ beam x θ

lemma Broad.neBot {x l} (h : Broad x l) : l.NeBot := by
  constructor
  intro e
  obtain ⟨_,he⟩ := h ∅ (by simp [e])
  exact empty_notMem _ he

namespace Cut

variable {x : ℂ} {θ : ℝ} {t u : Bool}

private lemma nice_region (x θ w u) :
    Nice (beam x (θ+3/2) ⊓ 𝓟 (region x θ w u)) := by
  have b : (beam x (θ+3/2)).HasBasis (fun ε => 0 < ε ∧ ε ≤ 1) (sector x (θ+3/2)) := by
    apply (beam_basis _ _).restrict
    intro r hr
    refine ⟨min r 1,lt_min hr zero_lt_one,min_le_right ..,?_⟩
    rintro _ ⟨s,⟨lo,hi⟩,a,⟨lo',hi'⟩,rfl⟩
    have le := min_le_left r 1
    exact ⟨s,⟨lo, hi.trans_le le⟩, a,⟨by linarith, by linarith⟩, rfl⟩
  have b' := b.inf_principal (region x θ w u)
  intro s h
  obtain ⟨r,hr,hs⟩ := b'.mem_iff.mp h
  exact ⟨_, b'.mem_of_mem hr, hs, (isOpen_sector _ _ _).inter (region_open _ _ _ _),
    preconnected_sector_region _ _ _ _ hr.2⟩

lemma nice_half (x θ t u) : Nice (half x θ t u) := by
  simpa [region, half] using nice_region x θ {t} u

lemma nice_thin (x θ) : Nice (thin x θ) := nice_region _ _ _ _

lemma shift_inner {ε : ℝ} (θ : ℝ) (v : Bool) (h : ε ∈ Ioo 0 1) :
    if v then ⟪ray (shift θ v ε + 3/2), ray θ⟫_ℝ < 0
    else 0 < ⟪ray (shift θ v ε + 3/2), ray θ⟫_ℝ := by
  obtain ⟨lo,hi⟩ := h
  unfold shift
  split
  · rw [inner_ray_neg, abs_of_pos]
    · linarith
    · linarith
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · rw [inner_ray_pos, abs_of_pos]
    · linarith
    · linarith
    exact abs_le.mpr ⟨by linarith,by linarith⟩

private lemma side_shift (x θ t v) {ε : ℝ} (h : ε ∈ Ioo 0 1) :
    side x θ t (v ^^ t) ∈ beam x (shift θ v ε + 3/2) := by
  have hi := shift_inner θ v h
  cases t <;> cases v
  · apply Cover.dist_closer (dist_center x θ false)
    rwa [center,add_sub_cancel_left]
  · apply Cover.dist_farther (dist_center x θ false)
    rwa [center,add_sub_cancel_left]
  · apply Cover.dist_farther (dist_center x θ true)
    simpa only [center,Bool.false_eq_true, ↓reduceIte, add_sub_cancel_left, inner_neg_right, neg_pos, neg_neg_iff_pos] using hi
  · apply Cover.dist_closer (dist_center x θ true)
    simpa only [center,Bool.false_eq_true, ↓reduceIte, add_sub_cancel_left, inner_neg_right, neg_pos, neg_neg_iff_pos] using hi

lemma half_shift {s : Set ℂ} {v : Bool} (hs : s ∈ half x θ t (v ^^ t)) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), s ∈ beam x (shift θ v ε + 3/2) := by
  have h := Cover.eventually_beam_change
    (eventually_inf_principal.mp (eventually_mem_set.mpr hs))
  filter_upwards [((shift_tendsto θ v).add_const (3/2)).eventually h,
    Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with ε he hε
  exact (he.and (eventually_mem_set.mpr (side_shift x θ t v hε))).mono fun _ hj => hj.1 hj.2

lemma broad_half (x θ t u) : Broad x (half x θ t u) := by
  intro s hs
  have e : ((u ^^ t) ^^ t) = u := by cases u <;> cases t <;> rfl
  rw [← e] at hs
  obtain ⟨_,h⟩ := (half_shift hs).exists
  exact ⟨_,h⟩

instance (x θ t u) : (half x θ t u).NeBot := (broad_half x θ t u).neBot

instance (x θ) : (thin x θ).NeBot := by
  constructor
  intro e
  have he : (∅ : Set ℂ) ∈ thin x θ := by simp [e]
  obtain ⟨δ,hδ,hsub⟩ := ((beam_basis _ _).inf_principal _).mem_iff.mp he
  obtain ⟨r,hr,rδ⟩ := exists_between hδ
  apply @hsub (x + r • ray (θ + 3/2))
  refine ⟨⟨r,⟨hr,rδ⟩,_, ⟨sub_lt_self _ hδ,lt_add_of_pos_right _ hδ⟩,rfl⟩, ?_⟩
  simp only [region,mem_iInter]
  intro t _
  apply (polar hr).mpr
  cases t <;> simpa only [q,Bool.false_eq_true,↓reduceIte,inner_neg_right,inner_ray_quarter,
    neg_zero,mul_zero] using hr

lemma side_of_le {y : ℂ} (ne : y ≠ x) (h : dist y (center x θ t) ≤ 1) :
    y ∈ side x θ (!t) true := by
  let v : ℂ := if t then -ray θ else ray θ
  have hv : ‖v‖ = 1 := by unfold v; split <;> simp
  have hc : center x θ (!t) = x + -v := by cases t <;> simp [center,v]
  change 1 < dist y _
  change dist y (x + v) ≤ 1 at h
  rw [← sq_lt_sq₀ zero_le_one dist_nonneg, hc, dist_eq_norm, ← sub_sub, sub_neg_eq_add]
  rw [← sq_le_sq₀ dist_nonneg zero_le_one, dist_eq_norm, ← sub_sub] at h
  have e := parallelogram_law_with_norm ℝ (y-x) v
  rw [hv] at e
  linarith [sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ne))]

lemma half_near_le (x θ t) : half x θ t false ≤ half x θ (!t) true := by
  refine le_inf (half_le ..) (le_principal_iff.mpr ?_)
  have he : ∀ᶠ y in half x θ t false, y ≠ x :=
    half_le x θ t false (beam_le_nhdsNE _ _ self_mem_nhdsWithin)
  exact (he.and (eventually_mem_set.mpr (side_half x θ t false))).mono
    fun _ h => side_of_le h.1 (le_of_lt h.2)

end Cut
end OAI.Geometry.PlaneColoring.Fan
