module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relay.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relay.Recipe
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Powerset


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relay
open CategoryTheory Preadditive Limits
open SharedCat

/-- Parameters of a switch filtration. -/
structure Gauge where
  s : Scale
  /-- Maximum cardinality, used when removing. -/
  m : ℕ
  /-- Optional prefix. -/
  k : ℕ
  /-- If true, may mark any vertex but only count gaps beyond horizon. -/
  high : Prop

namespace Gauge

variable (G : Gauge) {I J : Face} {t : Times}

def low (s : Scale) (m k : ℕ) : Gauge := ⟨s,m,k,False⟩
def far (s : Scale) (m k : ℕ) : Gauge := ⟨s,m,k,True⟩

/-- Countable gap. -/
def ok (g : ℕ) (d : ℝ) : Prop :=
  g * G.s.lo ≤ d ∧ (G.high → G.s.horizon < d)

/-- Level at least `l`. -/
def band (l : ℕ) (I : Face) : Set Times :=
  {t | ∃ j ∈ I, (G.k ≤ j ∨ G.high) ∧ ∃ g : ℕ, ∃ A : Face,
    A ⊆ I ∧ A.Nonempty ∧ l ≤ g * (G.m+1) + A.card ∧ ∀ i ∈ A, G.ok g (t j - t i)}

variable {G} {g l i j r : ℕ}

lemma ok_mono {d e} (h : G.ok g d) (hle : d ≤ e) : G.ok g e :=
  ⟨h.1.trans hle, fun high => (h.2 high).trans_le hle⟩

lemma ok_step {d e} (h : G.ok g d) (hle : d + G.s.lo ≤ e) : G.ok (g+1) e :=
  ⟨by push_cast; linarith only [hle, h.1],
    fun high => (h.2 high).trans_le ((le_add_of_nonneg_right G.s.pos.le).trans hle)⟩

lemma sector_ok (hj : j ∈ I) (hi : i ∈ I) : IsSector I {t | G.ok g (t j - t i)} := by
  by_cases h : G.high
  · simp only [ok, h, true_implies]
    exact (IsSector.ge hj hi _).inter (IsSector.gt hj hi _)
  · simp only [ok, h, false_implies, and_true]
    exact IsSector.ge hj hi _

lemma sector_band (G : Gauge) (l : ℕ) (I : Face) : IsSector I (G.band l I) := by
  classical
  let M := I.filter fun j => G.k ≤ j ∨ G.high
  let P (g : ℕ) := I.powerset.filter fun A => A.Nonempty ∧ l ≤ g * (G.m+1) + A.card
  have eq : G.band l I = ⋃ j ∈ M, ⋃ g ∈ Finset.range (l+1),
      ⋃ A ∈ P g, ⋂ i ∈ A, {t | G.ok g (t j - t i)} := by
    ext t
    simp only [M, P, Set.mem_iUnion, Set.mem_iInter, Finset.mem_range,
      Finset.mem_filter, Finset.mem_powerset, _root_.Set.mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨j,hj,m,g,A,sub,ne,hsc,h⟩
      by_cases hg : g ≤ l
      · exact ⟨j,⟨hj,m⟩,g,by omega,A,⟨sub,ne,hsc⟩,h⟩
      have le := Nat.le_mul_of_pos_right l (Nat.succ_pos G.m)
      refine ⟨j,⟨hj,m⟩,l,by omega,A,⟨sub,ne,le.trans (Nat.le_add_right ..)⟩,fun i hi => ⟨le_trans ?_ (h i hi).1,
        (h i hi).2⟩⟩
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show l ≤ g by omega)) G.s.pos.le
    · rintro ⟨j,⟨hj,m⟩,g,_,A,⟨sub,ne,hsc⟩,h⟩
      exact ⟨j,hj,m,g,A,sub,ne,hsc,h⟩
  rw [eq]
  refine .biUnion fun j hj => .biUnion fun _ _ => .biUnion fun _ hA =>
    .biInter fun i hi => sector_ok (Finset.mem_filter.mp hj).1 ?_
  exact Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1 hi

lemma band_mono (subIJ : I ⊆ J) : G.band l I ⊆ G.band l J := by
  rintro t ⟨j,hj,m,g,A,sub,h⟩
  exact ⟨j,subIJ hj,m,g,A,sub.trans subIJ,h⟩

lemma band_switch (e : Adds i I J) (hr : t ∈ chamber J i) (hb : t ∈ G.band l I) :
    t ∈ G.band (l+1) J := by
  obtain ⟨j,hj,m,g,A,sub,⟨x,hx⟩,hsc,h⟩ := hb
  have ni : i ∉ A := fun hi => e.notMem (sub hi)
  refine ⟨j,e.subset hj,m,g,insert i A,Finset.insert_subset e.mem (sub.trans e.subset),
    ⟨_,Finset.mem_insert_self ..⟩,by rw [Finset.card_insert_of_notMem ni]; omega,?_⟩
  intro y hy
  rcases Finset.mem_insert.mp hy with rfl|hy
  · exact ok_mono (h x hx) (sub_le_sub_left (hr.2 _ (e.subset (sub hx))).le _)
  · exact h y hy

lemma band_rm (e : Adds i I J) (hcard : J.card ≤ G.m) (hi : i < G.k)
    (hr : r ∈ I) (hroot : t ∈ chamber J r)
    (hw : t i - t r ∈ Set.Icc G.s.lo G.s.hi) (hb : t ∈ G.band l J) :
    t ∈ G.band l I := by
  obtain ⟨j,hj,m,g,A,sub,⟨x,hx⟩,hsc,h⟩ := hb
  have ne : j ≠ i := by
    intro eq; subst j
    have high := m.resolve_left hi.not_ge
    exact ((h x hx).2 high).not_ge ((sub_le_sub_left (hroot.2 _ (sub hx)).le _).trans
      (hw.2.trans G.s.hi_le))
  refine ⟨j,e.pred_mem_iff.mpr ⟨ne,hj⟩,m,?_⟩
  by_cases hiA : i ∈ A
  · have le := (Finset.card_le_card sub).trans hcard
    refine ⟨g+1,{r},Finset.singleton_subset_iff.mpr hr,by simp,
      by rw [Nat.add_mul, one_mul]; omega,?_⟩
    intro y hy
    rw [Finset.mem_singleton.mp hy]
    exact ok_step (h i hiA) (by linarith only [hw.1])
  · exact ⟨g,A,e.subset_pred sub hiA,⟨x,hx⟩,hsc,h⟩

lemma band_disjoint {H : ℝ} (hcard : I.card ≤ G.m)
    (hl : (⌊H / G.s.lo⌋₊ + 1) * (G.m + 1) ≤ l) :
    Disjoint (G.band l I) (spanCut I H) := by
  apply Set.disjoint_left.mpr
  rintro t ⟨j,hj,m,g,A,sub,⟨x,hx⟩,hsc,h⟩ hspan
  have lt : g ≤ ⌊H / G.s.lo⌋₊ := Nat.le_floor <| (le_div_iff₀ G.s.pos).mpr
    ((h x hx).1.trans (hspan j hj x (sub hx)))
  have := Nat.mul_le_mul_right (G.m+1) lt
  have := (Finset.card_le_card sub).trans hcard
  rw [Nat.add_mul, one_mul] at hl
  omega

lemma band_empty (h : ¬ G.high) (hsub : I ⊆ Finset.range G.k) :
    G.band l I = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro t ⟨j,hj,m,_⟩
  exact (Finset.mem_range.mp (hsub hj)).not_ge (m.resolve_right h)

lemma band_univ (h : ¬ G.high) (hsub : ¬ I ⊆ Finset.range G.k) :
    G.band 0 I = Set.univ := by
  obtain ⟨j,hj,hj'⟩ := Finset.not_subset.mp hsub
  rw [Finset.mem_range, not_lt] at hj'
  apply Set.eq_univ_of_forall
  intro t
  refine ⟨j,hj,.inl hj',0,{j},Finset.singleton_subset_iff.mpr hj,by simp,by omega,?_⟩
  simp [ok,h]

lemma band_disjoint_high (h : G.high) :
    Disjoint (G.band l I) (spanCut I G.s.horizon) := by
  apply Set.disjoint_left.mpr
  rintro t ⟨j,hj,_,_,_,sub,⟨x,hx⟩,_,hb⟩ hspan
  exact ((hb x hx).2 h).not_ge (hspan j hj x (sub hx))

lemma band_high (h : G.high) :
    G.band 0 I = (spanCut I G.s.horizon)ᶜ := by
  apply Set.Subset.antisymm (Set.subset_compl_iff_disjoint_right.mpr (band_disjoint_high h))
  intro t hspan
  change ¬ ∀ j ∈ I, ∀ i ∈ I, t j - t i ≤ G.s.horizon at hspan
  push Not at hspan
  obtain ⟨j,hj,i,hi,hlt⟩ := hspan
  refine ⟨j,hj,.inr h,0,{i},Finset.singleton_subset_iff.mpr hi,by simp,by omega,?_⟩
  simp [ok,hlt]
  exact sub_nonneg.mp (G.s.horizon_pos.trans hlt).le

end Gauge

namespace Packet

variable {C : Type*} [Category* C] [Preadditive C] (R : Packet C)

variable {T : C} {I J : Face} {G : Gauge} {l i : ℕ}

/-- A generalized element supported in a sector. -/
def Inside (s : Set Times) (x : T ⟶ R.X I) : Prop :=
  x ≫ R.cut I s = x

namespace Inside
variable {R} {s t : Set Times} {x y : T ⟶ R.X I}

lemma comp (h : R.Inside s x) : x ≫ R.cut I s = x := h

lemma zero : R.Inside s (0 : T ⟶ R.X I) := zero_comp

lemma add (h : R.Inside s x) (h' : R.Inside s y) : R.Inside s (x+y) := by
  rw [Inside, add_comp, h.comp, h'.comp]

lemma neg (h : R.Inside s x) : R.Inside s (-x) := by
  rw [Inside, neg_comp, h.comp]

lemma sub (h : R.Inside s x) (h' : R.Inside s y) : R.Inside s (x-y) := by
  rw [Inside, sub_comp, h.comp, h'.comp]

lemma smul (h : R.Inside s x) (n : ℤ) : R.Inside s (n • x) := by
  rw [Inside, zsmul_comp, h.comp]

lemma sum {α : Type*} {a : Finset α} {x : α → (T ⟶ R.X I)}
    (h : ∀ i ∈ a, R.Inside s (x i)) :
    R.Inside s (∑ i ∈ a, x i) := by
  rw [Inside, sum_comp]
  exact Finset.sum_congr rfl h

lemma mono (h : R.Inside s x) (hs : IsSector I s) (ht : IsSector I t) (le : s ⊆ t) :
    R.Inside t x := by
  have e : R.cut I s ≫ R.cut I t = R.cut I s := (R.proj I).comp_of_subset hs ht le
  rw [← h.comp, Inside, Category.assoc, e]

lemma cut (x : T ⟶ R.X I) (hs : IsSector I s) : R.Inside s (x ≫ R.cut I s) := by
  have e : R.cut I s ≫ R.cut I s = R.cut I s := (R.proj I).idem hs
  rw [Inside, Category.assoc, e]

lemma narrow (h : R.Inside s x) (hs : IsSector I s) (ht : IsSector I t) :
    R.Inside (s ∩ t) (x ≫ R.cut I t) := by
  have e : R.cut I s ≫ R.cut I t = R.cut I (s ∩ t) := ((R.proj I).inter hs ht).symm
  rw [← h.comp, Category.assoc, e]
  exact cut x (hs.inter ht)

lemma empty (h : R.Inside ∅ x) : x = 0 := by
  have e : R.cut I ∅ = 0 := (R.proj I).empty
  rw [← h.comp, e, comp_zero]

lemma disjoint (h : R.Inside s x) (hs : IsSector I s) (ht : IsSector I t) (d : Disjoint s t) :
    x ≫ R.cut I t = 0 :=
  empty ((Set.disjoint_iff_inter_eq_empty.mp d) ▸ h.narrow hs ht)

lemma push_ins (h : R.Inside s x) (hs : IsSector I s) (e : Adds i I J) :
    R.Inside s (x ≫ R.ins e) := by
  rw [Inside, Category.assoc, ← R.cut_ins e hs, ← Category.assoc, h.comp]

lemma push_rm {x : T ⟶ R.X J} (h : R.Inside s x) (hs : IsSector I s) (e : Adds i I J) :
    R.Inside s (x ≫ R.rm e) := by
  rw [Inside, Category.assoc, ← R.cut_rm e hs, ← Category.assoc, h.comp]

end Inside

abbrev Deep (G : Gauge) (l : ℕ) (x : T ⟶ R.X I) := R.Inside (G.band l I) x

namespace Deep

variable {R} {x : T ⟶ R.X I}

lemma unit (h : R.Deep G l x) : x ≫ R.unit I = x :=
  h.mono (G.sector_band ..) .univ (Set.subset_univ _)

lemma leaf (h : R.Deep G l x) (e : Adds i I J) : R.Deep G l (x ≫ R.leaf e) := by
  have h' : R.Inside (G.band l I) (x ≫ R.leaf e) := by
    rw [Inside, Category.assoc, ← R.cut_leaf e (G.sector_band ..), ← Category.assoc, h.comp]
  exact h'.mono ((G.sector_band ..).mono e.subset) (G.sector_band ..) (G.band_mono e.subset)

lemma swap (h : R.Deep G l x) (e : Adds i I J) : R.Deep G (l+1) (x ≫ R.swap e) := by
  rw [Ops.swap, ← Category.assoc]
  have hs := (G.sector_band l I).mono e.subset
  exact ((h.push_ins (G.sector_band ..) e).narrow hs (sector_chamber ..)).mono
    (hs.inter (sector_chamber ..)) (G.sector_band ..) fun _ h => G.band_switch e h.2 h.1

lemma rm {y : T ⟶ R.X J} (h : R.Deep G l y) (w : R.Window G.s.lo G.s.hi)
    (e : Adds i I J) (hi : i < G.k) (hcard : J.card ≤ G.m) :
    R.Deep G l (y ≫ R.rm e) := by
  rw [← h.unit, ← R.sum_root R.void, comp_sum, sum_comp]
  refine Inside.sum fun r hr => ?_
  rcases e.mem_iff.mp hr with rfl|hri
  · rw [Category.assoc, R.root_rm_zero, comp_zero]
    exact Inside.zero
  rw [Category.assoc, ← w e hri, ← Category.assoc, ← Category.assoc]
  have hs := G.sector_band l J
  have hc := sector_chamber J r
  have hw := IsSector.Icc e.mem hr G.s.lo G.s.hi
  refine Inside.push_rm ?_ (G.sector_band ..) e
  exact ((h.narrow hs hc).narrow (hs.inter hc) hw).mono ((hs.inter hc).inter hw)
    ((G.sector_band ..).mono e.subset) fun _ h => G.band_rm e hcard hi hri h.1.2 h.2 h.1.1

lemma vanishing {H : ℝ} (h : R.Deep G l x) (hcard : I.card ≤ G.m)
    (hl : (⌊H / G.s.lo⌋₊ + 1) * (G.m + 1) ≤ l) :
    x ≫ R.cut I (spanCut I H) = 0 :=
  h.disjoint (G.sector_band ..) (sector_spanCut ..) (G.band_disjoint hcard hl)

lemma vanish (h : R.Deep G l x) (hcard : I.card ≤ G.m)
    (hl : (⌊G.s.horizon / G.s.lo⌋₊ + 1) * (G.m + 1) ≤ l)
    (f : R.FitsRange G.s) : x = 0 := by
  rw [← h.unit, ← f.horizon I, h.vanishing hcard hl]

lemma low_zero (h : R.Deep G l x) (hlo : ¬ G.high) (hI : I ⊆ Finset.range G.k) : x = 0 :=
  Inside.empty ((G.band_empty hlo hI) ▸ (show R.Inside (G.band l I) x from h))

lemma low (hlo : ¬ G.high) (hI : ¬ I ⊆ Finset.range G.k) (hx : x ≫ R.unit I = x) :
    R.Deep G 0 x := by rw [Deep, G.band_univ hlo hI]; exact hx

lemma high_clip (h : R.Deep G l x) (hhigh : G.high) :
    x ≫ R.cut I (spanCut I G.s.horizon) = 0 :=
  h.disjoint (G.sector_band ..) (sector_spanCut ..) (G.band_disjoint_high hhigh)

lemma high (hhigh : G.high) (hx : x ≫ R.unit I = x)
    (h : x ≫ R.cut I (spanCut I G.s.horizon) = 0) : R.Deep G 0 x := by
  have hc : R.cut I (spanCut I G.s.horizon)ᶜ = R.unit I - R.cut I (spanCut I G.s.horizon) :=
    (R.proj I).compl (sector_spanCut ..)
  rw [Deep, Inside, G.band_high hhigh, hc, comp_sub, hx, h, sub_zero]

end Deep
end Packet
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relay
