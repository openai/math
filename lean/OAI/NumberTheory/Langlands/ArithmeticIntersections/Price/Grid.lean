module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Lane
import OAI.NumberTheory.Langlands.StepRegular
import OAI.NumberTheory.Langlands.PrimeBasic

/-!
# Orbit grid

A synchronized subdivision induction for paired step profiles.
Any pair can be built by disjoint joins across orbits from aligned
cells, each consisting of finitely many lanes on a common time interval.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

open Set

variable {K : Type} [Field K] [NumberField K]
  (v : FinPlace K)
  {x y t : ℝ}

local notation "G" => Gal(K/ℚ)

abbrev domain := Ioc 0 (logPrime v.p)

namespace Lane

lemma point_exists (z : TimeGroup G) :
    ∃ p : Lane v, ∃ t ∈ domain v, p.point t = z := by
  obtain ⟨j,hj,-⟩ := existsUnique_sub_zsmul_mem_Ioc (logPrime_pos v.p) z.1.toAdd 0
  refine ⟨⟨j,z.2⟩, z.1.toAdd - j*logPrime v.p, by simpa [domain] using hj, ?_⟩
  simp [point, time]

lemma finite_active (a : Profile G) :
    ∃ s : Finset (Lane v), ∀ p : Lane v, ∀ t ∈ domain v, a (p.point t) ≠ 0 → p ∈ s := by
  classical
  have hc : IsCompact ((fun z => z.1.toAdd) '' tsupport a) :=
    a.hasCompactSupport.image continuous_fst
  obtain ⟨x,hx⟩ := hc.bddBelow
  obtain ⟨y,hy⟩ := hc.bddAbove
  have hp := logPrime_pos v.p
  let n := ⌈(x - logPrime v.p) / logPrime v.p⌉
  let m := ⌊y / logPrime v.p⌋
  let := Fintype.ofFinite G
  refine ⟨((Finset.Icc n m).product Finset.univ).image (fun j => ⟨j.1,j.2⟩), ?_⟩
  intro p t ht ha
  have h : p.time t ∈ (fun z => z.1.toAdd) '' tsupport a :=
    ⟨_, subset_tsupport _ ha, rfl⟩
  refine Finset.mem_image.mpr ⟨(p.j,p.g), Finset.mem_product.mpr
    ⟨Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr ((div_le_iff₀ hp).mpr ?_),
      Int.le_floor.mpr ((le_div_iff₀ hp).mpr ?_)⟩, Finset.mem_univ _⟩, rfl⟩
  · have lo := hx h
    unfold time at lo
    linarith [ht.2]
  · have hi := hy h
    unfold time at hi
    linarith [ht.1]

variable {v} (p q : Lane v)

open Classical in
lemma band_bot_apply (a : ℝ) (hs : Ioc x y ⊆ domain v) (ht : t ∈ domain v) :
    p.band ⊥ x y a (q.point t) = if q = p ∧ t ∈ Ioc x y then max a 0 else 0 := by
  rw [band_apply]
  congr 1
  apply propext
  constructor
  · rintro ⟨h1,h2⟩
    let u := (q.point t).1.toAdd - p.j * logPrime v.p
    have e : q.point t = p.point u := by
      refine Prod.ext ?_ ?_
      · simp [u, point, time]
      · simpa [point] using h2
    obtain ⟨rfl',he⟩ := q.point_inj p (by simp) ht (hs h1) e
    exact ⟨he, rfl'.symm ▸ h1⟩
  · rintro ⟨rfl,h⟩
    simp [point,time,h]

lemma step_point {a : Profile G} (ha : a.Step) :
    StepOn (fun t => a (p.point t)) (domain v) :=
  (ha.section_step _).comp_add_const _ (mapsTo_univ ..)

end Lane

/-- Separation by position in one pitch. -/
def TimeAway (a b : Profile G) : Prop :=
  ∀ p q : Lane v, ∀ t ∈ domain v, a (p.point t) * b (q.point t) = 0

variable {v} (s : Finset (Lane v))

def slab (x y : ℝ) (a : Lane v → ℝ) : Profile G :=
  ∑ p ∈ s, p.band ⊥ x y (a p)

lemma step_slab (x y : ℝ) (a : Lane v → ℝ) : (slab s x y a).Step :=
  Profile.Step.sum (fun p _ => p.step_band ..)

open Classical in
lemma slab_apply (a : Lane v → ℝ) (hs : Ioc x y ⊆ domain v) (p : Lane v) (ht : t ∈ domain v) :
    slab s x y a (p.point t) = if p ∈ s ∧ t ∈ Ioc x y then max (a p) 0 else 0 := by
  simp only [slab, Profile.sum_apply, Lane.band_bot_apply _ _ _ hs ht, ite_and]
  simp

private def Tracks (x y : ℝ) (f : Lane v → ℝ → ℝ) (a : Profile G) : Prop :=
  ∀ p t, t ∈ domain v → a (p.point t) = if t ∈ Ioc x y then f p t else 0

private lemma Tracks.add {z : ℝ} (hxy : x < y) (hyz : y < z)
    {f : Lane v → ℝ → ℝ} {a b : Profile G} (ha : Tracks x y f a) (hb : Tracks y z f b) :
    Tracks x z f (a+b) := by
  intro p t ht
  rw [Profile.add_apply, ha p t ht, hb p t ht]
  grind

variable (v) in
/-- Grid conditions implying a property of all pairs of step profiles. -/
structure GridClosed (P : Profile G → Profile G → Prop) : Prop where
  cell (s : Finset (Lane v)) {x y : ℝ} (a b : Lane v → ℝ) :
    0 ≤ x → x < y → y ≤ logPrime v.p → (∀ p, 0 ≤ a p) → (∀ p, 0 ≤ b p) →
    P (slab s x y a) (slab s x y b)
  join {a b c d : Profile G} : a.Step → b.Step → c.Step → d.Step → P a b → P c d →
    TimeAway v (a+b) (c+d) → P (a+c) (b+d)

private lemma GridClosed.build {P : Profile G → Profile G → Prop} (hP : GridClosed v P)
    (f g : Lane v → ℝ → ℝ)
    (hf : ∀ p, StepOn (f p) (domain v)) (hg : ∀ p, StepOn (g p) (domain v))
    (hn : ∀ p, ∀ t ∈ domain v, 0 ≤ f p t ∧ 0 ≤ g p t)
    (hz : ∀ p ∉ s, ∀ t ∈ domain v, f p t = 0 ∧ g p t = 0) :
    ∃ a b : Profile G, a.Step ∧ b.Step ∧ P a b ∧
      (∀ p t, t ∈ domain v → a (p.point t) = f p t) ∧
      (∀ p t, t ∈ domain v → b (p.point t) = g p t) := by
  let Q x y := ∃ a b : Profile G, a.Step ∧ b.Step ∧ P a b ∧ Tracks x y f a ∧ Tracks x y g b
  suffices Q 0 (logPrime v.p) by
    obtain ⟨a,b,ha,hb,h,hf,hg⟩ := this
    refine ⟨a,b,ha,hb,h, ?_, ?_⟩
    · intro p t ht; rw [hf p t ht, ite_eq_left ht]
    · intro p t ht; rw [hg p t ht, ite_eq_left ht]
  have hs : StepOn (fun t (p : s) => (f p t, g p t)) (domain v) :=
    StepOn.pi (fun p => (hf p).pair (hg p))
  refine hs.chain (P := Q) (logPrime_pos _) ?_ ?_
  · intro x y hx hxy hy he
    let u p := f p y
    let k p := g p y
    have sub := Ioc_subset_Ioc hx hy
    have hmy := sub (right_mem_Ioc.mpr hxy)
    refine ⟨slab s x y u, slab s x y k, step_slab .., step_slab ..,
      hP.cell s u k hx hxy hy (fun p => (hn p y hmy).1) (fun p => (hn p y hmy).2), ?_, ?_⟩
    · intro p t ht
      rw [slab_apply _ _ sub _ ht]
      by_cases hp : p ∈ s
      · rw [max_eq_left (hn p y hmy).1]
        split
        · rename_i hm
          rw [ite_eq_left hm.2]
          exact congrArg Prod.fst (congrFun (he t hm.2).symm ⟨p,hp⟩)
        · rw [ite_eq_right (by tauto)]
      · simp [hp,(hz p hp t ht).1]
    · intro p t ht
      rw [slab_apply _ _ sub _ ht]
      by_cases hp : p ∈ s
      · rw [max_eq_left (hn p y hmy).2]
        split
        · rename_i hm
          rw [ite_eq_left hm.2]
          exact congrArg Prod.snd (congrFun (he t hm.2).symm ⟨p,hp⟩)
        · rw [ite_eq_right (by tauto)]
      · simp [hp,(hz p hp t ht).2]
  · rintro x y z - hxy hyz - ⟨a,b,ha,hb,hab,ta,tb⟩ ⟨c,d,hc,hd,hcd,tc,td⟩
    refine ⟨_, _, ha.add hc, hb.add hd, hP.join ha hb hc hd hab hcd ?_,
      ta.add hxy hyz tc, tb.add hxy hyz td⟩
    intro p q t ht
    rw [Profile.add_apply, Profile.add_apply, ta p t ht, tb p t ht, tc q t ht, td q t ht]
    by_cases h : t ∈ Ioc x y
    · simp [show t ∉ Ioc y z from fun h' => h'.1.not_ge h.2]
    · simp [h]

lemma GridClosed.induction {P : Profile G → Profile G → Prop} (hP : GridClosed v P)
    {a b : Profile G} (ha : a.Step) (hb : b.Step) : P a b := by
  classical
  obtain ⟨sa,hsa⟩ := Lane.finite_active v a
  obtain ⟨sb,hsb⟩ := Lane.finite_active v b
  obtain ⟨c,d,-,-,h,hc,hd⟩ := hP.build (sa ∪ sb)
    (fun p t => a (p.point t)) (fun p t => b (p.point t))
    (fun p => p.step_point ha) (fun p => p.step_point hb) (fun _ _ _ => ⟨a.nonneg _, b.nonneg _⟩)
    (fun _ hp t ht =>
      ⟨of_not_not fun hn => hp (Finset.mem_union_left _ (hsa _ t ht hn)),
        of_not_not fun hn => hp (Finset.mem_union_right _ (hsb _ t ht hn))⟩)
  have e₁ : c = a := by
    ext z; obtain ⟨p,t,ht,rfl⟩ := Lane.point_exists v z; exact hc p t ht
  have e₂ : d = b := by
    ext z; obtain ⟨p,t,ht,rfl⟩ := Lane.point_exists v z; exact hd p t ht
  exact e₁ ▸ e₂ ▸ h

lemma profile_of_lanes (f : Lane v → ℝ → ℝ)
    (hf : ∀ p, StepOn (f p) (domain v)) (hn : ∀ p, ∀ t ∈ domain v, 0 ≤ f p t)
    (hz : ∀ p ∉ s, ∀ t ∈ domain v, f p t = 0) :
    ∃ a : Profile G, a.Step ∧ ∀ p t, t ∈ domain v → a (p.point t) = f p t := by
  have hP : GridClosed v (fun _ _ => True) := by constructor <;> intros <;> trivial
  obtain ⟨a,b,ha,-,-,he,-⟩ := hP.build s f f hf hf
    (fun p t ht => ⟨hn p t ht, hn p t ht⟩)
    (fun p hp t ht => ⟨hz p hp t ht, hz p hp t ht⟩)
  exact ⟨a,ha,he⟩

namespace TimeAway

lemma mono {a a' b b' : Profile G} (h : TimeAway v a b) (ha : a' ≤ a) (hb : b' ≤ b) :
    TimeAway v a' b' := by
  intro p q t ht
  exact le_antisymm
    ((mul_le_mul (ha _) (hb _) (b'.nonneg _) (a.nonneg _)).trans (h p q t ht).le)
    (mul_nonneg (a'.nonneg _) (b'.nonneg _))

lemma mul_eq {a b : Profile G} (h : TimeAway v a b) {j : ℤ}
    {u w : TimeGroup G} (he : w.1.toAdd = u.1.toAdd + j * logPrime v.p) :
    a u * b w = 0 := by
  obtain ⟨p,s,hs,rfl⟩ := Lane.point_exists v u
  obtain ⟨q,t,ht,rfl⟩ := Lane.point_exists v w
  obtain ⟨rfl,-⟩ := p.sync_time q (by simp) hs ht he
  exact h p q s hs

lemma separated {l k a b : ℝ} {i j : G} (h : TimeAway v (leg x l i a) (leg y k j b))
    (ha : 0 < a) (hb : 0 < b) :
    Separated (logPrime v.p) x l y k := by
  intro t ht n ht'
  have e := h.mul_eq (u := (Multiplicative.ofAdd t, i))
    (w := (Multiplicative.ofAdd (t+n*logPrime v.p), j)) (j := n) rfl
  rw [leg_apply, ite_eq_left ⟨ht,rfl⟩, leg_apply, ite_eq_left ⟨ht',rfl⟩,
    max_eq_left ha.le, max_eq_left hb.le] at e
  exact (mul_pos ha hb).ne' e

end TimeAway

variable [IsGalois ℚ K]

namespace Lane

def Linked (p q : Lane v) : Prop := Matched v (q.j-p.j) p.g q.g

lemma orbit_point_iff (p q : Lane v) {s t : ℝ} (hs : s ∈ domain v) (ht : t ∈ domain v) :
    Orbit v (p.point s) (q.point t) ↔ s = t ∧ p.Linked q := by
  constructor
  · rintro ⟨j,hj,h⟩
    obtain ⟨e,rfl⟩ := p.sync_time q (by simp) hs ht hj
    exact ⟨e,h⟩
  · rintro ⟨rfl,h⟩
    exact ⟨_, (p.time_shift q s).symm, h⟩

lemma Linked.refl (p : Lane v) : p.Linked p := by simp [Linked]

lemma Linked.symm {p q : Lane v} (h : p.Linked q) : q.Linked p := by
  rw [Linked, ← neg_sub, matched_neg]
  exact h

lemma Linked.trans {p q r : Lane v} (h : p.Linked q) (h' : q.Linked r) : p.Linked r := by
  rw [Linked, show r.j-p.j=q.j-p.j+(r.j-q.j) by ring]
  exact Matched.trans h h'

end Lane

lemma away_lane_iff (a b : Profile G) :
    Away v a b ↔ ∀ p q : Lane v, p.Linked q → ∀ t ∈ domain v, a (p.point t) * b (q.point t) = 0 := by
  constructor
  · intro h p q hp t ht
    exact h _ _ ((p.orbit_point_iff q ht ht).mpr ⟨rfl,hp⟩)
  · intro h x y ho
    obtain ⟨p,s,hs,rfl⟩ := Lane.point_exists v x
    obtain ⟨q,t,ht,rfl⟩ := Lane.point_exists v y
    obtain ⟨rfl,hp⟩ := (p.orbit_point_iff q hs ht).mp ho
    exact h p q hp s hs

lemma TimeAway.away {a b : Profile G} (h : TimeAway v a b) : Away v a b :=
  (away_lane_iff ..).mpr fun p q _ => h p q

variable (v) in
structure OrbitClosed (P : Profile G → Profile G → Prop) : Prop where
  cell (p : Lane v) (s t : Finset (Lane v)) {x y : ℝ} (a b : Lane v → ℝ) :
    0 ≤ x → x < y → y ≤ logPrime v.p →
    (∀ q ∈ s, 0 < a q) → (∀ q ∈ t, 0 < b q) →
    (∀ q ∈ s, p.Linked q) → (∀ q ∈ t, p.Linked q) →
    P (slab s x y a) (slab t x y b)
  join {a b c d : Profile G} : a.Step → b.Step → c.Step → d.Step → P a b → P c d →
    Away v (a+b) (c+d) → P (a+c) (b+d)

lemma OrbitClosed.gridClosed {P : Profile G → Profile G → Prop} (h : OrbitClosed v P) :
    GridClosed v P := by
  classical
  refine ⟨?_,fun ha hb hc hd hab hcd he => h.join ha hb hc hd hab hcd he.away⟩
  intro s x y a b hx hxy hy ha hb
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with he|⟨p,hp⟩
    · subst s
      exact h.cell ⟨0,1⟩ ∅ ∅ a b hx hxy hy (by simp) (by simp) (by simp) (by simp)
    let r := s.filter (p.Linked ·)
    let r' := s.filter (¬ p.Linked ·)
    have e (c : Lane v → ℝ) :
        slab s x y c = slab r x y c + slab r' x y c :=
      (Finset.sum_filter_add_sum_filter_not ..).symm
    rw [e a,e b]
    have hr : r' ⊂ s := by
      refine ⟨Finset.filter_subset .., fun hs => ?_⟩
      exact (Finset.mem_filter.mp (hs hp)).2 (.refl p)
    refine h.join (step_slab ..) (step_slab ..) (step_slab ..) (step_slab ..) ?_ (ih _ hr) ?_
    · let rr (c : Lane v → ℝ) := r.filter (0 < c ·)
      have ec (c) (hn : ∀ p, 0 ≤ c p) :
          slab r x y c = slab (rr c) x y c := by
        refine (Finset.sum_subset (Finset.filter_subset ..) ?_).symm
        intro q hq hq'
        have hz : c q = 0 := le_antisymm
          (not_lt.mp (fun hc => hq' (Finset.mem_filter.mpr ⟨hq,hc⟩))) (hn _)
        simp [hz]
      have pos (c) (q) (hq : q ∈ rr c) := (Finset.mem_filter.mp hq).2
      have link (c) (q) (hq : q ∈ rr c) := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
      rw [ec a ha,ec b hb]
      exact h.cell p _ _ a b hx hxy hy (pos _) (pos _) (link _) (link _)
    · apply (away_lane_iff ..).mpr
      intro q u hqu t ht
      have sub := Ioc_subset_Ioc hx hy
      simp only [Profile.add_apply, slab_apply _ _ sub _ ht]
      by_cases hq : q ∈ r
      · have hu : u ∉ r' := fun hu =>
          (Finset.mem_filter.mp hu).2 ((Finset.mem_filter.mp hq).2.trans hqu)
        simp [hu]
      · simp [hq]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
