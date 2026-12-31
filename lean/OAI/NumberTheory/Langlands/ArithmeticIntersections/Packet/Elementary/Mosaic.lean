module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Elementary.InterpolationAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPMass
public import OAI.Combinatorics.Langlands.GapSup
import Mathlib.Order.UpperLower.Closure

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Elementary

open Combinatorics.Langlands Langlands

open Set Filter _root_.MeasureTheory Langlands.TimeGroup Multiplicative
open scoped Topology NNReal

variable {G ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

/-! ## Exact binary subdivision induction for arcs and patches. -/


section

variable {α β : Type}

/-- A set is solid wrt another set if wholly inside it or wholly outside it. -/
def Solid (s t : Set α) : Prop := ∀ ⦃x⦄, x ∈ s → x ∈ t → s ⊆ t

theorem Solid.sub {s t u : Set α} (h : Solid s t) (hu : u ⊆ s) : Solid u t :=
  fun _ hx ht => hu.trans (h (hu hx) ht)

theorem Solid.inter {s t u : Set α} (h : Solid s t) (g : Solid s u) :
    Solid s (t ∩ u) :=
  fun _ hx hx' => subset_inter (h hx hx'.1) (g hx hx'.2)

/-- Stable under joining two disjoint pieces. -/
def Glues (shape : β → Set α) (P : β → Prop) : Prop :=
  ∀ ⦃X Y Z⦄, shape X = shape Y ∪ shape Z → Disjoint (shape Y) (shape Z) → P Y → P Z → P X

namespace Glues

variable {shape : β → Set α} {P : β → Prop}

theorem binary (h : Glues shape P) {X : β} (t : Set α)
    (left : ∃ Y, shape Y = shape X ∩ t)
    (right : ∃ Z, shape Z = shape X ∩ tᶜ)
    (ih : ∀ Y, shape Y ⊆ shape X → Solid (shape Y) t → P Y) : P X := by
  obtain ⟨Y, hy⟩ := left
  obtain ⟨Z, hz⟩ := right
  refine h ?_ ?_ (ih Y ?_ ?_) (ih Z ?_ ?_)
  · rw [hy, hz, ← inter_union_distrib_left, union_compl_self, inter_univ]
  · rw [hy, hz]
    exact disjoint_compl_right.mono inter_subset_right inter_subset_right
  · rw [hy]; exact inter_subset_left
  · rw [hy]; exact fun _ _ _ => inter_subset_right
  · rw [hz]; exact inter_subset_left
  · rw [hz]; exact fun _ hx hx' => (hx.2 hx').elim

/-- Enough check on pieces solid wrt all the items of the list. -/
theorem solidList
    (slice : ∀ X U,
      (∀ Y, shape Y ⊆ shape X → Solid (shape Y) (shape U) → P Y) → P X)
    (l : List β) {X : β}
    (h : ∀ Y, shape Y ⊆ shape X → (∀ U ∈ l, Solid (shape Y) (shape U)) → P Y) : P X := by
  induction l generalizing X with
  | nil => exact h X subset_rfl (by simp)
  | cons U l ih =>
    refine slice X U fun W hw sw => ih fun Y hy sy => h Y (hy.trans hw) ?_
    intro V hv
    rcases List.mem_cons.mp hv with rfl|hv
    · exact sw.sub hy
    · exact sy _ hv

end Glues

end

theorem Glues.patches {P : Patch G → Prop} (g : Glues Patch.set P)
    (l : List (Patch G)) {X : Patch G}
    (h : ∀ Y, (∀ U ∈ l, Solid Y.set U.set) → P Y) : P X := by
  refine solidList ?_ l fun Y _ => h Y
  intro Y U
  exact g.binary U.set ⟨⟨_, Y.jordan.inter U.jordan⟩, rfl⟩ ⟨⟨_, Y.jordan.inter Uᶜ.jordan⟩, rfl⟩

theorem Glues.arc {P : Arc → Prop} (g : Glues Arc.set P) (X U : Arc)
    (h : ∀ Y, Y.set ⊆ X.set → Solid Y.set U.set → P Y) : P X := by
  let A := upperClosure U.set
  let B := lowerClosure U.set
  have create (Y : Arc) {t} (ht : OrdConnected t) : ∃ Z : Arc, Z.set = Y.set ∩ t :=
    ⟨⟨_, Y.interval.inter ht, Y.bounded.closure_of_subset
      (inter_subset_left.trans subset_closure)⟩, rfl⟩
  refine g.binary A (create _ A.upper.ordConnected)
    (create _ A.upper.compl.ordConnected) fun Y hy sy => ?_
  refine g.binary B (create _ B.lower.ordConnected)
    (create _ B.lower.compl.ordConnected) fun Z hz sz => ?_
  rw [← U.interval.upperClosure_inter_lowerClosure] at h
  exact h Z (hz.trans hy) ((sy.sub hz).inter sz)

theorem Glues.arcs {P : Arc → Prop} (g : Glues Arc.set P) {δ : ℝ} (hd : 0 < δ)
    (l : List Arc) {X : Arc}
    (h : ∀ Y, Narrow δ Y → (∀ U ∈ l, Solid Y.set U.set) → P Y) : P X := by
  let hood (x : ℝ) : Arc :=
    ⟨Ioo (x - δ/2) (x + δ/2), ordConnected_Ioo, jordanSet_Ioo.isCompact_closure⟩
  obtain ⟨s, hs⟩ := X.bounded.elim_finite_subcover (fun x => (hood x).set) (fun _ => isOpen_Ioo)
    (fun x _ => mem_iUnion.mpr ⟨x, by constructor <;> linarith⟩)
  refine solidList g.arc (l ++ s.toList.map hood) fun Y hy sy => h Y ?_
    (fun U hu => sy _ (List.mem_append_left _ hu))
  intro x hx y hy'
  obtain ⟨z, hz, hx'⟩ := mem_iUnion₂.mp (hs (subset_closure (hy hx)))
  have zs := sy (hood z) (List.mem_append_right _
    (List.mem_map.mpr ⟨z, Finset.mem_toList.mpr hz, rfl⟩))
  linarith [hx'.1, (zs hx hx' hy').2]

/-! ## Passing pairs and strip splitting. -/

section

variable (G ι) in
abbrev Duo (S : RankPP Mat) := MP G ι × S.pred Mat.one

variable {S : RankPP Mat}

def Pass (d : ℝ) (x y : Duo G ι S) : Prop :=
  d * gap x.2 y.2 ≤ (x.1 - y.1).mass

def Exact (d : ℝ) (x : Duo G ι S) : Prop :=
  d * rk x.2 = x.1.mass

variable {d : ℝ} {x y z : Duo G ι S}

theorem pass_iff (hx : Exact d x) :
    Pass d x y ↔ (x.1 ⊓ y.1).mass ≤ d * rk (x.2 ⊓ y.2) := by
  rw [Pass, gap, mul_sub, hx, MP.mass_sub, sub_le_sub_iff_left]

theorem pass_in_bubble (le : x ≤ z) (hx : Exact d x) (hz : Exact d z)
    (p : Pass d z (x ⊓ y)) : Pass d x y := by
  rw [pass_iff hz, Prod.fst_inf, Prod.snd_inf,
    inf_eq_right.mpr (inf_le_left.trans le.1), inf_eq_right.mpr (inf_le_left.trans le.2)] at p
  exact (pass_iff hx).mpr p

theorem Pass.join (hx : Pass d x z) (hy : Pass d y z) (hd : 0 ≤ d)
    (disj : x.1 ⊓ y.1 = 0) : Pass d (x ⊔ y) z := by
  refine (mul_le_mul_of_nonneg_left (gap_sup₂_left _ _ _) hd).trans ?_
  rw [mul_add]
  refine (add_le_add hx hy).trans ?_
  rw [Prod.fst_sup, MP.mass_sub, MP.mass_sub, MP.mass_sub]
  have h := MP.mass_sup_add_mass_inf x.1 y.1
  rw [disj, MP.mass_zero, add_zero] at h
  have eq : (x.1 ⊔ y.1) ⊓ z.1 = (x.1 ⊓ z.1) ⊔ (y.1 ⊓ z.1) := by
    ext i r
    exact inf_sup_right (x.1 i r) (y.1 i r) (z.1 i r)
  rw [h, eq]
  linarith [MP.mass_sup_le_add (x.1 ⊓ z.1) (y.1 ⊓ z.1)]

theorem Pass.step (hx : Pass d x (y ⊔ z)) (hy : Pass d y z) : Pass d (x ⊔ y) z := by
  rw [Pass, Prod.snd_sup, gap_chain, mul_add]
  refine (add_le_add hx hy).trans ?_
  rw [Prod.fst_sup, Prod.fst_sup]
  have m := MP.mass_sup (x.1 ⊔ y.1) z.1
  rw [sup_assoc, MP.mass_sup, MP.mass_sup y.1 z.1] at m
  linarith

def place (i : ι) (J : Arc) (C : Patch G) (a : ℝ≥0) : MP G ι :=
  .single i (strip J C a)

def Has (i : ι) (J : Arc) (C : Patch G) (j : ι) (r : TimeGroup G) : Prop :=
  i = j ∧ r ∈ rect J C

set_option backward.isDefEq.respectTransparency.types false in
open Classical in
theorem place_apply (i : ι) (J : Arc) (C : Patch G) (a : ℝ≥0) (j : ι) (r : TimeGroup G) :
    place i J C a j r = if Has i J C j r then (a:ℝ) else 0 := by
  rw [place, Finsupp.single_apply]
  split
  · next h => simp [Has, h, strip, Set.indicator]
  · next h => simp [Has, h]

set_option backward.isDefEq.respectTransparency.types false in
private theorem place_split (i : ι) (a : ℝ≥0) {J K L : Arc} {C D E : Patch G}
    (e : rect J C = rect K D ∪ rect L E)
    (h : Disjoint (rect K D) (rect L E)) :
    place i J C a = place i K D a ⊔ place i L E a ∧ place i K D a ⊓ place i L E a = 0 := by
  constructor
  · ext j r
    simp only [Finsupp.sup_apply, Profile.sup_apply, place_apply, Has, e, mem_union, and_or_left]
    split_ifs <;> grind [NNReal.coe_nonneg]
  · ext j r
    simp only [Finsupp.inf_apply, Profile.inf_apply, place_apply, Has]
    split_ifs
    · next u v => exact (disjoint_left.mp h u.2 v.2).elim
    all_goals simp

theorem place_arc (i : ι) (C : Patch G) (a : ℝ≥0) {J K L : Arc}
    (e : J.set = K.set ∪ L.set) (h : Disjoint K.set L.set) :
    place i J C a = place i K C a ⊔ place i L C a ∧ place i K C a ⊓ place i L C a = 0 :=
  place_split i a (by simp [rect, e, union_prod]) (disjoint_left.mpr fun _ u v =>
    disjoint_left.mp h u.1 v.1)

theorem place_patch (i : ι) (J : Arc) (a : ℝ≥0) {C D E : Patch G}
    (e : C.set = D.set ∪ E.set) (h : Disjoint D.set E.set) :
    place i J C a = place i J D a ⊔ place i J E a ∧ place i J D a ⊓ place i J E a = 0 :=
  place_split i a (by simp [rect, e, prod_union]) (disjoint_left.mpr fun _ u v =>
    disjoint_left.mp h u.2 v.2)

namespace Wire

variable (W : Wire G ι S d)

/-- Elementary pair. -/
def tag (i : ι) (J : Arc) (C : Patch G) (a : ℝ≥0) : Duo G ι S :=
  (place i J C a, W.X i J C a)

/-- Full-label pair (even outside the allowed elementary domain). -/
def pole (i : ι) (J : Arc) (a : ℝ≥0) : Duo G ι S :=
  (place i J ⊤ a, W.scalar (place i J ⊤ a))

variable {i : ι} {J : Arc} {a : ℝ≥0}

theorem tag_exact (h : W.allows i J a) (C : Patch G) : Exact d (W.tag i J C a) := by
  rw [Exact, tag, Prod.fst, place, MP.mass_single]
  exact W.len h C

theorem pole_eq (h : W.allows i J a) : W.pole i J a = W.tag i J ⊤ a :=
  Prod.ext rfl (W.full h).symm

/-- Combined restriction, assuming availability on the smaller arc at
both ages. -/
theorem tag_le (h : W.allows i J a) {K : Arc} {b : ℝ≥0}
    (k : W.allows i K b) (m : W.allows i J b)
    {C D : Patch G} (s : J.set ⊆ K.set) (t : C.set ⊆ D.set) (le : a ≤ b) :
    W.tag i J C a ≤ W.tag i K D b := by
  refine ⟨?_, (W.nest_age h m le C).trans ((W.nest_patch m t).trans (W.nest_arc m k s D))⟩
  change place _ _ _ _ ≤ place _ _ _ _
  intro j r
  rw [place_apply, place_apply]
  split
  · next u =>
    rw [ite_eq_left (show Has i K D j r from ⟨u.1, s u.2.1, t u.2.2⟩)]
    exact le
  · split <;> simp

private theorem rank_split (hd : 0 < d) (h : W.allows i J a) {C D E : Patch G}
    (e : C.set = D.set ∪ E.set) (sep : Disjoint D.set E.set) :
    rk (W.X i J C a) = rk (W.X i J D a) + rk (W.X i J E a) := by
  have he (U) : d * rk (W.X i J U a) = (place i J U a).mass := W.tag_exact h U
  obtain ⟨u, v⟩ := place_patch i J a e sep
  apply mul_left_cancel₀ hd.ne'
  rw [mul_add, he, he, he, u, ← MP.mass_sup_add_mass_inf, v, MP.mass_zero, add_zero]

theorem tag_split (hd : 0 < d) (h : W.allows i J a) {C D E : Patch G}
    (e : C.set = D.set ∪ E.set) (sep : Disjoint D.set E.set) :
    W.tag i J C a = W.tag i J D a ⊔ W.tag i J E a := by
  have ortho : rk (W.X i J D a ⊓ W.X i J Dᶜ a) = 0 := by
    have m := rk_sup_add_rk_inf (W.X i J D a) (W.X i J Dᶜ a)
    rw [W.cover h, W.rank_split hd h (C := ⊤) (D := D) (E := Dᶜ)
      (union_compl_self _).symm disjoint_compl_right] at m
    exact (add_eq_left.mp m)
  refine Prod.ext (place_patch i J a e sep).1 ?_
  change W.X i J C a = W.X i J D a ⊔ W.X i J E a
  by_contra n
  have lt := rk_strictMono ((sup_le
      (W.nest_patch h (C := D) (D := C) (by rw [e]; exact subset_union_left))
      (W.nest_patch h (C := E) (D := C) (by rw [e]; exact subset_union_right))).lt_of_ne (Ne.symm n))
  have sub := W.nest_patch h (C := E) (D := Dᶜ) (fun _ u v => disjoint_left.mp sep v u)
  have zero : rk (W.X i J D a ⊓ W.X i J E a) ≤ 0 :=
    (rk_mono (inf_le_inf_left _ sub)).trans_eq ortho
  rw [W.rank_split hd h e sep, ← rk_sup_add_rk_inf] at lt
  exact lt.not_ge (add_le_of_nonpos_right zero)

end Wire

end

/-! ## Piecewise visibility; a sub-semilattice on which all tests pass. -/


variable {S : RankPP Mat} {d : ℝ}

namespace Wire

variable (W : Wire G ι S d)

/-- On this rectangle: an upper bound on profile, supplied by slot.
(Check all available positive ages through that bound.) -/
def Fits (i : ι) (J : Arc) (C : Patch G) (x : Duo G ι S) : Prop :=
  ∃ b : ℝ≥0, (∀ r ∈ rect J C, x.1 i r ≤ b) ∧
    ∀ a : ℝ≥0, 0 < a → a ≤ b → W.allows i J a → W.X i J C a ≤ x.2

variable {W} {i : ι} {J : Arc} {C : Patch G} {x y : Duo G ι S}

theorem Fits.sup (f : W.Fits i J C x) (g : W.Fits i J C y) :
    W.Fits i J C (x ⊔ y) := by
  obtain ⟨b, p, s⟩ := f
  obtain ⟨b', p', s'⟩ := g
  refine ⟨max b b', fun r hr => max_le_max (p r hr) (p' r hr), ?_⟩
  intro a ha le h
  rcases le_max_iff.mp le with le|le
  · exact le_sup_of_le_left (s a ha le h)
  · exact le_sup_of_le_right (s' a ha le h)

theorem Fits.inf (f : W.Fits i J C x) (g : W.Fits i J C y) :
    W.Fits i J C (x ⊓ y) := by
  obtain ⟨b, p, s⟩ := f
  obtain ⟨b', p', s'⟩ := g
  refine ⟨min b b', fun r hr => min_le_min (p r hr) (p' r hr), ?_⟩
  intro a ha le h
  exact le_inf (s a ha (le.trans (min_le_left ..)) h) (s' a ha (le.trans (min_le_right ..)) h)

theorem fits_outside (h : ∀ r ∈ rect J C, x.1 i r ≤ 0) : W.Fits i J C x :=
  ⟨0, h, fun _ ha le => (ha.not_ge le).elim⟩

/-- The upper bound (or our test age if smaller) witnesses enough
intersection rank. -/
theorem Fits.pass {a} (hd : 0 < d) (f : W.Fits i J C x)
    (all : ∀ c ≤ a, W.allows i J c) : Pass d (W.tag i J C a) x := by
  obtain ⟨b, p, s⟩ := f
  have bound : (W.tag i J C a).1 ⊓ x.1 ≤ place i J C (min a b) := by
    intro j r
    change min (place i J C a j r) _ ≤ _
    rw [place_apply, place_apply]
    split
    · next hr =>
      obtain ⟨rfl, hm⟩ := hr
      exact min_le_min_left _ (p _ hm)
    · exact min_le_left ..
  have ha := all _ le_rfl
  rw [pass_iff (W.tag_exact ha C)]
  refine (MP.mass_le_mass bound).trans ?_
  rcases (show 0 ≤ min a b from bot_le).eq_or_lt with h | h
  · have e : place i J C (min a b) = 0 := by ext; rw [place_apply, ← h]; simp
    rw [e, MP.mass_zero]
    exact mul_nonneg hd.le (S.rk_nonneg _)
  have hab := all _ (min_le_left a b)
  refine (W.tag_exact hab C).ge.trans ?_
  refine mul_le_mul_of_nonneg_left (rk_mono (le_inf ?_ ?_)) hd.le
  · exact W.nest_age hab ha (min_le_left ..) C
  · exact s _ h (min_le_right ..) hab

variable (W) in
/-- Fits after sufficiently fine subdivision. -/
def Mosaic (x : Duo G ι S) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ (l : List Arc) (m : List (Patch G)),
    ∀ i J C, Narrow δ J →
      (∀ K ∈ l, Solid J.set K.set) → (∀ D ∈ m, Solid C.set D.set) →
      W.Fits i J C x

theorem Mosaic.combine (f : W.Mosaic x) (g : W.Mosaic y)
    {z} (h : ∀ i J C, W.Fits i J C x → W.Fits i J C y → W.Fits i J C z) :
    W.Mosaic z := by
  obtain ⟨δ, hd, l, m, f⟩ := f
  obtain ⟨ε, he, l', m', g⟩ := g
  refine ⟨_, lt_min hd he, l ++ l', m ++ m', fun i J C n j c => h _ _ _ ?_ ?_⟩
  · exact f _ _ _ (fun _ a _ b => (n _ a _ b).trans_le (min_le_left ..))
      (fun K k => j _ (List.mem_append_left _ k))
      (fun D d => c _ (List.mem_append_left _ d))
  · exact g _ _ _ (fun _ a _ b => (n _ a _ b).trans_le (min_le_right ..))
      (fun K k => j _ (List.mem_append_right _ k))
      (fun D d => c _ (List.mem_append_right _ d))

theorem Mosaic.sup (f : W.Mosaic x) (g : W.Mosaic y) : W.Mosaic (x ⊔ y) :=
  f.combine g (fun _ _ _ => Fits.sup)

theorem Mosaic.inf (f : W.Mosaic x) (g : W.Mosaic y) : W.Mosaic (x ⊓ y) :=
  f.combine g (fun _ _ _ => Fits.inf)

variable (W) in
theorem mosaic_tag {a} (h : W.allows i J a) (C) : W.Mosaic (W.tag i J C a) := by
  obtain ⟨δ, hd, n⟩ := W.narrow a
  refine ⟨δ, hd, [J], [C], fun j K D nk sk sd => ?_⟩
  by_cases meet : ∃ r ∈ rect K D, Has i J C j r
  · obtain ⟨r, hr, rfl, hr'⟩ := meet
    refine ⟨a, ?_, fun b _ le g =>
      (W.tag_le g h (n _ _ nk a le_rfl)
        (sk J (by simp) hr.1 hr'.1) (sd C (by simp) hr.2 hr'.2) le).2⟩
    intro u _
    change place _ _ _ _ _ _ ≤ _
    rw [place_apply]
    split <;> simp
  · refine fits_outside (fun r hr => ?_)
    change place _ _ _ _ _ _ ≤ _
    rw [place_apply, ite_eq_right (fun hr' => meet ⟨r, hr, hr'⟩)]

/-- Main test: full-label strip against piecewise-visible data. -/
theorem Mosaic.pass_pole (f : W.Mosaic x) (hd : 0 < d) (i : ι) (J : Arc) (a : ℝ≥0) :
    Pass d (W.pole i J a) x := by
  obtain ⟨δ, hd', l, m, f⟩ := f
  obtain ⟨ε, he, n⟩ := W.narrow a
  have g : Glues Arc.set (fun K => Pass d (W.pole i K a) x) := by
    intro K L M e sep left right
    have eq : W.pole i K a = W.pole i L a ⊔ W.pole i M a := by
      refine Prod.ext (place_arc i ⊤ a e sep).1 ?_
      exact (congrArg W.scalar (place_arc i ⊤ a e sep).1).trans (W.scalar_sup _ _)
    rw [eq]
    exact left.join right hd.le (place_arc i ⊤ a e sep).2
  refine g.arcs (lt_min hd' he) l (fun K nk sk => ?_)
  have avail := n i K (fun _ u _ v => (nk _ u _ v).trans_le (min_le_right ..))
  have ha := avail a le_rfl
  rw [W.pole_eq ha]
  have p : Glues Patch.set (fun D => Pass d (W.tag i K D a) x) := by
    intro D E F e sep left right
    rw [W.tag_split hd ha e sep]
    exact left.join right hd.le (place_patch i K a e sep).2
  refine p.patches m (fun D sd => Fits.pass hd (f i K D ?_ sk sd) avail)
  exact fun _ u _ v => (nk _ u _ v).trans_le (min_le_left ..)

variable (W) in
/-- A join-stable domain on which to extend. -/
def Safe (x : Duo G ι S) : Prop :=
  W.Mosaic x ∧ ∀ y, W.Mosaic y → Pass d x y

theorem Safe.sup (f : W.Safe x) (g : W.Safe y) : W.Safe (x ⊔ y) :=
  ⟨f.1.sup g.1, fun _ m => (f.2 _ (g.1.sup m)).step (g.2 _ m)⟩

theorem Safe.pass (f : W.Safe x) (g : W.Safe y) : Pass d x y :=
  f.2 _ g.1

variable (W)

theorem safe_empty : W.Safe (0, ⊥) := by
  refine ⟨⟨1, zero_lt_one, [], [], fun _ _ _ _ _ _ => fits_outside (fun _ _ => le_rfl)⟩, ?_⟩
  intro y _
  rw [Pass, Prod.snd, gap_bot_left, mul_zero]
  exact MP.mass_nonneg _

theorem safe_tag (hd : 0 < d) {a} (h : W.allows i J a) (C) : W.Safe (W.tag i J C a) := by
  have m := W.mosaic_tag h C
  refine ⟨m, fun y f => ?_⟩
  refine pass_in_bubble (z := W.tag i J ⊤ a)
    (W.tag_le h h h subset_rfl (subset_univ _) le_rfl)
    (W.tag_exact h C) (W.tag_exact h ⊤) ?_
  exact W.pole_eq h ▸ (m.inf f).pass_pole hd i J a

end Wire

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Elementary
