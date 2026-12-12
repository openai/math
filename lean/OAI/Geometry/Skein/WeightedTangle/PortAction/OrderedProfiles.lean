import OAI.Geometry.Manifold.Collars.PrismRounding
import OAI.Geometry.Skein.WeightedTangle.PortAction.Wiring

/-!
Ordered interval profiles assign disjoint positions to the inputs of a layout and can be adapted to
substitution.
-/

namespace OAI.Geometry.Skein.WeightedTangle.PortAction

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Function PortShape OAI.CategoryTheory.DG

/-- Working chamber in normalized band coordinates. -/
abbrev fullInterval := Ioo (-1 : ℝ) 1

def halfInterval (d : Bool) : Set ℝ := if d then Ioo (-1) 0 else Ioo 0 1

lemma halfInterval_fullInterval (d : Bool) : halfInterval d ⊆ fullInterval := by
  cases d <;> apply Ioo_subset_Ioo <;> norm_num

lemma halfInterval_neg (d : Bool) (z : ℝ) :
    -z ∈ halfInterval (!d) ↔ z ∈ halfInterval d := by
  cases d <;> simp [halfInterval] <;> constructor <;> intro <;> constructor <;> linarith

/-- Interval at a line (also outside roots). -/
def PortShape.axialInterval (s : PortShape) (t : Option ℕ) :=
  match t with
  | none => fullInterval
  | some n => if s.isStrand = false ∧ n < s.count then halfInterval (s.outgoing n) else fullInterval

section
variable {s : PortShape}

lemma PortShape.Pin.axialInterval {n d} (h : s.Pin n d) :
    s.axialInterval (some n) = halfInterval d := by
  have : s.isStrand = false := Bool.eq_false_iff.mpr (mt strand_iff.mpr h.1)
  simp [PortShape.axialInterval, this, h.2.1, h.2.2]

lemma bit_axialInterval {t d} (h : s.optionalPort t d) : halfInterval d ⊆ s.axialInterval t :=
  match t with
  | none => halfInterval_fullInterval d
  | some _ => (Pin.axialInterval h).ge

lemma axialInterval_fullInterval (s : PortShape) (t) : s.axialInterval t ⊆ fullInterval := by
  cases t
  · exact subset_rfl
  unfold PortShape.axialInterval
  dsimp
  split
  · exact halfInterval_fullInterval _
  · exact subset_rfl

lemma axialInterval_neg (s : PortShape) (t z) :
    -z ∈ s.mirror.axialInterval t ↔ z ∈ s.axialInterval t := by
  have w : -z ∈ fullInterval ↔ z ∈ fullInterval := by
    rw [mem_Ioo, mem_Ioo]; constructor <;> intro <;> constructor <;> linarith
  cases t
  · exact w
  simp only [PortShape.axialInterval, PortShape.mirror]
  split
  · exact halfInterval_neg ..
  · exact w

end

structure PreservesHalfInterval (d : Bool) (f : Manifold.Collars.IncreasingDiffeo) : Prop where
  stays : MapsTo f (halfInterval d) (halfInterval d)
  fixes {z : ℝ} : z ∈ halfInterval d → 1/2 ≤ |z| → f z = z

namespace PreservesHalfInterval

variable {d : Bool} {f g : Manifold.Collars.IncreasingDiffeo}

lemma id (d : Bool) : PreservesHalfInterval d Manifold.Collars.IncreasingDiffeo.refl :=
  ⟨fun _ h => h, fun _ _ => rfl⟩

lemma trans (h : PreservesHalfInterval d f) (k : PreservesHalfInterval d g) :
    PreservesHalfInterval d (f.trans g) :=
  ⟨k.stays.comp h.stays, fun a b => (congrArg g.fn (h.fixes a b)).trans (k.fixes a b)⟩

lemma flip (h : PreservesHalfInterval d f) : PreservesHalfInterval (!d) f.mirror where
  stays := by
    intro z hz
    obtain ⟨x, rfl⟩ := neg_surjective z
    change -f (- -x) ∈ _
    rw [neg_neg, halfInterval_neg]
    exact h.stays ((halfInterval_neg d x).mp hz)
  fixes := by
    intro z hz b
    obtain ⟨x, rfl⟩ := neg_surjective z
    change -f (- -x) = _
    rw [abs_neg] at b
    rw [neg_neg, h.fixes ((halfInterval_neg d x).mp hz) b]

end PreservesHalfInterval

variable {I J : Type}

abbrev ProfileAssignment (I : Type) := InputPort I → Manifold.Collars.IncreasingDiffeo

abbrev InputPort.chamber (x : I → PortShape) (a : InputPort I) :=
  (x a.slot).axialInterval (some a.num)

def StrictlyBefore (x : I → PortShape) (f : ProfileAssignment I) (a b : InputPort I) :=
  ∀ z ∈ a.chamber x, ∀ w ∈ b.chamber x, f a z < f b w

structure OrderedProfiles (x : I → PortShape) (f : ProfileAssignment I) (r : Set ℝ)
    (l : List (InputPort I)) : Prop where
  inside : ∀ a ∈ l, MapsTo (f a) (a.chamber x) r
  preservesHalfInterval : ∀ a ∈ l, ∀ d, a.Pin x d → PreservesHalfInterval d (f a)
  queue : l.Pairwise (StrictlyBefore x f)

def Layout (x : I → PortShape) (s : PortShape) (F : Wiring I) (f : ProfileAssignment I) : Prop :=
  ∀ ⦃t l⦄, F.Line t l → OrderedProfiles x f (s.axialInterval t) l

variable {x : I → PortShape} {y : J → PortShape} {s : PortShape}
  {F : Wiring I} {f g : ProfileAssignment I}

namespace Layout

lemma var (x : I → PortShape) (i : I) :
    Layout x (x i) (Wiring.var x i) (fun _ => .refl) := by
  rintro (_|n) l e
  · cases e
  cases e
  refine ⟨?_, fun _ _ d _ => PreservesHalfInterval.id d, ?_⟩
  · intro a ha
    by_cases h : n < (x i).count
    · simp [Wiring.var, h] at ha
      subst a; exact fun _ z => z
    · simp [Wiring.var, h] at ha
  · by_cases h : n < (x i).count <;> simp [Wiring.var, h]

lemma bare (v : F.Valid x s) (sites : ∀ i ∈ F.used, x i ≠ strand) :
    Layout x s F (fun _ => .refl) := by
  intro t l e
  have pin {a} (h : a ∈ l) : ∃ d, a.Pin x d :=
    ⟨_, sites _ (v.validPort e h).1, (v.validPort e h).2, rfl⟩
  refine ⟨fun a h => ?_, fun _ _ d _ => PreservesHalfInterval.id d,
    (v.order e).imp_of_mem (fun {a b} h k q => ?_)⟩
  · obtain ⟨d, p⟩ := pin h
    rw [InputPort.chamber, Pin.axialInterval p]
    exact bit_axialInterval (v.optionalPort_of_pin e h p)
  · obtain ⟨_|_,pa⟩ := pin h
    · exact (q.1 pa).elim
    obtain ⟨_|_,pb⟩ := pin k
    · unfold StrictlyBefore InputPort.chamber
      rw [Pin.axialInterval pa, Pin.axialInterval pb]
      exact fun _ r _ z => lt_trans r.2 z.1
    · exact (q.2 pb).elim

lemma reflect (w : Layout x s F f) :
    Layout (fun i => (x i).mirror) s.mirror F.mirror (fun a => (f a).mirror) := by
  intro t _ e
  obtain ⟨l, d, rfl⟩ := Wiring.mirror_line.mp e
  have r := w d
  refine ⟨?_, ?_, List.pairwise_reverse.mpr (r.queue.imp ?_)⟩
  · intro a ha z hz
    obtain ⟨u, rfl⟩ := neg_surjective z
    change - f a (- -u) ∈ _
    rw [neg_neg, axialInterval_neg]
    exact r.inside a (List.mem_reverse.mp ha) ((axialInterval_neg ..).mp hz)
  · intro a ha b h
    have g := (r.preservesHalfInterval a (List.mem_reverse.mp ha) (!b) (mirror_pin.mp h)).flip
    simpa only [Bool.not_not] using g
  · intro a b h z hz u hu
    obtain ⟨z, rfl⟩ := neg_surjective z
    obtain ⟨u, rfl⟩ := neg_surjective u
    change - f b (- -z) < - f a (- -u)
    rw [neg_neg, neg_neg, neg_lt_neg_iff]
    exact h u ((axialInterval_neg ..).mp hu) z ((axialInterval_neg ..).mp hz)

lemma focus {r : I → J} {g : ProfileAssignment J} (w : Layout y s (F.map r) g) :
    Layout (fun i => y (r i)) s F (fun a => g (a.map r)) := by
  intro _ _ e
  have l := w (Wiring.line_map r e)
  exact ⟨fun a h => l.inside _ (List.mem_map_of_mem h),
    fun a h => l.preservesHalfInterval _ (List.mem_map_of_mem h),
    by have u := List.pairwise_map.mp l.queue; exact u⟩

end Layout

section
variable {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1)

abbrev mix (t z w : ℝ) := (1-t) * z + t * w

lemma mix_diag (t z : ℝ) : mix t z z = z := by unfold mix; ring

include h

lemma mix_lt {a b c d : ℝ} (u : a < c) (v : b < d) : mix t a b < mix t c d := by
  rcases h.1.eq_or_lt with k|k
  · simpa [mix, ← k]
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left u.le (sub_nonneg.mpr h.2))
      (mul_lt_mul_of_pos_left v k)

lemma mix_mem {z w : ℝ} {r : Set ℝ} (c : Convex ℝ r) (hz : z ∈ r) (hw : w ∈ r) :
    mix t z w ∈ r :=
  c hz hw (sub_nonneg.mpr h.2) h.1 (sub_add_cancel ..)

omit h in
lemma halfInterval_convex (d : Bool) : Convex ℝ (halfInterval d) := by
  cases d <;> apply convex_Ioo

omit h in
lemma axialInterval_convex (s : PortShape) (n) : Convex ℝ (s.axialInterval n) := by
  cases n
  · apply convex_Ioo
  · simp only [PortShape.axialInterval]
    split
    · exact halfInterval_convex _
    · apply convex_Ioo

lemma PreservesHalfInterval.blend {p q : Manifold.Collars.IncreasingDiffeo} {d}
    (a : PreservesHalfInterval d p) (b : PreservesHalfInterval d q) :
    PreservesHalfInterval d (p.blend q t h) where
  stays _ u := mix_mem h (halfInterval_convex d) (a.stays u) (b.stays u)
  fixes := by
    intro z hz k
    change mix _ _ _ = z
    rw [a.fixes hz k, b.fixes hz k, mix_diag]

lemma Layout.blend (a : Layout x s F f) (b : Layout x s F g) :
    Layout x s F (fun i => (f i).blend (g i) t h) := by
  intro _ _ e
  refine ⟨fun i u _ k => mix_mem h (axialInterval_convex ..) ((a e).inside i u k)
      ((b e).inside i u k),
    fun i u d k => PreservesHalfInterval.blend h ((a e).preservesHalfInterval i u d k) ((b e).preservesHalfInterval i u d k),
    ((a e).queue.and (b e).queue).imp fun p z u w k =>
      mix_lt h (p.1 z u w k) (p.2 z u w k)⟩

end

section grafting

variable {G : I → Wiring J}

structure SubstitutionAdapter (G : I → Wiring J) where
  atInputPort : InputPort J → Option (I × Option ℕ)
  hits {i t l} (e : (G i).Line t l) {a} (ha : a ∈ l) : atInputPort a = some (i, t)

lemma substitutionAdapter_exists (v : ∀ i, (G i).Valid y (x i))
    (h : DisjointSupports fun i => (G i).used) :
    Nonempty (SubstitutionAdapter G) := by
  have z (a : InputPort J) :
      ∃ r : Option (I × Option ℕ), ∀ i t l, (G i).Line t l → a ∈ l → r = some (i, t) := by
    by_cases k : ∃ i t l, (G i).Line t l ∧ a ∈ l
    · obtain ⟨i, t, l, e, p⟩ := k
      refine ⟨some (i, t), fun j u m d q => ?_⟩
      obtain rfl := h ((v i).validPort e p).1 ((v j).validPort d q).1
      obtain ⟨rfl, -⟩ := (v i).only e d p q
      rfl
    · exact ⟨none, fun _ _ _ e p => (k ⟨_, _, _, e, p⟩).elim⟩
  choose r hr using z
  exact ⟨⟨r, fun e _ k => hr _ _ _ _ e k⟩⟩

namespace SubstitutionAdapter
open Wiring
variable (C : SubstitutionAdapter G)

def stitch (C : SubstitutionAdapter G) (f : ProfileAssignment I) (g : I → ProfileAssignment J) :
    ProfileAssignment J :=
  fun b =>
    match C.atInputPort b with
    | none => .refl
    | some (i, none) => g i b
    | some (i, some n) => (g i b).trans (f ⟨i,n⟩)

variable (f : ProfileAssignment I) (g : I → ProfileAssignment J)

lemma splice_right {i l} (k : l ∈ (G i).joinsInputs) {b} (h : b ∈ l) :
    C.stitch f g b = g i b := by
  rw [stitch, C.hits (joinsInputs_line k) h]

lemma combine {a b} (h : b ∈ substitutedPort G a) :
    C.stitch f g b = (g a.slot b).trans (f a) := by
  rw [stitch, C.hits (substitutedPort_line G a) h]

end SubstitutionAdapter

lemma OrderedProfiles.congr {l r} (w : OrderedProfiles x f r l) (h : ∀ a ∈ l, g a = f a) :
    OrderedProfiles x g r l where
  inside a ha := by rw [h a ha]; exact w.inside a ha
  preservesHalfInterval a ha := by rw [h a ha]; exact w.preservesHalfInterval a ha
  queue := w.queue.imp_of_mem fun {a b} ha hb k => by
    unfold StrictlyBefore; rw [h a ha, h b hb]; exact k

open Wiring in
lemma Layout.stitch {g : I → ProfileAssignment J} (w : Layout x s F f)
    (z : ∀ i, Layout y (x i) (G i) (g i)) (v : ∀ i, (G i).Valid y (x i))
    (C : SubstitutionAdapter G) :
    Layout y s (F.sub G) (C.stitch f g) := by
  have e (a : InputPort I) : OrderedProfiles y (g a.slot) (a.chamber x) (substitutedPort G a) :=
    z a.slot (substitutedPort_line G a)
  intro t l k
  rcases sub_line.mp k with ⟨l,d,rfl⟩ | ⟨rfl,i,-,k⟩
  · refine ⟨?_, ?_, List.pairwise_flatMap.mpr ⟨?_, ?_⟩⟩
    · intro b h
      obtain ⟨a, u, h⟩ := List.mem_flatMap.mp h
      rw [C.combine _ _ h]
      exact ((w d).inside a u).comp ((e a).inside b h)
    · intro b h r p
      obtain ⟨a, u, h⟩ := List.mem_flatMap.mp h
      rw [C.combine _ _ h]
      exact ((e a).preservesHalfInterval b h r p).trans
        ((w d).preservesHalfInterval a u r ((v a.slot).optionalPort_of_pin (substitutedPort_line G a) h p))
    · intro a _
      exact (e a).queue.imp_of_mem fun {b c} hb hc h => by
        unfold StrictlyBefore
        rw [C.combine _ _ hb, C.combine _ _ hc]
        exact fun _ j _ k => (f a).strict (h _ j _ k)

    · exact (w d).queue.imp fun {a a'} h b hb b' hb' => by
        unfold StrictlyBefore
        rw [C.combine _ _ hb, C.combine _ _ hb']
        exact fun _ j _ k => h _ ((e a).inside b hb j) _ ((e a').inside b' hb' k)
  · exact (z i (joinsInputs_line k)).congr (fun _ h => C.splice_right _ _ k h)

end grafting

private lemma left_squeeze :
    ∃ f : Manifold.Collars.IncreasingDiffeo, PreservesHalfInterval true f ∧ ∀ z ∈ halfInterval true,
      f z < -(1/4) := by
  have r :
      Manifold.Collars.IncreasingDiffeo.refl (-(1/2)) < (Manifold.Collars.IncreasingDiffeo.translate
          (-(1/4))) 0 := by
    change -(1/2 : ℝ) < 0 + _; norm_num
  obtain ⟨f, l, u⟩ := Manifold.Collars.IncreasingDiffeo.splice' _ _ (by norm_num) r
  have a : f (-1) = -1 := l _ (by norm_num)
  have b : f 0 = -(1/4) := (u _ le_rfl).trans (zero_add _)
  have h (z) (hz : z ∈ halfInterval true) : f z < -(1/4) := b ▸ f.strict hz.2
  refine ⟨f, ⟨fun z hz => ⟨a ▸ f.strict hz.1, (h z hz).trans (by norm_num)⟩,
    fun {z} hz w => l z ?_⟩, h⟩
  rw [abs_of_neg hz.2] at w
  linarith

private lemma right_squeeze :
    ∃ f : Manifold.Collars.IncreasingDiffeo, PreservesHalfInterval false f ∧ ∀ z ∈
      halfInterval false, 1/4 < f z :=
  let ⟨p, left, k⟩ := left_squeeze
  ⟨p.mirror, left.flip, fun z hz => by
    change _ < -p (-z)
    have v := k (-z) ((halfInterval_neg false z).mpr hz)
    linarith⟩

private lemma gap (s : PortShape) (t) :
    ∃ c d : ℝ, c < d ∧ Ioo c d ⊆ s.axialInterval t ∩ Ioo (-(1/4)) (1/4) := by
  have leftcase (k : halfInterval true ⊆ s.axialInterval t) :
      Ioo (-(1/4)) 0 ⊆ s.axialInterval t ∩ Ioo (-(1/4)) (1/4) :=
    subset_inter ((Ioo_subset_Ioo (by norm_num) le_rfl).trans k)
      (Ioo_subset_Ioo le_rfl (by norm_num))
  have either : halfInterval true ⊆ s.axialInterval t ∨ halfInterval false ⊆ s.axialInterval t := by
    cases t
    · exact Or.inl (halfInterval_fullInterval _)
    simp only [PortShape.axialInterval]
    split
    · generalize s.outgoing _ = d
      cases d
      · exact Or.inr subset_rfl
      · exact Or.inl subset_rfl
    · exact Or.inl (halfInterval_fullInterval _)
  rcases either with k|k
  · exact ⟨_, _, by norm_num, leftcase k⟩
  · exact ⟨0,1/4,by norm_num,
      subset_inter ((Ioo_subset_Ioo le_rfl (by norm_num)).trans k)
        (Ioo_subset_Ioo (by norm_num) le_rfl)⟩

private lemma pack (x : I → PortShape) {l : List (InputPort I)} (nd : l.Nodup)
    {c d : ℝ} (p : c < d) :
    ∃ f : ProfileAssignment I, (∀ a ∈ l, MapsTo (f a) (a.chamber x) (Ioo c d)) ∧
      l.Pairwise (StrictlyBefore x f) := by

  classical
  induction l generalizing c with
  | nil => exact ⟨fun _ => .refl, (fun _ h => by cases h), List.Pairwise.nil⟩
  | cons a l ih =>
    obtain ⟨m, u, v⟩ := exists_between p
    obtain ⟨no, n⟩ := List.nodup_cons.mp nd
    obtain ⟨f, inB, t⟩ := ih n v
    obtain ⟨g, left, right⟩ :=
      Manifold.Collars.IncreasingDiffeo.through (by norm_num : (-1 : ℝ) < 1) u
    let F := Function.update f a g
    have inA : MapsTo (F a) (a.chamber x) (Ioo c m) := by
      rw [show F a = g from Function.update_self ..]
      exact fun _ h => (g.maps_Ioo left right _).mpr (axialInterval_fullInterval _ _ h)
    have eq {b} (h : b ∈ l) : F b = f b :=
      Function.update_of_ne (fun e : b = a => no (e ▸ h)) ..
    refine ⟨F, ?_, List.pairwise_cons.mpr ⟨?_, t.imp_of_mem ?_⟩⟩
    · intro b h
      rcases List.mem_cons.mp h with rfl|k
      · exact inA.mono_right (Ioo_subset_Ioo le_rfl v.le)
      rw [eq k]
      exact (inB b k).mono_right (Ioo_subset_Ioo u.le le_rfl)
    · intro b h z hz w hw
      rw [eq h]
      exact (inA hz).2.trans (inB b h hw).1
    · intro b b' h h' k
      unfold StrictlyBefore
      rw [eq h, eq h']
      exact k

private lemma make_orderedProfiles (v : F.Valid x s) {t l} (e : F.Line t l) :
    ∃ f, OrderedProfiles x f (s.axialInterval t) l := by
  obtain ⟨_, _, p, r⟩ := gap s t
  obtain ⟨f, inB, q⟩ := pack x (v.nodup e) p
  have adjust (a) : ∃ g : Manifold.Collars.IncreasingDiffeo, a ∈ l →
      MapsTo g (a.chamber x) (s.axialInterval t) ∧
      (∀ d, a.Pin x d → PreservesHalfInterval d g) ∧
      (¬a.Pin x false → ∀ z ∈ a.chamber x, g z ≤ f a z) ∧
      (¬a.Pin x true → ∀ z ∈ a.chamber x, f a z ≤ g z) := by
    by_cases L : a.Pin x true
    · obtain ⟨g, hem, b⟩ := left_squeeze
      have w := Pin.axialInterval L
      refine ⟨g, fun h => ⟨?_, fun d k => (Pin.unique L k) ▸ hem,
        fun _ z hz => le_of_lt ((b _ (w ▸ hz)).trans (r (inB a h hz)).2.1),
        fun k => (k L).elim⟩⟩
      rw [InputPort.chamber, w]
      exact hem.stays.mono_right (bit_axialInterval (v.optionalPort_of_pin e h L))
    by_cases R : a.Pin x false
    · obtain ⟨g, hem, b⟩ := right_squeeze
      have w := Pin.axialInterval R
      refine ⟨g, fun h => ⟨?_, fun d k => (Pin.unique R k) ▸ hem,
        fun k => (k R).elim,
        fun _ z hz => le_of_lt ((r (inB a h hz)).2.2.trans (b _ (w ▸ hz)))⟩⟩
      rw [InputPort.chamber, w]
      exact hem.stays.mono_right (bit_axialInterval (v.optionalPort_of_pin e h R))

    refine ⟨f a, fun h => ⟨fun _ hz => (r (inB a h hz)).1, ?_,
      fun _ _ _ => le_rfl, fun _ _ _ => le_rfl⟩⟩
    rintro (_|_) k
    · exact (R k).elim
    · exact (L k).elim
  choose g hg using adjust
  refine ⟨g, fun a h => (hg a h).1, fun a h => (hg a h).2.1,
    (q.and (v.order e)).imp_of_mem ?_⟩
  intro a b h k r z hz w hw
  exact lt_of_le_of_lt ((hg a h).2.2.1 r.2.1 _ hz)
    (lt_of_lt_of_le (r.1 z hz w hw) ((hg b k).2.2.2 r.2.2 _ hw))

lemma Layout.exists_profileAssignment (v : F.Valid x s) : ∃ f, Layout x s F f := by
  choose g hg using fun t l (e : F.Line t l) => make_orderedProfiles v e
  have u (a) : ∃ p, ∀ t l (e : F.Line t l), a ∈ l → p = g t l e a := by
    by_cases k : F.ValidPort x a
    · obtain ⟨t, l, e, h⟩ := v.locate k
      refine ⟨g t l e a, fun _ _ i j => ?_⟩
      obtain ⟨rfl, rfl⟩ := v.only e i h j
      rfl
    · exact ⟨.refl, fun _ _ i j => (k (v.validPort i j)).elim⟩

  choose f hf using u
  exact ⟨f, fun t l e => (hg t l e).congr (fun a => hf a t l e)⟩

end

end OAI.Geometry.Skein.WeightedTangle.PortAction
