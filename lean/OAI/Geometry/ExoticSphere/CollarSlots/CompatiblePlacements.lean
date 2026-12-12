import OAI.Geometry.ExoticSphere.CollarSlots.CuffCoordinates
import OAI.Geometry.ExoticSphere.SlotAction.GluingSquare

/-!
The placement conditions for slots are stable under composition and admit simultaneous geometric
realizations.
-/

/-! Geometric realization of `SlotAction` ops. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace CollarSlots

open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting Manifold.TorusGluing
open Incidence
open Decomposition SlotAction

variable {r : HeightSplitting} {p : SeamDecomposition r} {O : WestComplement p}

open OAI.CategoryTheory.DG (DisjointSupports)

variable {I J : Type} {a : I → Color} {b : Color}

abbrev slotInterval (a : Color) (s : Slot) :=
  openSlot a (port a s)

abbrev HeightMaps (I : Type) := I → Slot → ℝ → ℝ

/-- Strict separation on lanes. -/
def InOrder (q : SlotOperation a b) (f : HeightMaps I) : Prop :=
  ∀ s, (q.slotWord s).Pairwise fun x y =>
    ∀ v ∈ slotInterval (a x.1) s, ∀ w ∈ slotInterval (a y.1) s, f x.1 s v < f y.1 s w

/-- Partial placements, one per used input. -/
abbrev SlotPlacements (O : WestComplement p) (q : SlotOperation a b) :=
  (i : I) → i ∈ q.used → Manifold.Collars.OrientedEmbedding (chamberSpace O (a i)) (chamberSpace O b)

namespace SlotAtlas
variable (W : SlotAtlas O)

structure RealizesOrderedSlots (q : SlotOperation a b) (e : SlotPlacements O q) (f : HeightMaps I) :
    Prop where
  realizesSlot {i s t} (h : (i, t) ∈ q.slotWord s) :
    W.RealizesSlot (a i) b (port (a i) s) s t (f i s) (e i (q.used_mem h))
  order : InOrder q f

def OrderedPlacements (q : SlotOperation a b) (e : SlotPlacements O q) : Prop :=
  ∃ f, W.RealizesOrderedSlots q e f

end SlotAtlas

theorem order_or {α : Type*} {l : List α} {x y : α}
    (h : x ∈ l) (k : y ∈ l) (ne : x ≠ y) :
    (∀ {R : α → α → Prop}, l.Pairwise R → R x y) ∨
    (∀ {R : α → α → Prop}, l.Pairwise R → R y x) := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp h
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp k
  rcases lt_or_gt_of_ne (mt (congrArg l.get) ne) with lt|gt
  · exact .inl fun g => g.rel_get_of_lt lt
  · exact .inr fun g => g.rel_get_of_lt gt

lemma same_turn {q : SlotOperation a b} {i s t u}
    (h : (i, t) ∈ q.slotWord s) (k : (i, u) ∈ q.slotWord s) :
    t = u := by
  by_contra n
  have pw := List.pairwise_map.mp (q.nodup s)
  rcases order_or h k (mt (congrArg Prod.snd) n) with w|w <;> exact w pw rfl

namespace SlotAtlas
variable {W : SlotAtlas O} {q : SlotOperation a b} {e : SlotPlacements O q} {i : I}
  {f : HeightMaps I}

lemma OrderedPlacements.core (h : W.OrderedPlacements q e) (hi : i ∈ q.used) {x j y}
    (hc : W.pointLabel (a i) x = .core j y) :
    W.pointLabel b ((e i hi).f x) = .core j y := by
  obtain ⟨_, hf⟩ := h
  obtain ⟨_, _, h⟩ := hi
  exact (hf.realizesSlot h).core hc

lemma OrderedPlacements.of_core (h : W.OrderedPlacements q e) (hi : i ∈ q.used) {x j y}
    (hc : W.pointLabel b ((e i hi).f x) = .core j y) :
    W.pointLabel (a i) x = .core j y := by
  have v := W.pointLabel_valid (a i) x
  cases g : W.pointLabel (a i) x with
  | core => exact (h.core hi g).symm.trans hc
  | tube =>
    obtain ⟨_, hf⟩ := h
    rw [g] at v
    obtain ⟨_, _, k, rfl⟩ := q.port_use hi v.1
    rw [(hf.realizesSlot k).tube g] at hc
    contradiction

lemma RealizesOrderedSlots.of_tube (h : W.RealizesOrderedSlots q e f) (hi : i ∈ q.used) {x s z w}
    (hc : W.pointLabel b ((e i hi).f x) = .tube s z w) :
    ∃ t, (i, t) ∈ q.slotWord s ∧ w ∈ f i s '' slotInterval (a i) s := by
  have v := W.pointLabel_valid (a i) x
  cases g : W.pointLabel (a i) x with
  | core =>
    have : W.OrderedPlacements q e := ⟨_, h⟩
    rw [this.core hi g] at hc
    contradiction
  | tube =>
    rw [g] at v
    obtain ⟨_, _, k, rfl⟩ := q.port_use hi v.1
    cases hc.symm.trans ((h.realizesSlot k).tube g)
    exact ⟨_, k, _, v.2, rfl⟩

lemma OrderedPlacements.disjoint (h : W.OrderedPlacements q e) {j} (ne : i ≠ j)
    (hi : i ∈ q.used) (hj : j ∈ q.used) :
    Disjoint (range (e i hi).f) (range (e j hj).f) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, eq⟩
  cases g : W.pointLabel b ((e i hi).f x) with
  | core =>
    have vi := W.pointLabel_valid (a i) x
    have vj := W.pointLabel_valid (a j) y
    rw [h.of_core hi g] at vi
    rw [h.of_core hj ((congrArg _ eq).trans g)] at vj
    exact ne (q.sole hi hj vi.1 vj.1)
  | tube s _ _ =>
    obtain ⟨_, hf⟩ := h
    obtain ⟨_, ki, v, hv, rfl⟩ := hf.of_tube hi g
    obtain ⟨_, kj, w, hw, e⟩ := hf.of_tube hj ((congrArg _ eq).trans g)
    rcases order_or ki kj (mt (congrArg Prod.fst) ne) with o|o
    · exact (o (hf.order s) _ hv _ hw).ne e.symm
    · exact (o (hf.order s) _ hw _ hv).ne e

end SlotAtlas

lemma translated {x y l r : ℝ} (h : x < y) (k : l < r) :
    ∃ d : Manifold.Collars.IncreasingDiffeo, MapsTo d (Ioo x y) (Ioo l r) ∧
      (x = l → d.fn =ᶠ[𝓝 x] id) ∧ (y = r → d.fn =ᶠ[𝓝 y] id) := by
  have ex : Manifold.Collars.IncreasingDiffeo.translate (l-x) x = l := by
    change x+(l-x) = l; ring
  have ey : Manifold.Collars.IncreasingDiffeo.translate (r-y) y = r := by
    change y+(r-y) = r; ring
  obtain ⟨d, a, b, ha, hb, L, R⟩ := (Manifold.Collars.IncreasingDiffeo.translate (l-x)).splice
    (Manifold.Collars.IncreasingDiffeo.translate (r-y)) h (by rw [ex, ey]; exact k)

  refine ⟨d, fun _ => (d.maps_Ioo ((L _ ha.le).trans ex)
    ((R _ hb.le).trans ey) _).mpr, ?_, ?_⟩
  · rintro rfl
    filter_upwards [eventually_lt_nhds ha] with z hz
    exact (L z hz.le).trans (by simp [Manifold.Collars.IncreasingDiffeo.translate])
  · rintro rfl
    filter_upwards [eventually_gt_nhds hb] with z hz
    exact (R z hz.le).trans (by simp [Manifold.Collars.IncreasingDiffeo.translate])

private lemma blocks {is : List I} (nodup : is.Nodup) {x y : ℝ} (h : x < y) :
    ∃ l r : I → ℝ,
      (∀ i ∈ is, x ≤ l i ∧ l i < r i ∧ r i ≤ y) ∧
      (∀ i, is.head? = some i → x = l i) ∧
      (∀ i, is.getLast? = some i → y = r i) ∧
      is.Pairwise fun i j => r i ≤ l j := by
  classical
  by_cases e : is = []
  · subst is; exact ⟨0, 0, by simp⟩
  have len : 0 < (is.length : ℝ) := by
    exact_mod_cast List.length_pos_iff.mpr e
  obtain ⟨d, h0, hn⟩ := Manifold.Collars.IncreasingDiffeo.through len h
  rw [← h0, ← hn]
  refine ⟨fun i => d (is.idxOf i), fun i => d (is.idxOf i + 1), ?_, ?_, ?_, ?_⟩
  · intro i hi
    have lt := List.idxOf_lt_length_iff.mpr hi
    exact ⟨d.mono (by positivity), d.strict (by simp), d.mono (by exact_mod_cast lt)⟩

  · intro i hi
    rw [List.head?_eq_getElem?, List.getElem?_eq_some_iff] at hi
    obtain ⟨_, rfl⟩ := hi
    dsimp only
    rw [nodup.idxOf_getElem, Nat.cast_zero]
  · intro i hi
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_some_iff] at hi
    obtain ⟨_, rfl⟩ := hi
    dsimp only
    rw [nodup.idxOf_getElem, Nat.cast_sub (by omega), Nat.cast_one, sub_add_cancel]
  · rw [List.pairwise_iff_getElem]
    intro i j _ _ lt
    dsimp only
    rw [nodup.idxOf_getElem, nodup.idxOf_getElem]
    apply d.mono
    exact_mod_cast lt

private lemma one_fit (q : SlotOperation a b) {i s t} (h : (i, t) ∈ q.slotWord s)
    {l r : ℝ} (k : left b s ≤ l ∧ l < r ∧ r ≤ right b s)
    (L : (q.slotWord s).head? = some (i, t) → left b s = l)
    (R : (q.slotWord s).getLast? = some (i, t) → right b s = r) :
    ∃ d, Admissible (a i) b (port (a i) s) s t d ∧ MapsTo d (slotInterval (a i) s) (Ioo l r) := by
  have sub : Ioo l r ⊆ openSlot b s := Ioo_subset_Ioo k.1 k.2.2
  have dest := q.dest h
  by_cases e : a i = .band
  · rw [e]
    obtain ⟨d, hl, hr⟩ :=
      Manifold.Collars.IncreasingDiffeo.through (show (-1 : ℝ) < 1 by norm_num) k.2.1
    let g (x : ℝ) := d (t.det * x)

    have run : CompatibleHeight t g := by
      have := (CompatibleHeight.profile det_unit d).comp (CompatibleHeight.turn t)
      rwa [TorusMatrix.left_one] at this
    have m : MapsTo g Band (Ioo l r) := by
      rintro x ⟨h₁, h₂⟩
      apply (d.maps_Ioo hl hr _).mpr
      rcases det_sign t with h|h <;> rw [h] <;> constructor <;> norm_num <;> linarith
    exact ⟨g, .torusCylinder dest run (fun _ hx => sub (m hx)), m⟩
  obtain ⟨src, rfl⟩ := q.fixed e h
  simp only [slotInterval, port_eq src]
  obtain ⟨d, m, mL, mR⟩ := translated (depths (a i) s).2.1 k.2.1
  have u := q.used_mem h
  refine ⟨d, ⟨src, dest, .profile det_unit d,
    fun _ hx => sub (m hx), fun _ => ⟨rfl, rfl⟩, ?_, ?_⟩, m⟩
  · intro lo
    have ee := (left_root _ _).mpr lo
    refine ⟨q.core u lo, ?_⟩
    rw [← ee]
    exact mL (ee.trans (((left_root _ _).mpr (q.core u lo)).symm.trans (L (q.low u lo))))
  · intro hi
    have ee := (right_root src).mpr hi
    refine ⟨q.core u hi, ?_⟩
    rw [← ee]
    exact mR (ee.trans (((right_root dest).mpr (q.core u hi)).symm.trans (R (q.high u hi))))

private lemma all_fit (q : SlotOperation a b) :
    ∃ f : HeightMaps I, InOrder q f ∧ ∀ i s t, (i, t) ∈ q.slotWord s →
      Admissible (a i) b (port (a i) s) s t (f i s) := by

  choose l r k L R o using fun s => blocks (q.nodup s) (depths b s).2.1
  have claim (i : I) (s : Slot) :
      ∃ d, ∀ t, (i, t) ∈ q.slotWord s →
        Admissible (a i) b (port (a i) s) s t d ∧ MapsTo d (slotInterval (a i) s) (Ioo (l s i) (r s i)) := by
    by_cases h : ∃ t, (i, t) ∈ q.slotWord s
    · obtain ⟨t, h⟩ := h
      obtain ⟨d, hf⟩ := one_fit q h (k s i (List.mem_map.mpr ⟨_, h, rfl⟩))
        (fun eq => L s i (by rw [List.head?_map, eq]; rfl))
        (fun eq => R s i (by rw [List.getLast?_map, eq]; rfl))
      exact ⟨d, fun _ h' => (same_turn h h') ▸ hf⟩
    exact ⟨id, fun t h' => (h ⟨t, h'⟩).elim⟩
  choose f hf using claim
  refine ⟨f, ?_, fun i s t h => (hf i s t h).1⟩
  intro s
  apply (List.pairwise_map.mp (o s)).imp_of_mem
  rintro ⟨i, t⟩ ⟨j, u⟩ h k' le v hv w hw
  exact ((hf _ _ _ h).2 hv).2.trans (lt_of_le_of_lt le ((hf _ _ _ k').2 hw).1)

namespace SlotAtlas
variable (W : SlotAtlas O)

lemma exists_orderedPlacements (q : SlotOperation a b) :
    ∃ e, W.OrderedPlacements q e := by
  obtain ⟨f, o, hf⟩ := all_fit q
  have claim : ∀ i ∈ q.used,
      ∃ e, ∀ s t, (i, t) ∈ q.slotWord s →
        W.RealizesSlot (a i) b (port (a i) s) s t (f i s) e := by
    intro i hi
    by_cases g : a i = .band
    · rw [g]
      obtain ⟨s, t, h⟩ := hi
      have fit := hf i s t h
      rw [g] at fit
      refine ⟨W.reparametrizeTube fit, ?_⟩
      intro _ _ h'
      obtain rfl := q.band g h h'
      obtain rfl := same_turn h h'
      exact W.reparametrizeTube_realizesSlot fit
    let d : Reparametrization (a i) b :=
      ⟨f i, fun s hs => by simpa only [port_eq hs] using hf i s 1 (q.member g hi hs)⟩
    refine ⟨W.stretch d, ?_⟩
    intro s t h
    obtain ⟨hs, rfl⟩ := q.fixed g h
    rw [port_eq hs]
    exact W.stretch_realizesSlot d hs
  choose e he using claim
  exact ⟨e, f, fun h => he _ _ _ _ h, o⟩

end SlotAtlas

/-! ## Closure -/

lemma SlotAtlas.orderedPlacements_var (W : SlotAtlas O) (a : I → Color) (i : I)
    {e : SlotPlacements O (SlotOperation.var a i)}
    (unit : ∀ h, e i h = .refl _) :
    W.OrderedPlacements (SlotOperation.var a i) e := by
  refine ⟨fun _ _ => id, ?_, ?_⟩
  · intro j s t h
    have hs := (SlotOperation.var a i).dest h
    have hh := h
    rw [SlotOperation.slotWord_var, ite_eq_left hs, List.mem_singleton, Prod.mk.injEq] at hh
    obtain ⟨rfl, rfl⟩ := hh
    rw [unit, port_eq hs]
    exact W.realizesSlot_refl hs
  · intro s
    rw [SlotOperation.slotWord_var]
    split <;> simp

variable {z : J → Color}

lemma via_used {q : SlotOperation a b} {g : ∀ i, SlotOperation z (a i)}
    {hg : DisjointSupports fun i => (g i).used} {i j}
    (hi : i ∈ q.used) (hj : j ∈ (g i).used) :
    j ∈ (q.sub g hg).used :=
  (q.uses_substitutedWord g).mpr ⟨i, hi, hj⟩

lemma via_port {g : ∀ i, SlotOperation z (a i)} {i j s}
    (hj : j ∈ (g i).used) :
    port (z j) s = port (z j) (port (a i) s) := by
  by_cases e : z j = .band
  · rw [e]; rfl
  rw [show port (a i) s = s from ite_eq_right ((g i).dest_nonP hj e)]

lemma via_slotInterval {g : ∀ i, SlotOperation z (a i)} {i j s v}
    (hj : j ∈ (g i).used) (hv : v ∈ slotInterval (z j) s) :
    v ∈ slotInterval (z j) (port (a i) s) := by
  rw [slotInterval, ← via_port hj]; exact hv

namespace SlotAtlas
variable {W : SlotAtlas O} {q : SlotOperation a b} {g : ∀ i, SlotOperation z (a i)}
  {e : SlotPlacements O q} {d : ∀ i, SlotPlacements O (g i)}
  {hg : DisjointSupports fun i => (g i).used} {c : SlotPlacements O (q.sub g hg)}

lemma OrderedPlacements.sub (hq : W.OrderedPlacements q e)
    (hd : ∀ i, W.OrderedPlacements (g i) (d i))
    (law : ∀ {i j} hi hj, c j (via_used hi hj) = (d i j hj).comp (e i hi)) :
    W.OrderedPlacements (q.sub g hg) c := by
  obtain ⟨f, hq⟩ := hq
  choose k hd using hd
  have claim (j : J) :
      ∃ l : Slot → ℝ → ℝ, ∀ i, j ∈ (g i).used → ∀ s,
        l s = f i s ∘ k i j (port (a i) s) := by
    by_cases h : ∃ i, j ∈ (g i).used
    · obtain ⟨i, h⟩ := h
      exact ⟨fun s => f i s ∘ k i j (port (a i) s), fun i' h' => by obtain rfl := hg h h'; intro; rfl⟩
    exact ⟨fun _ => id, fun i hi => (h ⟨i, hi⟩).elim⟩
  choose l hl using claim
  refine ⟨l, ?_, ?_⟩

  · intro j s t h
    obtain ⟨i, t, hi, u, hj, rfl⟩ := (q.mem_substitutedWord g).mp h
    have v := (g i).used_mem hj
    rw [law (q.used_mem hi) v, hl j i v, via_port v]
    exact (hq.realizesSlot hi).comp ((hd i).realizesSlot hj)
  intro s
  rw [SlotOperation.slotWord_sub, relabel, List.pairwise_flatMap]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, t⟩ hi
    have run := (hq.realizesSlot hi).admissible.compatible
    have o := (hd i).order (port (a i) s)
    dsimp only
    rw [twist, List.pairwise_map]
    rcases det_sign t with e|e
    · rw [ite_eq_right (by simp [rev, e])]
      apply o.imp_of_mem
      rintro ⟨j, u⟩ ⟨j', u'⟩ h h' lt v hv w hw
      have x := (g i).used_mem h
      have y := (g i).used_mem h'
      dsimp only
      rw [hl _ _ x, hl _ _ y]
      exact run.mono e (lt _ (via_slotInterval x hv) _ (via_slotInterval y hw))
    · rw [ite_eq_left (by simp [rev, e]), List.pairwise_reverse]
      apply o.imp_of_mem
      rintro ⟨j, u⟩ ⟨j', u'⟩ h h' lt w hw v hv
      have x := (g i).used_mem h
      have y := (g i).used_mem h'
      dsimp only
      rw [hl _ _ x, hl _ _ y]
      exact run.anti e (lt _ (via_slotInterval x hv) _ (via_slotInterval y hw))

  · apply (hq.order s).imp
    rintro ⟨i, t⟩ ⟨i', t'⟩ lt ⟨j, u⟩ h ⟨j', u'⟩ h' v hv w hw
    obtain ⟨_, h, _⟩ := (mem_twist ..).mp h
    obtain ⟨_, h', _⟩ := (mem_twist ..).mp h'
    have x := (g i).used_mem h
    have y := (g i').used_mem h'
    dsimp only
    rw [hl _ _ x, hl _ _ y]
    exact lt _ (((hd i).realizesSlot h).admissible.maps (via_slotInterval x hv))
      _ (((hd i').realizesSlot h').admissible.maps (via_slotInterval y hw))

end SlotAtlas

end CollarSlots

end

end OAI.Geometry.ExoticSphere

/-! ## Common square of placements -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace CollarSlots

open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting Manifold.TorusGluing
open Incidence
open Decomposition SlotAction

variable {r : HeightSplitting} {p : SeamDecomposition r} {O : WestComplement p}

open Leg

namespace SlotSquare

lemma exists_open :
    ∃ d : Manifold.Collars.IncreasingDiffeo, (∀ x : ℝ, x ≤ 1/2 → d x = x - 1/2) ∧
      ∀ x : ℝ, 2/3 ≤ x → d x = x :=
  (Manifold.Collars.IncreasingDiffeo.translate (-(1/2))).splice' .refl (by norm_num)
    (by norm_num [Manifold.Collars.IncreasingDiffeo.translate, Manifold.Collars.IncreasingDiffeo.refl])

/-- Joint depth reparametrization (through seam). -/
def shiftLowerHalf := exists_open.choose

lemma shiftLowerHalf_of_le (v) (h : v ≤ 1/2) : shiftLowerHalf v = v - 1/2 :=
  exists_open.choose_spec.1 v h

lemma shiftLowerHalf_of_ge (v) (h : 2/3 ≤ v) : shiftLowerHalf v = v :=
  exists_open.choose_spec.2 v h

def shiftActiveUpper (b : Bool) (s : Slot) : Manifold.Collars.IncreasingDiffeo :=
  if hi s ∈ live b then shiftLowerHalf else .refl

/-- Right side real profile in slot coordinates. -/
def stretch (b : Bool) (s : Slot) : ℝ → ℝ :=
  bend (hi s) s (shiftActiveUpper b s) ∘ bend (lo s) s shiftLowerHalf

lemma stretch_runs (b s) : CompatibleHeight 1 (stretch b s) :=
  (bend_runs (hi s) s (shiftActiveUpper b s)).comp (bend_runs _ _ _)

lemma stretch_west (b s w) (h : w ≤ 0) :
    stretch b s w = shiftLowerHalf (w+1) - 1 := by
  simp only [stretch, bend, comp_apply, fromJoint, toJoint, ite_eq_right (lo_lt s).ne, ite_eq_left]
  have k : shiftLowerHalf (w+1) ≤ 1 := by
    simpa only [shiftLowerHalf_of_ge 1 (by norm_num)] using shiftLowerHalf.mono (show w+1 ≤ 1 by linarith)
  have same : ∀ x, 2/3 ≤ x → shiftActiveUpper b s x = x := by
    unfold shiftActiveUpper; split; exact shiftLowerHalf_of_ge; intros; rfl
  rw [same _ (by linarith)]
  ring

lemma stretch_east (b s w) (h : 0 ≤ w) :
    stretch b s w = 1 - shiftActiveUpper b s (1-w) := by
  simp only [stretch, bend, comp_apply, fromJoint, toJoint, ite_eq_right (lo_lt s).ne, ite_eq_left]
  rw [shiftLowerHalf_of_ge _ (by linarith), add_sub_cancel_right]

lemma stretch_foot {b} (a : SlotAction.Incidence b) (v : ℝ) (h : v ≤ 1) :
    stretch b a.s (fromJoint a.i a.s v) = fromJoint a.i a.s (shiftLowerHalf v) := by
  rcases a.touch with l|r
  · rw [fromJoint, ite_eq_left l, fromJoint, ite_eq_left l,
      stretch_west _ _ _ (by linarith),sub_add_cancel]
  · have e := mt (fun e => Eq.trans e r.symm) (lo_lt a.s).ne
    rw [fromJoint, ite_eq_right e, fromJoint, ite_eq_right e,
      stretch_east _ _ _ (by linarith), sub_sub_cancel,
      shiftActiveUpper, ite_eq_left (r.symm ▸ a.i.prop)]

lemma stretchFit (b s) : Admissible .band (.ambient b) 0 s 1 (stretch b s) := by
  refine Admissible.torusCylinder trivial (stretch_runs ..) ?_

  rintro w ⟨l, r⟩
  have mono := (stretch_runs b s).mono det_unit
  constructor
  · apply lt_of_le_of_lt _ (mono l)
    rw [stretch_west _ _ _ (by norm_num), shiftLowerHalf_of_le _ (by norm_num)]
    norm_num [left, collarLength]
  · apply lt_of_lt_of_le (mono r)
    rw [stretch_east _ _ _ (by norm_num), shiftActiveUpper]
    split
    · next h =>
      rw [(right_root (c := .ambient b) (s := s) trivial).mpr h, shiftLowerHalf_of_le _ (by norm_num)]
      norm_num [collarLength]
    · cases b
      · by_cases e : hi s = 3 <;> norm_num [right, e, Manifold.Collars.IncreasingDiffeo.refl, collarLength]
      · norm_num [right, Manifold.Collars.IncreasingDiffeo.refl, collarLength]

def front : Manifold.Collars.IncreasingDiffeo := .affine (1/4) (1/4) (by norm_num)

lemma front_mem {w} (hw : w ∈ Band) : front w ∈ Ioo (0 : ℝ) (1/2) := by
  obtain ⟨l, r⟩ := hw; constructor <;> dsimp [front, Manifold.Collars.IncreasingDiffeo.affine] <;> linarith

def head {b} (a : SlotAction.Incidence b) := fromJoint a.i a.s ∘ front

lemma headFit {b} (a : SlotAction.Incidence b) :
    Admissible .band .band 0 0 (flip a.i a.s) (head a) := by
  have run := (compatibleHeight_fromJoint a.i a.s).comp (CompatibleHeight.profile det_unit front)
  rw [TorusMatrix.right_one] at run
  refine Admissible.torusCylinder rfl run ?_
  intro w hw
  apply (slot_iff _ _ _).mpr
  obtain ⟨l, r⟩ := front_mem hw
  exact ⟨l, by linarith⟩

lemma head_pair {b} (s h) {v w} (hv : v ∈ Band) (hw : w ∈ Band) :
    head (Incidence.low b s) v < head (Incidence.high b s h) w := by

  change fromJoint (lo s) s (front v) < fromJoint (hi s) s (front w)
  rw [fromJoint, fromJoint, ite_eq_left rfl, ite_eq_right (lo_lt s).ne]
  linarith [(front_mem hv).2, (front_mem hw).2]

lemma extend_halfPipe {b} (a : SlotAction.Incidence b) {w} (hw : w ∈ Band) :
    stretch b a.s (head a w) = halfTorusCylinder a.i a.s w := by
  obtain ⟨l, r⟩ := front_mem hw
  rw [head, comp_apply, stretch_foot a _ (by linarith), shiftLowerHalf_of_le _ r.le, halfTorusCylinder]
  congr 1
  dsimp [front, Manifold.Collars.IncreasingDiffeo.affine]
  ring

lemma mem_incident_arms (b i a) :
    a ∈ (GluingSquare.vertexOperation b i).includeColors.used ↔ a.i = i := by
  rw [VertexOperation.used_includeColors]
  exact GluingSquare.used_vertexOperation _

lemma here_arm (b i a) (h : a ∈ (GluingSquare.vertexOperation b i).includeColors.used) :
    Incident i.val a.s :=
  (mem_incident_arms b i a).mp h ▸ a.touch

end SlotSquare

namespace SlotAtlas

open SlotSquare
variable (W : SlotAtlas O)

def upper {b} (a : SlotAction.Incidence b) :
    Manifold.Collars.OrientedEmbedding torusCylinder.inside torusCylinder.inside :=
  W.reparametrizeTube (headFit a)

def wide (b : Bool) (s : Slot) :
    Manifold.Collars.OrientedEmbedding torusCylinder.inside (chamberSpace O (.ambient b)) :=
  W.reparametrizeTube (stretchFit b s)

lemma pointLabel_upper {b} (a : SlotAction.Incidence b) (z w) :
    W.pointLabel .band ((W.upper a).f (z, w)) =
      .tube 0 ((flip a.i a.s).act z) (head a w) :=
  (W.reparametrizeTube_realizesSlot (headFit a)).tube (W.torusCylinder_name z w)

lemma upper_f {b} (a : SlotAction.Incidence b) (z w) :
    (W.upper a).f (z, w) =
      ((flip a.i a.s).act z, ⟨head a w, (headFit a).maps w.prop⟩) :=
  W.pointLabel_inj _ ((W.pointLabel_upper ..).trans (W.torusCylinder_name _
        ⟨_, (headFit a).maps w.prop⟩).symm)

lemma pointLabel_wide (b s z w) :
    W.pointLabel (.ambient b) ((W.wide b s).f (z, w)) =
      .tube s z (SlotSquare.stretch b s w) := by
  have := (W.reparametrizeTube_realizesSlot (stretchFit b s)).tube (W.torusCylinder_name z w)
  rwa [TorusMatrix.one_act] at this

lemma square {b} (a : SlotAction.Incidence b) :
    (W.halfCollarEmbedding (i := a.i) ⟨a.s, a.touch⟩).comp (W.vertexEmb b a.i a.i.prop) =
      (W.upper a).comp (W.wide b a.s) := by
  apply Manifold.Collars.OrientedEmbedding.ext_fun
  funext ⟨z, w⟩
  apply W.pointLabel_inj (.ambient b)
  change W.pointLabel _ ((W.vertexEmb b _ a.i.prop).f _) =
    W.pointLabel _ ((W.wide b a.s).f ((W.upper a).f (z, w)))
  rw [pointLabel_vertex, halfCollarEmbedding_pointLabel, upper_f, pointLabel_wide]
  exact congrArg (PointLabel.tube _ _) (extend_halfPipe a w.prop).symm

lemma orderedPlacements_cloth (b : Bool) :
    W.OrderedPlacements (GluingSquare.gluingOperation b) (fun i _ => W.vertexEmb b i i.prop) := by
  refine ⟨fun _ _ => id, ?_, ?_⟩
  · intro i s t h
    obtain ⟨hs, rfl⟩ := (GluingSquare.mem_pairedWord b).mp h
    refine ⟨?_, fun hc => (W.pointLabel_vertex ..).trans hc, fun ht => ?_⟩

    · exact ⟨hs, trivial, .refl, vertex_aperture_slotInterval _ hs,
        fun _ => ⟨rfl, rfl⟩,
        fun h => ⟨live_eq i h, .rfl⟩, fun h => ⟨live_eq i h, .rfl⟩⟩
    rw [TorusMatrix.one_act]
    exact (W.pointLabel_vertex ..).trans ht
  · intro s
    change List.Pairwise _ (GluingSquare.pairedWord b s)
    rw [GluingSquare.pairedWord, List.pairwise_cons]
    split
    · refine ⟨?_, by simp⟩
      intro _ h
      obtain rfl := List.mem_singleton.mp h
      intro v hv w hw
      change v ∈ openSlot (.vertex (lo s)) s at hv
      change w ∈ openSlot (.vertex (hi s)) s at hw
      change v < w
      simp only [openSlot, left, right, ite_eq_right (lo_lt s).ne, ite_eq_left, mem_Ioo] at hv hw
      linarith [hv.2, hw.1]
    · simp
where
  vertex_aperture_slotInterval (i : live b) {s} (hs : Incident i s) :
      MapsTo id (openSlot (.vertex i) s) (openSlot (.ambient b) s) :=
    fun _ hw => vertex_aperture i.prop hs hw
  live_eq (i : live b) {j} (h : j = i.val) : j ∈ live b := h.symm ▸ i.prop

lemma orderedPlacements_display (b : Bool) :
    W.OrderedPlacements (GluingSquare.stackOperation b) (fun s _ => W.wide b s) := by
  refine ⟨fun i _ => SlotSquare.stretch b i, ?_, ?_⟩
  · intro i s t h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
    exact W.reparametrizeTube_realizesSlot ..
  intro s
  exact List.pairwise_singleton _ _

lemma ordered_incident_arms (b : Bool) (i : live b) :
    W.OrderedPlacements (GluingSquare.vertexOperation b i).includeColors
      (fun a h => W.halfCollarEmbedding (i := i) ⟨a.s, here_arm b i a h⟩) := by
  refine ⟨fun _ => halfTorusCylinder i, ?_, ?_⟩
  · intro a s t h
    have hs := (GluingSquare.vertexOperation b i).includeColors.dest h
    have hh := h
    rw [GluingSquare.slotWord_vertexOperation b i s hs] at hh
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hh)
    exact W.reparametrizeTube_realizesSlot (half_admissible (i := i) ⟨s, hs⟩)
  intro s
  by_cases hs : Incident i s
  · rw [GluingSquare.slotWord_vertexOperation b i s hs]; simp
  rw [SlotOperation.out _ hs]; simp

lemma orderedPlacements_tensorCompatible (b : Bool) (s : Slot) :
    W.OrderedPlacements (GluingSquare.tensorCompatible b s).includeColors
      (fun a _ => W.upper a) := by
  refine ⟨fun a _ => head a, ?_, ?_⟩
  · intro a r t h
    obtain rfl : r = 0 := (GluingSquare.tensorCompatible b s).includeColors.dest h
    rw [GluingSquare.slotWord_tensorCompatible] at h
    obtain ⟨rfl, rfl⟩ := (GluingSquare.mem_incidentPair b).mp h
    exact W.reparametrizeTube_realizesSlot (headFit a)
  intro r
  by_cases hr : r = 0
  · subst r
    rw [GluingSquare.slotWord_tensorCompatible, GluingSquare.incidentPair, List.pairwise_cons]
    split
    · refine ⟨?_, by simp⟩
      intro _ h
      obtain rfl := List.mem_singleton.mp h
      exact fun _ hv _ hw => head_pair _ _ hv hw
    · simp
  rw [SlotOperation.out _ hr]; simp

lemma pointLabel_restore (x) :
    W.pointLabel (.ambient true) (O.inclusion.f x) = W.pointLabel (.ambient false) x := by
  rw [pointLabel_full, ← W.minus_inc]

lemma orderedPlacements_restore :
    W.OrderedPlacements (GluingSquare.restore.term ()) (fun _ _ => O.inclusion) := by
  refine ⟨fun _ _ => id, ?_, ?_⟩
  · rintro ⟨⟩ s t h
    rw [GluingSquare.slotWord_restore_var] at h
    obtain rfl := (Prod.mk.inj (List.mem_singleton.mp h)).2
    exact ⟨⟨trivial, trivial, .refl, (fun _ hw => aperture_full _ _ hw), fun _ => ⟨rfl, rfl⟩,
      fun _ => ⟨trivial, .rfl⟩, fun _ => ⟨trivial, .rfl⟩⟩,
      fun hc => (W.pointLabel_restore ..).trans hc,
      fun ht => by rw [TorusMatrix.one_act]; exact (W.pointLabel_restore ..).trans ht⟩
  intro s
  rw [GluingSquare.slotWord_restore_var]; simp

end SlotAtlas
end CollarSlots

end

end OAI.Geometry.ExoticSphere
