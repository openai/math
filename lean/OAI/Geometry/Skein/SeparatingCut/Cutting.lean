import OAI.Geometry.Skein.SeparatingCut.PermutationSign

/-!
Cutting a collared filling partitions its input balls with a Koszul sign. The resulting pair of
fillings respects the relations on each side.
-/

/-! ## A single cut -/

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

variable {S : Ambient}

namespace Slot

def Above (s : Slot S) (t : ℝ) := ∀ x ∈ s.port.body, t < S.height x

def Below (s : Slot S) (t : ℝ) := ∀ x ∈ s.port.body, S.height x < t

def Clear (s : Slot S) (t : ℝ) := ∀ x ∈ s.port.body, S.height x ≠ t

variable {s : Slot S} {t u : ℝ}

lemma Clear.side (h : s.Clear t) : s.Above t ∨ s.Below t := by
  by_cases a : s.Above t
  · exact Or.inl a
  right; unfold Above at a; push Not at a
  obtain ⟨x, hx, ex⟩ := a
  intro y hy
  by_contra! ey
  have c : IsPreconnected s.port.body :=
    (convex_closedBall _ _).isPreconnected.image s.port.chart
      ((continuousOn s.port.chart).mono s.port.disk_subset_source)
  obtain ⟨z, hz, e⟩ := (c.image S.height S.height_cont.continuousOn).ordConnected.out
    (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) ⟨ex, ey⟩
  exact h z hz e

lemma Above.clear (h : s.Above t) : s.Clear t := fun _ hx => (h _ hx).ne'

lemma Below.clear (h : s.Below t) : s.Clear t := fun _ hx => (h _ hx).ne

lemma Below.not_above (h : s.Below t) : ¬ s.Above t :=
  fun a => let q := s.port.center_body S.orientation; (h _ q).not_gt (a _ q)

lemma Above.mono (h : s.Above t) (e : u ≤ t) : s.Above u := fun _ hx => e.trans_lt (h _ hx)

lemma Fits.above (h : s.Fits t u) : s.Above t := fun _ hx => (h hx).1

lemma Fits.below (h : s.Fits t u) : s.Below u := fun _ hx => (h hx).2

end Slot

def up (t : ℝ) (s : Slot S) : Bool := by classical exact decide (s.Above t)

def down (t : ℝ) (s : Slot S) : Bool := !(up t s)

section
variable {s : Slot S} {t : ℝ}

@[simp] lemma up_iff : up t s = true ↔ s.Above t := by classical simp [up]

lemma down_iff (h : s.Clear t) : down t s = true ↔ s.Below t := by
  simp [down, Bool.eq_false_iff]
  exact ⟨h.side.resolve_left, Slot.Below.not_above⟩

end

namespace RelativeFilling

variable {a b c : Boundary S}

def AvoidsSlots (F : RelativeFilling a b) (t : ℝ) : Prop := ∀ x ∈ bodies F.slots, S.height x ≠ t

lemma AvoidsSlots.clear {F : RelativeFilling a b} {t : ℝ} (h : F.AvoidsSlots t) {s}
    (g : s ∈ F.slots) :
    s.Clear t :=
  fun _ hx => h _ ((mem_bodies _).mpr ⟨_, g, hx⟩)

lemma AvoidsSlots.of_clear {F : RelativeFilling a b} {t : ℝ} (h : ∀ s ∈ F.slots, Slot.Clear s t) :
    F.AvoidsSlots t := by
  intro x hx
  obtain ⟨s, hs, hx⟩ := (mem_bodies _).mp hx
  exact h s hs x hx

/-- `CanCut` for a single cut. -/
structure CanCut (F : RelativeFilling a b) (m : Boundary S) : Prop where
  lt : a.time < m.time
  gt : m.time < b.time
  free : F.AvoidsSlots m.time
  collar : m.Collared F.sheet

section
variable {F : RelativeFilling a b} {u v : Boundary S} {p : Slot S → Bool}

private theorem restrict_valid (ord : u.time < v.time)
    (sub : S.slab u.time v.time ⊆ S.slab a.time b.time)
    (low : u.Collared F.sheet)
    (high : v.Collared F.sheet)
    (fit : ∀ s ∈ F.slots, p s = true → s.Fits u.time v.time)
    (miss : ∀ s ∈ F.slots, ¬p s = true →
      Disjoint s.port.body (S.slab u.time v.time)) :
    Valid u v (F.slots.filter p) F.sheet where
  lt := ord
  apart := F.valid.apart.sublist (List.filter_sublist)
  fits s hs := let h := List.mem_filter.mp hs; fit s h.1 h.2
  matchSlots s hs := F.valid.matchSlots s (List.mem_filter.mp hs).1
  floor := low
  ceiling := high
  bounded := by
    have e : exterior u v (F.slots.filter p) =
        exterior a b F.slots ∩ S.slab u.time v.time := by
      ext x
      constructor
      · rintro ⟨hx, hn⟩
        refine ⟨⟨sub hx, fun hg => ?_⟩, hx⟩
        obtain ⟨s, hs, hg⟩ := (mem_holes _).mp hg
        by_cases h : p s = true
        · exact hn ((mem_holes _).mpr ⟨s, List.mem_filter.mpr ⟨hs, h⟩, hg⟩)
        exact Set.disjoint_left.mp (miss s hs h) (s.port.inside_sub hg) hx
      · rintro ⟨h, hx⟩
        refine ⟨hx, fun hg => h.2 ?_⟩
        obtain ⟨s, hs, hg⟩ := (mem_holes _).mp hg
        exact (mem_holes _).mpr ⟨s, (List.mem_filter.mp hs).1, hg⟩
    unfold exteriorSupport
    rw [e, ← inter_assoc]
    exact F.valid.bounded.inter_right S.slab_closed

end

section
variable (F : RelativeFilling a b) {m : Boundary S} (h : F.CanCut m)

def upper : RelativeFilling m b where
  slots := F.slots.filter (up m.time)
  sheet := F.sheet
  valid := restrict_valid h.gt (S.slab_mono h.lt.le le_rfl) h.collar F.valid.ceiling
    (fun s hs g _ hx => ⟨up_iff.mp g _ hx, (F.valid.fits s hs hx).2⟩)
    (fun _ hs g => by
      have hn := (h.free.clear hs).side.resolve_left (mt up_iff.mpr g)
      exact disjoint_left.mpr fun x hx e => (hn x hx).not_ge e.1)

def lower : RelativeFilling a m where
  slots := F.slots.filter (down m.time)
  sheet := F.sheet
  valid := restrict_valid h.lt (S.slab_mono le_rfl h.gt.le) F.valid.floor h.collar
    (fun s hs g _ hx => ⟨(F.valid.fits s hs hx).1, (down_iff (h.free.clear hs)).mp g _ hx⟩)
    (fun _ hs g => by
      have hc := h.free.clear hs
      have hn := hc.side.resolve_right (mt (down_iff hc).mpr g)
      exact disjoint_left.mpr fun x hx e => (hn x hx).not_ge e.2)

@[simp] lemma upper_slots : (F.upper h).slots = F.slots.filter (up m.time) := rfl

@[simp] lemma lower_slots : (F.lower h).slots = F.slots.filter (down m.time) := rfl

end

/-- The shuffle coefficient. -/
def cutSign (F : RelativeFilling a b) (t : ℝ) : ℂ :=
  sortSign Slot.h (up t) F.slots

section
variable {A : Type*} [AddCommGroup A] [Module ℂ A]
  (F : RelativeFilling a b) {m : Boundary S} (h : F.CanCut m)

def cutAt (place : RelativeModule m b →ₗ[ℂ] RelativeModule a m →ₗ[ℂ] A) : A :=
  F.cutSign m.time • place (F.upper h).cls (F.lower h).cls

lemma cut_via :
    SignedPerm Slot.h F.slots ((F.upper h).slots ++ (F.lower h).slots) (F.cutSign m.time) :=
  sortSign_via ..

theorem cutAt_glueRelative : F.cutAt h glueRelative = F.cls := by
  rw [cutAt, glueRelative_class]
  exact (cls_via (cut_via F h)
    fun x _ => by
      change F.frame x = if S.height x < m.time then (F.lower h).frame x else (F.upper h).frame x
      split <;> rfl).symm

end

variable (F : RelativeFilling b c) (G : RelativeFilling a b)

theorem glue_ready : (F.glue G).CanCut b where
  lt := G.valid.lt
  gt := F.valid.lt
  collar := F.collared_seam G
  free := AvoidsSlots.of_clear <| by
    intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · exact (F.valid.fits s hs).above.clear
    exact (G.valid.fits s hs).below.clear

lemma glue_upper_slots : ((F.glue G).upper (F.glue_ready G)).slots = F.slots := by
  rw [upper_slots, glue_slots, List.filter_append,
    (List.filter_eq_self (p := up b.time) (l := F.slots)).mpr
      fun s h => up_iff.mpr (F.valid.fits s h).above,
    (List.filter_eq_nil_iff (p := up b.time) (l := G.slots)).mpr
      fun s h => mt up_iff.mp (G.valid.fits s h).below.not_above,
    List.append_nil]

lemma glue_lower_slots : ((F.glue G).lower (F.glue_ready G)).slots = G.slots := by
  have p : F.slots.filter (down b.time) = [] :=
    List.filter_eq_nil_iff.mpr fun s h => by simp [down, (F.valid.fits s h).above]
  have q : G.slots.filter (down b.time) = G.slots :=
    List.filter_eq_self.mpr fun s h => by
      simp [down, Bool.eq_false_iff, (G.valid.fits s h).below.not_above]
  simp [p, q]

lemma glue_upper_reparam : Reparam ((F.glue G).upper (F.glue_ready G)) F :=
  .of_agree (F.glue_upper_slots G) fun _ e => F.glue_left G e.1

lemma glue_lower_reparam : Reparam ((F.glue G).lower (F.glue_ready G)) G :=
  .of_agree (F.glue_lower_slots G) fun _ e => F.glue_right G e.2

lemma glue_cutSign : (F.glue G).cutSign b.time = 1 := by
  have v := (F.glue G).cut_via (F.glue_ready G)
  rw [glue_upper_slots, glue_lower_slots] at v
  exact v.unique (.refl _) (F.glue G).nodup

theorem glue_cutAt {A : Type*} [AddCommGroup A] [Module ℂ A]
    (place : RelativeModule b c →ₗ[ℂ] RelativeModule a b →ₗ[ℂ] A) :
    (F.glue G).cutAt (F.glue_ready G) place = place F.cls G.cls := by
  rw [cutAt, glue_cutSign, one_smul, cls_reparam (F.glue_upper_reparam G),
    cls_reparam (F.glue_lower_reparam G)]

end RelativeFilling

end

end OAI.Geometry.Skein.SeparatingCut

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

variable {S : Ambient}

namespace RelativeFilling

variable {a b m : Boundary S} {c d : ℂ} {F G K : RelativeFilling a b}

lemma CanCut.congr (p : F.CanCut m)
    (slots : bodies G.slots ⊆ bodies F.slots)
    (e : EqOn F.frame G.frame (exterior a b F.slots)) : G.CanCut m where
  lt := p.lt
  gt := p.gt
  free _ h := p.free _ (slots h)
  collar := by
    intro x hx
    refine EventuallyEq.trans ?_ (p.collar x hx)
    filter_upwards [S.gap_open.mem_nhds (show x ∈ S.gap a.time b.time from by
      rw [S.mem_gap, hx]; exact ⟨p.lt, p.gt⟩), (bodies_closed F.slots).isOpen_compl.mem_nhds
        (show x ∈ (bodies F.slots)ᶜ from fun h => p.free _ h hx)] with y hy ey
    exact (e (show y ∈ _ from ⟨S.gap_subset_slab hy,
      fun h => ey (holes_subset _ h)⟩)).symm

lemma slab_upper (p : F.CanCut m) :
    S.slab m.time b.time ⊆ S.slab a.time b.time :=
  S.slab_mono p.lt.le le_rfl

lemma slab_lower (p : F.CanCut m) :
    S.slab a.time m.time ⊆ S.slab a.time b.time :=
  S.slab_mono le_rfl p.gt.le

lemma exterior_eq (p : F.CanCut m) :
    exterior a b F.slots =
      exterior m b (F.upper p).slots ∪ exterior a m (F.lower p).slots := by
  rw [← glue_exterior]
  unfold exterior holes
  simp only [(F.cut_via p).perm.mem_iff]

lemma SwapAt.v {a b : Boundary S} {F G : RelativeFilling a b} (e : SwapAt F G) :
    SignedPerm Slot.h F.slots G.slots e.sign := by
  rw [e.first,e.second]
  exact SignedPerm.swap ..

lemma SwapAt.ready (h : SwapAt F G) (p : F.CanCut m) : G.CanCut m :=
  p.congr (by unfold bodies; simp only [h.v.perm.mem_iff]; exact Subset.rfl)
    fun _ e => h.fg e.1

variable {W : Type*} [AddCommGroup W] [Module ℂ W]
  (place : RelativeModule m b →ₗ[ℂ] RelativeModule a m →ₗ[ℂ] W)

lemma cutAt_via (v : SignedPerm Slot.h F.slots G.slots c)
    (e : EqOn F.frame G.frame (S.slab a.time b.time))
    (p : F.CanCut m) (q : G.CanCut m) :
    F.cutAt p place = c • G.cutAt q place := by
  have vp : (F.upper p).slots.Perm (G.upper q).slots := v.perm.filter _
  have vn : (F.lower p).slots.Perm (G.lower q).slots := v.perm.filter _
  obtain ⟨x, i⟩ := SignedPerm.of_perm Slot.h vp
  obtain ⟨y, j⟩ := SignedPerm.of_perm Slot.h vn
  have r := SignedPerm.unique ((F.cut_via p).trans (i.append j))
    (v.trans (G.cut_via q)) F.nodup
  unfold cutAt
  rw [cls_via i (e.mono (slab_upper p)), cls_via j (e.mono (slab_lower p))]
  simp only [map_smul, LinearMap.smul_apply, smul_smul, mul_comm y x, r]

lemma cutAt_swap (h : SwapAt F G) (p : F.CanCut m) :
    F.cutAt p place = h.sign • G.cutAt (h.ready p) place :=
  cutAt_via _ h.v h.fg p (h.ready p)

end RelativeFilling

lemma up_eq {s r : Slot S} (h : s.port.body = r.port.body) (t) : up t s = up t r := by
  rw [Bool.eq_iff_iff, up_iff, up_iff, Slot.Above, Slot.Above, h]

namespace Slot.Reparam
variable {s t : Slot S} (a : s.Reparam t)
include a

lemma h_eq : s.h = t.h :=
  let ⟨_, _, e⟩ := a
  (congrArg Slot.h e).symm

lemma body : s.port.body = t.port.body := a.choose_spec.1.body

lemma inside : s.port.inside = t.port.inside := a.choose_spec.1.inside

end Slot.Reparam

namespace RelativeFilling
variable {a b m : Boundary S} {c d : ℂ} {F G K : RelativeFilling a b}
  {W : Type*} [AddCommGroup W] [Module ℂ W]
  (place : RelativeModule m b →ₗ[ℂ] RelativeModule a m →ₗ[ℂ] W)

namespace Reparam

private lemma equalSlots {l r} (h : List.Forall₂ (@Slot.Reparam S) l r) :
    bodies l = bodies r ∧ holes l = holes r := by
  induction h with
  | nil => simp
  | cons g _ ih => simp [g.body, g.inside, ih]

lemma bodies_eq (h : Reparam F G) : bodies F.slots = bodies G.slots := (equalSlots h.slots).1

lemma holes_eq (h : Reparam F G) : holes F.slots = holes G.slots := (equalSlots h.slots).2

lemma ready (h : Reparam F G) (p : F.CanCut m) : G.CanCut m :=
  p.congr h.bodies_eq.ge h.frame

private lemma filter {k : Slot S → Bool} (e : ∀ {x y : Slot S}, x.Reparam y → k x = k y)
    {l r} (h : List.Forall₂ Slot.Reparam l r) :
    List.Forall₂ Slot.Reparam (l.filter k) (r.filter k) := by
  induction h with
  | nil => exact .nil
  | @cons x y _ _ v _ i =>
    rw [List.filter_cons, List.filter_cons, e v]
    split
    · exact .cons v i
    · exact i

lemma upper (h : Reparam F G) (p : F.CanCut m) :
    Reparam (F.upper p) (G.upper (h.ready p)) where
  slots := filter (fun v => up_eq v.body _) h.slots
  frame := h.frame.mono (by rw [exterior_eq p]; exact subset_union_left)

lemma lower (h : Reparam F G) (p : F.CanCut m) :
    Reparam (F.lower p) (G.lower (h.ready p)) where
  slots := filter (k := down _) (fun v => congrArg Bool.not (up_eq v.body _)) h.slots
  frame := h.frame.mono (by rw [exterior_eq p]; exact subset_union_right)

lemma sign (h : Reparam F G) (t) :
    F.cutSign t = G.cutSign t :=
  sortSign_rel (fun _ _ v => ⟨v.h_eq, up_eq v.body _⟩) h.slots

end Reparam

lemma cutAt_reparam (h : Reparam F G) (p : F.CanCut m) :
    F.cutAt p place = G.cutAt (h.ready p) place := by
  rw [cutAt, cutAt, h.sign, cls_reparam (h.upper p), cls_reparam (h.lower p)]

namespace LinearAt
variable (h : LinearAt c d F G K)
include h

lemma bodies_eq :
    bodies F.slots = bodies G.slots ∧ bodies F.slots = bodies K.slots := by
  simp [h.first, h.second, h.third]

lemma canCut_left (p : F.CanCut m) : G.CanCut m :=
  p.congr h.bodies_eq.1.ge fun _ e => h.fg e.1

lemma canCut_right (p : F.CanCut m) : K.CanCut m :=
  p.congr h.bodies_eq.2.ge fun _ e => h.fk e.1

lemma signs (t) : F.cutSign t = G.cutSign t ∧ F.cutSign t = K.cutSign t := by
  simp only [cutSign, h.first, h.second, h.third]
  have e (x y) :
      sortSign Slot.h (@up S t) (h.l ++ Slot.mk h.port h.link h.deg x :: h.r) =
      sortSign Slot.h (@up S t) (h.l ++ Slot.mk h.port h.link h.deg y :: h.r) := by
    apply sortSign_block (l := [_])
    · simp [up, Slot.Above]; rfl
    · simp [Slot.h]
  exact ⟨e _ _, e _ _⟩

end LinearAt

lemma cutAt_linear (h : LinearAt c d F G K) (p : F.CanCut m) :
    F.cutAt p place = c • G.cutAt (h.canCut_left p) place + d • K.cutAt
      (h.canCut_right p) place := by
  have q := h.canCut_left p
  have r := h.canCut_right p
  let u := up m.time (Slot.mk h.port h.link h.deg h.x : Slot S)
  have eq : ∀ x, @up S m.time (.mk h.port h.link h.deg x) = u := fun x => up_eq rfl _
  have v : place (F.upper p).cls (F.lower p).cls =
      c • place (G.upper q).cls (G.lower q).cls + d • place (K.upper r).cls (K.lower r).cls := by
    cases e : u with
    | true =>
      have z := cls_linear (c := c) (d := d) (F := F.upper p) (G := G.upper q) (K := K.upper r)
        ⟨h.l.filter (up m.time), h.r.filter (up m.time), h.port, h.link, h.deg, h.x, h.y,
        by simp [h.first, eq, e], by simp [h.second,eq,e],
        by simp [h.third,eq,e], h.fg.mono (slab_upper p),
        h.fk.mono (slab_upper p)⟩
      have g : (F.lower p).cls = (G.lower q).cls := cls_reparam <|
        .of_agree (by simp [h.first,h.second,down,eq,e]) (h.fg.mono (slab_lower p))
      have k : (F.lower p).cls = (K.lower r).cls := cls_reparam <|
        .of_agree (by simp [h.first,h.third,down,eq,e]) (h.fk.mono (slab_lower p))
      simp [z, ← g, ← k]
    | false =>
      have z := cls_linear (c := c) (d := d) (F := F.lower p) (G := G.lower q) (K := K.lower r)
        ⟨h.l.filter (down m.time), h.r.filter (down m.time), h.port, h.link, h.deg, h.x, h.y,
        by simp [h.first,down,eq,e], by simp [h.second,down,eq,e],
        by simp [h.third,down,eq,e], h.fg.mono (slab_lower p),
        h.fk.mono (slab_lower p)⟩
      have g : (F.upper p).cls = (G.upper q).cls := cls_reparam <|
        .of_agree (by simp [h.first,h.second,eq,e]) (h.fg.mono (slab_upper p))
      have k : (F.upper p).cls = (K.upper r).cls := cls_reparam <|
        .of_agree (by simp [h.first,h.third,eq,e]) (h.fk.mono (slab_upper p))
      simp [z, ← g, ← k]
  rw [cutAt, cutAt, cutAt, v, ← (h.signs m.time).1, ← (h.signs m.time).2, smul_add,
    smul_comm _ c, smul_comm _ d]

end RelativeFilling

namespace Substitution
variable (P : Substitution S) {t : ℝ}

lemma under {s} (e : s ∈ P.children) :
    s.port.body ⊆ P.port.body := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp e
  exact (P.nests i).trans P.port.inside_sub

lemma up_child (h : P.parent.Clear t) {s} (e : s ∈ P.children) :
    up t s = up t P.parent := by
  rw [Bool.eq_iff_iff, up_iff, up_iff]
  rcases h.side with g|g
  · have a : s.Above t := fun x hx => g x (P.under e hx)
    simp [g, a]
  · have a : s.Below t := fun x hx => g x (P.under e hx)
    simp [g.not_above, a.not_above]

end Substitution
namespace RelativeFilling

namespace PlugAt
variable {a b m : Boundary S} {F G : RelativeFilling a b} (h : PlugAt F G)
include h

lemma bodies_subset : bodies G.slots ⊆ bodies F.slots := by
  rw [h.first, h.second, bodies_append, bodies_append, bodies_append,bodies_cons]
  exact union_subset_union_right _ (union_subset_union_left _ (by
    intro x hx
    obtain ⟨_, e, hx⟩ := (mem_bodies _).mp hx
    exact h.P.under e hx))

lemma end_common : EqOn F.frame G.frame (exterior a b F.slots) :=
  fun x e => h.unchange ⟨e.1, fun g => e.2 ((mem_holes _).mpr
    ⟨h.P.parent, by simp [h.first], g⟩)⟩

lemma ready (p : F.CanCut m) : G.CanCut m :=
  p.congr h.bodies_subset h.end_common

lemma clear (p : F.CanCut m) : h.P.parent.Clear m.time :=
  p.free.clear (by simp [h.first])

lemma signs (p : F.CanCut m) :
    G.cutSign m.time = F.cutSign m.time := by
  rw [cutSign, cutSign, h.first, h.second]
  exact sortSign_block Slot.h (up m.time) (fun _ e => h.P.up_child (h.clear p) e)
    h.P.weight_children _ _

end PlugAt

variable {a b m : Boundary S} {F G : RelativeFilling a b}
  {W : Type*} [AddCommGroup W] [Module ℂ W]
  (place : RelativeModule m b →ₗ[ℂ] RelativeModule a m →ₗ[ℂ] W)

lemma cutAt_plug (h : PlugAt F G) (p : F.CanCut m) :
    F.cutAt p place = G.cutAt (h.ready p) place := by
  have q := h.ready p
  rw [cutAt, cutAt, h.signs p]
  rcases (h.clear p).side with e|e
  · have i := up_iff.mpr e
    have w : h.P.children.filter (up m.time) = h.P.children :=
      List.filter_eq_self.mpr fun _ v => (h.P.up_child (h.clear p) v).trans i
    have u : (F.upper p).cls = (G.upper q).cls := cls_plug
      ⟨h.l.filter (up m.time), h.r.filter (up m.time), h.P,
        by simp [h.first,i], by simp [h.second,w],
        h.unchange.mono (sdiff_subset_sdiff (slab_upper p) Subset.rfl),
        h.within⟩
    have w' : h.P.children.filter (down m.time) = [] :=
      List.filter_eq_nil_iff.mpr fun _ v => by
        simp [down, h.P.up_child (h.clear p) v, i]
    have j : down m.time h.P.parent = false := by simp [down,i]
    have z : (F.lower p).cls = (G.lower q).cls :=
      cls_reparam (.of_agree (by simp [h.first,h.second,w',j])
        fun x t => h.unchange ⟨slab_lower p t, fun r =>
          (e x (h.P.port.inside_sub r)).not_ge t.2⟩)
    rw [u, z]
  have i : up m.time h.P.parent = false := by simp [Bool.eq_false_iff,e.not_above]
  have j : down m.time h.P.parent = true := by simp [down,i]
  have w : h.P.children.filter (down m.time) = h.P.children :=
    List.filter_eq_self.mpr fun _ v => by simp [down,h.P.up_child (h.clear p) v,i]
  have z : (F.lower p).cls = (G.lower q).cls := cls_plug
    ⟨h.l.filter (down m.time), h.r.filter (down m.time), h.P,
      by simp [h.first,j], by simp [h.second,w],
      h.unchange.mono (sdiff_subset_sdiff (slab_lower p) Subset.rfl),
      h.within⟩
  have w' : h.P.children.filter (up m.time) = [] :=
    List.filter_eq_nil_iff.mpr fun _ v => by simp [h.P.up_child (h.clear p) v,i]
  have u : (F.upper p).cls = (G.upper q).cls :=
    cls_reparam (.of_agree (by simp [h.first,h.second,w',i])
      fun x t => h.unchange ⟨slab_upper p t, fun r =>
        (e x (h.P.port.inside_sub r)).not_ge t.1⟩)
  rw [u, z]

end RelativeFilling

end

end OAI.Geometry.Skein.SeparatingCut

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

structure Band where
  lo : ℝ
  hi : ℝ
  lt : lo < hi
  levels : Icc lo hi ⊆ levels

namespace Band
variable (J : Band)

lemma leftMem : J.lo ∈ Icc J.lo J.hi := ⟨le_rfl, J.lt.le⟩

lemma rightMem : J.hi ∈ Icc J.lo J.hi := ⟨J.lt.le, le_rfl⟩

lemma left : J.lo ∈ SeparatingCut.levels := J.levels J.leftMem

lemma right : J.hi ∈ SeparatingCut.levels := J.levels J.rightMem

end Band

namespace RelativeFilling

variable {S : Ambient} {a b : Boundary S}

def HasFreeBand (F : RelativeFilling a b) := ∃ t ∈ levels, F.AvoidsSlots t

def FreeBand (F : RelativeFilling a b) (J : Band) := ∀ ⦃t⦄, t ∈ Icc J.lo J.hi → F.AvoidsSlots t

lemma FreeBand.hasFreeBand {F : RelativeFilling a b} {J : Band} (h : F.FreeBand J) :
    F.HasFreeBand := ⟨J.lo, J.left, h J.leftMem⟩

lemma free_nhds {F : RelativeFilling a b} {t : ℝ} (e : t ∈ levels)
    (h : F.AvoidsSlots t) : (levels ∩ {r | F.AvoidsSlots r}) ∈ 𝓝 t := by
  refine inter_mem (isOpen_Ioo.mem_nhds e) ?_
  simp only [AvoidsSlots, show {r : ℝ | ∀ x ∈ bodies F.slots, S.height x ≠ r} =
    (S.height '' bodies F.slots)ᶜ by ext; simp]
  exact ((bodies_compact _).image S.height_cont).isClosed.isOpen_compl.mem_nhds
    fun ⟨x, hx, g⟩ => h x hx g

lemma AvoidsSlots.leftBand {F : RelativeFilling a b} {t : ℝ} (h : F.AvoidsSlots t)
    (e : t ∈ levels) : ∃ J : Band, F.FreeBand J ∧ J.hi = t := by
  obtain ⟨l, r, te, g⟩ := mem_nhds_iff_exists_Ioo_subset.mp (free_nhds e h)
  obtain ⟨q, j, k⟩ := exists_between te.1
  have v : Icc q t ⊆ levels ∩ {r | F.AvoidsSlots r} := fun x hx =>
    g ⟨j.trans_le hx.1, hx.2.trans_lt te.2⟩
  exact ⟨⟨q, t, k, v.trans inter_subset_left⟩, fun _ hx => (v hx).2, rfl⟩

lemma AvoidsSlots.rightBand {F : RelativeFilling a b} {t : ℝ} (h : F.AvoidsSlots t)
    (e : t ∈ levels) : ∃ J : Band, F.FreeBand J ∧ J.lo = t := by
  obtain ⟨l, r, te, g⟩ := mem_nhds_iff_exists_Ioo_subset.mp (free_nhds e h)
  obtain ⟨q, j, k⟩ := exists_between te.2
  have v : Icc t q ⊆ levels ∩ {r | F.AvoidsSlots r} := fun x hx =>
    g ⟨te.1.trans_le hx.1, hx.2.trans_lt k⟩
  exact ⟨⟨t, q, j, v.trans inter_subset_left⟩, fun _ hx => (v hx).2, rfl⟩

end RelativeFilling

end

end OAI.Geometry.Skein.SeparatingCut

/-! ## When a move is all on one side of the cut -/

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

variable {S : Ambient}

/-- A lies strictly above the whole interval, or strictly below. -/
def OnOneSide (S : Ambient) (l u : ℝ) (A : Set S.X) :=
  (A ⊆ S.gap u S.hi.time) ∨ (A ⊆ S.gap S.lo.time l)

variable {l u t : ℝ} {A : Set S.X}

lemma OnOneSide.atPoint (h : OnOneSide S l u A)
    (e : t ∈ Icc l u) : OnOneSide S t t A :=
  h.imp (fun g => g.trans (S.gap_mono e.2 le_rfl)) fun g =>
    g.trans (S.gap_mono le_rfl e.1)

lemma OnOneSide.miss (h : OnOneSide S l u A) :
    Disjoint (S.slab l u) A := by
  refine Set.disjoint_left.mpr fun x hx g =>
    h.elim (fun p => hx.2.not_gt (p g).1) (fun p => hx.1.not_gt (p g).2)

lemma OnOneSide.notMem (h : OnOneSide S t t A) {x} (g : S.height x = t) :
    x ∉ A := Set.disjoint_left.mp h.miss ⟨g.ge, g.le⟩

variable {J : Band} {m : PositiveDiffeomorph S} {F : ClosedFilling S}
  (e : m.SupportedIn A) (h : OnOneSide S t t A)

namespace RelativeFilling

lemma AvoidsSlots.off (a : F.AvoidsSlots t) {A} {m : PositiveDiffeomorph S}
    (e : m.SupportedIn A) (h : OnOneSide S t t A) : (F.moved m).AvoidsSlots t := by
  intro x g hx
  have u := e.apply (h.notMem hx)
  rw [RelativeFilling.push_slots, push_bodies, ← u,
    (@Function.Injective.mem_set_image _ _ (m.f : S.X → S.X) m.f.injective)] at g
  exact a x g hx

lemma FreeBand.off (a : F.FreeBand J)
    (e : m.SupportedIn A) (h : OnOneSide S J.lo J.hi A) : (F.moved m).FreeBand J :=
  fun _ g => (a g).off e (h.atPoint g)

variable {c : Cut S}

lemma CanCut.moved_off (p : F.CanCut c.face) (e : m.SupportedIn A)
    (h : OnOneSide S c.time c.time A) :
    (F.moved m).CanCut c.face :=
  ⟨p.lt, p.gt, p.free.off e h, fun x g =>
    (e.fixed (h.notMem g) _).trans (p.collar x g)⟩

section
include e h

private lemma up_off (s : Slot S) : up t (s.push m) = up t s := by
  have v (x) : t < S.height (m.f x) ↔ t < S.height x := by
    rcases h with g|g
    · exact e.mem (B := {y | t < S.height y}) (fun _ hy => (g hy).1)
    have k : S.height (m.f x) ≤ t ↔ S.height x ≤ t :=
      e.mem (B := {y | S.height y ≤ t}) (fun _ hy => (g hy).2.le)
    exact not_le.symm.trans ((not_congr k).trans not_le)
  rw [Bool.eq_iff_iff]
  simp [Slot.Above, v]

private lemma sign_off (F : ClosedFilling S) : cutSign F t = cutSign (F.moved m) t := by
  rw [cutSign, cutSign, push_slots]
  refine sortSign_rel (R := fun s t => t = s.push m) (fun _ _ r => ?_)
    (List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr (fun _ _ => rfl)))
  subst r
  exact ⟨rfl, (up_off e h _).symm⟩

end

private lemma cls_off {a b : Boundary S} {m : PositiveDiffeomorph S} {H K : RelativeFilling a b}
    (e : m.IsotopicIn A)
    (h : A ⊆ S.gap a.time b.time ∨ Disjoint (S.slab a.time b.time) A)
    (sl : K.slots = H.slots.map (Slot.push m)) (sh : K.sheet = H.sheet.pushforward m.chart) :
    H.cls = K.cls := by
  rcases h with g|g
  · exact (H.cls_move m (e.mono g)).trans
      (congrArg RelativeFilling.cls (RelativeFilling.ext sl sh).symm)
  refine cls_reparam ⟨sl.symm ▸ reparam_fixed_slots m H e.within (g.mono_left S.gap_subset_slab),
    fun x v => ?_⟩
  unfold frame; rw [sh]
  exact (e.within.fixed (Set.disjoint_left.mp g v.1) H.sheet).self_of_nhds.symm

lemma cutAt_off {B : Type*} [AddCommGroup B] [Module ℂ B]
    (place : RelativeModule c.face S.hi →ₗ[ℂ] RelativeModule S.lo c.face →ₗ[ℂ] B)
    (e : m.IsotopicIn A)
    (p : F.CanCut c.face) (h : OnOneSide S c.time c.time A) :
    F.cutAt p place = (F.moved m).cutAt (p.moved_off e.within h) place := by
  have l : up c.face.time ∘ Slot.push m = (@up S c.face.time) := funext (up_off e.within h)
  have r : down c.face.time ∘ Slot.push m = (@down S c.face.time) :=
    funext fun _ => congrArg Bool.not (congrFun l _)
  have zz : (F.upper p).cls = ((F.moved m).upper (p.moved_off e.within h)).cls :=
    cls_off e (h.imp id fun g => Set.disjoint_left.mpr fun _ ht hx =>
      ht.1.not_gt (g hx).2) (by rw [upper_slots, push_slots, upper_slots, List.filter_map, l])
      rfl
  have kk : (F.lower p).cls = ((F.moved m).lower (p.moved_off e.within h)).cls :=
    cls_off e (h.symm.imp id fun g => Set.disjoint_left.mpr fun _ ht hx =>
      ht.2.not_gt (g hx).1) (by rw [lower_slots, push_slots, lower_slots, List.filter_map, r])
      rfl
  rw [cutAt, cutAt, zz, kk, Cut.face_time, sign_off e.within h]

end RelativeFilling

end

end OAI.Geometry.Skein.SeparatingCut
