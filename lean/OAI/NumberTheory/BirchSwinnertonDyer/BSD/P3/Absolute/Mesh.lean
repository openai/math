module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Radial.Zone
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.SubobjectComplete
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.SubobjectFill

/-!
# Rectangular structure on a Laurent series object

Here we give the laws (splitting by exponents; radial kernels
and their interpolation and incidence properties). A mesh
is all we will need for radial rewriting, independently of
the details of its geometric realization.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Absolute
open Radial SharedCat
open scoped Classical ENNReal
universe v u
variable {I : Type}

/-- One exponent span: an infinite ray or finite band, always with
the closed-open convention and nonempty interior. -/
inductive Span
| ray (lo : ℝ)
| seg (b : Band)

namespace Span

def lo : Span → ℝ
| ray a => a
| seg b => b.lo

def width : Span → ℝ
| ray _ => 0
| seg b => b.width

def Long : Span → Prop
| ray _ => True
| seg _ => False

def range : Span → Set ℝ
| ray a => Set.Ici a
| seg b => Set.Ico b.lo b.hi

def cut (s : Span) (f : Form I) : Zone I :=
  match s with
  | ray a => high f a
  | seg b => b.cut f

variable {r : ℝ}

def scale (s : Span) (h : 0 < r) : Span :=
  match s with
  | ray a => ray (r * a)
  | seg b => seg (b.scale h)

instance : Membership ℝ Span := ⟨fun s x => x ∈ s.range⟩
local instance instPre : Preorder Span := Preorder.lift range

variable {s t : Span} {x a : ℝ} {b c : Band}

lemma le_def : s ≤ t ↔ ∀ ⦃x⦄, x ∈ s → x ∈ t := Iff.rfl

@[simp] lemma mem_range : x ∈ s.range ↔ x ∈ s := Iff.rfl
@[simp] lemma mem_ray : x ∈ ray a ↔ a ≤ x := Iff.rfl
@[simp] lemma mem_seg : x ∈ seg b ↔ x ∈ b := Iff.rfl

@[simp] lemma mem_cut {f : Form I} {p : I → ℝ} :
    p ∈ s.cut f ↔ f p ∈ s := by cases s <;> simp [cut]

@[simp] lemma long_ray : (ray a).Long := trivial
@[simp] lemma not_long_seg : ¬(seg b).Long := id

@[simp] lemma lo_ray : (ray a).lo = a := rfl
@[simp] lemma lo_seg : (seg b).lo = b.lo := rfl
@[simp] lemma width_ray : (ray a).width = 0 := rfl
@[simp] lemma width_seg : (seg b).width = b.width := rfl

lemma lo_le (h : x ∈ s) : s.lo ≤ x := by cases s; exact h; exact h.1
@[simp] lemma lo_mem : s.lo ∈ s := by
  cases s <;> simp [Band.mem,Band.pos]

lemma lo_anti (h : s ≤ t) : t.lo ≤ s.lo := lo_le (h lo_mem)

@[simp] lemma le_ray : s ≤ ray a ↔ a ≤ s.lo :=
  ⟨lo_anti,fun h _ hx => h.trans (lo_le hx)⟩

@[simp] lemma not_ray_le_seg : ¬ ray a ≤ seg b :=
  fun h => (le_max_right a b.hi).not_gt (h (mem_ray.mpr (le_max_left _ b.hi))).2

@[simp] lemma seg_le_seg :
    seg b ≤ seg c ↔ c.lo ≤ b.lo ∧ b.hi ≤ c.hi :=
  Set.Ico_subset_Ico_iff (lt_add_of_pos_right _ b.pos)

instance : PartialOrder Span where
  le_antisymm s t h k := by
    have e := (lo_anti k).antisymm (lo_anti h)
    cases s <;> cases t
    · exact congrArg ray e
    · exact (not_ray_le_seg h).elim
    · exact (not_ray_le_seg k).elim
    · have d := (seg_le_seg.mp h).2.antisymm (seg_le_seg.mp k).2
      simp only [lo_seg] at e
      simp [Band.hi,e] at d
      exact congrArg seg (Band.ext e d)

lemma Long.ray_lo (h : s.Long) : ray s.lo = s := by cases s; rfl; exact h.elim

lemma seg_of_short (h : ¬ s.Long) : ∃ b, s = seg b := by cases s <;> simp_all

lemma width_pos (h : ¬ s.Long) : 0 < s.width := by
  obtain ⟨b,rfl⟩ := seg_of_short h
  exact b.pos

lemma Long.up (hs : s.Long) (h : s ≤ t) : t.Long := by
  rw [← hs.ray_lo] at h
  cases t; trivial; exact (not_ray_le_seg h).elim

@[simp] lemma long_scale (h : 0 < r) : (s.scale h).Long ↔ s.Long := by cases s <;> rfl
@[simp] lemma lo_scale (h : 0 < r) : (s.scale h).lo = r * s.lo := by cases s <;> rfl
@[simp] lemma mul_mem_scale (h : 0 < r) : r * x ∈ s.scale h ↔ x ∈ s := by
  cases s <;> simp [scale,mul_le_mul_iff_right₀ h]

end Span

/-- Rectangle shape. -/
abbrev Shape (I : Type) := I → Span

namespace Shape

def zone [Fintype I] (q : Shape I) : Zone I where
  carrier := {x | ∀ i, x i ∈ q i}
  isZone := by
    let s := Finset.univ.inf fun i => (q i).cut (ax i)
    rw [show {x | ∀ i, x i ∈ q i} = s.carrier by
      ext x
      change (∀ i, _) ↔ x ∈ s
      simp [s]]
    exact s.isZone

def lo (q : Shape I) (i : I) : ℝ := (q i).lo
def active (q : Shape I) : Set I := {i | (q i).Long}
def Short (q : Shape I) : Prop := ∀ i, i ∉ q.active
def Lit (q : Shape I) (e : Edge I) : Prop := e.i ∈ q.active ∧ e.j ∈ q.active

def set (q : Shape I) (i : I) (s : Span) : Shape I := Function.update q i s
def rays (x : I → ℝ) : Shape I := fun i => .ray (x i)

variable {q r : Shape I} {i j : I} {a b : ℝ} {s t : Span} {e : Edge I} {x y : I → ℝ}

def scale (q : Shape I) (e : Edge I) (h : 0 < a) : Shape I :=
  fun i => if e.Away i then q i else (q i).scale h

@[simp] lemma active_scale (h : 0 < a) : (q.scale e h).active = q.active := by
  ext i; change ((q.scale e h) i).Long ↔ _
  unfold scale; split; rfl; exact Span.long_scale _

section
variable [Fintype I]

@[simp] lemma mem_zone : x ∈ q.zone ↔ ∀ i, x i ∈ q i := Iff.rfl

lemma zone_mono (h : q ≤ r) : q.zone ≤ r.zone :=
  fun _ hx i => h i (hx i)

@[simp] lemma lo_mem : q.lo ∈ q.zone := fun _ => Span.lo_mem

@[simp] lemma zone_le_zone : q.zone ≤ r.zone ↔ q ≤ r := by
  refine ⟨?_, zone_mono⟩
  intro h i a ha
  have m : Function.update q.lo i a ∈ q.zone := by
    intro j; by_cases g : j = i
    · simpa [g] using ha
    · rw [Function.update_of_ne g]
      exact Span.lo_mem
  have n := h m i
  simpa using n

lemma scale_mem (ha : 0 < a) : e.scale a x ∈ (q.scale e ha).zone ↔ x ∈ q.zone := by
  simp only [mem_zone]
  refine forall_congr' fun i => ?_
  by_cases h : e.Away i <;> simp [scale, h, Edge.scale]

end

lemma mem_active : i ∈ q.active ↔ (q i).Long := Iff.rfl

lemma active_mono (h : q ≤ r) : q.active ⊆ r.active :=
  fun {i} hi => Span.Long.up hi (h i)

lemma span_ray (h : i ∈ q.active) : q i = .ray (q.lo i) :=
  (Span.Long.ray_lo h).symm

lemma Lit.up (l : q.Lit e) (h : q ≤ r) : r.Lit e :=
  ⟨active_mono h l.1,active_mono h l.2⟩

@[simp] lemma lit_rev : q.Lit e.rev ↔ q.Lit e := and_comm

lemma Short.down (k : r.Short) (h : q ≤ r) : q.Short := fun _ hi => k _ (active_mono h hi)

@[simp] lemma rays_apply : rays x i = Span.ray (x i) := rfl
@[simp] lemma lo_rays : (rays x).lo = x := rfl
@[simp] lemma active_rays : (rays x).active = Set.univ := Set.ext fun _ => Iff.rfl
@[simp] lemma lit_rays : (rays x).Lit e := ⟨trivial,trivial⟩

@[simp] lemma le_rays : q ≤ rays x ↔ x ≤ q.lo :=
  ⟨fun h i => Span.le_ray.mp (h i), fun h i => Span.le_ray.mpr (h i)⟩

lemma rays_anti : Antitone (rays (I := I)) := fun _ _ h => le_rays.mpr h

@[simp] lemma set_eq : q.set i s i = s := Function.update_self ..

@[simp] lemma set_ne (h : j ≠ i) : q.set i s j = q j := Function.update_of_ne h ..

@[simp] lemma set_self : q.set i (q i) = q := Function.update_eq_self ..

@[simp] lemma set_set : (q.set i s).set i t = q.set i t := Function.update_idem ..

lemma set_le_iff : q.set i s ≤ r ↔ s ≤ r i ∧ ∀ j, j ≠ i → q j ≤ r j := by
  constructor
  · exact fun h => ⟨by simpa using h i,fun j n => by simpa [n] using h j⟩
  · rintro ⟨h,k⟩ j
    by_cases n : j=i
    · simpa [n] using h
    · simpa [n] using k j n

lemma set_mono (h : q ≤ r) (k : s ≤ t) : q.set i s ≤ r.set i t :=
  set_le_iff.mpr ⟨by simpa using k,fun j n => by simpa [n] using h j⟩

lemma set_le (h : s ≤ q i) : q.set i s ≤ q :=
  set_le_iff.mpr ⟨h,fun _ _ => le_rfl⟩

lemma le_set (h : q i ≤ s) : q ≤ q.set i s :=
  set_self.ge.trans (set_mono le_rfl h)

def front (q : Shape I) (i : I) (ha : 0 < a) : Shape I :=
  q.set i (.seg ⟨q.lo i, a, ha⟩)

def back (q : Shape I) (i : I) (a : ℝ) : Shape I :=
  q.set i (.ray (q.lo i + a))

@[simp] lemma front_here (ha : 0 < a) : q.front i ha i = .seg ⟨q.lo i,a,ha⟩ := set_eq

@[simp] lemma back_here : q.back i a i = .ray (q.lo i + a) := set_eq

@[simp] lemma front_ne (ha : 0 < a) (h : j ≠ i) : q.front i ha j = q j := set_ne h

@[simp] lemma back_ne (h : j ≠ i) : q.back i a j = q j := set_ne h

@[simp] lemma lo_front (ha : 0 < a) : (q.front i ha).lo = q.lo := by
  funext j; by_cases n : j=i <;> simp [lo,n]

@[simp] lemma active_front (ha : 0 < a) : (q.front i ha).active = q.active \ {i} := by
  ext j; by_cases n : j=i <;> simp [mem_active,n]

lemma active_back (h : i ∈ q.active) : (q.back i a).active = q.active := by
  ext j; by_cases n : j=i
  · subst j; simp [mem_active, mem_active.mp h]
  · simp [mem_active,n]

lemma front_le (h : i ∈ q.active) (ha : 0 < a) : q.front i ha ≤ q :=
  set_le (by rw [span_ray h]; exact Span.le_ray.mpr le_rfl)

lemma front_mono (h : q ≤ r) (g : q.lo i = r.lo i) (ha : 0 < a) :
    q.front i ha ≤ r.front i ha :=
  set_mono h (by rw [g])

lemma back_zero (h : i ∈ q.active) : q.back i 0 = q := by
  rw [back, add_zero, ← span_ray h, set_self]

lemma back_anti (h : a ≤ b) : q.back i b ≤ q.back i a :=
  set_mono le_rfl (Span.le_ray.mpr (by simpa using h))

lemma back_le (h : i ∈ q.active) (ha : 0 ≤ a) : q.back i a ≤ q :=
  (back_anti ha).trans (back_zero h).le

lemma Lit.front (l : q.Lit e) (h : e.Away i) (ha : 0 < a) : (q.front i ha).Lit e := by
  simpa only [Lit, active_front, Set.mem_sdiff, Set.mem_singleton_iff] using
    And.intro (And.intro l.1 h.1.symm) (And.intro l.2 h.2.symm)

section
variable [Fintype I]

lemma mem_zone_set :
    x ∈ (q.set i s).zone ↔ x i ∈ s ∧ ∀ j, j ≠ i → x j ∈ q j := by
  refine ⟨fun h => ⟨by simpa using h i,fun j n => by simpa [n] using h j⟩, ?_⟩
  rintro ⟨h,k⟩ j
  by_cases n : j=i
  · simpa [n] using h
  · simpa [n] using k j n

lemma zone_set (h : s ≤ q i) :
    (q.set i s).zone = q.zone ⊓ s.cut (ax i) := by
  apply SetLike.ext; intro x
  rw [Zone.mem_inf,Span.mem_cut,ax_apply]
  exact ⟨fun k => ⟨zone_mono (set_le h) k, (mem_zone_set.mp k).1⟩,
    fun k => mem_zone_set.mpr ⟨k.2, fun j _ => k.1 j⟩⟩

lemma zone_front (h : i ∈ q.active) (ha : 0 < a) :
    (q.front i ha).zone = q.zone ⊓ slab (ax i) (q.lo i) (q.lo i+a) :=
  zone_set ((set_le_iff.mp (front_le h ha)).1)

lemma zone_back (h : i ∈ q.active) (ha : 0 ≤ a) :
    (q.back i a).zone = q.zone ⊓ high (ax i) (q.lo i+a) :=
  zone_set ((set_le_iff.mp (back_le h ha)).1)

end

/-- Active on `S`, with basic bands elsewhere. -/
def panel (b : I → Band) (S : Set I) (x : I → ℝ) : Shape I :=
  fun i => if i ∈ S then .ray (x i) else .seg (b i)

/-- Schedule of shapes for an absolute face. In disc mode (`¬ t`)
the active axes stay put at the start of the basic interval.
In Laurent mode (`t`) they expand left. -/
def scene (t : Prop) (b : I → Band) (S : Set I) (n : ℕ) : Shape I :=
  panel b S (fun i => if t then (b i).lo - n else (b i).lo)

section
variable {B : I → Band} {S : Set I}

@[simp] lemma panel_in (h : i ∈ S) : panel B S x i = .ray (x i) := _root_.ite_eq_left h
@[simp] lemma panel_out (h : i ∉ S) : panel B S x i = .seg (B i) := _root_.ite_eq_right h

@[simp] lemma active_panel : (panel B S x).active = S := by
  ext i; by_cases h : i ∈ S <;> simp [h,mem_active]

lemma panel_anti (h : ∀ i ∈ S, x i ≤ y i) : panel B S y ≤ panel B S x := by
  intro i; by_cases k : i ∈ S
  · simpa [k] using h i k
  · simp [k]

variable {t : Prop} {n : ℕ}

@[simp] lemma active_scene : (scene t B S n).active = S := active_panel

lemma scene_mono : Monotone (scene t B S) := by
  intro _ _ h; apply panel_anti; intro _ _
  split
  · exact sub_le_sub_left (Nat.cast_le.mpr h) _
  · exact le_rfl

end
end Shape

/-- Splitting of a region (or subobject). -/
structure Parts {α : Type*} [Lattice α] [OrderBot α] (r u v : α) : Prop where
  sup_eq : u ⊔ v = r
  disjoint : Disjoint u v

namespace Parts
variable {α : Type*} [Lattice α] [OrderBot α] {r u v : α}

lemma symm (h : Parts r u v) : Parts r v u := ⟨(sup_comm ..).trans h.sup_eq,h.disjoint.symm⟩
lemma left (h : Parts r u v) : u ≤ r := le_sup_left.trans h.sup_eq.le
lemma right (h : Parts r u v) : v ≤ r := h.symm.left
lemma inf_eq (h : Parts r u v) : u ⊓ v = ⊥ := h.disjoint.eq_bot
lemma cover (h : Parts r u v) : r ≤ u ⊔ v := h.sup_eq.ge

end Parts

variable {C : Type u} [Category.{v} C] [Abelian C] [SubobjectComplete C] [LengthInf C] {L : C}

/-- Rectangle and kernel structure. -/
structure Mesh (I : Type) [Fintype I] (L : C) where
  box : Shape I → Subobject L
  K : Edge I → ℝ → Subobject L

  mono : Monotone box
  split {q : Shape I} {i : I} (hi : i ∈ q.active) {a : ℝ} (ha : 0 < a) :
    Parts (box q) (box (q.front i ha)) (box (q.back i a))

  cover : ⨆ x, box (Shape.rays x) = ⊤
  fill (x) : Subobject.Fill (fun n => ⨆ i, box ((Shape.rays x).back i n))

  weight : ℝ
  nonneg : 0 ≤ weight
  size {q : Shape I} (h : q.Short) :
    esize (box q) = ENNReal.ofReal (weight * ∏ i, (q i).width)

  anti (e) : Antitone (K e)
  rev (e a) : K e.rev a = K e a

  triangle (e f g : Edge I) (hi : f.i = e.i) (hj : g.i = e.j) (hk : f.j = g.j)
      {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    K e (a+b) ≤ K f a ⊔ K g b
  mark {q : Shape I} {e : Edge I} (he : q.Lit e) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    box q ⊓ K e (a+b) ≤ box (q.back e.i a) ⊔ box (q.back e.j b)

  interp {q : Shape I} {e : Edge I} (he : q.Lit e) {a : ℝ} (ha : 0 < a) :
    Parts (box q) (box (q.front e.i ha)) (box q ⊓ K e a)
  leaf {q : Shape I} {e f : Edge I} (he : q.Lit e) (hf : q.Lit f)
      (h : f.Away e.i) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    box q ⊓ K f b ≤ box (q.front e.i ha) ⊓ K f b ⊔ box q ⊓ K e a

namespace Mesh
variable [Fintype I]

structure Rescale (M N : Mesh I L) (e : Edge I) {a : ℝ} (ha : 0 < a) : Prop where
  boxes (q) : N.box (Shape.scale q e ha) = M.box q
  here (r) : N.K e (a * r) = M.K e r
  apart (f) (r) (h : e.Apart f) : N.K f r = M.K f r

/-- Arbitrarily large rescalings on any pair, by invertible integers. -/
def Large (M : Mesh I L) : Prop :=
  ∀ (e : Edge I) (b : ℝ), ∃ (n : ℕ) (h : 0 < (n : ℝ)) (N : Mesh I L),
    b < n ∧ IsIso (n • 𝟙 L) ∧ M.Rescale N e h

/-- Input region for the absolute face, before quotienting by kernels. -/
def face (M : Mesh I L) (t : Prop) (b : I → Band) (S : Set I) :=
  ⨆ n, M.box (Shape.scene t b S n)

end Mesh

end BSD.P3.Absolute

end OAI.NumberTheory.BirchSwinnertonDyer
