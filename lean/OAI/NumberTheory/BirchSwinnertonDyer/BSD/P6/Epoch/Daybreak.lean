module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Atlas
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Raw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Reach

/-!
# Switches from phases: inputs and family estimates

* `pointRaw`: raw switches at points.
* `Phase`, `Phase.Glint`: one-spoke unnormalized phase operation.
* Family estimates for the phases, reducing to leaf estimates.
* `Recovery`: undoing increases of cutoff.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch

open _root_.CategoryTheory CategoryTheory SharedCat P3.Stars

variable {s : Finset ℝ} (e : Epoch) (hs : e.Zone s)
lemma Short.adm {A B : Short s} (le : A ≤ B) {q r}
    (h : A.val.CanSwitch B.val q r) :
    ∃ a, Adm a q r A B := by
  obtain ⟨a, ha⟩ := Short.exists_delay le
  exact ⟨_, le, h, ha⟩

section

variable (k : Docking) {q r : ℝ} {A B : Short s}

/-- Raw arrow on points. -/
def pointRaw {a} (h : Adm a q r A B) :
    e.y hs k q A ⟶ e.y hs k r B :=
  (e.good_const Bgt.spark k q A).raw
    (e.good_const Bgt.spark k r B) hs (fun _ => h)

lemma pointRaw_congr {a} (h : Adm a q r A B)
    {a'} (h' : Adm a' q r A B) :
    e.pointRaw hs k h = e.pointRaw hs k h' := rfl

lemma pointRaw_id {a} (h : Adm a q q A A) :
    e.pointRaw hs k h = 𝟙 _ :=
  Good.raw_id ..

@[reassoc]
lemma pointRaw_comp {a b c t} {D : Short s}
    (h : Adm a q r A B) (g : Adm b r t B D) (j : Adm c q t A D) :
    e.pointRaw hs k h ≫ e.pointRaw hs k g =
      e.pointRaw hs k j :=
  Good.raw_comp ..

lemma pointRaw_mono (le : A ≤ B) (root : A.val.root = B.val.root) (cut : q ≤ r) :
    e.pointRaw hs k (Adm.same (A := A.val) le root cut) =
      (e.good_const Bgt.spark k q A).mono
        (e.good_const Bgt.spark k r B) hs (fun _ => le) (fun _ => root) (fun _ => cut) := rfl

end

/-- Endpoint phases for an epoch and zone.
Only used for indices on the face. Root phase should be the identity. -/
def Phase :=
  ∀ (k : Docking) (r : ℝ) (B : Short s) (_ : ℝ),
    e.y hs k r B ⟶ e.y hs k r B

variable {e hs}

namespace Phase

variable (P : e.Phase hs)

/-- Phase normalized at a nominal lower bound a. -/
def fromTime (a : ℝ) (k : Docking) (r : ℝ) (B : Short s) (x : ℝ) :
    e.y hs k r B ⟶ e.y hs k r B :=
  P k r B x ≫ PCat.time _ (-a)

lemma fromTime_shift (a : ℝ) (k r B x) :
    PCat.time _ a ≫ P.fromTime a k r B x = P k r B x := by
  rw [fromTime, PCat.time_natural_assoc, PCat.time_comp_time, add_neg_cancel,
    PCat.time_zero, Category.comp_id]

end Phase

/-- Live stationary-face family (for splitting into finitely many cases). -/
structure Locked (t : Finset ℝ) (y : ℝ) {I : Type} (B : I → Short s) : Prop where
  face (i) : (B i).val.face = t
  root (i) : (B i).val.root = y
  live (i) : (B i).val.mask.Nonempty

namespace Phase

variable (P : e.Phase hs)

/-- Estimates on phases. -/
structure Bound : Prop where
  root (k r) (B : Short s) : P k r B B.val.root = 𝟙 _
  leaf {I : Type} [Nonempty I] {b : Bgt I} {k r} {B : I → Short s}
    (hB : e.Good b k r B)
    {t y} (L : Locked t y B)
    (x a) (hi : ∀ i, (B i).val.Leaf x)
    (ha : ∀ i z, 0 < (B i).val.wind x () z → a ≤ z) :
    PCat.HasDel (hB.y hs) (hB.y hs) 0
      (fun i => P.fromTime a (k i) (r i) (B i) x)

/-- Switch laws on unnormalized phases. -/
structure Glint : Prop extends P.Bound where
  change (k) {a q r} {A B : Short s} (h : Adm a q r A B)
    {x} (hi : x ∈ A.val.face) :
    P k q A x ≫ e.pointRaw hs k h ≫ P k r B A.val.root =
      e.pointRaw hs k h ≫ P k r B x

end Phase

variable {I : Type} {b : Bgt I} {k : I → Docking} {q r : I → ℝ}
variable {B : I → Short s}

/-- Reduce target bounds to live stationary-face families.
The tag `x` takes values in the zone (for phase estimates, the phase leaf). -/
lemma locked_reduce (hB : e.Good b k r B) (x : I → ℝ) (hx : ∀ i, x i ∈ s)
    {X : PCat (e.base s b)} (f : PCat.Family X (hB.y hs))
    {a : ℝ}
    (H : ∀ (J : Type) [Nonempty J] (g : J → I) t y u
      (_L : Locked t y (fun j => B (g j))) (_hx : ∀ j, x (g j) = u),
      PCat.HasDel
        ((PCat.reindex ((b.change_pull g).can e s)).obj X)
        ((hB.reindex (b.change_pull g)).y hs)
        a (fun j => f (g j))) :
    PCat.HasDel X (hB.y hs) a f := by
  let tag : Option (↥s.powerset × ↥s × ↥s) → Set I
    | none => {i | (B i).val.mask = ∅}
    | some (t, y, u) => {i | (B i).val.face = t.val ∧
        (B i).val.root = y.val ∧ (B i).val.mask.Nonempty ∧ x i = u.val}
  refine PCat.HasDel.cover tag ?_ ?_

  · intro i
    rcases (B i).val.mask.eq_empty_or_nonempty with h|h
    · exact ⟨none,h⟩
    exact ⟨some (⟨_,Finset.mem_powerset.mpr (B i).face_subset⟩,
      ⟨_,(B i).face_subset (B i).val.root_mem⟩, ⟨_,hx i⟩),rfl,rfl,h,rfl⟩
  · rintro (_|⟨t,y,u⟩)
    · apply PCat.HasDel.zero.congr
      rintro ⟨i,hi⟩
      have hd := (e.good_const Bgt.spark (k i) (r i) (B i)).dead hs (fun _ => hi)
      exact hd.eq_of_tgt _ _
    · let J := ↥(tag (some (t,y,u)))
      cases isEmpty_or_nonempty J
      · exact PCat.HasDel.zero.congr (fun i => isEmptyElim (α := J) i)
      exact H J Subtype.val t y u
        ⟨fun i => i.property.1, fun i => i.property.2.1, fun i => i.property.2.2.1⟩
        (fun i => i.property.2.2.2)

namespace Phase.Bound

variable {P : e.Phase hs}

lemma via_alive (G : P.Bound) (hB : e.Good b k r B) (x : I → ℝ)
    (hx : ∀ i, x i ∈ (B i).val.face)
    (a : ℝ)
    (ha : ∀ i, (B i).val.mask.Nonempty → x i = (B i).val.root → a ≤ 0)
    (hl : ∀ i, (B i).val.mask.Nonempty → x i ≠ (B i).val.root →
      ∀ z, 0 < (B i).val.wind (x i) () z → a ≤ z) :
    PCat.HasDel (hB.y hs) (hB.y hs) 0
      (fun i => P.fromTime a (k i) (r i) (B i) (x i)) := by
  apply locked_reduce hB x (fun i => (B i).face_subset (hx i))
  intro J hJ g t y u L xu
  have h := hB.reindex (b.change_pull g)
  by_cases e : u = y
  · have xu' (j) := ((xu j).trans e).trans (L.root j).symm
    have na : 0 ≤ -a := by
      obtain ⟨j⟩ := hJ
      exact neg_nonneg.mpr (ha _ (L.live j) (xu' j))
    refine PCat.HasDel.of_arrow _ ((h.y hs).forward_time na).del (fun j => ?_)
    rw [xu', fromTime, G.root, Category.id_comp]
    rfl
  · have un (j : J) : x (g j) ≠ (B (g j)).val.root := by
      rw [xu, L.root]; exact e
    refine (G.leaf h L u a (fun j => xu j ▸ ⟨hx _,un j⟩)
      (fun j => xu j ▸ hl _ (L.live j) (un j))).congr (fun j => ?_)
    rw [xu]

lemma via_delay (G : P.Bound) (hB : e.Good b k r B)
    {A : I → Short s} (le : A ≤ B)
    {a : ℝ} (ha : ∀ i, (A i).val.Delay a (B i).val) :
    PCat.HasDel (hB.y hs) (hB.y hs) 0
      (fun i => P.fromTime a (k i) (r i) (B i) (A i).val.root) :=
  G.via_alive hB _
    (fun i => (le i).1 (A i).val.root_mem) _
    (fun i h => (Inclines.of_delay (le i) (ha i) h).same)
    (fun i h => (Inclines.of_delay (le i) (ha i) h).move)

lemma hasDel_change (G : P.Bound) {A : I → Short s}
    (hA : e.Good b k q A) (hB : e.Good b k r B)
    {a : ℝ} (h : ∀ i, Adm a (q i) (r i) (A i) (B i)) :
    PCat.HasDel (hA.y hs) (hB.y hs) a
      (fun i => e.pointRaw hs (k i) (h i) ≫ P (k i) (r i) (B i) (A i).val.root) := by
  have d : PCat.HasDel (hA.y hs) (hB.y hs) a
      (fun i => e.pointRaw hs (k i) (h i) ≫ PCat.time _ a) := by
    refine PCat.HasDel.of_arrow _ (PCat.del_comp_time (hA.raw_decay hB hs h)) (fun i => ?_)
    rw [Functor.map_comp]
    rfl
  refine (d.comp_zero (G.via_delay hB (A := A) (fun i => (h i).le)
    (fun i => (h i).delay))).congr fun i => ?_
  erw [Category.assoc, P.fromTime_shift a (k i) (r i) (B i) (A i).val.root]

end Phase.Bound

abbrev Good.rise (hq : e.Good b k q B) (hr : e.Good b k r B) (hs : e.Zone s)
    (h : q ≤ r) : hq.y hs ⟶ hr.y hs :=
  hq.mono hr hs le_rfl (fun _ => rfl) h

/-- Recovery of a rise. It suffices to check on locked families. -/
def Recovery (e : Epoch) (hs : e.Zone s) : Prop :=
  ∀ {I : Type} [Nonempty I] {b : Bgt I} {k q r} {B : I → Short s}
    (hq : e.Good b k q B) (hr : e.Good b k r B) (h : q ≤ r)
    {t y} (_ : Locked t y B),
    ∃ g, hq.rise hr hs h ≫ g = 𝟙 _ ∧ g ≫ hq.rise hr hs h = 𝟙 _ ∧ Del 0 g

section

variable (e hs) (l : Docking) (A : Short s) {v w : ℝ} (h : v ≤ w)

abbrev rise : e.y hs l v A ⟶ e.y hs l w A :=
  (e.good_const Bgt.spark l v A).rise
    (e.good_const Bgt.spark l w A) hs (fun _ => h)

end

namespace Recovery

variable (R : Recovery e hs)
include R

lemma iso (l : Docking) (A : Short s) {v w : ℝ} (h : v ≤ w) :
    IsIso (e.rise hs l A h) := by
  rcases A.val.mask.eq_empty_or_nonempty with d|d
  · exact ⟨0, ((e.good_const ..).dead hs fun _ => d).eq_of_tgt _ _,
      ((e.good_const ..).dead hs fun _ => d).eq_of_tgt _ _⟩

  obtain ⟨g,e₁,e₂,_⟩ := R (e.good_const Bgt.spark l v A)
    (e.good_const _ l w A) (fun _ => h)
    ⟨fun _ => rfl, fun _ => rfl, fun _ => d⟩
  exact ⟨g,e₁,e₂⟩

abbrev back (l : Docking) (A : Short s) {v w : ℝ} (h : v ≤ w) :=
  letI := R.iso l A h
  inv (e.rise hs l A h)

lemma right (l : Docking) (A : Short s) {v w : ℝ} (h : v ≤ w) :
    e.rise hs l A h ≫ R.back l A h = 𝟙 _ :=
  letI := R.iso l A h
  IsIso.hom_inv_id _

lemma left (l : Docking) (A : Short s) {v w : ℝ} (h : v ≤ w) :
    R.back l A h ≫ e.rise hs l A h = 𝟙 _ :=
  letI := R.iso l A h
  IsIso.inv_hom_id _

lemma credit (hq : e.Good b k q B) (hr : e.Good b k r B) (h : q ≤ r) :
    PCat.HasDel (hr.y hs) (hq.y hs) 0 (fun i => R.back (k i) (B i) (h i)) := by
  apply locked_reduce hq _ (fun i => (B i).face_subset (B i).val.root_mem)
  intro J _ g t y _ L _
  obtain ⟨f,e₁,_,d⟩ := R (hq.reindex (b.change_pull g))
    (hr.reindex (b.change_pull g)) (fun j => h (g j)) L
  refine PCat.HasDel.of_arrow _ d (fun j => ?_)
  symm
  have := R.iso (k (g j)) (B (g j)) (h (g j))
  apply IsIso.inv_eq_of_hom_inv_id
  exact (Functor.map_comp _ _ _).symm.trans
    ((congrArg (PCat.point _ j).map e₁).trans ((PCat.point _ j).map_id _))

end Recovery

namespace Phase

variable (P : e.Phase hs)

section

variable (k' : Docking) {v w : ℝ} {A D : Short s}

/-- Raw then phase at the vacated root on the target. -/
def go (le : A ≤ D) (c : A.val.CanSwitch D.val v w) :
    e.y hs k' v A ⟶ e.y hs k' w D :=
  e.pointRaw hs k' (Short.adm le c).choose_spec ≫ P k' w D A.val.root

lemma go_adm {a} (h : Adm a v w A D) :
    P.go k' h.le h.can = e.pointRaw hs k' h ≫ P k' w D A.val.root := rfl

variable {P}

lemma Glint.go_same (G : P.Glint) (le : A ≤ D)
    (root : A.val.root = D.val.root) (cut : v ≤ w) :
    P.go k' le (Aster.canSwitch_same root cut) =
      e.pointRaw hs k' (Adm.same (A := A.val) le root cut) := by
  rw [go, root, G.root, Category.comp_id]
  rfl

lemma Glint.go_rise (G : P.Glint) (A : Short s) (cut : v ≤ w) :
    P.go k' (le_refl A) (A.can_same cut) = e.rise hs k' A cut :=
  G.go_same k' _ rfl cut

lemma Glint.go_triangle (G : P.Glint) {C : Short s} {t}
    (le : A ≤ C) (le' : C ≤ D)
    (c : A.val.CanSwitch C.val v t)
    (d : C.val.CanSwitch D.val t w)
    (j : A.val.CanSwitch D.val v w) :
    P.go k' le c ≫ P.go k' le' d = P.go k' (le.trans le') j := by
  rw [go, go, go, Category.assoc, G.change _ _ (le.1 A.val.root_mem)]
  exact pointRaw_comp_assoc ..

end

/-- Build the pilot out of recovery of cutoff rises and phase calculus. -/
def pilot (G : P.Glint) (R : Recovery e hs) : Pilot e hs where
  go k _ _ _ _ := P.go k
  refl k q A := (G.go_same k (le_refl A) rfl le_rfl).trans (e.pointRaw_id ..)
  triangle k _ _ _ _ _ _ := G.go_triangle k
  undo k A _ _ := R.back k A
  right k A _ _ h := by rw [G.go_rise k A h, R.right]
  left k A _ _ h := by rw [G.go_rise k A h, R.left]
  bound hA hB le c _ ha :=
    G.toBound.hasDel_change hA hB (fun i => ⟨le i, c i, ha i⟩)
  credit := R.credit

end Phase
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch
