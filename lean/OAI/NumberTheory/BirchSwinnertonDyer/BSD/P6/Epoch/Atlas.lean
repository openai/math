module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Y
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Gather

/-!
# Cutoff calculus for points and families

General extension of the arrow calculus from admissible to arbitrary
switches by inverting cutoff increases. We include the delay estimates
in families. `Pilot` has the required inputs, `Atlas` has all arrows.

Two levels of uniformity:

* An identity of PCat arrows can always be tested pointwise.
* The matrix/propagation estimates (which give the right to form the
  arrows in the first place) **must be established uniformly**.
  In particular we only allow non-admissible cutoff switches in
  families when one can go via higher cutoffs within budget.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch

open _root_.CategoryTheory CategoryTheory SharedCat P3.Stars

variable {I J : Type} {s : Finset ℝ}

/-- Coordinates at a point. -/
abbrev y (e : Epoch) (hs : e.Zone s) (k : Docking) (q : ℝ) (A : Short s) :
    PCat (e.base s Bgt.spark) :=
  (e.good_const Bgt.spark k q A).y hs

lemma Short.can_same (A : Short s) {x y} (h : x ≤ y) :
    A.val.CanSwitch A.val x y :=
  Aster.canSwitch_same rfl h

lemma Short.existsCan {A B : Short s} (le : A ≤ B) (x y : ℝ) :
    ∃ z ≥ y, A.val.CanSwitch B.val x z := by
  obtain ⟨z,hz,h⟩ := ((Filter.eventually_ge_atTop y).and
    (B.val.arithmetic_uniform.switch_eventually
      ((A.val.uniform_le B.val).mpr le) x)).exists
  exact ⟨_,hz,(A.val.canSwitch_uniform _).mp h⟩

lemma same_delay {A B : Short s} (e : A.val.root = B.val.root) :
    A.val.Delay 0 B.val :=
  fun _ _ => by rw [e,sub_self]

lemma Short.exists_delay {A B : Short s} (h : A ≤ B) : ∃ a, A.val.Delay a B.val := by
  by_cases e : A.val.root = B.val.root
  · exact ⟨_,same_delay e⟩
  have hx : B.val.Leaf A.val.root := ⟨h.1 A.val.root_mem,e⟩
  obtain ⟨a,_,_,ha⟩ := B.property.2 _ hx
  refine ⟨a,fun x hb => ?_⟩
  obtain ⟨pos,hb'⟩ := hb
  exact (ha _ _ ((add_pos (pos _ hx.1)
    (mul_pos (Real.exp_pos _) (pos _ B.val.root_mem))).trans (hb' _ hx))).1

/-- Permission to switch out of A toward B. Independent of target cutoff. -/
structure Flight (b : Bgt I) (q : I → ℝ) (A B : I → Short s) : Prop where
  le (i) : A i ≤ B i
  bounded : ∃ a, ∀ i, (A i).val.Delay a (B i).val
  high : ∃ z, b.Cut z ∧ ∀ i, (A i).val.CanSwitch (B i).val (q i) (z i)

namespace Flight

variable {b : Bgt I} {q r : I → ℝ} {A B : I → Short s}

lemma via {a : ℝ} (hr : b.Cut r) (le : ∀ i, A i ≤ B i)
    (can : ∀ i, (A i).val.CanSwitch (B i).val (q i) (r i))
    (ha : ∀ i, (A i).val.Delay a (B i).val) :
    Flight b q A B :=
  ⟨le, ⟨_,ha⟩, ⟨_,hr,can⟩⟩

lemma same (hq : b.Cut q) (le : ∀ i, A i ≤ B i)
    (e : ∀ i, (A i).val.root = (B i).val.root) :
    Flight b q A B :=
  via hq le (fun i => Aster.canSwitch_same (e i) le_rfl) (fun i => same_delay (e i))

lemma refl (hq : b.Cut q) : Flight b q A A :=
  same hq (fun _ => le_rfl) fun _ => rfl

lemma fixed (b : Bgt I) (q : ℝ) {A B : Short s} (le : A ≤ B) :
    Flight b (fun _ => q) (fun _ => A) (fun _ => B) := by
  obtain ⟨_,ha⟩ := Short.exists_delay le
  obtain ⟨_,_,h⟩ := Short.existsCan le q q
  exact via (b.cut_const _) (fun _ => le) (fun _ => h) (fun _ => ha)

lemma of_upper {e : Epoch} {k : I → Docking} {a u : ℝ}
    (hB : e.Good b k r B) (hq : ∀ i, q i ≤ u)
    (le : ∀ i, A i ≤ B i) (ha : ∀ i, (A i).val.Delay a (B i).val) :
    Flight b q A B := by
  obtain ⟨_,hz,_,h⟩ := hB.raise u
  exact via hz le (fun i => (h i _ (le i)).mono (hq i) le_rfl) ha

lemma high_ge (f : Flight b q A B) (hr : b.Cut r) :
    ∃ z, b.Cut z ∧ r ≤ z ∧ ∀ i, (A i).val.CanSwitch (B i).val (q i) (z i) := by
  obtain ⟨_,hz,h⟩ := f.high
  exact ⟨_,hz.max hr,fun _ => le_max_right ..,
    fun i => (h i).mono le_rfl (le_max_left ..)⟩

lemma reindex (f : Flight b q A B) {c : Bgt J} {j : J → I} (hj : b.Change c j) :
    Flight c (fun i => q (j i)) (fun i => A (j i)) (fun i => B (j i)) := by
  obtain ⟨_,h⟩ := f.bounded
  obtain ⟨_,hz,h'⟩ := f.high
  exact via (hz.reindex hj) (fun _ => f.le _) (fun _ => h' _) (fun _ => h _)

end Flight

/-- Point arrow calculus after removing denominators. -/
structure Atlas (e : Epoch) (hs : e.Zone s) where
  map (k : Docking) (q r : ℝ) {A B : Short s} (h : A ≤ B) :
    e.y hs k q A ⟶ e.y hs k r B
  id (k q) (A : Short s) : map k q q (le_refl A) = 𝟙 _
  comp (k q r t) {A B D : Short s} (h : A ≤ B) (g : B ≤ D) :
    map k q r h ≫ map k r t g = map k q t (h.trans g)
  bound {I : Type} {b : Bgt I} {k q r} {A B : I → Short s}
    (hA : e.Good b k q A) (hB : e.Good b k r B)
    (f : Flight b q A B) {a} (ha : ∀ i, (A i).val.Delay a (B i).val) :
    PCat.HasDel (hA.y hs) (hB.y hs) a
      (fun i => map (k i) (q i) (r i) (f.le i))

/-- Point arrow calculus, admissible only. -/
structure Pilot (e : Epoch) (hs : e.Zone s) where
  go (k : Docking) {q r : ℝ} {A B : Short s}
    (h : A ≤ B) (c : A.val.CanSwitch B.val q r) :
    e.y hs k q A ⟶ e.y hs k r B
  refl (k q) (A : Short s) : go k (le_refl A) (A.can_same (le_refl q)) = 𝟙 _

  triangle (k) {q r t} {A B D : Short s} (h : A ≤ B) (g : B ≤ D)
    (c : A.val.CanSwitch B.val q r) (d : B.val.CanSwitch D.val r t)
    (e : A.val.CanSwitch D.val q t) :
    go k h c ≫ go k g d = go k (h.trans g) e
  undo (k : Docking) (A : Short s) {q r : ℝ} (h : q ≤ r) :
    e.y hs k r A ⟶ e.y hs k q A
  right (k A) {q r} (h : q ≤ r) : go k le_rfl (A.can_same h) ≫ undo k A h = 𝟙 _
  left (k A) {q r} (h : q ≤ r) : undo k A h ≫ go k le_rfl (A.can_same h) = 𝟙 _
  bound {I : Type} {b : Bgt I} {k q r} {A B : I → Short s}
    (hA : e.Good b k q A) (hB : e.Good b k r B)
    (h : ∀ i, A i ≤ B i)
    (c : ∀ i, (A i).val.CanSwitch (B i).val (q i) (r i))
    {a} (ha : ∀ i, (A i).val.Delay a (B i).val) :
    PCat.HasDel (hA.y hs) (hB.y hs) a (fun i => go (k i) (h i) (c i))
  credit {I : Type} {b : Bgt I} {k q r} {A : I → Short s}
    (hq : e.Good b k q A) (hr : e.Good b k r A) (h : q ≤ r) :
    PCat.HasDel (hr.y hs) (hq.y hs) 0 (fun i => undo (k i) (A i) (h i))

namespace Pilot

variable {e : Epoch} {hs : e.Zone s} (P : Pilot e hs) (k : Docking)
variable {A B D : Short s} {q r t : ℝ}

abbrev up (A : Short s) (h : q ≤ r) :=
  P.go k le_rfl (A.can_same h)

lemma up_mono (A : Short s) (h : q ≤ r) : Mono (P.up k A h) :=
  ⟨fun f g e => by
    rw [← Category.comp_id f, ← Category.comp_id g, ← P.right k A h,
      ← Category.assoc, e, Category.assoc]⟩

lemma up_up (A : Short s) (h : q ≤ r) (g : r ≤ t) :
    P.up k A h ≫ P.up k A g = P.up k A (h.trans g) :=
  P.triangle ..

lemma go_up (h : A ≤ B) (c : A.val.CanSwitch B.val q r) (g : r ≤ t) :
    P.go k h c ≫ P.up k B g = P.go k h (c.mono le_rfl g) :=
  P.triangle ..

private theorem exists_map (q r) (h : A ≤ B) :
    ∃ f : e.y hs k q A ⟶ e.y hs k r B,
      ∀ {t} (g : r ≤ t) (c : A.val.CanSwitch B.val q t),
      f ≫ P.up k B g = P.go k h c := by
  obtain ⟨u,ru,d⟩ := Short.existsCan h q r
  let f := P.go k h d ≫ P.undo k B ru
  have ef : f ≫ P.up k B ru = P.go k h d := by
    unfold f up; rw [Category.assoc, P.left, Category.comp_id]
  refine ⟨f,fun {t} g c => ?_⟩
  have := P.up_mono k B (le_max_left t u)
  apply (cancel_mono (P.up k B (le_max_left t u))).mp

  rw [Category.assoc, P.up_up, ← P.up_up k B ru (le_max_right ..),
    ← Category.assoc, ef, P.go_up, P.go_up]

opaque value (q r) (h : A ≤ B) :
    {f : e.y hs k q A ⟶ e.y hs k r B //
      ∀ {t} (g : r ≤ t) (c : A.val.CanSwitch B.val q t),
      f ≫ P.up k B g = P.go k h c} :=
  ⟨_, (P.exists_map k q r h).choose_spec⟩

def map (q r) (h : A ≤ B) : e.y hs k q A ⟶ e.y hs k r B :=
  (P.value k q r h).val

lemma map_up (h : A ≤ B) (g : r ≤ t) (c : A.val.CanSwitch B.val q t) :
    P.map k q r h ≫ P.up k B g = P.go k h c :=
  (P.value k q r h).property g c

lemma map_eq (h : A ≤ B) (c : A.val.CanSwitch B.val q r) :
    P.map k q r h = P.go k h c := by
  rw [← P.map_up k h le_rfl c, up, P.refl, Category.comp_id]

lemma map_via (h : A ≤ B) (g : r ≤ t) (c : A.val.CanSwitch B.val q t) :
    P.map k q r h = P.go k h c ≫ P.undo k B g := by
  rw [← P.map_up k h g c, Category.assoc, up, P.right, Category.comp_id]

lemma map_id (q) (A : Short s) : P.map k q q (le_refl A) = 𝟙 _ :=
  (P.map_eq k _ (A.can_same le_rfl)).trans (P.refl ..)

lemma map_comp (q r t) (h : A ≤ B) (g : B ≤ D) :
    P.map k q r h ≫ P.map k r t g = P.map k q t (h.trans g) := by
  obtain ⟨r',rr,c⟩ := Short.existsCan h q r
  obtain ⟨t',tt,d⟩ := Short.existsCan g r' t
  obtain ⟨u,tu,v⟩ := Short.existsCan (h.trans g) q t'
  have d' := d.mono le_rfl tu
  have d'' := d'.mono rr le_rfl
  have := P.up_mono k D (tt.trans tu)
  have h₁ : P.up k B rr ≫ P.go k g d' = P.go k g d'' := P.triangle ..
  rw [← cancel_mono (P.up k D (tt.trans tu)), Category.assoc,
    P.map_up _ _ _ d'', P.map_up _ _ _ v, ← h₁, ← Category.assoc,
    P.map_up _ _ _ c]
  exact P.triangle ..

def atlas : Atlas e hs where
  map k q r _ _ h := P.map k q r h
  id := P.map_id
  comp k q r t _ _ _ h g := P.map_comp k q r t h g
  bound {I b k q r A B} hA hB f {a} ha := by
    obtain ⟨_,hz,h,c⟩ := f.high_ge hB.cut
    have hC := hB.change hz
    exact ((P.bound hA hC f.le c ha).comp_zero (P.credit hB hC h)).congr
      (fun _ => (P.map_via ..).symm)

lemma atlas_eq (h : A ≤ B) (c : A.val.CanSwitch B.val q r) :
    P.atlas.map k q r h = P.go k h c :=
  P.map_eq k h c

end Pilot
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch
