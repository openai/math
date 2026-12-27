module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Motion.Placement


/-! ## The mobile palette and cube masks

The chosen scalar labels lift the entire additive game of positive
boxes. The same splitting on individual sections supplies the
projectors separating cubes.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

namespace BSD.P4.Motion

open _root_.CategoryTheory CategoryTheory Limits P3.Global
open P2 hiding Cell
open SharedCat hiding Cell

namespace Panel

variable {C : Context} {d : Type}

abbrev Leaf (d : Type) := Page d Pole
abbrev shell (x : Leaf d) : Plain d := Twist.rectangle (fun i => (x i).val)
abbrev egg (x : Leaf d) : Address d := ⟨1, shell x⟩
abbrev heart (C : Context) (d : Type) : Leaf d :=
  fun _ => ⟨_, show 0 < mass (C.R.b • Pole.H) from by simpa using C.R.b_pos⟩

lemma shell_mono : Monotone (shell (d := d)) :=
  fun _ _ h => ⟨h, le_rfl⟩

lemma tall_egg (x : Leaf d) : Tall C (egg x) := by
  refine Address.Room.rect rfl ?_
  intro i
  simpa [egg, shell] using (x i).2

lemma apart_scale {a b : Pole} (h : apart a b) (r s : ℝ) : apart (r • a) (s • b) := by
  rw [Pole.apart_def] at *
  intro i
  rcases h i with h | h <;> simp [h]

lemma tax_none (C : Context) (w : Wrd d) (D : Plain d) :
    tax C w (LegTwist.plain D) = w.margin C.model.cost :=
  Desk.tax_plain _ _ rfl

variable {x y z : Leaf d} {i : d}

lemma shell_sub (h : ∀ j ≠ i, x j = z j) :
    shell z - Twist.unary i ((z i).val - (x i).val) = shell x := by
  refine Twist.ext (funext fun j => ?_) (by simp [shell])
  by_cases hj : j = i <;> simp [shell, hj, h]

variable [Fintype d] [LinearOrder d] (p : Panel C d)

abbrev poly : Plain d ⥤ Obj p.M :=
  LegTwist.plain.monotone'.functor ⋙ p.showSec 1

lemma poly_sum {D E F : Plain d} (a b : Cut Pole) (ha : apart a.val b.val)
    (ae : D - Twist.unary i a.val = E) (bf : D - Twist.unary i b.val = F)
    (s : D.seam = 0) (h : Tall C (Address.mk 1 D)) (w : D.width i = a.val.width + b.val.width)
    (f : E ⟶ D) (g : F ⟶ D) :
    IsIso (biprod.desc (p.poly.map f) (p.poly.map g)) := by
  refine p.split_iso (D := LegTwist.plain D) (B := LegTwist.plain E) (E := LegTwist.plain F)
    (w := 1) a b ha ?_ ?_ ?_ ?_ ?_ w _ _

  · exact LegTwist.ext ae (by simp)
  · exact LegTwist.ext bf (by simp)
  · simp [s]
  · rw [Safe, tax_none]
    exact h.wide
  · simp [tax_none]

abbrev stretch (q : Cell d) (a : Cut Pole) : Cut Pole :=
  ⟨q.side • a.val, smul_nonneg q.side_pos.le a.2⟩

omit [LinearOrder d] [Fintype d] in
lemma plant_shift {x z : Leaf d} (h : ∀ j ≠ i, x j = z j)
    (h' : x i ≤ z i) (b : ℝ) (q : Cell d) :
    plant b q (shell z) - Twist.unary i (stretch q (Pos.diff h')).val =
      plant b q (shell x) := by
  rw [← shell_sub h, plant_sub]
  exact congrArg (_ - ·) (Twist.unary_smul ..)

abbrev spike (h : x ≤ z) : p.bed (egg x) ⟶ p.bed (egg z) :=
  p.widthMap 1 (shell_mono h)

lemma sprouts (h : Page.Split z x y) (l : x ≤ z) (r : y ≤ z) (q) :
    IsIso (biprod.desc (p.spike l q) (p.spike r q)) := by
  rcases h with ⟨i, hi, h⟩
  refine p.poly_sum _ _ (apart_scale hi.apart _ _)
    (plant_shift (fun j a => (h j a).1) hi.left C.R.b q)
    (plant_shift (fun j a => (h j a).2) hi.right C.R.b q)
    (by simp [shell]) ((tall_egg z).place ..) ?_ (homOfLE (plant_mono _ _ (shell_mono l)))
      (homOfLE (plant_mono _ _ (shell_mono r)))
  rw [plant_width]
  simpa [shell, stretch, ← mul_add, q.side_pos.ne'] using hi.width

end Panel

namespace Shutter

open P3.Mask Panel Function

variable {C : Context} {d : Type} {i : d}

lemma pole_width (I : Arc) (b) :
    (I.pole b).width = b * (I.r - I.l) := by
  simp [Arc.pole, dy, mul_sub]

lemma apart_dirs : apart Pole.H dy := by
  rw [Pole.apart_def]
  intro x
  simp [dy, Pole.H, Pole.atBase_apply]

  by_contra! h
  rcases h with ⟨⟨a, ha, rfl⟩, b, hb, e⟩
  cases Sum.inl.inj e
  simp only [Set.mem_ofPred_eq] at ha hb
  simp [ha] at hb

abbrev Box (d : Type) := d → Arc
variable (C)
abbrev box (A : Box d) : Plain d := Twist.rectangle fun i => (A i).pole C.R.b
lemma box_top : box C (⊤ : Box d) = hub C.R.b := by
  unfold box hub
  exact congrArg Twist.rectangle (funext fun i => Arc.pole_top _)

lemma order : Monotone (box C (d := d)) :=
  fun _ _ h => ⟨fun i => Arc.pole_mono (h i) C.R.b_pos.le, le_rfl⟩

lemma tall_box (A : Box d) : Tall C (Address.mk 1 (box C A)) := by
  refine Address.Room.rect rfl ?_
  intro i
  simp [box, pole_width]
  exact mul_pos C.R.b_pos (sub_pos.mpr (A i).lt)

variable {C} [LinearOrder d] {A B : Box d} {t : ℝ}

abbrev Cross (i : d) (t : ℝ) (A : Box d) := (A i).l < t ∧ t < (A i).r

namespace Cross
variable (h : Cross i t A)

abbrev L : Box d :=
  update A i ⟨_, _, (A i).nonneg, h.1, h.2.le.trans (A i).le_one⟩
abbrev R : Box d :=
  update A i ⟨_, _, (A i).nonneg.trans h.1.le, h.2, (A i).le_one⟩

lemma left : h.L ≤ A := by
  intro j
  by_cases g : j = i
  · simpa [L, g, Arc.le_iff] using h.2.le
  · simp [L, g]

lemma right : h.R ≤ A := by
  intro j
  by_cases g : j = i
  · simpa [R, g, Arc.le_iff] using h.1.le
  · simp [R, g]

lemma contained_l (a : B ≤ A) (b : (B i).r ≤ t) : B ≤ h.L := by
  intro j
  by_cases g : j = i
  · simpa [L, g, Arc.le_iff, b] using (a i).1
  · simpa [L, g] using a j

lemma contained_r (a : B ≤ A) (b : t ≤ (B i).l) : B ≤ h.R := by
  intro j
  by_cases g : j = i
  · simpa [R, g, Arc.le_iff, b] using (a i).2
  · simpa [R, g] using a j

variable [Fintype d] (p : Panel C d)

lemma split (f : box C h.L ⟶ box C A) (g : box C h.R ⟶ box C A) :
    IsIso (biprod.desc (p.poly.map f) (p.poly.map g)) := by
  let a : Cut Pole :=
    ⟨(C.R.b * ((A i).r - t)) • Pole.H, smul_nonneg
      (mul_pos C.R.b_pos (sub_pos.mpr h.2)).le Pole.H_nonneg⟩
  let b : Cut Pole :=
    ⟨(C.R.b * (t - (A i).l)) • dy, smul_nonneg
      (mul_pos C.R.b_pos (sub_pos.mpr h.1)).le dy_nonneg⟩
  refine p.poly_sum (i := i) a b (apart_scale apart_dirs _ _) ?_ ?_ rfl (tall_box _ _) ?_ _ _
  · refine Twist.ext (funext fun j => ?_) (by simp [box])
    by_cases g : j = i
    · simp [box, L, g, a, Arc.pole]
      module
    · simp [box, L, g]
  · refine Twist.ext (funext fun j => ?_) (by simp [box])

    by_cases g : j = i
    · simp [box, R, g, b, Arc.pole]
      module
    · simp [box, R, g]
  · simp [box, pole_width, a, b, dy]
    ring

lemma project {M : Type*} [Category* M] [Preadditive M] [HasBinaryBiproducts M]
    {X Y Z : M} (f : X ⟶ Z) (g : Y ⟶ Z) (h : IsIso (biprod.desc f g)) :
    ∃ e : Z ⟶ Z, f ≫ e = f ∧ g ≫ e = 0 := by
  let e := inv (biprod.desc f g) ≫ biprod.fst ≫ f
  have w : biprod.desc f g ≫ e = biprod.fst ≫ f := by simp [e]
  exact ⟨e, by simpa using congrArg (biprod.inl ≫ ·) w,
    by simpa using congrArg (biprod.inr ≫ ·) w⟩

include h

lemma get :
    ∃ e : p.poly.obj (box C A) ⟶ p.poly.obj (box C A), ∀ B, B ≤ A →
      ∀ (f : box C B ⟶ box C A),
      ((B i).r ≤ t → p.poly.map f ≫ e = p.poly.map f) ∧
      (t ≤ (B i).l → p.poly.map f ≫ e = 0) ∧
      ∃ g, p.poly.map f ≫ e = g ≫ p.poly.map f := by
  let l := homOfLE (order C h.left)
  let r := homOfLE (order C h.right)
  obtain ⟨e, he, hr⟩ := project (p.poly.map l) (p.poly.map r) (h.split p l r)

  have L (B) (a : B ≤ A) (f : box C B ⟶ box C A) (b : (B i).r ≤ t) :
      p.poly.map f ≫ e = p.poly.map f := by
    have : f = homOfLE (order C (h.contained_l a b)) ≫ l := Subsingleton.elim ..
    rw [this, p.poly.map_comp, Category.assoc, he]
  have R (B) (a : B ≤ A) (f : box C B ⟶ box C A) (b : t ≤ (B i).l) :
      p.poly.map f ≫ e = 0 := by
    have : f = homOfLE (order C (h.contained_r a b)) ≫ r := Subsingleton.elim ..
    rw [this, p.poly.map_comp, Category.assoc, hr, comp_zero]
  refine ⟨e, fun B a f => ⟨L B a f, R B a f, ?_⟩⟩
  by_cases hl : (B i).r ≤ t
  · exact ⟨𝟙 _, by rw [L _ a f hl, Category.id_comp]⟩
  by_cases hr : t ≤ (B i).l
  · exact ⟨0, by rw [R _ a f hr, zero_comp]⟩
  have k : Cross i t B := ⟨not_le.mp hr, not_le.mp hl⟩
  let x := homOfLE (order C k.left)
  let y := homOfLE (order C k.right)
  have := k.split p x y
  obtain ⟨g, hg, hg'⟩ := project _ _ this
  refine ⟨g, (cancel_epi (biprod.desc (p.poly.map x) (p.poly.map y))).mp ?_⟩
  apply biprod.hom_ext'
  · rw [biprod.inl_desc_assoc, biprod.inl_desc_assoc, ← Category.assoc, ← p.poly.map_comp,
      L _ (k.left.trans a) _ (by simp [Cross.L]), p.poly.map_comp,
      ← Category.assoc _ g, hg]
  · rw [biprod.inr_desc_assoc, biprod.inr_desc_assoc, ← Category.assoc, ← p.poly.map_comp,
      R _ (k.right.trans a) _ (by simp [Cross.R]), ← Category.assoc _ g, hg', zero_comp]

end Cross
variable [Fintype d] (p : Panel C d)

lemma find (ht : 0 < t) (ht' : t < 1) (i : d) :
    ∃ e : p.poly.obj (hub C.R.b) ⟶ p.poly.obj (hub C.R.b), ∀ q : Cell d,
      ∀ (f : plant C.R.b q (hub C.R.b) ⟶ hub C.R.b),
        (q.hi i ≤ t → p.poly.map f ≫ e = p.poly.map f) ∧
        (t ≤ q.lo i → p.poly.map f ≫ e = 0) ∧
        ∃ g, p.poly.map f ≫ e = g ≫ p.poly.map f := by
  rw [← box_top C]
  have h : Cross i t ⊤ := ⟨ht, ht'⟩
  obtain ⟨e, he⟩ := h.get p
  refine ⟨e, fun q => ?_⟩
  have : plant C.R.b q (box C ⊤) = box C (arc q) := by rw [box_top, plant_hub]; rfl
  rw [this]
  exact he _ le_top

lemma send (ht : 0 < t) (ht' : t < 1) (i : d) :
    ∃ e : MatP.unit p.R ⟶ MatP.unit p.R, ∀ q : Cell d,
      (q.hi i ≤ t → p.insertMap q ≫ e = p.insertMap q) ∧
      (t ≤ q.lo i → p.insertMap q ≫ e = 0) ∧
      ∃ g, p.insertMap q ≫ e = g ≫ p.insertMap q := by
  obtain ⟨e, he⟩ := find p ht ht' i
  refine ⟨p.core.send p.core e, fun q => ?_⟩
  let f : plant C.R.b q (hub C.R.b) ⟶ hub C.R.b := homOfLE (center_le q).1
  obtain ⟨l, r, g, t⟩ := he q f
  have b := p.rel_insert q
  rw [includeOp_arrow] at b
  have a := b.comp (p.core.rel_send p.core e)
  let s := p.shadow (tall_center.place C.R.b q)
  exact ⟨fun h => Loom.Move.relate a b (l h),
    fun h => Loom.Move.relate a (RepBy.Rel.zero ..) (r h),
    s.send s g, Loom.Move.relate a ((s.rel_send s g).comp b) t⟩

lemma separates : MasksApart (X := fun q => p.shelf (pageAt C (center C d) q)) p.insertMap := by
  rintro q v ⟨i, h | h⟩
  · obtain ⟨e, he⟩ := send p ((q.lo_nonneg i).trans_lt (q.lo_lt i))
      (h.trans_lt ((v.lo_lt i).trans_le (v.hi_le i))) i
    exact ⟨e, (he q).1 le_rfl, (he v).2.1 h, fun _ => (he _).2.2⟩
  · obtain ⟨e, he⟩ := send p ((v.lo_nonneg i).trans_lt (v.lo_lt i))
      (h.trans_lt ((q.lo_lt i).trans_le (q.hi_le i))) i
    refine ⟨𝟙 _ - e, ?_, ?_, ?_⟩
    · erw [Preadditive.comp_sub, Category.comp_id, (he q).2.1 h, sub_zero]
    · erw [Preadditive.comp_sub, Category.comp_id, (he v).1 le_rfl, sub_self]
    intro x
    obtain ⟨g, hg⟩ := (he x).2.2
    exact ⟨𝟙 _ - g, by erw [Preadditive.comp_sub, Preadditive.sub_comp,
      Category.comp_id, Category.id_comp, hg]⟩

end Shutter
namespace Loom

open Panel
open scoped Entries

variable {C : Context} {d : Type} [Fintype d] [LinearOrder d] [Nonempty d]
  (L : Loom C) (p : Panel C d)

@[instance_reducible]
def stock : PrintKit (L.deck p) where
  toScene := Bimod.scene _
  w := (L.label p tall_center).over
  palette X := ∃ x, ∃ (h : Tall C x), (L.label p h).over.obj = X
  hw := span.of ⟨_, tall_center, rfl⟩
  read := L.sign p
  split := Entries.split_mono p.insertMap p.split_insert
  sep := Shutter.separates p
  scale := by
    rintro _ ⟨x, h, rfl⟩
    exact ⟨L.fuel.val x, (L.shop p).length h⟩

abbrev kit := (L.stock p).toKit

lemma product (q : Panel C d) (h : Disjoint p.B.s q.B.s) (a : Cell d) (X Y)
    (hx : (L.kit p).palette X) (hy : (L.kit q).palette Y) :
    L.r (L.W.evalP.obj (p.pair q h (X a) (Y a))) =
      L.r ((L.raw p).evalP.obj (X a)) * L.r ((L.raw q).evalP.obj (Y a)) := by
  rcases hx with ⟨x, hx, rfl⟩
  rcases hy with ⟨y, hy, rfl⟩
  exact L.fuel.product p q h (hx.place C.R.b a) (hy.place C.R.b a)
    (p.shadow (hx.place ..)) (q.shadow (hy.place ..))

lemma color {x} (h : Tall C x) : (L.kit p).color (L.label p h).over :=
  span.of ⟨x, h, rfl⟩

section
variable {M P : Type*} [Category* M] [Preadditive M]
    [HasBinaryBiproducts M] [Category* P] [Preadditive P] [HasBinaryBiproducts P]

lemma lift_desc (G : M ⥤ P) [G.Additive] {A B D : M}
    {X Y Z : P} (x : G.obj A ≅ X) (y : G.obj B ≅ Y) (z : G.obj D ≅ Z)
    {f : X ⟶ Z} {g : Y ⟶ Z} {u : A ⟶ D} {v : B ⟶ D}
    (a : G.map u ≫ z.hom = x.hom ≫ f) (b : G.map v ≫ z.hom = y.hom ≫ g)
    (h : IsIso (biprod.desc f g)) : IsIso (G.map (biprod.desc u v)) := by
  have := preservesBinaryBiproducts_of_preservesBinaryProducts G
  have e : biprod.desc (G.map u) (G.map v) =
      (biprod.mapIso x y).hom ≫ biprod.desc f g ≫ z.inv := by
    rw [← cancel_mono z.hom]
    apply biprod.hom_ext' <;> simp [a, b]
  rw [← (G.mapBiprod A B).hom_inv_id_assoc (G.map _),
    biprod.mapBiprod_inv_map_desc, e]
  infer_instance

lemma desc {I : Type} {F : M ⥤ (I → P)} (s : Scene F) {X Y Z : I → P}
    {x : Seal F X} {y : Seal F Y} {z : Seal F Z} {f : X ⟶ Z} {g : Y ⟶ Z}
    (a : x.OK z f) (b : y.OK z g) (h : ∀ i, IsIso (biprod.desc (f i) (g i))) :
    IsIso (biprod.desc a.map b.map) := by
  have := s.add
  apply s.isIso
  refine Entries.iso _ fun i => ?_
  let G := Pi.eval (fun _ : I => P) i
  exact lift_desc (F ⋙ G) (G.mapIso x.iso) (G.mapIso y.iso) (G.mapIso z.iso)
    (congr_fun a.comm i) (congr_fun b.comm i) (h i)

end

abbrev nest (x : Leaf d) := L.label p (tall_egg x)

lemma pokes {x y : Leaf d} (h : x ≤ y) :
    (L.nest p x).OK (L.nest p y) (p.spike h) :=
  L.width_ok _ _ _

def binder : Binder (fun x => (L.nest p x).over) where
  go h := (L.pokes p h).map
  sum h l r := desc (L.mirror p).toScene (L.pokes p l) (L.pokes p r) (p.sprouts h l r)

lemma fledged (x : Leaf d) : (L.kit p).E (L.nest p x).over :=
  (L.binder p).anywhere (L.kit p).E (fun h _ => (L.kit p).Es.biproduct (fun _ => h))
    (fun r => (L.kit p).E_retract r) x (y := heart C d) (L.kit p).E_w

abbrev In {X} (s : Suit (L.deck p).T X) := (L.kit p).E s.over

abbrev Listed {x} (h : Tall C x) := L.In p (L.label p h)

lemma one {D : Plain d} (hs : D.seam = 0) (h : Tall C (Address.mk 1 D)) :
    L.Listed p h := by
  have w (i) : 0 < D.width i := by
    obtain ⟨b, hb, k⟩ := h.fits
    have t : 0 ≤ b i := hb.nonneg (Set.mem_univ i)
    simpa [Address.net] using t.trans_lt (k i)
  obtain ⟨x, rfl⟩ : ∃ x, D = shell x := by
    refine ⟨fun i => ⟨D.pole i, ?_⟩, Twist.ext rfl hs⟩
    simpa [Twist.width, hs] using w i
  exact L.fledged p x

abbrev desk := (L.kit p).ground ⋙ reflect _ _

lemma desk_mirror : Mirror (L.desk p) := (L.kit p).scene.reflect

abbrev trim {X} {s : Suit (L.deck p).T X} (h : L.In p s) : Seal (L.desk p) X :=
  ⟨⟨s.over, h⟩, s.iso⟩

abbrev restore {X} (s : Seal (L.desk p) X) : Suit (L.deck p).T X :=
  ⟨s.over.obj, s.iso⟩

lemma ok {X Y} {s : Seal (L.desk p) X} {t : Seal (L.desk p) Y} {f : X ⟶ Y} :
    s.OK t f ↔ (L.restore p s).OK (L.restore p t) f :=
  ⟨fun ⟨g, h⟩ => ⟨g.hom, h⟩, fun ⟨g, h⟩ => ⟨⟨g⟩, h⟩⟩

variable {L p}

lemma via {x} {h : Tall C x} {Y} {s : Suit (L.deck p).T Y} {f : p.bed x ⟶ Y}
    (a : (L.label p h).OK s f) (m : ∀ q, Mono (f q)) (b : L.In p s) :
    L.Listed p h :=
  (L.kit p).E_cut ((infl_comp_iff _ _).mp
    (a.infl ((Seal.rep (L.mirror p) (L.label p h)).mono (Seal.rep (L.mirror p) s) m)))
    b (L.color p _)

lemma via_high {w} {D E} (x : Tall C (Address.mk w D)) (y : Tall C (Address.mk w E))
    (h : D ≤ E) (b : L.Listed p y) :
    L.Listed p x :=
  via (L.width_ok _ _ h) (p.width_mono w h) b

lemma receptacle_in {x} {P} (h : Top C x P) (b : L.Listed p h.room) :
    ∃ s : Suit (L.deck p).T (p.wall x (tooth P)),
      (L.label p h.room).OK s (p.wallDrop x (tooth P)) ∧ L.In p s := by
  have a : L.Listed p h.lo :=
    via (L.low_ok h) (fun q => (p.tooth_seq h q).mono) b
  have c : (L.trim p a).OK (L.trim p b) (p.wallLow x P) :=
    (L.ok p).mpr (L.low_ok h)
  obtain ⟨s, hs⟩ := c.exists_cokernel (L.desk_mirror p) (fun q => p.leaf_rep (h.place _ q))
    (fun q => (p.tooth_seq h q).epi) (fun q => (p.tooth_seq h q).toExactPair)
  exact ⟨_, (L.ok p).mp hs, s.over.property⟩

end Loom
end BSD.P4.Motion

end

/-! ## Spawning letter sections

Membership in the mobile palette for plus-primary rectangular
sections, by archimedean detection in one variable.
-/

@[expose] public noncomputable section

namespace BSD.P4.Motion

open _root_.CategoryTheory CategoryTheory Limits P3.Global
open P2 hiding Cell
open SharedCat hiding Cell

variable {C : Context} {d : Type} [Fintype d] [LinearOrder d]
  (L : Loom C) (p : Panel C d)

namespace Panel

variable {s t : Shape}

abbrev scaleWorks (f : Matrix t s ℤ) :
    p.W.station.WorksCoeff (fun _ => .base s) (fun _ => .base t) (fun _ => f) :=
  P4.Station.Basic.uniform (S := p.W.station) (p.valid _) (p.valid _) _ (fun _ => .base ..)
    (by
      obtain ⟨c, h⟩ := (Set.finite_range (fun i : t × s => |f i.1 i.2|)).bddAbove
      exact ⟨c, fun _ i j => h ⟨(i, j), rfl⟩⟩)

abbrev lever (f : Matrix t s ℤ) : p.Grip .glob (.base s) (.base t) :=
  ⟨_, p.scaleWorks f⟩

abbrev leverReel (D : Plain d) (f : Matrix t s ℤ) :
    p.Reel ⟨.base s, D⟩ ⟨.base t, D⟩ (fun _ => []) where
  op _ := ⟨_, (p.lever f).Q, (add_zero _).le⟩
  pair _ _ := Grip.badge (p.lever f) (p.lever f) .glob (fun _ _ => HEq.rfl)

abbrev row (i : s) : Matrix Shape.one s ℤ := Matrix.single () i 1
abbrev col (i : s) : Matrix s Shape.one ℤ := Matrix.single i () 1

lemma sum_col_row (s : Shape) : ∑ i : s, col i * row i = 1 := by
  simp only [col, row, Matrix.single_mul_single_same, mul_one]
  ext i j
  rw [Matrix.sum_apply, Fintype.sum_eq_single i]
  · simp [Matrix.single, Matrix.one_apply]
  · intro _ h
    simp [Matrix.single, h]

open P4.Station.WorksCoeff

lemma lever_split (s : Shape) :
    ∑ i : s, (p.lever (row i)).raw ≫ (p.lever (col i)).raw = 𝟙 _ := by
  have hv : p.W.station.Valid (fun _ => .base s) := p.valid _
  let m : s → _ := fun i (_ : p.W.α) => col i * row i
  have g := ofMatrix_linear hv hv .univ (fun _ => 1) m (fun _ _ => p.scaleWorks _)
  simp only [one_smul] at g
  have : ∑ i, m i = 1 := by funext i; erw [Finset.sum_apply]; exact sum_col_row _
  rw [this, ofMatrix_one hv] at g
  refine Eq.trans ?_ g.symm
  exact Finset.sum_congr rfl fun i _ =>
    (ofMatrix_mul (p.scaleWorks (col i)) (p.scaleWorks (row i))).symm

attribute [local instance] Abelian.hasFiniteBiproducts

lemma pick_mono {P Q : Type*} [Category* P] [Preadditive P]
    [Category* Q] [Preadditive Q] [HasFiniteBiproducts Q]
    (F : P ⥤ Q) [F.Additive] {X Y : P} {X' Y' : Q}
    (x : F.obj X ≅ X') (y : F.obj Y ≅ Y')
    {I : Type} [Fintype I] {u : I → (X ⟶ Y)} {v : I → (Y ⟶ X)}
    {u' : I → (X' ⟶ Y')}
    (a : ∀ i, CommSq (F.map (u i)) x.hom y.hom (u' i))
    (h : ∑ i, u i ≫ v i = 𝟙 _) :
    Mono (biproduct.lift u') where
  right_cancellation := by
    intro B f g e
    have eq (i) := congrArg (· ≫ biproduct.π _ i) e
    simp only [Category.assoc, biproduct.lift_π] at eq
    rw [← cancel_mono x.inv, ← Category.comp_id (_ ≫ x.inv),
      ← Category.comp_id (g ≫ x.inv), ← F.map_id, ← h, F.map_sum,
      Preadditive.comp_sum, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [F.map_comp, ← Category.assoc, ← Category.assoc (g ≫ _)]
    congr 1
    rw [← cancel_mono y.hom]
    simp only [Category.assoc, (a i).w, Iso.inv_hom_id_assoc, eq]

abbrev readout (D : Plain d) (s : Shape) :
    p.bed ⟨.base s, D⟩ ⟶ bouquets (fun _ : s => p.bed ⟨1, D⟩) :=
  fun q => biproduct.lift (fun i => (p.leverReel D (row i)).arrow q)

lemma readout_proj (D : Plain d) (i : s) :
    p.readout D s ≫ proj _ i = (p.leverReel D (row i)).arrow :=
  funext fun q => biproduct.lift_π (fun j => (p.leverReel D (row j)).arrow q) i

lemma readout_mono (D : Plain d) (s : Shape) (q) : Mono (p.readout D s q) := by
  let E := here (pageAt C ⟨.base s, D⟩ q)
  exact pick_mono (Grip.render p E ⋙ p.print)
    (p.print.mapIso (Grip.lens p E (.base s) .glob))
    (p.print.mapIso (Grip.lens p E 1 .glob))
    (fun i => ((p.lever (row i)).lens_comm E).map p.print) (p.lever_split s)

end Panel
open Panel
namespace Loom

open scoped Entries
variable [Nonempty d]

lemma many (s : Shape) {D : Plain d} (hs : D.seam = 0)
    (h : Tall C (Address.mk (.base s) D)) :
    L.Listed p h := by
  have w : Tall C (Address.mk 1 D) := ⟨h.sparse, h.fits⟩
  let t := fun _ : s => L.label p w
  refine via (Seal.to_pack t ?_) (p.readout_mono D s)
    ((L.kit p).Es.biproduct (fun _ => L.one p hs w))
  intro i
  rw [readout_proj]
  exact L.plain_ok h w (p.leverReel ..)

end Loom

namespace Panel

abbrev horn := (atlas Pole).cut true

abbrev blow (i : d) (s : Cut ℝ) (D : Plain d) :=
  D + Twist.unary i (horn s).val

abbrev marker (i : d) (s : Cut ℝ) : Cut (Plain d) :=
  ⟨Twist.unary i (arc s).val, Twist.unary_nonneg i (arc s).2⟩

omit [Fintype d] [LinearOrder d] in
lemma blow_le (i : d) (s) (D) : D ≤ blow i s D :=
  le_add_of_nonneg_right (Twist.unary_nonneg i (horn s).2)

abbrev shrinks (q : Cell d) (s : Cut ℝ) : Cut ℝ := ⟨q.side * s.val, mul_nonneg q.side_pos.le s.2⟩

omit [Fintype d] [LinearOrder d] in
lemma shrink_arc (q : Cell d) (s : Cut ℝ) :
    q.side • (arc s).val = (arc (shrinks q s)).val := by
  exact (mul_smul _ _ _).symm

omit [Fintype d] [LinearOrder d] in
lemma marker_keys (q : Cell d) (i : d) (s : Cut ℝ) :
    tooth (marker i s) q = [ray i (shrinks q s)] := by
  refine congrArg (fun a => [a]) (Subtype.ext ?_)
  change seat d (LegTwist.plain (q.side • Twist.unary i _)) = _
  rw [← Twist.unary_smul, shrink_arc]
  exact LegTwist.ext (Twist.const_unary ..) rfl

abbrev fork (q : Cell d) (s : Cut ℝ) := stretch q (horn s)

omit [Fintype d] [LinearOrder d] in
lemma fork_back (C : Context) (q : Cell d) (s : Cut ℝ) (i) (D) :
    seat d (tPlot C (blow i s D) q) - (beam i (fork q s)).val = seat d (tPlot C D q) := by
  rw [seat_sub]
  unfold tPlot blow
  rw [plant_add, ← Twist.unary_smul, map_add]
  exact congrArg _ (add_sub_cancel_right ..)

omit [Fintype d] [LinearOrder d] in
lemma fork_apart (q : Cell d) (s : Cut ℝ) :
    apart (arc (shrinks q s)).val (fork q s).val := by
  rw [← shrink_arc]
  exact apart_scale ((atlas Pole).apart_ray s.2 s.2) _ _

lemma loud (i : d) (w : Wrd d) (D : Plain d) (s : Cut ℝ)
    (h : D.width i + w.margin C.model.cost i ≤ s.val) (q) :
    Mono (p.widthMap w (blow_le i s D) q ≫ p.drop _ (tooth (marker i s) q)) := by
  rw [marker_keys]
  let z := wPlot w q
  let a := ray i (shrinks q s)
  let b := beam i (fork q s)
  let f := (seat d).functor.map (homOfLE (plot_le C (blow_le i s D) q))
  have k : Fresh (p.rX z) a b := p.fresh _ _ _ _ fun _ => fork_apart q s
  have m : Mono ((Γ (p.rX z)).map f ≫ p.play z [a] _) := by
    refine detector (p.regular z a rfl) k f (fork_back ..) (p.dark_ray z _ i _ ?_)
    simp [tPlot, z, wPlot, tax_none, WW.margin_shift, plant_width, Real.exp_log q.side_pos,
      ← mul_add]
    exact mul_le_mul_of_nonneg_left h q.side_pos.le

  have := p.print.map_mono ((Γ (p.rX z)).map f ≫ p.play z [a] _)
  rw [p.print.map_comp] at this
  exact this

variable {D : Plain d} {w : Wrd d}

omit [LinearOrder d] [Fintype d] in
lemma strict (h : Tall C (Address.mk w D)) (i) :
    w.margin C.model.cost i < D.width i := by
  obtain ⟨b, hb, k⟩ := h.fits
  exact sub_pos.mp ((hb.nonneg (Set.mem_univ i)).trans_lt (k i))

omit [LinearOrder d] [Fintype d] in
lemma scalar (h : Tall C (Address.mk w D)) (s : Shape) :
    Tall C (Address.mk (.base s) D) := by
  obtain ⟨b, hb, k⟩ := h.fits
  refine ⟨h.sparse, b, hb, fun i => (k i).trans_le ?_⟩
  apply sub_le_sub_left
  exact w.margin_nonneg i C.model.cost_nonneg

omit [LinearOrder d] in
lemma clear (hs : D.seam = 0) (h : Tall C (Address.mk w D))
    (hw : w.All fun a _ => a.neg = false) (i : d) (s : Cut ℝ) :
    Address.Clear C.model.cost ⟨w, blow i s D⟩ (marker i s).val := by
  have seam : (blow i s D).seam = 0 := by simp [blow, hs]
  refine ⟨⟨.rect seam ?_, .rect (by simp [Address.lower, seam]) ?_⟩, seam, hw⟩
  · intro j
    by_cases g : j = i
    · subst j
      simpa [blow] using (strict h i).trans_le (le_add_of_nonneg_right s.2)
    · simpa [blow, Twist.width_unary_ne g] using strict h j
  · intro j
    by_cases g : j = i
    · subst j; simpa [Address.lower, blow] using strict h i
    · simpa [Address.lower, blow, Twist.width_unary_ne g] using strict h j

lemma exitReel (a : Letter) (i : d) (c : ℝ) (s : Cut ℝ) (E : Plain d) :
    ∃ f : p.Reel ⟨insertOne a i c, E⟩ ⟨target d a, E⟩ (tooth (marker i s)),
      ∀ q, IsIso (f.arrow q) := by
  let g (q : Cell d) := p.exitGrip a i (c + Real.log q.side) (shrinks q s)
  rw [show tooth (marker i s) = (fun q => p.keysOf (arch i (shrinks q s))) from
    funext fun q => marker_keys q i s]
  refine ⟨⟨fun q => ⟨_, (g q).Q, (add_zero _).le⟩, fun _ _ => p.exit_badge ..⟩, fun q => ?_⟩
  let D := here (pageAt C ⟨insertOne a i c, E⟩ q)
  change IsIso (p.print.map ((g q).app D))
  have : IsIso ((g q).app D) := p.exit_iso ..
  infer_instance

end Panel
namespace Loom

variable [Nonempty d]

lemma plus (a : Letter) (ha : a.neg = false) (i : d) (c : ℝ) {D : Plain d}
    (hs : D.seam = 0) (h : Tall C (Address.mk (insertOne a i c) D)) :
    L.Listed p h := by
  let s : Cut ℝ :=
    ⟨_, le_max_left 0 (D.width i + (insertOne a i c).margin C.model.cost i)⟩
  have hx := clear hs h (by simpa [WW.All, insertOne] using ha) i s
  have hy := clear hs (scalar h a.coeff.ι) (by simp [WW.All]) i s
  obtain ⟨r, hr, e⟩ := receptacle_in hy.toTop (L.many p a.coeff.ι hy.rect hy.room)

  obtain ⟨f, hf⟩ := p.exitReel a i c s (blow i s D)
  refine via ((L.width_ok h hx.room (blow_le i s D)).comp
    (L.pitch_ok hx hy f hr)) ?_ e
  intro q
  let x := insertOne a i c
  have := p.loud i x D s (le_max_right ..) q
  change Mono (p.widthMap x (blow_le i s D) q ≫ p.drop _ _ ≫ f.arrow q)
  rw [← Category.assoc]
  infer_instance

end Loom
end BSD.P4.Motion

end
end OAI.NumberTheory.BirchSwinnertonDyer
