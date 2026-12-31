module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch.Bell
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Sword
import OAI.NumberTheory.Langlands.DG.Exact
import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.GateOps

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch

open DG LatticeModifications Emission PIT Supply Filter
open scoped Ac

open _root_.CategoryTheory SSP Galley Press

/-! The gauge for reading Bells. Only a **high** tag is needed. -/

variable {K : Ac.{0}} [Tensor K] {Ω : Store.{0}} [Serre.Available.{0}]
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {x : Brine K Ω U} {y : Brine K Ω V}
  {z : Bow x} {t : Bow y} {F : Face} {L : Layout Ω}
  {m : Ω.Move}

variable [Db.Law] {ι : Type} (d : ι → ℕ)


structure Gauge (b : Dock t F L) where
  test : Enh b.D (Probe.cat ℚ d (Db y.W.C))
  page : Level ι → y.H
  tag : ((stain y.W).probed d).Tag (test.h.obj (bell b)) page

variable {d} {a : Dock z F L} {b : Dock t F L}

@[expose] def Gauge.Live (G : Gauge d b) (hm : Snug L m) : Prop :=
  ∀ f, G.tag.Spells G.tag (G.test.h.map (chime b hm f))
    (fun i => action y.W f (G.page i))

@[expose] def Gauge.Range [Probe.PricingAPI] [Fintype ι]
    (G : Gauge d b) (p : Price b.D.triCat) : Prop :=
  ∃ (z : ι → ℂ) (h : (Db.price y.W.C).Complete),
    z ∈ Probe.upper ∧ ∀ x,
      (Probe.price d ⟨_,h⟩ z).mass (G.test.h.obj x) = p.mass x

variable (g : Gate x.W y.W)

/-- A through-post link between gauges. Only needed on the high inks of
the warm cell. Allow a discrepancy supported at bottom. -/
@[expose] def Gauge.Bridge (A : Gauge d a) (B : Gauge d b)
    (η : Enh a.D b.D) (w : η.h.obj (bell a) ≅ bell b) : Prop :=
  ∃ (post : Enh (Db x.W.C) (Db y.W.C))
    (D : (stain x.W).Dilute (stain y.W) g.recipe post)
    (i : A.test.h ⋙ (post.post _).h ≅ η.h ⋙ B.test.h),
    let t := (A.tag.change (D.wash d)).carry
      ((i.app (bell a)) ≪≫ B.test.h.mapIso w)
    ∀ᶠ j in atTop, ∃ e : y.W.arr (g.j (A.page j)) (B.page j),
      y.W.stored.Supports ⊥ e ∧ (stain y.W).dye e ≫ B.tag.ink j = t.ink j

omit [Serre.Available] [Db.Law] in
private theorem bleed {L D : Type} [Preorder L] [SmallCategory D] [Preadditive D]
    {W : Stock K Ω} {c : Canvas W L D} {X : D} {u v : L → K}
    {s : c.Tag X u} {t : c.Tag X v}
    (h : ∀ᶠ i in atTop, ∃ e : W.arr (u i) (v i),
      W.stored.Supports ⊥ e ∧ c.dye e ≫ t.ink i = s.ink i)
    {a : X ⟶ X} {f : Shelf W}
    (k : t.Spells t a (fun i => action W f (v i))) :
    s.Spells s a (fun i => action W f (u i)) := by
  filter_upwards [h,k] with i ei hi
  obtain ⟨e,he,ee⟩ := ei
  rw [← ee, ← Category.assoc, ← c.dye_seq, action_comm W (he.commute_all f).symm,
    c.dye_seq, Category.assoc, hi, Category.assoc]


omit [Serre.Available] [Db.Law] in
private theorem peal {A B X Y : Type} [SmallCategory A] [SmallCategory B]
    [SmallCategory X] [SmallCategory Y]
    {F : A ⥤ X} {P : X ⥤ Y} {η : A ⥤ B} {G : B ⥤ Y}
    (i : F ⋙ P ≅ η ⋙ G) {a c : A} {b d : B}
    (u : a ⟶ c) (v : b ⟶ d) (w : η.obj a ≅ b) (j : η.obj c ≅ d)
    (h : η.map u ≫ j.hom = w.hom ≫ v) :
    P.map (F.map u) ≫ (i.app c ≪≫ G.mapIso j).hom =
      (i.app a ≪≫ G.mapIso w).hom ≫ G.map v := by
  change (F ⋙ P).map u ≫ i.hom.app _ ≫ G.map _ =
    (i.hom.app _ ≫ G.map _) ≫ G.map _
  erw [← Category.assoc, i.hom.naturality, Category.assoc, Category.assoc,
    Functor.comp_map, ← G.map_comp, h, G.map_comp]

-- Comparison of probe target categories
set_option backward.isDefEq.lazyProjDelta false in
theorem Gauge.equalizes [Probe.PricingAPI] [SwordAPI] [Fintype ι]
    {A : Gauge d a} {B : Gauge d b} {η : Enh a.D b.D}
    {w : η.h.obj (bell a) ≅ bell b} (bridge : Gauge.Bridge g A B η w)
    {hm : Snug L m} (live : B.Live hm)
    {Λ : Type} [Finite Λ] {α : Bell Λ a} {β : Bell Λ b}
    (chimes : α.Chimes β η w) {p : Price b.D.triCat} (reads : B.Range p)
    (core) (q) :
    g.Equalizes core (β.panel hm p q) := by
  choose e he using chimes
  obtain ⟨post,D,i,high⟩ := bridge
  obtain ⟨z,c,up,em⟩ := reads
  refine SwordAPI.equalizes (d := d) {
    F := post
    dilute := D
    z := z
    upper := up
    complete := c
    test := B.test.h
    exact := B.test.exact
    scale := 1
    pos := by norm_num
    mass := fun x => (em x).trans (one_mul _).symm
    W := A.test.h.obj (bell a)
    sink l := A.test.h.obj (α.sink l)
    u l := A.test.h.map (α.u l)
    page := A.page
    tag := A.tag
    fromW := (i.app _) ≪≫ B.test.h.mapIso w
    fromSink l := (i.app _) ≪≫ B.test.h.mapIso (e l)
    square := fun l => peal i (α.u l) (β.u l) w (e l) (he l)
    spells := fun f _ l => bleed high (live (f l)) }

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch
