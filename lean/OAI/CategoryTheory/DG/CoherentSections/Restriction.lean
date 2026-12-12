import OAI.CategoryTheory.DG.CoherentSections.Basic

/-!
Coherent sections extend uniquely along slot-preserving functors.
-/

/-! ## `Section` invariance along tight maps -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Functor

universe v v' v'' u u' u''

open OAI.Algebra.BigradedComplex BigradedDG
set_option backward.isDefEq.respectTransparency false

namespace CoherentSections

open MonoidalCategory BarGluing

variable {J : Type u} [Category.{v} J] [HasProjections J]
  {C : Type u'} [Category.{v'} C] [MonoidalCategory C] [SymmetricCategory C]
  (F : SplitDiagram J C) (Φ : C ⥤ DG.DGCat) [Φ.LaxBraided]

variable {F Φ}
  {I : Type u''} [Category.{v''} I] [HasProjections I] {j : I ⥤ J} {x x' : I}

@[simps]
def Section.restrict (h : PreservesCuts j) (T : Section F Φ (j.obj x)) :
    Section (h.pullObj F) Φ x where
  val f := T.val (j.map f)
  splitIso f c := T.splitIso (j.map f) (h.cuts c)
  map_active f a := by rw [map_comp]; exact T.map_active _ (h.active a)
  blank f e := T.blank _ (h.blank _ e)
  invertible _ _ := T.invertible _ _
  src _ _ := T.src _ _
  dst f c := by rw [map_comp,map_comp]; exact T.dst _ _
  splitIso_active f c c' hg hl hr el er := by
    rw [map_comp]
    apply T.splitIso_active _ _ _ (h.active hg) (h.active hl) (h.active hr)
    · rw [← map_comp, ← map_comp, el]
    · rw [← map_comp, ← map_comp, er]
  trivialize _ _ e := T.trivialize _ _ (h.blank _ e)
  flip _ _ := T.flip _ _
  coassoc g d e m n t u v := by
    simp only [map_comp]
    exact T.coassoc _ (h.cuts d) (h.cuts e) (h.cuts m) (h.cuts n)
      (by rw [← map_comp, t]) (by rw [← map_comp, ← map_comp, u]) (by rw [← map_comp, v])

@[simps]
def Hom.restrict (h : PreservesCuts j) {T U : Section F Φ (j.obj x)}
    (s : CoherentSections.Hom T U) :
    CoherentSections.Hom (T.restrict h) (U.restrict h) where
  component f := s.component (j.map f)
  src _ := s.src _
  dst _ := s.dst _
  natural f a := by rw [map_comp]; exact s.natural _ (h.active a)
  blank _ e := s.blank _ (h.blank _ e)
  square f c := by rw [map_comp,map_comp]; exact s.square _ (h.cuts c)

namespace Extension

variable {y z : J} {f : j.obj x ⟶ y}

structure LiftFactor (h : PreservesSlots j) (f : j.obj x ⟶ y) where
  obj : I
  front : x ⟶ obj
  back : j.obj obj ⟶ y
  projects : Projects front
  active : Active back
  w : j.map front ≫ back = f

variable {h : PreservesSlots j}

instance : Subsingleton (LiftFactor h f) where
  allEq := by
    rintro ⟨o, p, q, a, b, c⟩ ⟨r, p', q', a', b', c'⟩
    obtain ⟨rfl, e⟩ := HasProjections.proj_unique a a' (by
      ext
      rw [← h.mem_live_map, ← h.mem_live_map,
        ← b.live_comp, ← b'.live_comp, c, c'])
    have : p = p' := by simpa using e
    subst this
    have := HasProjections.proj_epi (h.projects a)
    have : q = q' := (cancel_epi _).mp (c.trans c'.symm)
    subst q'
    rfl

lemma liftFactor_nonempty : Nonempty (LiftFactor h f) := by
  obtain ⟨a, p, q, hp, hq, e⟩ := HasProjections.factor f
  let t : h.LiftedProjection (Active.id _) hp := default
  exact ⟨t.obj, t.projection, t.tail ≫ q, t.good, t.active.comp hq,
    by rw [t.w_assoc,id_comp,e]⟩

instance : Inhabited (LiftFactor h f) := Classical.inhabited_of_nonempty liftFactor_nonempty

def LiftFactor.post (t : LiftFactor h f) {g : y ⟶ z} (a : Active g) :
    LiftFactor h (f ≫ g) where
  obj := t.obj
  front := t.front
  back := t.back ≫ g
  projects := t.projects
  active := t.active.comp a
  w := by rw [← assoc, t.w]

def LiftFactor.pre (t : LiftFactor h f) {p : y ⟶ z} {hp : Projects p}
    (S : h.LiftedProjection t.active hp) :
    LiftFactor h (f ≫ p) where
  obj := S.obj
  front := t.front ≫ S.projection
  back := S.tail
  projects := proj_comp t.projects S.good
  active := S.active
  w := by rw [map_comp,assoc,S.w,← assoc,t.w]

variable (h) (T : Section (h.pullObj F) Φ x)

def fill (f : j.obj x ⟶ y) : (dgFiber F Φ y).Obj :=
  let t : LiftFactor h f := default
  (Φ.map (F.map t.active)).obj (T.val t.front)

lemma fill_eq (t : LiftFactor h f) :
    fill h T f = (Φ.map (F.map t.active)).obj (T.val t.front) := by
  rw [Subsingleton.elim t default]
  rfl

variable {a b : J} {p : y ⟶ a} {q : y ⟶ b}

def extendSplitAt (t : LiftFactor h f) (c : Cuts p q)
    (L : h.LiftedProjection t.active c.fst) (R : h.LiftedProjection t.active c.snd) :=
  (T.splitIso t.front (L.cuts R c)).map
    (Φ.map (F.map L.active ⊗ₘ F.map R.active))

def extendSplit (f : j.obj x ⟶ y) (c : Cuts p q) :=
  extendSplitAt h T (f := f) default c default default

lemma extendSplit_eq (t : LiftFactor h f) (c : Cuts p q)
    (L : h.LiftedProjection t.active c.fst) (R : h.LiftedProjection t.active c.snd) :
    extendSplit h T f c =
      (T.splitIso t.front (L.cuts R c)).map (Φ.map (F.map L.active ⊗ₘ F.map R.active)) := by
  have eq : t = default := Subsingleton.elim ..
  subst eq
  rw [Subsingleton.elim L default, Subsingleton.elim R default]
  rfl

def afterLiftFactor (t : LiftFactor h f) {g : y ⟶ z} (hg : Active g)
    {a' : J} {p' : z ⟶ a'} {hp : Projects p} {rs : a ⟶ a'}
    (hp' : Projects p') (hl : Active rs)
    (el : g ≫ p' = p ≫ rs) (L : h.LiftedProjection t.active hp) :
    h.LiftedProjection (t.post hg).active hp' where
  obj := L.obj
  projection := L.projection
  tail := L.tail ≫ rs
  good := L.good
  active := L.active.comp hl
  w := by
    change _ = (t.back ≫ g) ≫ p'
    rw [L.w_assoc, assoc, el]

lemma extendSplit_act (c : Cuts p q) {a' b' : J} {g : y ⟶ z} {p' : z ⟶ a'} {q' : z ⟶ b'}
    {l : a ⟶ a'} {r : b ⟶ b'} (c' : Cuts p' q')
    (hg : Active g) (hl : Active l) (hr : Active r)
    (el : g ≫ p' = p ≫ l) (er : g ≫ q' = q ≫ r) :
    extendSplit h T (f ≫ g) c' = (extendSplit h T f c).map (Φ.map (F.map hl ⊗ₘ F.map hr)) := by
  let t : LiftFactor h f := default
  let L : h.LiftedProjection t.active c.fst := default
  let R : h.LiftedProjection t.active c.snd := default
  rw [extendSplit_eq h T t c L R, extendSplit_eq h T (t.post hg) c'
        (afterLiftFactor h t hg c'.fst hl el L) (afterLiftFactor h t hg c'.snd hr er R),
      ← BundledGrassmannHom.map_comp, ← map_comp, tensorHom_comp_tensorHom,
      ← F.map_comp, ← F.map_comp]
  rfl

lemma extendSplit_src (f : j.obj x ⟶ y) (c : Cuts p q) :
    (extendSplit h T f c).src = (Φ.map (F.split c)).obj (fill h T f) := by
  let t : LiftFactor h f := default
  let L : h.LiftedProjection t.active c.fst := default
  let R : h.LiftedProjection t.active c.snd := default
  have z := F.natural (h.cuts (L.cuts R c)) c t.active L.active R.active L.w.symm R.w.symm
  replace z := congrArg Φ.map z
  rw [map_comp, map_comp] at z
  rw [extendSplit_eq h T t c L R, BundledGrassmannHom.map_src, T.src, fill_eq h T t]
  exact (congrArg (fun g => g.obj (T.val t.front)) z).symm

lemma extendSplit_coassoc {c ab bc : J} {i : y ⟶ ab} {k : y ⟶ bc}
    {p : ab ⟶ a} {q : ab ⟶ b} {r : bc ⟶ b} {s : bc ⟶ c}
    {l : y ⟶ a} {g : y ⟶ c} (f : j.obj x ⟶ y)
    (d : Cuts p q) (e : Cuts r s)
    (m : Cuts i g) (n : Cuts l k) (e₁ : i ≫ p = l)
    (e₂ : i ≫ q = k ≫ r) (e₃ : k ≫ s = g) :
    splitLeft Φ (F.split d) (extendSplit h T f m) (extendSplit h T (f ≫ i) d) (fill h T (f ≫ g)) =
      splitRight Φ (F.split e) (extendSplit h T f n) (fill h T (f ≫ l))
        (extendSplit h T (f ≫ k) e) := by
  let t : LiftFactor h f := default
  let A : h.LiftedProjection t.active n.fst := default
  let C' : h.LiftedProjection t.active m.snd := default
  let B : h.LiftedProjection t.active (proj_comp m.fst d.snd) := default
  let D : h.LiftedProjection t.active m.fst := default
  let E : h.LiftedProjection t.active n.snd := default
  let DA := D.quotient A d.fst e₁
  let DB := D.quotient B d.snd rfl
  let EB := E.quotient B e.fst e₂.symm
  let EC := E.quotient C' e.snd e₃

  have base := T.coassoc t.front (DA.cuts DB d) (EB.cuts EC e)
    (D.cuts C' m) (A.cuts E n)
    (D.projection_factor A e₁)
    ((D.projection_factor B rfl).trans (E.projection_factor B e₂.symm).symm)
    (E.projection_factor C' e₃)
  let w := Φ.map (F.map A.active ⊗ₘ (F.map B.active ⊗ₘ F.map C'.active))
  have thru := congrArg (fun z => z.map w) base
  rw [extendSplit_eq h T t m D C',
    extendSplit_eq h T t n A E,
    extendSplit_eq h T (t.pre D) d DA DB,
    extendSplit_eq h T (t.pre E) e EB EC,
    fill_eq h T (t.pre A), fill_eq h T (t.pre C')]
  have l₁ := splitLeft_natural Φ (F.split (h.cuts (DA.cuts DB d))) (F.split d)
    (F.map A.active) (F.map B.active) (F.map C'.active) (F.map D.active)
    (F.natural _ _ D.active DA.active DB.active DA.w.symm DB.w.symm)
    _ _ _ _ (T.dst t.front (D.cuts C' m)) (T.src _ (DA.cuts DB d))
  have l₂ := splitRight_natural Φ (F.split (h.cuts (EB.cuts EC e))) (F.split e)
    (F.map A.active) (F.map B.active) (F.map C'.active) (F.map E.active)
    (F.natural _ _ E.active EB.active EC.active EB.w.symm EC.w.symm)
    _ _ _ _ (T.dst t.front (A.cuts E n)) (T.src _ (EB.cuts EC e))
  exact l₁.symm.trans (thru.trans l₂)

def inflate : Section F Φ (j.obj x) where
  val := fill h T
  splitIso := extendSplit h T
  map_active {y z g} f a := by
    let t : LiftFactor h f := default
    rw [fill_eq h T t, fill_eq h T (t.post a)]
    change (Φ.map (F.map (t.active.comp a))).obj _ = _
    rw [F.map_comp, map_comp]; rfl
  blank f e := by
    let t : LiftFactor h f := default
    have ht : IsEmpty (Slot t.obj) := by
      rw [← arity_eq_zero, ← h.arity_obj]
      exact arity_eq_zero.mpr (t.active.isEmpty e)
    have z := congrArg Φ.map (F.unit_natural t.active (h.blank _ ht) e)
    rw [map_comp] at z
    rw [fill_eq h T t]
    exact (congrArg (fun i => i.obj (T.val t.front)) z).trans (T.blank _ ht)
  invertible f c := by
    rw [extendSplit_eq h T default c default default]
    exact (T.invertible _ _).pushforward _
  src f c := extendSplit_src h T f c
  dst f c := by
    let t : LiftFactor h f := default
    let L : h.LiftedProjection t.active c.fst := default
    let R : h.LiftedProjection t.active c.snd := default
    rw [fill_eq h T (t.pre L), fill_eq h T (t.pre R),
      extendSplit_eq h T t c L R, BundledGrassmannHom.map_dst, T.dst]
    exact tensorObj_tensor ..
  splitIso_active f c c' hg hl hr el er := extendSplit_act h T c c' hg hl hr el er
  trivialize f c e := by
    let t : LiftFactor h f := default
    let L : h.LiftedProjection t.active c.fst := default
    let R : h.LiftedProjection t.active c.snd := default
    rw [← extendSplit_src h T f c, extendSplit_eq h T t c L R,
      T.trivialize _ _ (L.obj_empty e), BundledGrassmannHom.map_one]; rfl

  flip f c := by
    let t : LiftFactor h f := default
    let L : h.LiftedProjection t.active c.fst := default
    let R : h.LiftedProjection t.active c.snd := default
    rw [extendSplit_eq h T t c L R, extendSplit_eq h T t c.flip R L]
    rw [show R.cuts L c.flip = (L.cuts R c).flip from rfl, T.flip t.front (L.cuts R c)]
    change (((T.splitIso t.front (L.cuts R c)).map
        (Φ.map (β_ (F.obj _) (F.obj _)).hom)).map
        (Φ.map (F.map R.active ⊗ₘ F.map L.active))) = _
    rw [← BundledGrassmannHom.map_comp, ← BundledGrassmannHom.map_comp, ← map_comp, ← map_comp,
      BraidedCategory.braiding_naturality]
    rfl
  coassoc g d e m n i j k := extendSplit_coassoc h T g d e m n i j k

def atImage {x' : I} {f : x ⟶ x'} (hf : Projects f) : LiftFactor h (j.map f) where
  obj := x'
  front := f
  back := 𝟙 _
  projects := hf
  active := Active.id _
  w := comp_id _

def identityLift {a : I} {p : x ⟶ a} (hp : Projects p) :
    h.LiftedProjection (Active.id _) (h.projects hp) where
  obj := a
  projection := p
  tail := 𝟙 _
  good := hp
  active := Active.id _
  w := by simp

lemma inflate_restrict_intro (V : Section F Φ (j.obj x)) :
    inflate h (V.restrict h.toPreservesCuts) = V := by
  apply Section.ext
  · funext y f
    let t : LiftFactor h f := default
    change fill h _ _ = _
    rw [fill_eq h _ t, Section.restrict_val, ← V.map_active _ t.active, t.w]
  · funext y a b p q f c
    let t : LiftFactor h f := default
    let L : h.LiftedProjection t.active c.fst := default
    let R : h.LiftedProjection t.active c.snd := default
    change extendSplit h _ _ c = _
    rw [extendSplit_eq h _ t c L R, Section.restrict_splitIso,
      ← V.splitIso_active _ (h.cuts (L.cuts R c)) c t.active L.active R.active L.w.symm R.w.symm, t.w]

end Extension

theorem Section.ext_projections {x : J} (T U : Section F Φ x)
    (v : ∀ {y} (p : x ⟶ y), Projects p → T.val p = U.val p)
    (d : ∀ {y a b} (p : x ⟶ y), Projects p →
      ∀ {l : y ⟶ a} {r : y ⟶ b} (c : Cuts l r), T.splitIso p c = U.splitIso p c) :
    T = U := by
  apply Section.ext
  · funext y f
    obtain ⟨i, p, a, h, h', rfl⟩ := HasProjections.factor f
    rw [T.map_active _ h', U.map_active _ h', v p h]
  · funext y a b l r f c
    obtain ⟨i, p, g, h, h', rfl⟩ := HasProjections.factor f
    let L :
        (PreservesSlots.id J).LiftedProjection (show Active (g : i ⟶ y) from h') c.fst := default
    let R : (PreservesSlots.id J).LiftedProjection h' c.snd := default
    rw [T.splitIso_active p (L.cuts R c) c h' L.active R.active L.w.symm R.w.symm,
      U.splitIso_active p (L.cuts R c) c h' L.active R.active L.w.symm R.w.symm,
      d p h]

namespace Extension
variable (h : PreservesSlots j)

lemma restrict_inflate (T : Section (h.pullObj F) Φ x) :
    (inflate h T).restrict h.toPreservesCuts = T := by
  apply Section.ext_projections
  · intro y p hp
    rw [Section.restrict_val]
    change fill h _ _ = _
    rw [fill_eq h T (atImage h hp)]
    change (Φ.map (F.map (Active.id _))).obj (T.val p) = _
    rw [F.map_id, Φ.map_id]; rfl
  · intro y a b p hp l r c
    rw [Section.restrict_splitIso]
    change extendSplit h _ _ (h.cuts c) = _
    rw [extendSplit_eq h T (atImage h hp) (h.cuts c) (identityLift h c.fst) (identityLift h c.snd)]
    change (T.splitIso p c).map (Φ.map (F.map (Active.id _) ⊗ₘ F.map (Active.id _))) = _
    erw [F.map_id, F.map_id, tensorHom_id, id_whiskerRight, Φ.map_id, BundledGrassmannHom.map_id]

variable {T U : Section F Φ (j.obj x)}
  (s : CoherentSections.Hom (T.restrict h.toPreservesCuts) (U.restrict h.toPreservesCuts))

def extendComponent {y : J} (f : j.obj x ⟶ y) : BundledGrassmannHom (dgFiber F Φ y) :=
  let t : LiftFactor h f := default
  (s.component t.front).map (Φ.map (F.map t.active))

lemma extendComponent_eq {y : J} {f : j.obj x ⟶ y} (t : LiftFactor h f) :
    extendComponent h s f = (s.component t.front).map (Φ.map (F.map t.active)) := by
  rw [Subsingleton.elim t default]; rfl

def fillHom : CoherentSections.Hom T U where
  component := extendComponent h s
  src f := by
    let t : LiftFactor h f := default
    rw [extendComponent_eq h s t, BundledGrassmannHom.map_src, s.src, Section.restrict_val,
        ← T.map_active _ t.active, t.w]
  dst f := by
    let t : LiftFactor h f := default
    rw [extendComponent_eq h s t, BundledGrassmannHom.map_dst, s.dst, Section.restrict_val,
        ← U.map_active _ t.active, t.w]
  natural f a := by
    let t : LiftFactor h f := default
    rw [extendComponent_eq h s t, extendComponent_eq h s (t.post a),
      ← BundledGrassmannHom.map_comp, ← map_comp, ← F.map_comp]; rfl
  blank f e := by
    let t : LiftFactor h f := default
    have b : IsEmpty (Slot t.obj) := by
      rw [← arity_eq_zero, ← h.arity_obj]
      exact arity_eq_zero.mpr (t.active.isEmpty e)
    rw [extendComponent_eq h s t, s.blank _ b, BundledGrassmannHom.map_one, Section.restrict_val,
        ← T.map_active _ t.active, t.w]

  square f c := by
    let t : LiftFactor h f := default
    let L : h.LiftedProjection t.active c.fst := default
    let R : h.LiftedProjection t.active c.snd := default
    let w := Φ.map (F.map L.active ⊗ₘ F.map R.active)
    have sq := congrArg (fun z => z.map w) (s.square t.front (L.cuts R c))
    have g (T : Section F Φ (j.obj x)) :
        T.splitIso f c = ((T.restrict h.toPreservesCuts).splitIso t.front (L.cuts R c)).map w := by
      rw [Section.restrict_splitIso]
      unfold w
      rw [← T.splitIso_active _ (h.cuts (L.cuts R c)) c t.active L.active R.active L.w.symm
          R.w.symm, t.w]
    rw [BundledGrassmannHom.map_compTotal, BundledGrassmannHom.map_compTotal] at sq
    · rw [extendComponent_eq h s t, extendComponent_eq h s (t.pre L), extendComponent_eq h s
          (t.pre R),
        ← BundledGrassmannHom.map_comp, ← map_comp,
        F.natural (h.cuts (L.cuts R c)) c t.active L.active R.active L.w.symm R.w.symm,
        Φ.map_comp, BundledGrassmannHom.map_comp, g U, g T, ← tensorArrow_tensor]
      exact sq
    · rw [Section.dst, tensorArrow_src, s.src, s.src]
    · rw [Section.src, BundledGrassmannHom.map_dst, s.dst]

lemma restrict_fill : (fillHom h s).restrict h.toPreservesCuts = s := by
  apply Hom.ext
  funext y f
  obtain ⟨a, p, g, hp, hg, rfl⟩ := HasProjections.factor f
  rw [Hom.natural _ _ hg, s.natural _ hg, Hom.restrict_component]
  have e : (fillHom h s).component (j.map p) = s.component p := by
    change extendComponent h s _ = _
    rw [extendComponent_eq h s (atImage h hp)]
    change (s.component p).map (Φ.map (F.map (Active.id _))) = _
    erw [F.map_id, Φ.map_id, BundledGrassmannHom.map_id]
  rw [e]

lemma fill_restrict (u : CoherentSections.Hom T U) :
    fillHom h (u.restrict h.toPreservesCuts) = u := by
  apply Hom.ext
  funext y f
  let t : LiftFactor h f := default
  change extendComponent h _ _ = _
  rw [extendComponent_eq h _ t, Hom.restrict_component, ← u.natural _ t.active, t.w]

end Extension

lemma Section.restrict_bijective (h : PreservesSlots j) :
    Function.Bijective (Section.restrict h.toPreservesCuts
      (F := F) (Φ := Φ) (x := x)) :=
  ⟨(Function.LeftInverse.injective (Extension.inflate_restrict_intro h)),
    fun T => ⟨Extension.inflate h T, Extension.restrict_inflate h T⟩⟩

lemma Hom.restrict_bijective (h : PreservesSlots j) {T U : Section F Φ (j.obj x)} :
    Function.Bijective (Hom.restrict h.toPreservesCuts (T := T) (U := U)) :=
  ⟨(Function.LeftInverse.injective (Extension.fill_restrict h)),
    fun s => ⟨Extension.fillHom h s, Extension.restrict_fill h s⟩⟩

end CoherentSections

end

end OAI.CategoryTheory.DG
