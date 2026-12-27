module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip.Padding

/-!
# Bracket preservation from unary endpoint compatibility
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory SharedCat P2 P4 Log Couple

section

variable {κ : Type*} {C : Type*} [Category* C]
    {A B X Y : C}

def Steps (r : κ → (A ⟶ X)) (s : κ → (B ⟶ Y)) (f : X ⟶ Y) : Prop :=
  ∃ a : A ⟶ B, ∀ k, r k ≫ f = a ≫ s k

def Duet (r : κ → (A ⟶ X)) (s : κ → (B ⟶ Y)) (e : X ≅ Y) : Prop :=
  Steps r s e.hom ∧ Steps s r e.inv

variable {D Z : C} {r : κ → (A ⟶ X)} {s : κ → (B ⟶ Y)} {t : κ → (D ⟶ Z)}
    {f : X ⟶ Y} {g : Y ⟶ Z} {e : X ≅ Y} {j : Y ≅ Z}

lemma Steps.comp (h : Steps r s f) (i : Steps s t g) : Steps r t (f ≫ g) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := i
  exact ⟨a ≫ b, fun k => by rw [← Category.assoc,ha,Category.assoc,hb,Category.assoc]⟩

lemma Steps.congr {f' : X ⟶ Y} (h : Steps r s f) (e : f = f') : Steps r s f' := e ▸ h

lemma Duet.trans (h : Duet r s e) (i : Duet s t j) : Duet r t (e ≪≫ j) :=
  ⟨h.1.comp i.1,i.2.comp h.2⟩

lemma Duet.tap (a : A ⟶ B) (b : B ⟶ A) (hab : b ≫ a = 𝟙 _)
    (ha : ∀ k, r k ≫ e.hom = a ≫ s k) :
    Duet r s e := by
  refine ⟨⟨a,ha⟩,b,fun k => ?_⟩
  rw [← cancel_mono e.hom, Category.assoc,Iso.inv_hom_id,Category.comp_id,Category.assoc,
    ha, ← Category.assoc, hab,Category.id_comp]

lemma Duet.read {s : κ → (A ⟶ Y)} (h : ∀ k, r k ≫ e.hom = s k) : Duet r s e :=
  Duet.tap (𝟙 _) (𝟙 _) (by simp) (by simp [h])

variable {C' : Type*} [Category* C'] (F : C ⥤ C')

lemma Steps.map (h : Steps r s f) :
    Steps (fun k => F.map (r k)) (fun k => F.map (s k)) (F.map f) := by
  obtain ⟨a,ha⟩ := h
  exact ⟨F.map a,fun k => by rw [← F.map_comp, ha,F.map_comp]⟩

lemma Duet.map (h : Duet r s e) :
    Duet (fun k => F.map (r k)) (fun k => F.map (s k)) (F.mapIso e) :=
  ⟨h.1.map F,h.2.map F⟩

lemma Steps.bin (h : Steps r t (f ≫ j.hom)) (i : Duet s t j) : Steps r s f := by
  simpa using h.comp i.2

variable {F}
lemma Steps.nat (r : κ → (A ⟶ X)) {G : C ⥤ C'} (η : F ⟶ G) :
    Steps (fun k => F.map (r k)) (fun k => G.map (r k)) (η.app X) :=
  ⟨η.app A,fun _ => η.naturality _⟩
end

section
variable {κ : Type*} {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [Preadditive C] [Preadditive D] [Preadditive E] (μ : BiAdd C D E)
    {A X X' : C} {B Y Y' : D}

lemma Steps.right (r : κ → (A ⟶ X)) (g : Y ⟶ Y') :
    Steps (fun k => μ.map (r k) (𝟙 Y)) (fun k => μ.map (r k) (𝟙 Y')) (μ.map (𝟙 _) g) :=
  ⟨μ.map (𝟙 _) g,fun k => by rw [← μ.map_comp, ← μ.map_comp]; simp⟩

lemma Steps.left (f : X ⟶ X') (r : κ → (B ⟶ Y)) :
    Steps (fun k => μ.map (𝟙 X) (r k)) (fun k => μ.map (𝟙 X') (r k)) (μ.map f (𝟙 _)) :=
  ⟨μ.map f (𝟙 _),fun k => by rw [← μ.map_comp, ← μ.map_comp]; simp⟩

lemma Duet.tensor (r : κ → (A ⟶ X)) (s : κ → (B ⟶ Y))
    {M N : E} {q : κ → (M ⟶ N)} {e : N ≅ μ.obj X Y}
    {A' B'} (u : μ.obj A' B' ≅ M)
    (x : A' ⟶ A) (y : B' ⟶ B) (v : A ⟶ A') (w : B ⟶ B')
    (hv : v ≫ x = 𝟙 _) (hw : w ≫ y = 𝟙 _)
    (h : ∀ k, u.hom ≫ q k ≫ e.hom = μ.map (x ≫ r k) (y ≫ s k)) :
    Duet q (fun k => μ.map (r k) (s k)) e := by
  apply Duet.tap (u.inv ≫ μ.map x y) (μ.map v w ≫ u.hom)
  · rw [Category.assoc,Iso.hom_inv_id_assoc, ← μ.map_comp,hv,hw,μ.map_id]
  · intro k
    rw [Category.assoc, ← μ.map_comp, ← h k,Iso.inv_hom_id_assoc]

end

variable {R : Realization} {q : Couple} [R.World] {ℓ : Nat.Primes} {i j : Bool}
    (t : q.Sight R ℓ) (T : Primary)

/-! ## Active row -/

namespace Port
open Sense
variable (p : Port i) (S : Sense R ℓ Unit)

abbrev script := singleW T p.a

abbrev bench :=
  (Γ (S.X (p.script T))).obj (STw.path ℓ (p.D i))

abbrev aperture :=
  S.breeze.flashIso p.slit_plain

abbrev cloth :=
  p.slit.obj (R.sWire S.dir)

/-- Active unary read, in sensor coordinates. -/
def weft (k : T.obj.ι) : p.bench T S ⟶ (Obj.toReps S.breezeOver).obj (p.cloth S) :=
  (Γmap (S.π (p.script T) [p.slitK ℓ])).app _ ≫
    (Γmap (S.prismR [p.slitK ℓ] (p.script T) () k)).app _ ≫
    (p.aperture S).inv

abbrev clothMap : S.apply.obj (p.bench T S) ⟶ S.eyeL T.obj.ι (p.s i) (p.t i) :=
  S.roll (p.script T) (p.D i) (p.s i) (p.t i)

/-- Active unary read, in ambient coordinates. -/
abbrev traceRow (k : T.obj.ι) :=
  p.clothMap T S ≫ S.eyeProj T.obj.ι (p.s i) (p.t i) k

private lemma watch_aux {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) {A B Y Z : C} {M X : D}
    (f : A ⟶ B) (g : F.obj B ⟶ M) (r : M ⟶ X) (x : X ⟶ F.obj Y)
    (e : Y ≅ Z) {y : Y ⟶ Z} {b : B ⟶ Z} (he : e.hom = y)
    (h : g ≫ r ≫ x ≫ F.map y = F.map b) :
    ((F.map f ≫ g) ≫ r) ≫ x = F.map (f ≫ b ≫ e.inv) := by
  rw [F.map_comp,F.map_comp, ← h, ← he]
  simp


private lemma watch_any (w : Wrd Unit) {s t : ℝ} {D : Pole} {z : Cut (STw ℓ Unit)}
    (h : STw.Files ℓ (AP s t) D z) (k) :
    (S.slide w s t D z ≫ S.eyeProj w.ι s t k) ≫ (S.watchIso _).hom =
    S.apply.map (
      (Γmap (S.π w [z])).app (STw.path ℓ D) ≫
      (Γmap (S.prismR [z] w () k)).app (STw.path ℓ D) ≫
      (S.breeze.flashIso h).inv) :=
  watch_aux S.apply _
    (S.reader w s t D z) (S.eyeProj _ _ _ k) (S.watchIso _).hom
    (S.breeze.flashIso h)
    (S.breeze.flashIso_hom h)
    (S.reader_prismR _ h k)

lemma watch_duet :
    Duet (p.traceRow T S) (fun k => S.apply.map (p.weft T S k)) (S.watchIso (p.cloth S)) :=
  Duet.read (fun k => watch_any S (p.script T) p.slit_plain k)


end Port

namespace Couple.Sight
variable {i : Bool} (p : Port i)

lemma imageX :
    R.sheet q.x T (p.panel i).b p.a (p.s i) (p.t i) ℓ t.n =
      Limits.imageSubobject (p.clothMap T t.SX) :=
  (R.plate_booth _ _ _ _ _ _ _).trans (t.SX.imprint_tiny (p.script T) p.slit_plain)

lemma imageY :
    R.sheet q.y T (p.panel i).b p.a (p.s i) (p.t i) ℓ t.n =
      Limits.imageSubobject (p.clothMap T t.SY) :=
  (R.plate_booth _ _ _ _ _ _ _).trans (t.SY.imprint_tiny (p.script T) p.slit_plain)
end Couple.Sight

namespace Port

variable (R q) in
abbrev clothX (p : Port i) := (AP (p.s false) (p.t false)).obj (q.wx R)
variable (R q) in
abbrev clothY (p : Port i) := (AP (p.s true) (p.t true)).obj (q.wy R)

namespace Good
variable {p : Port i} (h : p.Good)

/-- Endpoint compatibility. -/
def WarpX {p : Port false} (h : p.Good) : Prop :=
  Duet (h.record (T := T) t)
    (fun k => t.tensor.day.map (p.weft T t.SX k) (𝟙 _))
    (t.cleave (p.clothX R q) (p.clothY R q))

def WarpY {p : Port true} (h : p.Good) : Prop :=
  Duet (h.record (T := T) t)
    (fun k => t.tensor.day.map (𝟙 _) (p.weft T t.SY k))
    (t.cleave (p.clothX R q) (p.clothY R q))

/-- Pair records in the ambient category. -/
abbrev viewRecord (k : T.obj.ι) :=
  t.S.apply.map (h.record t k) ≫ (t.glass _).inv

lemma glass_duet :
    Duet (h.viewRecord t T) (fun k => t.S.apply.map (h.record t k)) (t.glass _) :=
  Duet.read (fun k => by simp [viewRecord])

variable {t T}

section X
variable {p : Port false} {h : p.Good}

lemma WarpX.duet (w : h.WarpX t T) :
    Duet (h.viewRecord t T)
      (fun k => t.S.apply.map (t.tensor.day.map (p.weft T t.SX k) (𝟙 _)))
      (t.lens (p.clothX R q) (p.clothY R q)) :=
  Duet.trans (h.glass_duet t T) (Duet.map t.S.apply w)

lemma WarpX.insert (w : h.WarpX t T) (l : q.R₁ R ⟶ p.clothY R q) :
    Steps (p.traceRow T t.SX) (h.viewRecord t T)
      ((R.eye ℓ t.n).map (q.fromX R (p.clothX R q) l).raw) := by
  apply Steps.bin _ w.duet
  refine Steps.congr ?_ (t.fromX_lens _ _ l).symm
  exact (p.watch_duet T t.SX).1.comp
    ((Steps.nat _ t.strapX.hom).comp
      ((Steps.right t.tensor.day _ _).map t.S.apply))

lemma WarpX.extract (w : h.WarpX t T) (r : p.clothY R q ⟶ q.R₁ R) :
    Steps (h.viewRecord t T) (p.traceRow T t.SX)
      ((R.eye ℓ t.n).map (q.toX R (p.clothX R q) r).raw) := by
  apply Steps.bin _ (p.watch_duet T t.SX)
  refine Steps.congr ?_ (t.toX_lens _ _ r).symm
  exact w.duet.1.comp
    (((Steps.right t.tensor.day _ _).map t.S.apply).comp
      (Steps.nat _ t.strapX.inv))
end X

section Y
variable {p : Port true} {h : p.Good}

lemma WarpY.duet (w : h.WarpY t T) :
    Duet (h.viewRecord t T)
      (fun k => t.S.apply.map (t.tensor.day.map (𝟙 _) (p.weft T t.SY k)))
      (t.lens (p.clothX R q) (p.clothY R q)) :=
  Duet.trans (h.glass_duet t T) (Duet.map t.S.apply w)

lemma WarpY.insert (w : h.WarpY t T) (l : q.L₁ R ⟶ p.clothX R q) :
    Steps (p.traceRow T t.SY) (h.viewRecord t T)
      ((R.eye ℓ t.n).map (q.fromY R (p.clothY R q) l).raw) := by
  apply Steps.bin _ w.duet
  refine Steps.congr ?_ (t.fromY_lens _ _ l).symm
  exact (p.watch_duet T t.SY).1.comp
    ((Steps.nat _ t.strapY.hom).comp
      ((Steps.left t.tensor.day _ _).map t.S.apply))

lemma WarpY.extract (w : h.WarpY t T) (r : p.clothX R q ⟶ q.L₁ R) :
    Steps (h.viewRecord t T) (p.traceRow T t.SY)
      ((R.eye ℓ t.n).map (q.toY R (p.clothY R q) r).raw) := by
  apply Steps.bin _ (p.watch_duet T t.SY)
  refine Steps.congr ?_ (t.toY_lens _ _ r).symm
  exact w.duet.1.comp
    (((Steps.left t.tensor.day _ _).map t.S.apply).comp
      (Steps.nat _ t.strapY.inv))
end Y
end Good
end Port

namespace Ticket

variable {T}

lemma steps {k : Bool} {r : Passage i k j} {h : r.Good T} {f}
    (hf : Ticket (R := R) (q := q) h f) :
    Steps (h.start.viewRecord t T) (h.finish.viewRecord t T) ((R.eye ℓ t.n).map f.raw) := by
  have s : Steps (h.start.record (T := T) t) (h.finish.record t) (t.δ.map f) := by
    obtain ⟨u,hu⟩ := hf.record t (𝟙 _)
    exact ⟨u,fun k => by simpa only [Category.id_comp] using hu k⟩
  apply Steps.bin _ (h.finish.glass_duet t T)
  rw [t.glass_map]
  exact (h.start.glass_duet t T).1.comp (s.map t.S.apply)

private lemma amplify (S : Sense R ℓ Unit)
    {m : Shape} {s t : ℝ} {X : Raw R.A}
    {A B : R.sat.RAb}
    (a : A ⟶ (R.eye ℓ S.n).obj ((Raw.copies m).obj X))
    (b : B ⟶ S.eyeL m s t)
    (f : X ⟶ ((AP s t).obj (R.sWire S.dir)).raw)
    (h : Steps (fun i => a ≫ (R.eye ℓ S.n).map (Raw.sumProj (fun _ : m => X) i))
        (fun i => b ≫ S.eyeProj m s t i) ((R.eye ℓ S.n).map f)) :
    (Limits.imageSubobject a).push ((R.eye ℓ S.n).map ((Raw.copies m).map f)) ≤
     Limits.imageSubobject b := by
  obtain ⟨g,e⟩ := h
  have r : a ≫ (R.eye ℓ S.n).map ((Raw.copies m).map f) = g ≫ b := by
    apply S.eyeProj_ext; intro i
    rw [Category.assoc g, ← e i, Category.assoc, Category.assoc]
    rw [Sense.eyeProj, ← (R.eye ℓ S.n).map_comp, ← (R.eye ℓ S.n).map_comp]
    exact congrArg (fun z => a ≫ (R.eye ℓ S.n).map z) (Raw.map_sumProj _ i)
  rw [← Subobject.image_comp, r]
  exact Limits.imageSubobject_comp_le _ _

end Ticket

/-- Global Warp statement for a primary instance. -/
def Warps : Prop :=
  (∀ {p : Port false} (h : p.Good), h.WarpX t T) ∧
  (∀ {p : Port true} (h : p.Good), h.WarpY t T)

namespace Ticket

variable {T}

omit [R.World] in
private lemma eye_trip {a b c d : RawOver (q.pair R)}
    (x : a ⟶ b) (y : b ⟶ c) (z : c ⟶ d) :
    (R.eye ℓ t.n).map x.raw ≫ (R.eye ℓ t.n).map y.raw ≫ (R.eye ℓ t.n).map z.raw =
    (R.eye ℓ t.n).map (x ≫ y ≫ z).raw := by
  rw [Proj.Hom.raw_comp,Proj.Hom.raw_comp y,(R.eye ℓ t.n).map_comp,
    (R.eye ℓ t.n).map_comp y.raw]


lemma can_go {r : Passage false i true} {h : r.Good T} {f}
    (hf : Ticket (R := R) (q := q) h f)
    (w : ∀ (ℓ : Nat.Primes) (t : q.Sight R ℓ), Warps t T) :
    q.CanGo R T f (r.start.panel false).b r.start.a (r.finish.panel true).b r.finish.a := by
  intro l g p n
  let t := q.sight R p n
  have s := ((w p t).1 h.start).insert l
  have u := ((w p t).2 h.finish).extract g
  rw [t.imageX T r.start,t.imageY T r.finish]
  apply amplify t.SY
  exact (s.comp ((hf.steps t).comp u)).congr (eye_trip t _ _ _)

lemma can_return {r : Passage true i false} {h : r.Good T} {f}
    (hf : Ticket (R := R) (q := q) h f)
    (w : ∀ (ℓ : Nat.Primes) (t : q.Sight R ℓ), Warps t T) :
    q.CanReturn R T f (r.start.panel true).b r.start.a (r.finish.panel false).b r.finish.a := by
  intro l g p n
  let t := q.sight R p n
  have s := ((w p t).2 h.start).insert l
  have u := ((w p t).1 h.finish).extract g
  rw [t.imageY T r.start,t.imageX T r.finish]
  apply amplify t.SX
  exact (s.comp ((hf.steps t).comp u)).congr (eye_trip t _ _ _)

end Ticket
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip
