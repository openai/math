module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Pre
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Quotient
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Land.Small

/-!
# Existence of the associated sheaf
-/

@[expose] public noncomputable section

/-!
## A small filtered-colimit lemma on complexes

For existence of stalks. The diagram can be large provided it has a
small cofinal family of objects (arrows not needed).
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Moon

open Plate

namespace SmallColim

universe u

variable {I : Type u}

structure Diagram (A : I → DG) where
  step : ∀ ⦃i j⦄, (A i).Hom (A j) → Prop
  id : ∀ i, step (A i).id
  comp : ∀ ⦃i j k⦄ {f : (A j).Hom (A k)} {g : (A i).Hom (A j)},
    step f → step g → step (f.comp g)
  ne : Nonempty I
  upper : ∀ i j, ∃ (k : I) (f : (A i).Hom (A k)) (g : (A j).Hom (A k)), step f ∧ step g
  equal : ∀ ⦃i j⦄ {f g : (A i).Hom (A j)}, step f → step g →
    ∃ (k : I) (h : (A j).Hom (A k)), step h ∧ ∀ x, h (f x) = h (g x)

variable {A : I → DG} (S : Diagram A)

namespace Diagram

def dies (i) : (A i).Sub where
  carrier := {x | ∃ (j : I) (f : (A i).Hom (A j)), S.step f ∧ f x = 0}
  zero_mem' := ⟨i, _, S.id i, rfl⟩
  add_mem' := by
    rintro x y ⟨j,f,hf,xf⟩ ⟨k,g,hg,yg⟩
    obtain ⟨l,p,q,hp,hq⟩ := S.upper j k
    obtain ⟨r,h,hh,e⟩ := S.equal (S.comp hp hf) (S.comp hq hg)
    refine ⟨r, _, S.comp hh (S.comp hp hf), ?_⟩
    rw [map_add, DG.Hom.comp_apply _ _ y, e y]
    simp [xf, yg]
  neg_mem' := by
    rintro x ⟨j,f,hf,xf⟩
    exact ⟨j,f,hf,by rw [map_neg, xf, neg_zero]⟩
  d_mem' := by
    rintro x ⟨j,f,hf,xf⟩
    exact ⟨j,f,hf,by rw [← f.d_apply₀, xf, map_zero]⟩
  part_mem' := by
    rintro x ⟨j,f,hf,xf⟩ k
    exact ⟨j,f,hf,by rw [← f.part_apply₀, xf, map_zero]⟩

def above (i j : I) : Prop :=
  ∃ f : (A i).Hom (A j), S.step f

theorem above_trans {i j k} : S.above i j → S.above j k → S.above i k := by
  rintro ⟨f,hf⟩ ⟨g,hg⟩; exact ⟨_,S.comp hg hf⟩

variable {J : Type} (b : J → I)

/-- In a product indexed by the small family, families for which all
sufficiently late coordinates die after some step. -/
def nullFamilies : (DG.prodAll (fun t ↦ A (b t))).Sub where
  carrier := {x | ∃ i, ∀ t, S.above i (b t) → x t ∈ S.dies (b t)}
  zero_mem' := ⟨S.ne.some, fun _ _ ↦ DG.Sub.zero_mem _⟩
  add_mem' := by
    rintro x y ⟨i,h⟩ ⟨j,k⟩
    obtain ⟨l,f,g,hf,hg⟩ := S.upper i j
    exact ⟨l, fun t p ↦ DG.Sub.add_mem _ (h t (S.above_trans ⟨_,hf⟩ p))
      (k t (S.above_trans ⟨_,hg⟩ p))⟩
  neg_mem' := by
    rintro x ⟨i,h⟩
    exact ⟨i, fun t p ↦ DG.Sub.neg_mem _ (h t p)⟩
  d_mem' := by
    rintro x ⟨i,h⟩
    exact ⟨i, fun t p ↦ DG.Sub.d_mem _ (h t p)⟩
  part_mem' := by
    rintro x ⟨i,h⟩ k
    exact ⟨i, fun t p ↦ DG.Sub.part_mem _ (h t p) k⟩

open Classical in
def go (i j : I) : (A i).Hom (A j) :=
  if h : S.above i j then h.choose else 0

theorem step_go {i j} (h : S.above i j) : S.step (S.go i j) := by
  rw [go, _root_.dite_eq_left h]; exact h.choose_spec

def send (i) : (A i).Hom (S.nullFamilies b).Quot :=
  (S.nullFamilies b).mkQ.comp (DG.prodAll.lift (fun t ↦ S.go i (b t)))

theorem send_eq {i j} {f : (A i).Hom (A j)} (hf : S.step f) (x) :
    S.send b j (f x) = S.send b i x := by
  refine (S.nullFamilies b).mkQ_eq.mpr ⟨j, ?_⟩
  intro t p
  obtain ⟨k,h,hh,e⟩ := S.equal (S.comp (S.step_go p) hf)
    (S.step_go (S.above_trans ⟨_,hf⟩ p))
  refine ⟨k,h,hh, ?_⟩
  change h (S.go j (b t) (f x) - S.go i (b t) x) = 0
  rw [map_sub]
  exact sub_eq_zero.mpr (e x)

theorem dies_of_send (hb : ∀ i, ∃ t, S.above i (b t))
    {i} {x} (hx : S.send b i x = 0) : x ∈ S.dies i := by
  obtain ⟨j,h⟩ := (S.nullFamilies b).mkQ_eq_zero.mp hx
  obtain ⟨k,p,q,hp,hq⟩ := S.upper i j
  obtain ⟨t, ht⟩ := hb k
  obtain ⟨l,f,hf,e⟩ := h t (S.above_trans ⟨_,hq⟩ ht)
  exact ⟨l, _, S.comp hf (S.step_go (S.above_trans ⟨_,hp⟩ ht)), e⟩

def image : (S.nullFamilies b).Quot.Sub where
  carrier := {x | ∃ i y, S.send b i y = x}
  zero_mem' := ⟨S.ne.some, _, map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨i,x,rfl⟩ ⟨j,y,rfl⟩
    obtain ⟨k,p,q,hp,hq⟩ := S.upper i j
    exact ⟨k, p x + q y, by rw [map_add, S.send_eq b hp, S.send_eq b hq]⟩
  neg_mem' := by
    rintro _ ⟨i,x,rfl⟩; exact ⟨i,_,map_neg _ _⟩
  d_mem' := by
    rintro _ ⟨i,x,rfl⟩; exact ⟨i,_,((S.send b i).d_apply₀ x).symm⟩
  part_mem' := by
    rintro _ ⟨i,x,rfl⟩ k; exact ⟨i,_,((S.send b i).part_apply₀ k x).symm⟩

/-- Existence of a DG with element-wise filtered-colimit properties. -/
theorem exists_colim (hb : ∀ i, ∃ t, S.above i (b t)) :
    ∃ (C : DG) (u : ∀ i, (A i).Hom C),
      (∀ ⦃i j⦄ (f : (A i).Hom (A j)), S.step f → ∀ x, u j (f x) = u i x) ∧
      (∀ y, ∃ i x, u i x = y) ∧
      (∀ i x, u i x = 0 → ∃ (j : I) (f : (A i).Hom (A j)), S.step f ∧ f x = 0) := by
  refine ⟨(S.image b).dg, fun i ↦ (S.send b i).codRestrict _ (fun x ↦ ⟨i, x, rfl⟩),
    fun _ _ _ hf x ↦ Subtype.ext (S.send_eq b hf x), ?_,
    fun _ _ hx ↦ S.dies_of_send b hb (congrArg Subtype.val hx)⟩
  intro y
  obtain ⟨i,x,h⟩ := y.property
  exact ⟨i, x, Subtype.ext h⟩

end Diagram
end SmallColim
end BSD.Moon

/-! ## Construction -/

open CategoryTheory

namespace BSD.Moon

open Plate

namespace Box.Pre

variable {X Y Z W : Land}

structure Nbd (x : X.Pt) where
  Y : Land
  f : Y ⟶ X
  et : Et f
  y : Y.Pt
  eq : f y = x

variable (P : Pre X) (x : X.Pt)

abbrev value (i : Nbd x) : DG :=
  P.obj i.f i.et

def diagram : SmallColim.Diagram (P.value x) where
  step i j m := ∃ (a : j.Y ⟶ i.Y) (h : a ≫ i.f = j.f),
    a j.y = i.y ∧ m = P.restrict i.et j.et a h
  id i := ⟨𝟙 _, rfl, rfl, DFunLike.ext _ _ fun s ↦ (P.restrict_id _ s).symm⟩
  comp := by
    rintro i j k _ _ ⟨b,hb,e,rfl⟩ ⟨a,ha,t,rfl⟩
    exact ⟨b ≫ a, by rw [Category.assoc, ha, hb],
      (congrArg (fun y ↦ a y) e).trans t,
      DFunLike.ext _ _ (P.restrict_comp _ _ _ a b ha hb)⟩
  ne := ⟨⟨X, 𝟙 _, .id _, x, rfl⟩⟩
  upper i j := by
    obtain ⟨W, a, b, w, eb, sq, e, d⟩ := i.et.common j.f (i.eq.trans j.eq.symm)
    let k : Nbd x := ⟨W, b ≫ j.f, eb.comp j.et, w,
      (congrArg (fun y ↦ j.f y) d).trans j.eq⟩
    exact ⟨k,_,_,⟨a,sq,e,rfl⟩,⟨b,rfl,d,rfl⟩⟩
  equal := by
    rintro i j _ _ ⟨a,ha,e,rfl⟩ ⟨b,hb,d,rfl⟩
    obtain ⟨W, c, w, ec, t, p⟩ :=
      i.et.equal (ha.trans hb.symm) (e.trans d.symm)
    let k : Nbd x := ⟨W, c ≫ j.f, ec.comp j.et, w,
      (congrArg (fun y ↦ j.f y) p).trans j.eq⟩
    refine ⟨k,_,⟨c,rfl,p,rfl⟩,fun s ↦ ?_⟩
    rw [P.restrict_comp, P.restrict_comp]
    simp only [t]

/-- A stalk with the element-wise colimit properties. -/
structure At where
  obj : DG
  germ : ∀ i, (P.value x i).Hom obj
  natural : ∀ ⦃i j : Nbd x⦄ (a : j.Y ⟶ i.Y) (h : a ≫ i.f = j.f), a j.y = i.y →
    ∀ s, germ j (P.restrict i.et j.et a h s) = germ i s
  realize : ∀ u, ∃ i s, germ i s = u
  sep : ∀ i s, germ i s = 0 → ∃ (j : Nbd x) (a : j.Y ⟶ i.Y)
    (h : a ≫ i.f = j.f), a j.y = i.y ∧ P.restrict i.et j.et a h s = 0

theorem nonempty_at : Nonempty (P.At x) := by
  obtain ⟨I,Y,f,y,good,cov⟩ := Land.et_small x
  let b (t : I) : Nbd x := ⟨_, f t, (good t).1, y t, (good t).2⟩
  have hb (i) : ∃ t, (P.diagram x).above i (b t) := by
    obtain ⟨t,a,h,e⟩ := cov i.f i.et i.y i.eq
    exact ⟨t, _, a, h, e, rfl⟩
  obtain ⟨C, u, h, r, e⟩ := (P.diagram x).exists_colim b hb
  refine ⟨⟨C, u, fun _ _ a t p ↦ h _ ⟨a,t,p,rfl⟩, r, fun i s hs ↦ ?_⟩⟩
  obtain ⟨j,_,⟨a,t,p,rfl⟩,q⟩ := e i s hs
  exact ⟨j,a,t,p,q⟩

variable {P}
variable (T : ∀ x, P.At x)

/-- Sections obtained directly from a presheaf section on one étale test. -/
def charts {Y} (f : Y ⟶ X) (s : ∀ y, (T (f y)).obj) : Prop :=
  ∃ (Z : Land) (g : Z ⟶ X) (hg : Et g) (a : Y ⟶ Z)
    (h : a ≫ g = f) (t : P.obj g hg),
    ∀ y, (T (f y)).germ ⟨_,g,hg,a y,atPt h y⟩ t = s y

theorem charts_add (f : Y ⟶ X) (s t)
    (hs : charts T f s) (ht : charts T f t) :
    charts T f (fun y ↦ s y + t y) := by
  obtain ⟨Z,g,hg,a,ha,u,hu⟩ := hs
  obtain ⟨W,k,hk,b,hb,v,hv⟩ := ht
  obtain ⟨V,p,q,pb⟩ := hg.ft.pb k
  obtain ⟨c,ca,cb⟩ := pb.exists_lift a b (ha.trans hb.symm)
  have e := (hg.bc pb).comp hk
  have h : c ≫ q ≫ k = f := by rw [← Category.assoc, cb, hb]
  refine ⟨_,_,e,c,h,P.restrict hg e p pb.w u + P.restrict hk e q rfl v, fun y ↦ ?_⟩
  dsimp only
  rw [map_add, ← hu, ← hv]
  let j : Nbd (f y) := ⟨_,_,e,c y,atPt h y⟩
  exact congrArg₂ (· + ·)
    ((T (f y)).natural (i := ⟨_,_,hg,a y,atPt ha y⟩) (j := j) p pb.w (atPt ca y) u)
    ((T (f y)).natural (i := ⟨_,_,hk,b y,atPt hb y⟩) (j := j) q rfl (atPt cb y) v)

theorem At.zero (U : P.At x) (i : Nbd x) (s) (e : U.germ i s = 0) :
    ∃ (Z : Land) (a : Z ⟶ i.Y) (ha : Et a),
      i.y ∈ Set.range a ∧ P.res i.f i.et a ha s = 0 := by
  obtain ⟨⟨Z,k,hk,z,_⟩,a,h,p,q⟩ := U.sep i s e
  dsimp only at a h p q
  subst k
  exact ⟨_,a,.of_comp hk i.et,⟨z,p⟩,q⟩

theorem chartsGen : Gen (fun x ↦ (T x).obj) (fun _ f ↦ charts T f) where
  bdd := by
    obtain ⟨i,h⟩ := P.bdd
    refine ⟨i, fun x j hj u d ↦ ?_⟩
    obtain ⟨k,s,rfl⟩ := (T x).realize u
    rw [← d.eq, DG.Hom.part_apply₀, h k.f k.et hj (DG.deg_part _ _ _), map_zero]
  gl_zero _ f :=
    ⟨X,𝟙 _,.id _,f,rfl,0,fun _ ↦ map_zero _⟩
  gl_add _ f s t := charts_add T f s t
  gl_neg := by
    rintro _ _ _ ⟨Z,g,hg,a,h,t,e⟩
    exact ⟨_,_,hg,a,h,-t,fun y ↦ (map_neg _ _).trans (congrArg Neg.neg (e y))⟩
  gl_d := by
    rintro _ _ _ ⟨Z,g,hg,a,h,t,e⟩
    exact ⟨_,_,hg,a,h,(P.obj g hg).d t,fun y ↦
      (DG.Hom.d_apply₀ _ _).symm.trans (congrArg _ (e y))⟩
  gl_part := by
    rintro _ _ _ ⟨Z,g,hg,a,h,t,e⟩ i
    exact ⟨_,_,hg,a,h,(P.obj g hg).part i t,fun y ↦
      (DG.Hom.part_apply₀ _ _ _).symm.trans (congrArg _ (e y))⟩
  gl_res := by
    rintro _ _ _ ⟨Z,g,hg,a,rfl,t,e⟩ _ b
    exact ⟨_,_,hg,b ≫ a,rfl,t,fun y ↦ e (b y)⟩
  realize := by
    intro Y f R k y u
    obtain ⟨⟨Z,g,hg,z,e⟩,s,rfl⟩ := (T (f y)).realize u
    obtain ⟨W,a,b,w,hb,h,rfl,rfl⟩ := hg.common f e
    exact k b hb
      (fun v ↦ (T (f (b v))).germ ⟨_,_,hg,a v,atPt h v⟩ s)
      ⟨_,_,hg,a,h,s,fun _ ↦ rfl⟩ w
  sep := by
    rintro Y f s ⟨Z,g,hg,a,h,t,e⟩ R k y q
    obtain ⟨W,b,hb,⟨w,p⟩,d⟩ :=
      At.zero _ (T (f y)) ⟨_,_,hg,a y,atPt h y⟩ t ((e y).trans q)
    dsimp only at b hb p d
    obtain ⟨V,r,c,v,hc,sq,_,rfl⟩ := hb.common a p
    refine k c hc (fun z ↦ ?_) v
    have l : b (r z) = a (c z) := atPt sq z
    let i : Nbd (f (c z)) := ⟨_,_,hg,a (c z),atPt h (c z)⟩
    let j : Nbd (f (c z)) := ⟨_,_,hb.comp hg,r z,
      (congrArg (fun t ↦ g t) l).trans (atPt h (c z))⟩
    rw [← e]
    refine ((T (f (c z))).natural (i := i) (j := j) b rfl l t).symm.trans ?_
    change (T (f (c z))).germ j (P.res g hg b hb t) = 0
    rw [d, map_zero]

def chartGerm (f : Y ⟶ X) (hf : Et f) (y) : (P.obj f hf).Hom (T (f y)).obj :=
  (T (f y)).germ ⟨_,_,hf,y,rfl⟩

def chartRead (f : Y ⟶ X) (hf : Et f) :
    (P.obj f hf).Hom (pull f (chartsGen T).box).sec where
  toFun s := ⟨fun y ↦ chartGerm T f hf y s,
    (chartsGen T).gl (f := f) ⟨_,_,hf,𝟙 _,rfl,s,fun _ ↦ rfl⟩⟩
  map_zero' := sec.ext fun y ↦ map_zero (chartGerm T f hf y)
  map_add' _ _ := sec.ext fun y ↦ map_add (chartGerm T f hf y) _ _
  map_deg := DG.ofDeg_zero.mpr fun _ _ d ↦ sec.deg_iff.mpr fun y ↦
    (chartGerm T f hf y).deg₀ d
  d_map s := sec.ext fun y ↦ (chartGerm T f hf y).d_apply₀ s

def chartDisplay : Display P (chartsGen T).box where
  read _ f hf := chartRead T f hf
  natural _ f hf _ g hg s := sec.ext fun z ↦
    (T (f (g z))).natural (i := ⟨_,_,hf,g z,rfl⟩)
      (j := ⟨_,_,hg.comp hf,z,rfl⟩) g rfl rfl s
  realize _ f hf R k y u := by
    obtain ⟨⟨Z,g,hg,z,e⟩,s,rfl⟩ := (T (f y)).realize u
    obtain ⟨W,a,b,w,hb,h,rfl,rfl⟩ := hg.common f e
    have q := (T (f (b w))).natural (i := ⟨_,_,hg,a w,e⟩)
      (j := ⟨_,_,hb.comp hf,w,rfl⟩) a h rfl s
    exact q ▸ k b hb (P.restrict hg (hb.comp hf) a h s) w
  sep _ f hf s R k y e := by
    obtain ⟨_,a,ha,⟨z,p⟩,q⟩ := At.zero _ (T (f y)) ⟨_,_,hf,y,rfl⟩ s e
    exact (show a z = y from p) ▸ k a ha q z

variable (P)

theorem exists_display : ∃ A, Nonempty (Display P A) :=
  ⟨_, ⟨chartDisplay (fun x ↦ (P.nonempty_at x).some)⟩⟩

/-- Associated sheaf. -/
def assoc : Box X :=
  P.exists_display.choose

def display : Display P P.assoc :=
  P.exists_display.choose_spec.some

end Box.Pre
end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
