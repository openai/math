module
import Mathlib.Order.Filter.Prod
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Assoc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dawn.Lens.Germ
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Stack.StackRel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.LocalHigh
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiAdd.DayBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cech

/-!
# Chart and Čech comparisons

For a stack on sections, for which the axis partitions respect
bumps. A stack for `day`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Dawn.Lens

open _root_.CategoryTheory CategoryTheory Category Limits Filter BSD.SharedCat BSD.P2
open scoped Cut

attribute [local instance] Abelian.hasFiniteBiproducts


variable {I J K : Type*} [LinearOrder I] [Finite I]
  [LinearOrder J] [Finite J] [LinearOrder K] [Finite K]
  {T U V : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
  [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
  {W : Type} [AddCommGroup W] [PartialOrder W] [IsOrderedAddMonoid W] [IsDirectedOrder W]
  {r : RayData I W T} {s : RayData J W U} {t : RayData K W V}

abbrev top (r : RayData I W T) (x) (i) := (r.path x i).obj

lemma top_tendsto
    {I : Type*} [LinearOrder I] [Finite I]
    {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {W : Type} [AddCommGroup W] [PartialOrder W] [IsOrderedAddMonoid W] [IsDirectedOrder W]
    (r : RayData I W T) (x : T) (i) : Tendsto (top r x i) atTop r.high :=
  tendsto_def.mpr fun _ h => r.path_eventually h x i

lemma top_le
    {I : Type*} [LinearOrder I] [Finite I]
    {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {W : Type} [AddCommGroup W] [PartialOrder W] [IsOrderedAddMonoid W] [IsDirectedOrder W]
    {r : RayData I W T}
    {x x' d : T} (h : x+d ≤ x') (i w) :
    top r x i w + d ≤ top r x' i w := by
  change x + r.bump i w + d ≤ x' + _
  rw [add_right_comm]
  exact add_le_add_left h _

universe h
variable {P Q R : Type*} [Category.{h} P] [Preadditive P]
  [Category.{h} Q] [Preadditive Q] [Category.{h} R] [Preadditive R]
  {X X' : Sh I T (Obj P)} {Y Y' : Sh J U (Obj Q)} {Z Z' : Sh K V (Obj R)}

section
variable (p : IsPMat r X)

abbrev peek (x i) : Germ (Cut W) ((X.obj x).obj i) where
  seq :=
    { obj := fun w => (Γ X).obj (top r x i w)
      map := fun f => (Γ X).map ((r.path x i).map f)
      map_id := (r.path x i ⋙ Γ X).map_id
      map_comp := (r.path x i ⋙ Γ X).map_comp }
  leg := (p.toIsWeak.cone x i).ι.app
  fac := (p.toIsWeak.cone x i).w

lemma peek_conv
    {W : Type} [AddCommGroup W] [PartialOrder W] [IsOrderedAddMonoid W] [IsDirectedOrder W]
    {r : RayData I W T} {P : Type*} [Category.{h} P] [Preadditive P]
    {X : Sh I T (Obj P)} (p : IsPMat r X)
    (x i) : (peek p x i).Converges :=
  ⟨p.toIsSheaf.coneColimit x i⟩

@[reassoc]
lemma leg_rise
    {W : Type} [AddCommGroup W] [PartialOrder W] [IsOrderedAddMonoid W] [IsDirectedOrder W]
    {r : RayData I W T} {P : Type*} [Category.{h} P] [Preadditive P]
    {X : Sh I T (Obj P)} (p : IsPMat r X)
    (x i w) :
    (peek p x i).leg w ≫ (X.map (r.rise x i w)).app i = Γπ X (top r x i w) i := by
  change (_ ≫ (p.toIsWeak.riseIso x i w).inv) ≫ (p.toIsWeak.riseIso x i w).hom = _
  rw [assoc, Iso.inv_hom_id, comp_id]

lemma peek_seed (x i w) :
    (Γ X).map (r.rise x i w) ≫ (peek p x i).leg w = Γπ X x i := by
  have := p.toIsWeak.iso_rise x i w
  rw [← cancel_mono ((X.map (r.rise x i w)).app i), assoc, leg_rise, Γ_map_π]


lemma peek_chart (x) {i j} (f : i ⟶ j) (w) :
    (peek p x i).Goes (peek p x j) w ((Γ X).map (r.riseChart f x w))
      ((X.obj x).map f) := by
  have := p.toIsWeak.iso_rise x j w
  rw [Germ.Goes, ← cancel_mono ((X.map (r.rise x j w)).app j), assoc, assoc,
    leg_rise, Γ_map_π, NatTrans.naturality, show r.rise x j w =
      r.rise x i w ≫ r.riseChart f x w from Subsingleton.elim ..,
    X.map_comp, NatTrans.comp_app, assoc, leg_rise_assoc p, ← NatTrans.naturality,
    Γπ_map_assoc]

lemma peek_sat (p' : IsPMat r X') {x x' d} (f : Sat X X' d) (h : x+d ≤ x') (i w) :
    (peek p x i).Goes (peek p' x' i) w
      (f.Γ.app _ _ (top_le h i w)) ((f.app x x' h).app i) := by
  have := p'.toIsWeak.iso_rise x' i w
  rw [Germ.Goes, ← cancel_mono ((X'.map (r.rise x' i w)).app i), assoc, assoc,
    leg_rise, ← NatTrans.comp_app, f.post,
    ← f.pre (r.rise x i w) (top_le h i w), NatTrans.comp_app, leg_rise_assoc p]
  exact (limMap_π ..).symm

end


/-- Compatibility of ray bumps with the twist product. -/
structure Frame (rX : RayData I W T) (s : RayData J W U) (t : RayData K W V)
    (τ : TMap₂ T U V) extends Partition I J K where
  desc : toPartition.flip.Asc
  join {x y z} : τ x y = z → ∀ i w, τ (top rX x (toPartition.L i) w)
    (top s y (toPartition.R i) w) = top t z i w

variable {τ : TMap₂ T U V} {μ : BiAdd P Q R}

/-- Section comparison at compatible twists. -/
def beam (S : Stack μ.day τ X Y Z) {x y z} (h : τ x y = z) :=
  S.app x y ≪≫ (Γ Z).mapIso (eqToIso h)

lemma beam_self (S : Stack μ.day τ X Y Z) (x y) :
    beam S (x := x) (y := y) rfl = S.app x y := by
  ext
  simp [beam]

lemma beam_nat (S : Stack μ.day τ X Y Z) {x y z x' y' z'}
    (h : τ x y = z) (h' : τ x' y' = z')
    (f : x ⟶ x') (g : y ⟶ y') (k : z ⟶ z') :
    μ.day.map ((Γ X).map f) ((Γ Y).map g) ≫ (beam S h').hom =
      (beam S h).hom ≫ (Γ Z).map k := by
  subst z z'
  rw [beam_self,beam_self]
  exact S.naturality f.le g.le


lemma beam_sat {S : Stack μ.day τ X Y Z} {S' : Stack μ.day τ X' Y' Z'}
    {d e c} {f : Sat X X' d} {g : Sat Y Y' e} {k : Sat Z Z' c}
    (rel : S.Rel S' f g k)
    {x y z x' y' z'} (h : τ x y = z) (h' : τ x' y' = z')
    (hf : x+d ≤ x') (hg : y+e ≤ y') (hk : z+c ≤ z') :
    μ.day.map (f.Γ.app x x' hf) (g.Γ.app y y' hg) ≫ (beam S' h').hom =
      (beam S h).hom ≫ k.Γ.app z z' hk := by
  subst z z'
  rw [beam_self,beam_self]
  exact rel.comm ..

lemma day_left
    {W : Type} [AddCommGroup W] [PartialOrder W] [IsOrderedAddMonoid W] [IsDirectedOrder W]
    {P Q R : Type*} [Category.{h} P] [Preadditive P]
    [Category.{h} Q] [Preadditive Q] [Category.{h} R] [Preadditive R]
    {μ : BiAdd P Q R}
    {x : Obj P} (h : (reps P).essImage x) :
    PreservesColimitsOfShape (Cut W) (μ.day.left x) := by
  obtain ⟨p,⟨e⟩⟩ := h
  let i : AdditiveFunctor.forget _ _ ⋙ (evaluation _ _).obj p ≅ x.obj := ((additiveFunctor _ _).ι.mapIso e)
  have := preservesColimitsOfShape_of_natIso (J := Cut W) i
  infer_instance

lemma day_peek (p : IsPMat r X) (q : IsPMat s Y) (x y i j) :
    (Germ.pair μ.day (peek p x i) (peek q y j)).Converges := by
  refine Germ.pair_converges _ _ _ ?_ ((peek_conv p x i).push _)
  filter_upwards [r.path_eventually p.repr_high x i] with w hw
  have : PreservesColimitsOfShape (Cut W) (μ.day.left ((peek p x i).at' w)) := day_left hw
  exact (peek_conv q y j).push _


/-- A daylight stack on PMats. -/
structure StackLit (m : Frame r s t τ) (μ : BiAdd P Q R)
    (X : Sh I T (Obj P)) (Y : Sh J U (Obj Q)) (Z : Sh K V (Obj R)) where
  p : IsPMat r X
  q : IsPMat s Y
  pm : IsPMat t Z
  S : Stack μ.day τ X Y Z

namespace StackLit

variable {m : Frame r s t τ} (l : StackLit m μ X Y Z)
  {x : T} {y : U} {z : V} (h : τ x y = z)

def beamPath (i) :
    (Germ.pair μ.day (peek l.p x (m.L i)) (peek l.q y (m.R i))).seq ≅
      (peek l.pm z i).seq :=
  NatIso.ofComponents (fun w => beam l.S (m.join h i w))
    (fun f => beam_nat l.S _ _ ((r.path x _).map f) ((s.path y _).map f)
      ((t.path z _).map f))

/-- Product identification on a chart. -/
def chart (i) :=
  (day_peek l.p l.q x y _ _).iso (peek_conv l.pm z i) (l.beamPath h i)

lemma goes (i w) :
    Germ.Goes (Germ.pair μ.day (peek l.p x (m.L i)) (peek l.q y (m.R i)))
      (peek l.pm z i) w (beam l.S (m.join h i w)).hom (l.chart h i).hom :=
  (day_peek l.p l.q x y _ _).goes _ (l.beamPath h i) w

@[reassoc]
lemma chart_section (i) :
    μ.day.map (Γπ X x (m.L i)) (Γπ Y y (m.R i)) ≫ (l.chart h i).hom =
      (beam l.S h).hom ≫ Γπ Z z i := by
  rw [← peek_seed l.p x _ 0, ← peek_seed l.q y _ 0,
    ← peek_seed l.pm z _ 0, BiAdd.map_comp, assoc]
  have g := (l.goes h i 0).eq
  change μ.day.map _ _ ≫ _ = _ at g
  rw [g, ← assoc, beam_nat l.S h _ _ _ (t.rise z i 0), assoc]

/-- Chartwise product. -/
def extern :
    m.split.Extern μ.day (X.obj x) (Y.obj y) (Z.obj z) where
  app := l.chart h
  nat {i j} f := by
    refine (day_peek l.p l.q x y (m.L i) (m.R i)).agree (x' := peek l.pm z j) ?_
    intro w
    have a := Germ.Goes.pair μ.day (peek_chart l.p x (m.split.iMap f) w)
      (peek_chart l.q y (m.split.jMap f) w)
    refine ⟨_, a.comp (l.goes h j w), ?_⟩
    rw [beam_nat l.S (m.join h i w) _ _ _ (t.riseChart f z w)]
    exact (l.goes h i w).comp (peek_chart ..)

/-- Čech product identification. -/
abbrev product := Cech.roll m.desc (l.extern h)

section
variable (l' : StackLit m μ X' Y' Z')
  {d e c} {f : Sat X X' d} {g : Sat Y Y' e} {k : Sat Z Z' c}
  (rel : l.S.Rel l'.S f g k)
  {x' y' z'} (h' : τ x' y' = z') (hf : x+d ≤ x') (hg : y+e ≤ y') (hk : z+c ≤ z')
include rel

@[reassoc]
lemma chart_sat (i) :
    μ.day.map ((f.app x x' hf).app (m.L i)) ((g.app y y' hg).app (m.R i)) ≫
      (l'.chart h' i).hom =
    (l.chart h i).hom ≫ (k.app z z' hk).app i := by
  refine (day_peek l.p l.q x y (m.L i) (m.R i)).agree (x' := peek l'.pm z' i) ?_
  intro w
  have a := Germ.Goes.pair μ.day (peek_sat l.p l'.p f hf (m.L i) w)
    (peek_sat l.q l'.q g hg (m.R i) w)
  refine ⟨_, a.comp (l'.goes h' i w), ?_⟩
  rw [beam_sat rel (m.join h i w) _ _ _ (top_le hk i w)]
  exact (l.goes h i w).comp (peek_sat ..)

@[reassoc]
lemma product_sat :
    μ.day.boxMap ((cech I).cochainMap (f.app x x' hf))
      ((cech J).cochainMap (g.app y y' hg)) ≫ (l'.product h').hom =
    (l.product h).hom ≫ (cech K).cochainMap (k.app z z' hk) :=
  SplitCell.Extern.roll_nat _ _ _ _ _ _ (l.chart_sat h l' rel h' hf hg hk)

end

@[reassoc]
lemma product_nat {x' y' z'} (h' : τ x' y' = z')
    (f : x ⟶ x') (g : y ⟶ y') (k : z ⟶ z') :
    μ.day.boxMap ((cech I).cochainMap (X.map f))
      ((cech J).cochainMap (Y.map g)) ≫ (l.product h').hom =
    (l.product h).hom ≫ (cech K).cochainMap (Z.map k) :=
  l.product_sat h l (.id _) h' ((add_zero _).le.trans f.le)
    ((add_zero _).le.trans g.le) ((add_zero _).le.trans k.le)


lemma product_entry :
    μ.day.map (Cech.entry (X.obj x)) (Cech.entry (Y.obj y)) ≫
      μ.day.boxι _ _ 0 0 0 rfl ≫ (l.product h).hom.f 0 =
    (beam l.S h).hom ≫ Cech.entry (Z.obj z) :=
  Cech.entry_product m.desc (l.extern h) _ (fun _ => (l.chart_section ..).symm)



/-- A chart isomorphism specified by its behavior at every
stage. For comparing across different decompositions. -/
structure Focal {i j k} (f : μ.day.obj ((X.obj x).obj i) ((Y.obj y).obj j) ≅
    (Z.obj z).obj k) : Prop where
  join (w) : τ (top r x i w) (top s y j w) = top t z k w
  goes (w) : (Germ.pair μ.day (peek l.p x i) (peek l.q y j)).Goes
    (peek l.pm z k) w (beam l.S (join w)).hom f.hom

lemma focal (k) : Focal l (l.chart h k) where
  join := m.join h k
  goes := l.goes h k

end StackLit

end BSD.P4.Dawn.Lens

namespace BSD.P4.Dawn.Lens

open _root_.CategoryTheory CategoryTheory Category Limits Filter BSD.SharedCat BSD.P2


variable {W : Type} [AddCommGroup W] [PartialOrder W] [IsOrderedAddMonoid W] [IsDirectedOrder W]
  {I J K M N O : Type*} [LinearOrder I] [LinearOrder J] [LinearOrder K]
  [LinearOrder M] [LinearOrder N] [LinearOrder O]
  [Finite I] [Finite J] [Finite K] [Finite M] [Finite N] [Finite O]
  {T U V L R Λ : Type*}
  [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
  [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
  [AddCommGroup L] [Preorder L] [IsOrderedAddMonoid L]
  [AddCommGroup R] [Preorder R] [IsOrderedAddMonoid R]
  [AddCommGroup Λ] [Preorder Λ] [IsOrderedAddMonoid Λ]

universe g
variable
  {r : RayData I W T} {s : RayData J W U} {t : RayData K W V}
  {r' : RayData M W L} {s' : RayData N W R} {t' : RayData O W Λ}
  {τ : TMap₂ T U L} {υ : TMap₂ U V R} {δ : TMap₂ L V Λ} {ε : TMap₂ T R Λ}
  {f : Frame r s r' τ} {g : Frame s t s' υ} {h : Frame r' t t' δ} {k : Frame r s' t' ε}
  {A B C D E H : Type*}
  [Category.{g} A] [Preadditive A]
  [Category.{g} B] [Preadditive B]
  [Category.{g} C] [Preadditive C]
  [Category.{g} D] [Preadditive D]
  [Category.{g} E] [Preadditive E]
  [Category.{g} H] [Preadditive H]
  {μ : BiAdd A B D} {ν : BiAdd B C E} {ξ : BiAdd D C H} {ζ : BiAdd A E H}
  {X : Sh I T (Obj A)} {Y : Sh J U (Obj B)} {Z : Sh K V (Obj C)}
  {P : Sh M L (Obj D)} {Q : Sh N R (Obj E)} {S : Sh O Λ (Obj H)}

variable {A1 : StackLit f μ X Y P} {A2 : StackLit g ν Y Z Q}
  {A3 : StackLit h ξ P Z S} {A4 : StackLit k ζ X Q S}
  {σ : μ.day.Assoc ν.day ξ.day ζ.day}
  {x : T} {y : U} {z : V} {u : L} {v : R} {a : Λ}

open scoped Cut
lemma beam_assoc
    {W : Type} [AddCommGroup W] [PartialOrder W] [IsOrderedAddMonoid W] [IsDirectedOrder W]
    {I J K M N O : Type*} [LinearOrder I] [LinearOrder J] [LinearOrder K]
    [LinearOrder M] [LinearOrder N] [LinearOrder O]
    [Finite I] [Finite J] [Finite K] [Finite M] [Finite N] [Finite O]
    {T U V L R Λ : Type*}
    [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
    [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
    [AddCommGroup L] [Preorder L] [IsOrderedAddMonoid L]
    [AddCommGroup R] [Preorder R] [IsOrderedAddMonoid R]
    [AddCommGroup Λ] [Preorder Λ] [IsOrderedAddMonoid Λ]
    {r : RayData I W T} {s : RayData J W U} {t : RayData K W V}
    {r' : RayData M W L} {s' : RayData N W R} {t' : RayData O W Λ}
    {τ : TMap₂ T U L} {υ : TMap₂ U V R} {δ : TMap₂ L V Λ} {ε : TMap₂ T R Λ}
    {f : Frame r s r' τ} {g : Frame s t s' υ} {h : Frame r' t t' δ} {k : Frame r s' t' ε}
    {A B C D E H : Type*}
    [Category.{g} A] [Preadditive A]
    [Category.{g} B] [Preadditive B]
    [Category.{g} C] [Preadditive C]
    [Category.{g} D] [Preadditive D]
    [Category.{g} E] [Preadditive E]
    [Category.{g} H] [Preadditive H]
    {μ : BiAdd A B D} {ν : BiAdd B C E} {ξ : BiAdd D C H} {ζ : BiAdd A E H}
    {X : Sh I T (Obj A)} {Y : Sh J U (Obj B)} {Z : Sh K V (Obj C)}
    {P : Sh M L (Obj D)} {Q : Sh N R (Obj E)} {S : Sh O Λ (Obj H)}
    {A1 : StackLit f μ X Y P} {A2 : StackLit g ν Y Z Q}
    {A3 : StackLit h ξ P Z S} {A4 : StackLit k ζ X Q S}
    {σ : μ.day.Assoc ν.day ξ.day ζ.day}
    {x : T} {y : U} {z : V} {u : L} {v : R} {a : Λ}
    (has : A1.S.AssocAt A2.S A3.S A4.S σ x y z)
    (e1 : τ x y = u) (e2 : υ y z = v) (e3 : δ u z = a) (e4 : ε x v = a) :
    ξ.day.map (beam A1.S e1).hom (𝟙 _) ≫ (beam A3.S e3).hom =
      (σ.app _ _ _).hom ≫ ζ.day.map (𝟙 _) (beam A2.S e2).hom ≫ (beam A4.S e4).hom := by
  subst u v
  cases e4
  rw [beam_self, beam_self, beam_self]
  exact has.comm


lemma focal_assoc
    (has : ∀ᶠ p in r.high ×ˢ (s.high ×ˢ t.high), A1.S.AssocAt A2.S A3.S A4.S σ p.1 p.2.1 p.2.2)
    {i j l m n o}
    {w1 : μ.day.obj ((X.obj x).obj i) ((Y.obj y).obj j) ≅ (P.obj u).obj m}
    {w2 : ν.day.obj ((Y.obj y).obj j) ((Z.obj z).obj l) ≅ (Q.obj v).obj n}
    {w3 : ξ.day.obj ((P.obj u).obj m) ((Z.obj z).obj l) ≅ (S.obj a).obj o}
    {w4 : ζ.day.obj ((X.obj x).obj i) ((Q.obj v).obj n) ≅ (S.obj a).obj o}
    (s1 : A1.Focal w1) (s2 : A2.Focal w2) (s3 : A3.Focal w3) (s4 : A4.Focal w4) :
    ξ.day.map w1.hom (𝟙 _) ≫ w3.hom =
      (σ.app _ _ _).hom ≫ ζ.day.map (𝟙 _) w2.hom ≫ w4.hom := by
  let Xg := peek A1.p x i
  let Yg := peek A1.q y j
  let Zg := peek A2.q z l
  let Gl := Germ.pair ξ.day (Germ.pair μ.day Xg Yg) Zg
  let Gr := Germ.pair ζ.day Xg (Germ.pair ν.day Yg Zg)
  have : IsIso (ξ.day.map w1.hom (𝟙 ((Z.obj z).obj l))) := (ξ.day.iso w1 (.refl _)).isIso_hom
  have : IsIso (ζ.day.map (𝟙 ((X.obj x).obj i)) w2.hom) := (ζ.day.iso (.refl _) w2).isIso_hom
  refine (peek_conv A3.pm a o).agree_inv (x' := Gl) _ _ ?_
  filter_upwards [((top_tendsto r x i).prodMk ((top_tendsto s y j).prodMk
    (top_tendsto t z l))).eventually has] with p hp
  have rot : Gl.Goes Gr p (σ.app _ _ _).hom (σ.app _ _ _).hom :=
    σ.naturality (Xg.leg p) (Yg.leg p) (Zg.leg p)
  have left := (Germ.Goes.pair ξ.day (s1.goes p) (Zg.goes_id p)).comp (s3.goes p)
  refine ⟨_, ?_, left, ?_⟩
  · exact ((ξ.day.iso _ (.refl _)) ≪≫ _).isIso_hom
  · rw [beam_assoc hp (s1.join p) (s2.join p) (s3.join p) (s4.join p)]
    exact rot.comp ((Germ.Goes.pair ζ.day (Xg.goes_id p) (s2.goes p)).comp (s4.goes p))

end BSD.P4.Dawn.Lens

end OAI.NumberTheory.BirchSwinnertonDyer
