module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.RawOver
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Over
public import OAI.NumberTheory.BirchSwinnertonDyer.ExactPair

/-!
# Tagging diagrams

A convenience for transporting equations, splittings etc. from raw integral
or rational gauges through an additive functor (defined on objects and arrows
supported on a subring). Each object in the target diagram gets a `Tag`;
we can then read its arrows from raw arrows (`Travels`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4

open Log

universe v u
variable {R : Type*} [Ring R] {S : Subring R}
variable {C : Type u} [Category.{v} C]

/-- Target `x` realizes raw object `X`. -/
structure Tag (F : RawOver S ⥤ C) (x : C) (X : Raw R) where
  over : X.over S
  chart : x ≅ F.obj (RawOver.lift X over)

namespace Tag

variable {F : RawOver S ⥤ C} {x y z : C} {X Y Z : Raw R}
  (e : Tag F x X) (k : Tag F y Y)

abbrev up := RawOver.lift X e.over

@[instance_reducible]
def taut (F : RawOver S ⥤ C) {X : Raw R} (hx : X.over S) :
    Tag F (F.obj (RawOver.lift X hx)) X where
  over := hx
  chart := .refl _

variable {φ φ' : X ⟶ Y} {ψ : Y ⟶ Z} {f f' : x ⟶ y} {g : y ⟶ z}

abbrev liftHom (h : φ.over S) : e.up ⟶ k.up := RawOver.liftHom _ h

def run (h : φ.over S) : x ⟶ y :=
  e.chart.hom ≫ F.map (e.liftHom k h) ≫ k.chart.inv

/-- `f` is read from `φ`. -/
structure Travels (f : x ⟶ y) (φ : X ⟶ Y) : Prop where
  over : φ.over S
  comm : f ≫ k.chart.hom = e.chart.hom ≫ F.map (e.liftHom k over)

attribute [reassoc] Travels.comm

lemma runs (h : φ.over S) : e.Travels k (e.run k h) φ where
  over := h
  comm := by simp [run]

lemma id : e.Travels e (𝟙 _) (𝟙 _) where
  over := e.over
  comm := by
    change 𝟙 _ ≫ _ = _ ≫ F.map (𝟙 _)
    simp

lemma zero [HasZeroMorphisms C] [F.PreservesZeroMorphisms] :
    e.Travels k 0 0 where
  over := .zero
  comm := by
    change 0 ≫ _ = _ ≫ F.map 0
    simp

include e in
lemma isZero [HasZeroMorphisms C] [F.PreservesZeroMorphisms] (h : IsZero X) :
    IsZero x := by
  have hz : IsZero e.up :=
    (IsZero.iff_id_eq_zero _).mpr (Proj.Hom.raw_ext (h.eq_of_src ..))
  exact (F.map_isZero hz).of_iso e.chart

variable {e k} {l : Tag F z Z}

namespace Travels

lemma eq (s : e.Travels k f φ) (t : e.Travels k f' φ') (h : φ = φ') : f = f' := by
  subst h
  rw [← cancel_mono k.chart.hom, s.comm, t.comm]

lemma eq_zero [HasZeroMorphisms C] [F.PreservesZeroMorphisms] (s : e.Travels k f φ)
    (h : φ = 0) : f = 0 := s.eq (e.zero k) h

lemma eq_id {f : x ⟶ x} {φ : X ⟶ X} (s : e.Travels e f φ)
    (h : φ = 𝟙 _) : f = 𝟙 _ := s.eq e.id h

lemma eq_run (s : e.Travels k f φ) : f = e.run k s.over :=
  s.eq (e.runs k s.over) rfl

lemma congr (s : e.Travels k f φ) (h : φ = φ') : e.Travels k f φ' := h ▸ s

lemma comp (s : e.Travels k f φ) (t : k.Travels l g ψ) :
    e.Travels l (f ≫ g) (φ ≫ ψ) where
  over := s.over.comp t.over
  comm := by
    rw [Category.assoc,t.comm,s.comm_assoc,← F.map_comp]
    rfl

lemma add [Preadditive C] [F.Additive] (s : e.Travels k f φ) (t : e.Travels k f' φ') :
    e.Travels k (f + f') (φ + φ') where
  over := s.over.add t.over
  comm := by
    rw [Preadditive.add_comp,s.comm,t.comm,← Preadditive.comp_add,← F.map_add]
    rfl

lemma mono (s : e.Travels k f φ) {ρ} (h : φ ≫ ρ = 𝟙 _) (hr : ρ.over S) : Mono f := by
  have : IsSplitMono f := ⟨⟨_, (s.comp (k.runs e hr)).eq_id h⟩⟩
  infer_instance

lemma epi (s : e.Travels k f φ) {ρ} (h : ρ ≫ φ = 𝟙 _) (hr : ρ.over S) : Epi f := by
  have : IsSplitEpi f := ⟨⟨_, ((k.runs e hr).comp s).eq_id h⟩⟩
  infer_instance

lemma splits [Preadditive C] [F.Additive] (s : e.Travels k f φ) (t : k.Travels l g ψ)
    {d : Wide.Splitting φ ψ} (h : d.Over S) : Wide.Splits f g := by
  have r := k.runs e h.r
  have m := l.runs k h.s
  exact ⟨⟨_, _, (s.comp t).eq_zero d.zero, (s.comp r).eq_id d.i_r,
    (m.comp t).eq_id d.s_p, ((r.comp s).add (t.comp m)).eq_id d.total⟩⟩

lemma ses [Abelian C] [F.Additive] (s : e.Travels k f φ) (t : k.Travels l g ψ)
    {d : Wide.Splitting φ ψ} (h : d.Over S) : IsSES f g :=
  (s.splits t h).ses.isSES

end Travels

variable (k)

/-- Change gauge along a supported raw isomorphism. -/
def gauge (i : X ≅ Y) (hi : i.hom.over S) (hj : i.inv.over S) : Tag F y X :=
  let hx : X.over S := by
    change Proj.Hom.over (𝟙 X) S
    rw [← i.hom_inv_id]
    exact hi.comp hj
  let d : RawOver.lift X hx ≅ k.up :=
    ⟨RawOver.liftHom _ hi, RawOver.liftHom _ hj,
      Proj.Hom.raw_ext i.hom_inv_id, Proj.Hom.raw_ext i.inv_hom_id⟩
  ⟨hx,k.chart ≪≫ F.mapIso d.symm⟩

lemma gaugeInv (i : X ≅ Y) (hi : i.hom.over S) (hj : i.inv.over S) :
    k.Travels (k.gauge i hi hj) (𝟙 _) i.inv where
  over := hj
  comm := by rw [Category.id_comp]; rfl

lemma gaugeHom (i : X ≅ Y) (hi : i.hom.over S) (hj : i.inv.over S) :
    (k.gauge i hi hj).Travels k (𝟙 _) i.hom where
  over := hi
  comm := by
    let q := k.gauge i hi hj
    have h : k.liftHom q hj ≫ q.liftHom k hi = 𝟙 _ := Proj.Hom.raw_ext i.inv_hom_id
    have s := (k.gaugeInv i hi hj).comm
    rw [Category.id_comp] at s
    rw [Category.id_comp,s,Category.assoc,← F.map_comp,h,F.map_id,Category.comp_id]

variable {k}

/-- Convert to gauged tags, using the hom square only. -/
lemma Travels.swap {X' Y' : Raw R} {e' : Tag F x X'} {k' : Tag F y Y'}
    {i : X' ≅ X} {j : Y' ≅ Y} {p : X' ⟶ Y'}
    (s : e.Travels k f φ)
    (l : e'.Travels e (𝟙 _) i.hom) (r : k.Travels k' (𝟙 _) j.inv)
    (h : i.hom ≫ φ = p ≫ j.hom) :
    e'.Travels k' f p := by
  have t := (l.comp s).comp r
  rw [Category.id_comp,Category.comp_id,h,Category.assoc,j.hom_inv_id,Category.comp_id] at t
  exact t

end Tag
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
