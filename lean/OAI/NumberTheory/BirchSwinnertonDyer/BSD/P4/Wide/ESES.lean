module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Reach

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound
namespace BSD.P4.Wide

universe v₁ u₁
variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] {V I K : Type}


section Point
variable {X Y Z : Wide V C}

structure Epic (f : X ⟶ Y) where
  fits : f.Fits 1
  ceil : ℝ
  x : X.ceil ≤ ceil
  y : Y.ceil ≤ ceil
  split {a : Pole V} (ha : ceil ≤ deg a) : SplitEpi (f.onE (x.trans ha) (y.trans ha) (fits.refl a))

structure ESES (f : X ⟶ Y) (g : Y ⟶ Z) where
  first : f.Fits 1
  second : g.Fits 1
  ceil : ℝ
  x : X.ceil ≤ ceil
  y : Y.ceil ≤ ceil
  z : Z.ceil ≤ ceil
  split {a : Pole V} (ha : ceil ≤ deg a) :
    Splitting (f.onE (x.trans ha) (y.trans ha) (first.refl a))
      (g.onE (y.trans ha) (z.trans ha) (second.refl a))

variable {f : X ⟶ Y} {g : Y ⟶ Z}

namespace Epic

def refl [Nonempty V] (X : Wide V C) : Epic (𝟙 X) where
  fits := Hom.Fits.id X
  ceil := X.ceil
  x := le_rfl
  y := le_rfl
  split _ := ⟨𝟙 _, by simp⟩

def comp [Nonempty V] (e : Epic f) (e' : Epic g) : Epic (f ≫ g) where
  fits := by simpa using e.fits.comp e'.fits
  ceil := max e.ceil e'.ceil
  x := e.x.trans (le_max_left ..)
  y := e'.y.trans (le_max_right ..)
  split {a} ha :=
    have h := (le_max_left ..).trans ha
    have h' := (le_max_right ..).trans ha
    ⟨(e'.split h').section_ ≫ (e.split h).section_, by
      rw [Category.assoc, ← Hom.onE_onE _ (e.y.trans h) _ (e.fits.refl a) (e'.fits.refl a),
        (e.split h).id_assoc, (e'.split h').id]⟩

theorem epi [Nontrivial V] (e : Epic f) : Epi f := by
  constructor
  intro W m n eq
  refine Hom.ext_E _ _ (fun a => ?_)
  have h := raiseTo_deg e.ceil a (Classical.arbitrary V)
  obtain ⟨b, hb, i, j⟩ := m.both_high n (raiseTo e.ceil a (Classical.arbitrary V))
  refine ⟨_, b, (raiseTo_bump ..).le, e.y.trans h, hb, i, j, ?_⟩
  have : IsSplitEpi _ := ⟨⟨e.split h⟩⟩
  rw [← cancel_epi (f.onE (e.x.trans h) (e.y.trans h) (e.fits.refl _)), Hom.onE_onE, Hom.onE_onE,
    Hom.congr_onE eq]

end Epic

namespace ESES

def epic (e : ESES f g) : Epic g where
  fits := e.second
  ceil := e.ceil
  x := e.y
  y := e.z
  split ha := (e.split ha).right

variable [Nontrivial V]

@[reassoc]
theorem zero (e : ESES f g) : f ≫ g = 0 := by
  refine Hom.ext_E _ _ (fun a => ?_)
  have h := raiseTo_deg e.ceil a (Classical.arbitrary V)
  have k := (e.split h).zero
  rw [Hom.onE_onE] at k
  exact ⟨_, _, (raiseTo_bump ..).le, e.x.trans h, e.z.trans h,
    _, Hom.Allows.zero _ _ _ _, k.trans (Hom.onE_zero ..).symm⟩

theorem mono (e : ESES f g) : Mono f := by
  constructor
  intro W m n eq
  refine Hom.ext_E _ _ (fun a => ?_)
  obtain ⟨b, hb, ab⟩ := W.exists_high_ge a
  obtain ⟨c, -, i, j⟩ := m.both_high n b
  have h := raiseTo_deg e.ceil c (Classical.arbitrary V)
  refine ⟨b, _, ab, hb, e.x.trans h,
    i.mono le_rfl (raiseTo_bump ..).le, j.mono le_rfl (raiseTo_bump ..).le, ?_⟩
  have := (e.split h).ses.mono
  rw [← cancel_mono (f.onE (e.x.trans h) (e.y.trans h) (e.first.refl _)), Hom.onE_onE, Hom.onE_onE,
    Hom.congr_onE eq]
end ESES
end Point

variable (T : TameSys C) (h : V → ℝ) (u : I → ℝ)
variable {X Y Z : I → Wide V C} {f : ∀ i, X i ⟶ Y i} {g : ∀ i, Y i ⟶ Z i}

structure Epic.Test (e : ∀ i, Epic (f i)) : Prop where
  ceil : Moderate u (fun i => (e i).ceil)
  split {a} (ma : SmallPole h u a) (ha : ∀ i, (e i).ceil ≤ deg (a i)) :
    T.GoodMap u (fun i => ((e i).split (ha i)).section_)

structure ESES.Test (e : ∀ i, ESES (f i) (g i)) : Prop where
  ceil : Moderate u (fun i => (e i).ceil)
  split {a} (ma : SmallPole h u a) (ha : ∀ i, (e i).ceil ≤ deg (a i)) :
    Splitting.Tame T u (fun i => (e i).split (ha i))

/-- Tameness (including arbitrary reindexing). -/
def Epic.Tame (e : ∀ i, Epic (f i)) : Prop :=
  ∀ ⦃K : Type⦄ ⦃w : K → ℝ⦄ (r : K → I), Poly w (fun j => u (r j)) →
    Epic.Test T h w (fun j => e (r j))

namespace Epic.Tame
variable {T h u} {e : ∀ i, Epic (f i)}

theorem here (he : Epic.Tame T h u e) : Epic.Test T h u e :=
  he id (Poly.refl _)

theorem reindex (he : Epic.Tame T h u e) (r : K → I) :
    Epic.Tame T h (fun j => u (r j)) (fun j => e (r j)) :=
  fun _ _ s p => he (fun k => r (s k)) p

theorem mono (he : Epic.Tame T h u e) {w} (p : Poly w u) : Epic.Tame T h w e :=
  fun _ _ r p' => he r (p'.trans (p.comp r))

end Epic.Tame

/-- Tameness (including arbitrary reindexing). -/
def ESES.Tame (e : ∀ i, ESES (f i) (g i)) : Prop :=
  ∀ ⦃K : Type⦄ ⦃w : K → ℝ⦄ (r : K → I), Poly w (fun j => u (r j)) →
    ESES.Test T h w (fun j => e (r j))

namespace ESES.Tame
variable {T h u} {e : ∀ i, ESES (f i) (g i)}

theorem here (he : ESES.Tame T h u e) : ESES.Test T h u e :=
  he id (Poly.refl _)

theorem reindex (he : ESES.Tame T h u e) (r : K → I) :
    ESES.Tame T h (fun j => u (r j)) (fun j => e (r j)) :=
  fun _ _ s p => he (fun k => r (s k)) p

theorem mono (he : ESES.Tame T h u e) {w} (p : Poly w u) : ESES.Tame T h w e :=
  fun _ _ r p' => he r (p'.trans (p.comp r))

end ESES.Tame

variable {T h u}

lemma ESES.Tame.epic {e : ∀ i, ESES (f i) (g i)} (he : ESES.Tame T h u e) :
    Epic.Tame T h u (fun i => (e i).epic) :=
  fun _ _ r p => ⟨(he r p).ceil, fun ma ha => ((he r p).split ma ha).s⟩

variable [T.Law] [Nonempty V]

lemma Epic.Tame.refl (hx : Wide.Tame T h u X) : Epic.Tame T h u (fun i => .refl (X i)) :=
  fun _ _ r p => ⟨(hx r p).ceil, fun ma ha => ((hx r p).E ma ha).id⟩

lemma Epic.Tame.comp {e : ∀ i, Epic (f i)} {e' : ∀ i, Epic (g i)}
    (he : Epic.Tame T h u e) (he' : Epic.Tame T h u e') :
    Epic.Tame T h u (fun i => (e i).comp (e' i)) :=
  fun _ _ r p => ⟨(he r p).ceil.max (he' r p).ceil, fun ma ha =>
    ((he' r p).split ma (fun i => (le_max_right ..).trans (ha i))).comp
      ((he r p).split ma fun i => (le_max_left ..).trans (ha i))⟩

end BSD.P4.Wide

end OAI.NumberTheory.BirchSwinnertonDyer
