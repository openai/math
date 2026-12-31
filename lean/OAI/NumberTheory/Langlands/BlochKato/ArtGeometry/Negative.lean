module

public import OAI.NumberTheory.Langlands.BlochKato.ArtGeometry.Race
public import OAI.NumberTheory.Langlands.BlochKato.ArtGeometry.Film
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.Projective

/-!
# From a stage to the rim
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.ArtGeometry

open _root_.CategoryTheory AG Space AlgebraicGeometry.Langlands.EtaleTheory HTheory

set_option autoImplicit false

open Var

variable {A K : Type} [CommRing A] [Field K]
variable {F : Type} [Field F] {R : Stage F}
  {x y : Piece F} {w : Wire x y}
  {α : R →+* A} {s : A →+* K} {t : A →+* AlgClosure F}

structure Negative (α : R →+* A) (s : A →+* K) (t : A →+* AlgClosure F)
    (i : Print R x) where
  X : Over (spec K)
  a : Rim s t X x.geo
  base : Change α i.P a.P
  eq : a.y.top ≫ base.top = x.generic.top ≫ i.base.top

lemma Print.negative (s : A →+* K) (e : t.comp α = (algebraMap F (AlgClosure F)).comp R.inc)
    (i : Print R x) :
    Nonempty (Negative α s t i) := by
  let d := Change.std α i.P
  obtain ⟨b,hb⟩ := d.factor (i.base.trans x.generic rfl) e
  exact ⟨⟨_,⟨_,i.proper.base d.sq,Change.std _ _,b⟩,d,hb⟩⟩

namespace Negative

variable {i : Print R x} {j : Print R y}
  (m : Negative α s t i) (n : Negative α s t j)

lemma good [ProjectiveFacts F] : m.a.Good x.d := by
  have sq := (m.base.trans m.a.x rfl).sq
  obtain ⟨p,_⟩ := i.window.some.change m.base
  exact ⟨⟨⟨i.smooth.base sq,i.proper.base sq⟩,
    i.proj.base sq,i.pure.base sq⟩,x.geo_spd,⟨p⟩⟩


def lifts (v : Film i j w) : (m.a.box n.a).Lifts w.batch w.r := by
  have e : (m.a.box n.a).y.top ≫ (m.base.box n.base).top =
      boxBase x y ≫ (i.base.box j.base).top :=
    (boxSq i.P j.P).hom_ext (congrArg (leftProj.left ≫ ·) m.eq)
      (congrArg (rightProj.left ≫ ·) n.eq)
  exact ⟨(QC.pull (m.base.box n.base).top).obj v.W, v.rank.pull _,
    eqToIso (congrArg (fun f => (QC.pull f).obj v.W) e) ≪≫
      (QC.pull (boxBase x y)).mapIso v.iso⟩

lemma turn (g : AbsGal F) (σ : A →+* A) (τ : K →+* K)
    (h : σ.comp α = α) (hs : τ.comp s = s.comp σ)
    (ht : g.toAlgHom.toRingHom.comp t = t.comp σ) :
    m.a.Turn g τ := by
  obtain ⟨c,e⟩ := m.base.factor m.base h
  obtain ⟨f,k⟩ := m.a.x.factor (c.trans m.a.x rfl) hs
  refine ⟨c.top,f.top,f.sq.w,k,m.base.sq.hom_ext ?_ ?_⟩
  · rw [Category.assoc,Category.assoc,e,m.eq]
    rfl
  · rw [Category.assoc,Category.assoc,c.sq.w,m.a.y.sq.w,
      ← Category.assoc,← Category.assoc,(x.spin g).sq.w,m.a.y.sq.w,
      Category.assoc,Category.assoc]
    exact congrArg _ (congrArg sp ht)

end Negative


attribute [local instance] etaleCohomology

variable [Concrete] [FiniteDimensionality] [WheelNumbers] [NumberField F]
  [Grass.API] [IsAlgClosed K]
  [ProjectiveFacts F] [ProjectiveFacts (AlgClosure F)] [ProjectiveFacts K]

theorem Film.compare
    {i : Print R x} {j : Print R y} {u : Wire y x}
    (v : Film i j w) (l : Film j i u)
    (e : t.comp α = (algebraMap F (AlgClosure F)).comp R.inc)
    (g : AbsGal F) (σ : A →+* A) (τ : K →+* K)
    (h : σ.comp α = α) (hs : τ.comp s = s.comp σ)
    (ht : g.toAlgHom.toRingHom.comp t = t.comp σ)
    (pow : IsPowerInverse τ)
    {ℓ ℓ' : ℕ} [Fact ℓ.Prime] [Fact ℓ'.Prime]
    (z : Roots (AlgClosure F) ℓ) (z' : Roots (AlgClosure F) ℓ')
    (r : Nonempty (Arch s t z.wheel)) (r' : Nonempty (Arch s t z'.wheel)) :
    ∃ q : ℚ, z.setting.alt w u g = q ∧ z'.setting.alt w u g = q := by
  obtain ⟨m⟩ := i.negative s e
  obtain ⟨n⟩ := j.negative s e
  exact race m.a n.a m.good n.good w u (m.lifts n v) (n.lifts m l)
    z z' r.some r'.some g (m.turn g σ τ h hs ht) pow

end OAI.NumberTheory.Langlands.BlochKato.ArtGeometry
