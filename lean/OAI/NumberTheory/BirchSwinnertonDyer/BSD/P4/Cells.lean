module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Calm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RibbonLocal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Fiber

/-! # Locality for Tide and Calm estimates -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory BSD.Bound


variable {I V : Type} {u : I → ℝ}

lemma patch_moderate {f : I → ℝ}
    (g : Locally (fun r => Moderate (u ∘ r) (f ∘ r))) :
    Moderate u f := by
  obtain ⟨_,_,k,e⟩ := g.on_fibers
  exact Moderate.fiberCover _ e (fun i => ⟨k i, ⟨i,rfl⟩, rfl⟩)

variable {C : Type*} [Category* C] [Preadditive C]
variable {T : TameSys C} [T.Law] {h : V → ℝ}

open Wide

namespace Wide

theorem Splitting.Tame.patch {A B D : I → C} {a : ∀ i, A i ⟶ B i} {b : ∀ i, B i ⟶ D i}
    {s : ∀ i, Splitting (a i) (b i)}
    (g : Locally (fun r => Splitting.Tame T (u ∘ r) (fun i => s (r i)))) :
    Splitting.Tame T u s where
  r := .locally (g.mono fun _ k => k.r)
  s := .locally (g.mono fun _ k => k.s)

theorem Band.Test.patch {X : I → Band C}
    (g : Locally (fun t => Band.Test T (u ∘ t) (fun i => X (t i)))) :
    Band.Test T u X where
  B mk ml :=
    .locally (g.mono fun t k => k.B
      (mk.comp t) (ml.comp t))
  tr mk ml mk' ml' hk hl :=
    .locally (g.mono fun t k => k.tr
      (mk.comp t) (ml.comp t) (mk'.comp t) (ml'.comp t) (fun i => hk (t i)) (fun i => hl (t i)))

theorem Band.Tame.patch {X : I → Band C}
    (g : Locally (fun t => Band.Tame T (u ∘ t) (fun i => X (t i)))) :
    Band.Tame T u X :=
  fun _ _ r e => .patch ((g.reindex r).mono fun t k => k id (e.comp t))

theorem Band.Frame.Test.patch {X : I → Band C} {F : ∀ i, (X i).Frame}
    (g : Locally (fun t => Band.Frame.Test T (u ∘ t) (fun i => F (t i)))) :
    Band.Frame.Test T u F where
  obj :=
    .patch (g.mono fun _ k => k.obj)
  split mk ml mm hk hl :=
    .patch (g.mono fun t k => k.split
      (mk.comp t) (ml.comp t) (mm.comp t) (fun i => hk (t i)) (fun i => hl (t i)))

theorem Band.Frame.Tame.patch {X : I → Band C} {F : ∀ i, (X i).Frame}
    (g : Locally (fun t => Band.Frame.Tame T (u ∘ t) (fun i => F (t i)))) :
    Band.Frame.Tame T u F :=
  fun _ _ r e => .patch ((g.reindex r).mono fun t k => k id (e.comp t))

theorem Band.MapTest.patch {X Y : I → Band C} {f : ∀ i, X i ⟶ Y i}
    (g : Locally (fun t => Band.MapTest T (u ∘ t) (fun i => f (t i)))) :
    Band.MapTest T u f where
  app mk ml mk' ml' hk hl :=
    .locally (g.mono fun t k => k.app
      (mk.comp t) (ml.comp t) (mk'.comp t) (ml'.comp t) (fun i => hk (t i)) (fun i => hl (t i)))

theorem Band.MapTame.patch {X Y : I → Band C} {f : ∀ i, X i ⟶ Y i}
    (g : Locally (fun t => Band.MapTame T (u ∘ t) (fun i => f (t i)))) :
    Band.MapTame T u f :=
  fun _ _ r e => .patch ((g.reindex r).mono fun t k => k id (e.comp t))

theorem Test.patch {X : I → Wide V C}
    (g : Locally (fun t => Test T h (u ∘ t) (fun i => X (t i)))) :
    Test T h u X where
  ceil :=
    patch_moderate (g.mono fun _ k => k.ceil)
  floor :=
    patch_moderate (g.mono fun _ k => k.floor)
  E ma ha :=
    .locally (g.mono fun t k => k.E
      (ma.comp t) (fun i => ha (t i)))
  band {v} mv :=
    .patch (g.mono fun t k => k.band (v := v ∘ t)
      (mv.comp t))
  inc ma mb ha hab :=
    .locally (g.mono fun t k => k.inc
      (ma.comp t) (mb.comp t) (fun i => ha (t i)) (fun i => hab (t i)))
  read {v _ _ _} mv ma mk ml ha hk :=
    .locally (g.mono fun t k => k.read (v := v ∘ t)
      (mv.comp t) (ma.comp t) (mk.comp t) (ml.comp t) (fun i => ha (t i)) (fun i => hk (t i)))

theorem Tame.patch {X : I → Wide V C}
    (g : Locally (fun t => Tame T h (u ∘ t) (fun i => X (t i)))) :
    Tame T h u X :=
  fun _ _ r e => .patch ((g.reindex r).mono fun t k => k id (e.comp t))

theorem Frame.Test.patch {X : I → Wide V C} {F : ∀ i, (X i).Frame}
    (g : Locally (fun t => Frame.Test T h (u ∘ t) (fun i => F (t i)))) :
    Frame.Test T h u F where
  obj :=
    .patch (g.mono fun _ k => k.obj)
  band {v} mv :=
    .patch (g.mono fun t k => k.band (v := v ∘ t)
      (mv.comp t))
  bump {v _ _} mv ma mb ha hab :=
    .patch (g.mono fun t k => k.bump (v := v ∘ t)
      (mv.comp t) (ma.comp t) (mb.comp t) (fun i => ha (t i)) (fun i => hab (t i)))
  detect {v _ _} mv ma mb ha hb hab :=
    .locally (g.mono fun t k => k.detect (v := v ∘ t)
      (mv.comp t) (ma.comp t) (mb.comp t) (fun i => ha (t i)) (fun i => hb (t i)) (fun i => hab (t i)))

theorem Frame.Tame.patch {X : I → Wide V C} {F : ∀ i, (X i).Frame}
    (g : Locally (fun t => Frame.Tame T h (u ∘ t) (fun i => F (t i)))) :
    Frame.Tame T h u F :=
  fun _ _ r e => .patch ((g.reindex r).mono fun t k => k id (e.comp t))

theorem MapTest.patch {X Y : I → Wide V C} {f : ∀ i, X i ⟶ Y i}
    (g : Locally (fun t => MapTest T h (u ∘ t) (fun i => f (t i)))) :
    MapTest T h u f where
  localMap {v} mv :=
    .patch (g.mono fun t k => k.localMap (v := v ∘ t)
      (mv.comp t))
  onE ma mb ha hb hab :=
    .locally (g.mono fun t k => k.onE
      (ma.comp t) (mb.comp t) (fun i => ha (t i)) (fun i => hb (t i)) (fun i => hab (t i)))

theorem MapTame.patch {X Y : I → Wide V C} {f : ∀ i, X i ⟶ Y i}
    (g : Locally (fun t => MapTame T h (u ∘ t) (fun i => f (t i)))) :
    MapTame T h u f :=
  fun _ _ r e => .patch ((g.reindex r).mono fun t k => k id (e.comp t))

end Wide

namespace XTide
variable [Nontrivial V] {v : V}

theorem Test.patch {X : I → XTide v C}
    (g : Locally (fun t => Test T h (u ∘ t) (fun i => X (t i)))) :
    Test T h u X where
  frame mq :=
    .patch (g.mono fun t k => k.frame
      (mq.comp t))
  inc mq mr hqr :=
    .patch (g.mono fun t k => k.inc
      (mq.comp t) (mr.comp t) (fun i => hqr (t i)))
  basis :=
    .patch (g.mono fun _ k => k.basis)
  beta mq :=
    .patch (g.mono fun t k => k.beta
      (mq.comp t))
  inv mq mk ml mn :=
    .locally (g.mono fun t k => k.inv
      (mq.comp t) (mk.comp t) (ml.comp t) (mn.comp t))

theorem Tame.patch {X : I → XTide v C}
    (g : Locally (fun t => Tame T h (u ∘ t) (fun i => X (t i)))) :
    Tame T h u X :=
  fun _ _ r e => .patch ((g.reindex r).mono fun t k => k id (e.comp t))



end XTide
namespace Shore

open P2

variable {R : Realization}

theorem Tame.const (X : Shore R) (u : I → ℝ) :
    Tame u (fun _ => X) :=
  (X.tame.reindex (fun _ => ())).mono (.const ..)

theorem Tame.finite [Finite I] (X : I → Shore R) (u : I → ℝ) :
    Tame u X := by
  apply XTide.Tame.patch
  refine (Locally.cases (id : I → I)).mono ?_
  rintro J _ t ⟨i,e⟩
  have : t = fun _ => i := funext e
  subst t
  exact Tame.const _ _

end Shore

namespace Calm

open P2

variable {R : Realization} {X Y : I → Calm R} {f : ∀ i, X i ⟶ Y i}

theorem Steady.patch {X Y : I → Tide (Place ℚ) (Log.Raw R.A)} {m : ∀ i, X i ⟶ Y i}
    (h : Locally (fun r => Steady (u ∘ r) (fun i => m (r i)))) :
    Steady u m :=
  fun _ _ r e _ mq => .patch ((h.reindex r).mono fun t k => k _ id (e.comp t) (mq.comp t))

theorem Good.patch {a : I → Pole (Place ℚ)}
    (h : Locally (fun r => Good (u ∘ r) (fun i => f (r i)) (a ∘ r))) :
    Good u f a where
  source := XTide.Tame.patch (h.mono fun _ k => k.source)
  target := XTide.Tame.patch (h.mono fun _ k => k.target)
  steady := .patch (h.mono fun _ k => k.steady)
  small := patch_moderate (h.mono fun _ k => k.small)
  flat i := by
    obtain ⟨_,_,t,g⟩ := h
    exact (g (fun _ : Unit => i) (t i) (fun _ => rfl)).flat ()

end Calm
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
