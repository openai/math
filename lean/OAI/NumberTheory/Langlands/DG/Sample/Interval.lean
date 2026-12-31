module

public import OAI.NumberTheory.Langlands.DG.Sample.Patch.Works

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Sample

open CategoryTheory Vec

variable {T : Type*}


variable {X Y : vec.Obj}

structure Inverse (f : vec.hom X Y) where
  g : vec.hom Y X
  a : vec.hom X X
  b : vec.hom Y Y
  f₀ : Deg 0 f
  g₀ : Deg 0 g
  a₁ : Deg (-1) a
  b₁ : Deg (-1) b
  df : (vec.hom X Y).d f = 0
  dg : (vec.hom Y X).d g = 0
  da : (vec.hom X X).d a = vec.comp g f - vec.id X
  db : (vec.hom Y Y).d b = vec.comp f g - vec.id Y

theorem inverse_iff (f : vec.hom X Y) :
    Nonempty (Inverse f) ↔ ∃ z : vec.Z X Y, z.1 = f ∧ IsIso (vec.π z) := by
  constructor
  · rintro ⟨w⟩
    let z : vec.Z X Y := ⟨f,w.f₀,w.df⟩
    let v : vec.Z Y X := ⟨w.g,w.g₀,w.dg⟩
    refine ⟨z,rfl,⟨vec.π v,?_,?_⟩⟩
    · rw [← vec.π_zcomp,← vec.π_zid]
      exact vec.π_eq_iff.mpr ⟨w.a,w.a₁,w.da⟩
    · rw [← vec.π_zcomp,← vec.π_zid]
      exact vec.π_eq_iff.mpr ⟨w.b,w.b₁,w.db⟩

  rintro ⟨z,rfl,⟨v,p,q⟩⟩
  obtain ⟨g,rfl⟩ := vec.π_surjective v
  rw [← vec.π_zcomp,← vec.π_zid] at p q
  obtain ⟨a,a₁,ha⟩ := vec.π_eq_iff.mp p
  obtain ⟨b,b₁,hb⟩ := vec.π_eq_iff.mp q
  exact ⟨⟨g.1,a,b,z.2.1,g.2.1,a₁,b₁,z.2.2,g.2.2,ha,hb⟩⟩

open Patch

theorem descent {A B : T → vec.Obj} {P : Patch A} {Q : Patch B}
    {f : ∀ t, vec.hom (A t) (B t)} (w : ∀ t, Inverse (f t))
    {f'} (p : P.Works Q f' f)
    (g : ∃ g, Q.Works P g (fun t => (w t).g))
    (a : ∃ a, P.Works P a (fun t => (w t).a))
    (b : ∃ b, Q.Works Q b (fun t => (w t).b)) :
    Nonempty (Inverse f') := by
  obtain ⟨g,G⟩ := g
  obtain ⟨a,u⟩ := a
  obtain ⟨b,v⟩ := b
  let f₀ t := (w t).f₀
  let g₀ t := (w t).g₀
  let a₁ t := (w t).a₁
  let b₁ t := (w t).b₁
  exact ⟨⟨g,a,b,p.deg f₀,G.deg g₀,u.deg a₁,v.deg b₁,

    (p.d f₀).eq (Works.zero _ _) (fun t => (w t).df),
    (G.d g₀).eq (Works.zero _ _) (fun t => (w t).dg),
    (u.d a₁).eq ((G.comp p).sub (Works.id _)) (fun t => (w t).da),
    (v.d b₁).eq ((p.comp G).sub (Works.id _)) (fun t => (w t).db)⟩⟩

end Sample
end OAI.NumberTheory.Langlands.DG
