module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric.Fiber

/-!
# Factoring two exact sequences

Given $D→E→F$ with a second map $E→H$ and an injection $I→H$,
suppose

* $E→F$ is surjective,
* its kernel maps to $H$ with image $I$,
* the common kernel is identified with $D$.

Thus we have two short exact sequences: one with quotient $F$,
then one with kernel $D$ and quotient $I$. We implement functorially
testing conditions by sections locally.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Plate BSD.Common BSD.Common.Sch CategoryTheory Filter Topology

namespace BSD.P6.PathMark.Fabric

variable {X : QP ℚ} {D E F I H : Fabric X}

/-- Divisibility by an injection, tested on sections. -/
theorem Ribbon.divide (r : D.Ribbon) (f : D ⟶ H) (t : I ⟶ H) (k : Thin t)
    (l : ∀ x, ∃ c : X.space.AffChart, x ∈ c.region ∧
      ∀ v, ∃ w, t.sect c w = f.sect c v) :
    ∃ a : D ⟶ I, a ≫ t = f := by
  have p x : ∃ u : D.fiber x →ₗ[ℂ] I.fiber x, ∀ v, D.Valid v x →
      ∃ w, I.Valid w x ∧ (∀ᶠ y in 𝓝 x, t.act w y = f.act v y) ∧
        w x = u (v x) := by
    obtain ⟨c,hx,d⟩ := l x
    choose g e using d
    let m : D.Sect c →ₗ[c.S] I.Sect c := {
      toFun := g
      map_add' _ _ := k.sect c (by rw [e,map_add,map_add,e,e])
      map_smul' _ _ := k.sect c (by simp [e])
    }
    obtain ⟨u,ue⟩ := r.extend hx m
    refine ⟨u,fun v hv ↦ ?_⟩
    obtain ⟨s,a,ha,h⟩ := r.pack.co.quasi.repr hx hv
    refine ⟨_,I.smul ha ((g s).valid hx), ?_, ?_⟩
    · filter_upwards [h] with y hy
      rw [map_smul,←val_sect,e,val_sect,←map_smul]
      exact f.act_congr hy
    · rw [Pi.smul_apply',←h.self_of_nhds,map_smul,ue]
      rfl
  choose u hu using p
  refine ⟨⟨u,?_⟩,r.ext ?_⟩
  · intro v x hv
    obtain ⟨w,hw,e,-⟩ := hu x v hv
    refine I.cong hw ?_
    filter_upwards [D.event hv,I.event hw,e.eventually_nhds] with y hy hy' he
    obtain ⟨w',hw',e',j⟩ := hu y v hy
    refine Eq.trans ?_ j
    exact (k.ext t hy' hw' ((he.and e').mono fun _ h ↦ h.1.trans h.2.symm)).self_of_nhds
  · intro x v hv
    obtain ⟨w,-,e,j⟩ := hu x v hv
    change t.atPt x (u x (v x)) = _
    rw [←j]; exact e.self_of_nhds

/-- The two-kernel conditions. -/
structure Taut {D E F I H : Type} [Zero F] [Zero H]
    (a : D → E) (g : E → F) (k : E → H) (t : I → H) : Prop where
  inj : Function.Injective a
  mono : Function.Injective t
  range (y) : g y = 0 ∧ k y = 0 ↔ ∃ x, a x = y
  through (y) : g y = 0 → ∃ z, t z = k y
  onto (z) : ∃ y, g y = 0 ∧ k y = t z

structure Trapeze (a : D ⟶ E) (g : E ⟶ F) (k : E ⟶ H) (t : I ⟶ H) : Prop where
  left : D.Ribbon
  mid : E.Ribbon
  right : F.Ribbon
  low : I.Ribbon
  thick : Thick g
  taut (x) : ∃ c : X.space.AffChart, x ∈ c.region ∧
    Taut (a.sect c) (g.sect c) (k.sect c) (t.sect c)

variable {a : D ⟶ E} {g : E ⟶ F} {k : E ⟶ H} {t : I ⟶ H}

theorem sect_comp (f : D ⟶ E) (g : E ⟶ F) (c) (x) :
    (f ≫ g).sect c x = g.sect c (f.sect c x) := rfl

theorem Trapeze.thin (h : Trapeze a g k t) : Thin t :=
  thin_of_sect h.low.pack.co.quasi fun x ↦
    have ⟨_,hx,l⟩ := h.taut x; ⟨_,hx,l.mono⟩

theorem Trapeze.split (h : Trapeze a g k t)
    {M : Fabric X} (r : M.Ribbon) {j : M ⟶ E} (s : Short j g) :
    ∃ (p : D ⟶ M) (q : M ⟶ I), p ≫ j = a ∧ q ≫ t = j ≫ k ∧ Short p q := by
  obtain ⟨p,hp⟩ := h.left.divide a j s.thin fun x ↦ by
    obtain ⟨c,hx,l⟩ := h.taut x
    exact ⟨c,hx,fun _ ↦ (s.exact_sect c _).mp ((l.range _).mpr ⟨_,rfl⟩).1⟩
  obtain ⟨q,hq⟩ := r.divide (j ≫ k) t h.thin fun x ↦ by
    obtain ⟨c,hx,l⟩ := h.taut x
    exact ⟨c,hx,fun _ ↦ l.through _ ((s.exact_sect c _).mpr ⟨_,rfl⟩)⟩
  refine ⟨p,q,hp,hq,short_of_sect h.left.pack.co.quasi r.pack.co.quasi
    h.low.pack.co.quasi fun x ↦ ?_⟩
  obtain ⟨c,hx,l⟩ := h.taut x
  refine ⟨c,hx,⟨?_,?_,?_⟩⟩
  · exact fun _ _ e ↦ l.inj (by rw [←hp,sect_comp,sect_comp,e])
  · intro z
    obtain ⟨y,u,e⟩ := l.onto z
    obtain ⟨w,rfl⟩ := (s.exact_sect c _).mp u
    exact ⟨w,l.mono (by rw [←sect_comp,hq,sect_comp,e])⟩
  · intro w
    constructor
    · intro e
      obtain ⟨v,eq⟩ := (l.range (j.sect c w)).mp
        ⟨(s.exact_sect c _).mpr ⟨_,rfl⟩,by rw [←sect_comp,←hq,sect_comp,e,map_zero]⟩
      exact ⟨v,s.thin.sect c (by rw [←sect_comp,hp,eq])⟩
    · rintro ⟨v,rfl⟩
      apply l.mono
      rw [map_zero,←sect_comp,hq,sect_comp,←sect_comp p j,hp]
      exact ((l.range _).mpr ⟨_,rfl⟩).2

universe u v

variable {C : Type u} [Category.{v} C]

/-- A short exact sequence across diagrams. -/
def Stitch (D E F : C ⥤ Fabric X) : Prop :=
  ∃ (f : D ⟶ E) (g : E ⟶ F), ∀ i, Short (f.app i) (g.app i)

theorem Stitch.twist {D E F : C ⥤ Fabric X} (s : Stitch D E F) (d : Scale X) :
    Stitch (D ⋙ twisting d) (E ⋙ twisting d) (F ⋙ twisting d) :=
  have ⟨f,g,h⟩ := s; ⟨Functor.whiskerRight f _,Functor.whiskerRight g _,fun i ↦ (h i).twist d⟩

theorem trapeze_stitch {D E F I H : C ⥤ Fabric X}
    (a : D ⟶ E) (g : E ⟶ F) (k : E ⟶ H) (t : I ⟶ H)
    (h : ∀ i, Trapeze (a.app i) (g.app i) (k.app i) (t.app i)) :
    ∃ M : C ⥤ Fabric X, (∀ i, (M.obj i).Ribbon) ∧ Stitch M E F ∧ Stitch D M I := by
  let M := kerFun g ⋙ polishing X
  let j : M ⟶ E := Functor.whiskerLeft (kerFun g) (gleaming X) ≫ kerNat g
  have r (i) : (M.obj i).Ribbon :=
    ((h i).thick.short.pack (h i).mid.pack (h i).right.pack).ribbon
  have s (i) : Short (j.app i) (g.app i) :=
    (clean_short (ker (g.app i)).clean_glean clean_id clean_id (by rfl) (by rfl)).mpr
      (h i).thick.short
  choose p q hp hq sh using fun i ↦ (h i).split (r i) (s i)
  refine ⟨M,r,⟨j,g,s⟩,⟨p,?_⟩,⟨q,?_⟩,sh⟩
  · intro i i' f
    apply (h i).left.cancel (s i').thin
    rw [Category.assoc,hp,a.naturality,Category.assoc,j.naturality,
      ←Category.assoc,hp]
  · intro i i' f
    apply (r i).cancel (h i').thin
    rw [Category.assoc,Category.assoc,t.naturality,
      ←Category.assoc (q i),hq,hq,Category.assoc,
      ←Category.assoc,j.naturality,Category.assoc,k.naturality]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric
