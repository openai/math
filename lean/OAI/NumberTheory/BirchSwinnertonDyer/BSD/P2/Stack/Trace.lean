module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GridDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TowerSetting
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Generated
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.DaySlot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Push
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatRepr

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open _root_.CategoryTheory CategoryTheory Limits
open SharedCat QSlot TowerEnd


variable {I J K : Type} [Finite I] [Finite J] [Finite K] [LinearOrder I] [LinearOrder J]
  [LinearOrder K]
variable {T U V : Type*}
  [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
  [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
section

variable {C D E A : Type*} [Category* C] [Category* D] [Category* E] [Category* A]
  [Abelian C] [Abelian D] [Abelian E] [Abelian A]
variable {μ : BiAdd C D E} {τ : TMap₂ T U V}
variable {X : Sh I T C} {Y : Sh J U D} {Z : Sh K V E}

namespace Stack
open Grid

section

variable {X' : Sh I T C} {Z' : Sh K V E}
variable (S : Stack μ τ X Y Z) (R : Stack μ τ X' Y Z')
variable {P : C ⥤ A} {Q : E ⥤ A}
variable {u : U} (s : μ.right ((Γ Y).obj u) ⋙ Q ⟶ P)

private def link (t : T) :
    Q.obj ((Γ Z).obj (τ t u)) ⟶ P.obj ((Γ X).obj t) :=
  Q.map (S.app t u).inv ≫ s.app _

omit [Abelian A] in
private lemma link_square [Abelian A] {μ : BiAdd C D E} {τ : TMap₂ T U V}
    {X : Sh I T C} {Y : Sh J U D} {Z : Sh K V E} {X' : Sh I T C} {Z' : Sh K V E}
    (S : Stack μ τ X Y Z) (R : Stack μ τ X' Y Z') {P : C ⥤ A} {Q : E ⥤ A}
    {u : U} (s : μ.right ((Γ Y).obj u) ⋙ Q ⟶ P) {t t' : T}
    (a : (Γ X).obj t ⟶ (Γ X').obj t')
    (b : (Γ Z).obj (τ t u) ⟶ (Γ Z').obj (τ t' u))
    (h : μ.map a (𝟙 _) ≫ (R.app t' u).hom = (S.app t u).hom ≫ b) :
    Q.map b ≫ R.link s t' = S.link s t ≫ P.map a := by
  have h' : b ≫ (R.app t' u).inv = (S.app t u).inv ≫ μ.map a (𝟙 _) := by
    rw [← cancel_epi (S.app t u).hom, Iso.hom_inv_id_assoc,
      ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [link, link, ← Functor.map_comp_assoc, h', Functor.map_comp,
    Category.assoc, Category.assoc]
  exact congrArg ((Q.map (S.app t u).inv) ≫ ·) (s.naturality a)

private lemma link_natRel {f : X ⟶ X'} {g : Z ⟶ Z'} (h : S.NatRel R f (𝟙 _) g) (t : T) :
    Q.map ((Γmap g).app (τ t u)) ≫ R.link s t = S.link s t ≫ P.map ((Γmap f).app t) := by
  apply link_square
  have id : Γmap (𝟙 Y) = 𝟙 _ := by simp
  simpa only [id, NatTrans.id_app] using h t u

private lemma link_map {t t' : T} (le : t ≤ t') :
    Q.map ((Γ Z).map (homOfLE (show τ t u ≤ τ t' u from (τ.right u).monotone le)))
        ≫ S.link s t' =
      S.link s t ≫ P.map ((Γ X).map (homOfLE le)) := by
  apply link_square
  rw [← (Γ Y).map_id u]
  exact S.naturality le (le_refl u)

end

omit [Abelian C] [Abelian A] in
private lemma generated_legs [Abelian C] [Abelian A] {F G : C ⥤ A} (h : Generated F G) :
    ∃ (n : ℕ) (s : Fin n → (F ⟶ G)), ∀ (x : C) {b : A} (f : b ⟶ F.obj x),
      (∀ i, f ≫ (s i).app x = 0) → f = 0 := by
  obtain ⟨ι,hι,s,r,e⟩ := Generated.iff_forall.mp h
  let p := Fintype.equivFin ι
  refine ⟨_, fun i => s (p.symm i), fun x b f hf => ?_⟩
  rw [← Category.comp_id f, ← e x, Preadditive.comp_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [← Category.assoc, show f ≫ (s i).app x = 0 by simpa using hf (p i), zero_comp]

private lemma links_on_rectangle
    (S : Stack μ τ X Y Z)
    (P : C ⥤ A) (Q : E ⥤ A) [P.Additive] [Q.Additive]
    {ps qs gs us vs}
    (L : Stack μ τ (QSlot X ps) (QSlot Y gs) (QSlot Z us))
    (R : Stack μ τ (QSlot X qs) (QSlot Y gs) (QSlot Z vs))
    {t t' : T} {u : U}
    (hx : Restr X ps qs) (hz : Restr Z us vs) (tx : t ≤ t')
    (hn : L.NatRel R (res _ _ _ hx) (𝟙 _) (res _ _ _ hz))
    (hL : ∀ s, S.Leg P Q (L.link (u := u) s t))
    (hR : ∀ s, S.Leg P Q (R.link (u := u) s t'))
    (hg : Generated (μ.right ((Γ (QSlot Y gs)).obj u) ⋙ Q) P) :
    S.Links P Q hx hz tx (show τ t u ≤ τ t' u from (τ.right u).monotone tx) := by
  obtain ⟨n,s,j⟩ := generated_legs hg
  refine ⟨n,_,_, fun i => hL (s i), fun i => hR (s i), ?_, ?_⟩
  · intro i
    rw [along, along, Q.map_comp, P.map_comp, Category.assoc,
      R.link_map (s i) tx, ← Category.assoc, L.link_natRel R _ hn, Category.assoc]
  · intro B k h
    rw [← cancel_mono (Q.map (R.app t' u).inv), zero_comp]
    apply j
    intro i
    erw [Category.assoc]
    exact h i

end Stack
end

namespace Stack

universe v

variable {A : Type*} [Category* A] [Abelian A] [LengthInf A]
variable {W : Type} [AddCommGroup W] [PartialOrder W] [IsOrderedAddMonoid W] [IsDirectedOrder W]
variable {M L N : Type*} [Category.{v} M] [Category.{v} L] [Category.{v} N]
  [Preadditive M] [Preadditive L] [Preadditive N]
variable {r : RayData I W T} {s : RayData J W U} {o : RayData K W V}
variable {X : Sh I T (Obj M)} {Y : Sh J U (Obj L)} {Z : Sh K V (Obj N)}
variable {μ : BiAdd M L N} {τ : TMap₂ T U V}
variable {P : Obj M ⥤ A} {B : Obj L ⥤ A} {Q : Obj N ⥤ A} [P.Additive] [Q.Additive]

private lemma leg_link
    (S : Stack μ.day τ X Y Z)
    {ps gs us}
    {R : Stack μ.day τ (QSlot X ps) (QSlot Y gs) (QSlot Z us)}
    (hr : S.NatRel R (π _ _) (π _ _) (π _ _))
    (hx : Setting r P X) (hy : Setting s B Y) (hz : Setting o Q Z)
    (hp : Regular X ps) (hg : Regular Y gs)
    (hray : (τ.right 0).Rays r o)
    (u : U) (t : T) :
    ∀ a, S.Leg P Q (R.link (u := u) a t) := by
  intro a _ _ x z px pz cuts hrel lx lz
  have h := slot_natRel (.day _) hx hy hz px pz cuts hray hrel hr hp hg lx lz
  simp only [probe_coeHom, gamma_coeHom]
  exact link_natRel _ _ _ h t

variable [IsIdempotentComplete M] [IsIdempotentComplete L] [IsIdempotentComplete N]
  [HasFiniteBiproducts L]
variable [PreservesFiniteLimits P] [PreservesFiniteLimits B] [PreservesFiniteLimits Q]
  [PreservesFiniteColimits P] [PreservesFiniteColimits B] [PreservesFiniteColimits Q]

lemma rectLinks_day
    (S : Stack μ.day τ X Y Z)
    (hx : IsPMat r X) (hy : IsPMat s Y) (hz : IsPMat o Z)
    (rl : ∀ t, (τ.left t).Rays s o)
    (rr : ∀ u, (τ.right u).Rays r o)
    (ap : PMatProbe P) (ab : PMatProbe B) (aq : PMatProbe Q)
    (gen : ∀ b, (reps L).essImage b → Generated (μ.day.right b ⋙ Q) P) :
    S.RectLinks P Q := by
  intro ps qs gs us vs restr rest' hp hq hg hu hv eu ev t t' u tx hc
  obtain ⟨L,hL⟩ := S.descends_day rl rr hx hy hz hp hg hu
    (fun _ => by rw [eu,List.mem_append,List.mem_append]; exact or_comm) (hx.qslot hp)
  obtain ⟨R,hR⟩ := S.descends_day rl rr hx hy hz hq hg hv
    (fun _ => by rw [ev,List.mem_append,List.mem_append]; exact or_comm) (hx.qslot hq)
  have sx := Setting.of_mat hx ap
  have sy := Setting.of_mat hy ab
  have sz := Setting.of_mat hz aq
  have rel := natRel_res (.day _) hx hy hp hg hq hg hL hR restr (.refl _ _) rest'
  rw [res_self] at rel
  exact links_on_rectangle S _ _ L R restr rest' tx rel
    (S.leg_link hL sx sy sz hp hg (rr _) _ _)
    (S.leg_link hR sx sy sz hq hg (rr _) _ _)
    (gen _ ((hy.qslot hg).repr hc))

end Stack
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
