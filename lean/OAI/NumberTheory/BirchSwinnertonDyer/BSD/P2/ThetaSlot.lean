module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ThetaStack
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Trunc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SquareHigh
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Compare

/-!
# Edge actions induced on quotient slots

Also epi/mono cancellation for equivariance tests.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

public noncomputable section

namespace BSD.P2.Theta
open _root_.CategoryTheory CategoryTheory Limits SharedCat

universe h
variable {I : Type*}
variable {T U : Type*} [Preorder T] [Preorder U]
variable {P : Type*} [Category.{h} P] [Preadditive P]
variable {X X' Y Y' : Sh I T (Obj P)} {B : Bimod.{h} P}
variable {θ : Theta B X} {θ' : Theta B X'} {φ : Theta B Y} {φ' : Theta B Y'}

set_option maxHeartbeats 30000

instance : Zero (Theta B X) :=
  ⟨⟨0,by simp⟩⟩

lemma unique_quotient {θ₁ θ₂ : Theta B X'}
    {π : X ⟶ X'} [Epi π] (h₁ : θ.Natural θ₁ π) (h₂ : θ.Natural θ₂ π) :
    θ₁ = θ₂ := by
  ext : 1
  exact (cancel_epi ((Sh.push (Obj.change B.inc)).map π)).mp ((Eq.symm h₁).trans h₂)

lemma natural_desc {π : X ⟶ X'} {f : X' ⟶ Y} [Epi π]
    (hπ : θ.Natural θ' π) (h : θ.Natural φ (π ≫ f)) :
    θ'.Natural φ f := by
  unfold Natural at *
  rw [Functor.map_comp,← Category.assoc,hπ, Category.assoc,Category.assoc] at h
  exact (cancel_epi _).mp h

lemma natural_lift {ι : Y ⟶ Y'} {f : X ⟶ Y} [Mono ι]
    (hι : φ.Natural φ' ι) (h : θ.Natural φ' (f ≫ ι)) :
    θ.Natural φ f := by
  unfold Natural at *
  rw [Functor.map_comp,← Category.assoc,Category.assoc _ _ φ'.hom,
    ← hι,← Category.assoc] at h
  exact (cancel_mono _).mp h

variable [AddCommGroup T] [IsOrderedAddMonoid T] {d : T}

omit [AddCommGroup T] [IsOrderedAddMonoid T] in
@[reassoc]
lemma Natural.view {π : X ⟶ X'} (hπ : θ.Natural θ' π) (x c) :
    θ.view x c ≫ (Obj.change B.inc).map ((π.app x).app c) =
      (Obj.change B.inc).map ((π.app x).app c) ≫ θ'.view x c :=
  NatTrans.congr_app (NatTrans.congr_app hπ x) c

lemma respects_prepend {π : X ⟶ X'} {f : Sat X' Y d}
    (hπ : θ.Natural θ' π) (hf : θ'.Respects φ f) :
    θ.Respects φ (f.prepend π) := by
  rw [respects_chart]
  intro x y h c
  simp [hπ.view_assoc, hf.chart]

lemma respects_append {ι : Y ⟶ Y'} {f : Sat X Y d}
    (hf : θ.Respects φ f) (hι : φ.Natural φ' ι) :
    θ.Respects φ' (f.append ι) := by
  rw [respects_chart]
  intro x y h c
  simp [hf.chart_assoc,hι.view]

lemma respects_desc {π : X ⟶ X'} {f : Sat X' Y d} [Epi π]
    (hπ : θ.Natural θ' π) (h : θ.Respects φ (f.prepend π)) :
    θ'.Respects φ f := by
  rw [respects_chart]
  intro x y l c
  rw [← cancel_epi ((Obj.change B.inc).map ((π.app x).app c))]
  simpa [hπ.view_assoc] using h.chart x y l c

lemma respects_lift {ι : Y ⟶ Y'} {f : Sat X Y d} [Mono ι]
    (hι : φ.Natural φ' ι) (h : θ.Respects φ' (f.append ι)) :
    θ.Respects φ f := by
  rw [respects_chart]
  intro x y l c
  rw [← cancel_mono ((Obj.change B.inc).map ((ι.app y).app c))]
  simpa [hι.view] using h.chart x y l c


lemma respects_of_relax_mono {e : T} {f : Sat X Y d} (le : d ≤ e)
    (mono : ∀ y, Mono (Y.map (homOfLE
      (show y ≤ y + (e-d) from le_add_of_nonneg_right (sub_nonneg.mpr le)))))
    (h : θ.Respects φ (f.relax le)) : θ.Respects φ f := by
  rw [Respects]
  refine Sat.ext fun x y l => ?_
  let y' := y + (e-d)
  let i : y ⟶ y' := homOfLE (le_add_of_nonneg_right (sub_nonneg.mpr le))
  have mi : Mono (Y.map i) := mono y
  let G : (Chart I ⥤ Obj P) ⥤ _ :=
    (Functor.whiskeringRight _ _ _).obj (Obj.change B.inc)
  have : Mono (((Sh.push (Obj.change B.inc)).obj Y).map i) :=
    inferInstanceAs (Mono (G.map (Y.map i)))
  rw [← cancel_mono (((Sh.push (Obj.change B.inc)).obj Y).map i),
    Sat.post,Sat.post]
  have le' : x + e ≤ y' := by
    rw [← sub_add_cancel e d]
    simpa only [y',add_sub_cancel_right,add_comm (e - d) d,← add_assoc] using
      add_le_add_left l (e-d)
  exact congrArg (fun a => a.app x y' le') h

open QSlot

private lemma quot_factor {C : Type*} [Category* C] [Abelian C]
    {F G : T ⥤ C} {ps : List (Cut T)} {q : F ⟶ G}
    (hq : IsQuotient F ps q) (f : F ⟶ F) :
    ∃ g : G ⟶ G, f ≫ q = q ≫ g := by
  have hk : ∀ x, Kills F ps ((f ≫ q).app x) := by
    intro x p hp
    rw [NatTrans.comp_app,inc,← Category.assoc,NatTrans.naturality,Category.assoc]
    erw [hq.kills x p hp,Limits.comp_zero]
  exact ⟨_,(hq.fac_descNat _ hk).symm⟩

lemma exists_qslot (θ : Theta B X) (q : X ⟶ Y) (ps : List (Cut T))
    (hq : IsQuotient _ ps ((Sh.push (Obj.change B.inc)).map q)) :
    ∃ φ : Theta B Y, θ.Natural φ q := by
  obtain ⟨f,hf⟩ := quot_factor hq θ.hom
  have := hq.epi
  refine ⟨⟨f,?_⟩,hf⟩
  exact (cancel_epi ((Sh.push _).map ((Sh.push (Obj.change B.inc)).map q))).mp (by
    rw [← Functor.map_comp,← hf,Functor.map_comp,θ.kernel,zero_comp,Limits.comp_zero])

variable [AddCommGroup U] [IsOrderedAddMonoid U]
variable {Z : Sh I U (Obj P)} (a : TMap T U)

lemma exists_preSlot (θ : Theta B (a.functor ⋙ Z)) (ps : List (Cut T)) :
    ∃ φ : Theta B (a.functor ⋙ QSlot Z (ps.map a.cut)),
      θ.Natural φ (Functor.whiskerLeft _ (π Z _)) := by
  apply exists_qslot θ _ ps
  let G : (Chart I ⥤ Obj P) ⥤ _ :=
    (Functor.whiskeringRight _ _ _).obj (Obj.change B.inc)
  exact (isQuotient_whiskerRight_π G Z (ps.map _)).reindex a

/-- Induced edge action on a quotient by the scaled cuts. -/
def preSlot (θ : Theta B (a.functor ⋙ Z)) (qs : List (Cut U)) :
    Theta B (a.functor ⋙ QSlot Z qs) :=
  match qs with
  | [] => θ
  | q::qs =>
      open Classical in
      if h : ∃ φ, θ.Natural φ (Functor.whiskerLeft _ (π Z (q::qs))) then
        Classical.choose h
      else 0

lemma preSlot_nil (θ : Theta B (a.functor ⋙ Z)) :
    θ.preSlot a [] = θ := by rfl

lemma natural_preSlot (θ : Theta B (a.functor ⋙ Z)) {qs : List (Cut U)}
    (h : ∃ ps : List _, ps.map a.cut = qs) :
    θ.Natural (θ.preSlot a qs) (Functor.whiskerLeft _ (π Z qs)) := by
  obtain ⟨ps,rfl⟩ := h
  cases ps with
  | nil =>
    change θ.Natural θ (Functor.whiskerLeft _ (𝟙 _))
    simp
  | cons p ps =>
    have h := θ.exists_preSlot a (p::ps)
    rw [List.map_cons] at h
    rw [List.map_cons, preSlot, _root_.dite_eq_left h]
    exact Classical.choose_spec h

end BSD.P2.Theta
end

/-!
## Passing compatibility to quotients
-/

public noncomputable section
set_option maxHeartbeats 30000

namespace BSD.P2
open _root_.CategoryTheory CategoryTheory SharedCat Filter

universe v

variable {I : Type*} [Finite I] [LinearOrder I]
  {J : Type*} [Finite J] [LinearOrder J]
  {K : Type*} [Finite K] [LinearOrder K]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
  {V : Type*} [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
variable {P : Type*} [Category.{v} P] [Preadditive P]
  {Q : Type*} [Category.{v} Q] [Preadditive Q]
  {R : Type*} [Category.{v} R] [Preadditive R]
variable {W : Type} [AddCommGroup W] [PartialOrder W] [IsOrderedAddMonoid W] [IsDirectedOrder W]
  {L : Type} [AddCommGroup L] [PartialOrder L] [IsOrderedAddMonoid L] [IsDirectedOrder L]
  {M : Type} [AddCommGroup M] [PartialOrder M] [IsOrderedAddMonoid M] [IsDirectedOrder M]
variable {A : Bimod.{v} P} {B : Bimod.{v} Q} {E : Bimod.{v} R}
variable {X X' : Sh I T (Obj P)} {Y Y' : Sh J U (Obj Q)} {Z Z' : Sh K V (Obj R)}
variable {θ : Theta A X} {φ : Theta B Y} {ψ : Theta E Z}
variable {θ' : Theta A X'} {φ' : Theta B Y'} {ψ' : Theta E Z'}
variable {f : X ⟶ X'} {g : Y ⟶ Y'} {k : Z ⟶ Z'}
variable {a : RayData I W T} {b : RayData J L U} {c : RayData K M V}

namespace Txn

lemma Matches.desc {F : P ⥤ Q} [F.Additive] {m : Bimod.Map A B F} {τ : TMap T U}
    {S : Txn (Obj.change F) τ X Y} {S' : Txn (Obj.change F) τ X' Y'}
    (h : S.Matches m θ φ)
    (hf : θ.Natural θ' f) (hg : φ.Natural φ' g) (sq : S.NatRel S' f g)
    (epi : ∀ᶠ t in a.high, Epi ((Γmap f).app t))
    (hx : IsPMat a X) (hx' : IsPMat a X') (hy' : IsPMat b Y')
    (rays : τ.Rays a b) :
    S'.Matches m θ' φ' := by
  apply matches_high hy' rays
  filter_upwards [hx.repr_high, hx'.repr_high, epi] with t rx rx' epi
  obtain ⟨_,⟨r⟩⟩ := RepBy.exists_repBy rx
  obtain ⟨_,⟨r'⟩⟩ := RepBy.exists_repBy rx'
  let s := r.viaTxn S
  let s' := r'.viaTxn S'
  refine ⟨_,_,r',s',?_⟩
  apply (m.square (hf.act r r')).cancel_left.mp
  rw [S.repIso_sq S' r r' s s' (sq t)]
  exact (h.act r s).comp (hg.act s s')

end Txn

namespace Stack

attribute [local instance] BiAdd.map_isSplitEpi

lemma Matches.desc {μ : BiAdd P Q R} {m : μ.Edges A B E} {τ : TMap₂ T U V}
    {S : Stack μ.day τ X Y Z} {S' : Stack μ.day τ X' Y' Z'}
    (h : S.Matches m θ φ ψ)
    (hf : θ.Natural θ' f) (hg : φ.Natural φ' g) (hk : ψ.Natural ψ' k) (sq : S.NatRel S' f g k)
    (ef : ∀ᶠ t in a.high, Epi ((Γmap f).app t))
    (eg : ∀ᶠ u in b.high, Epi ((Γmap g).app u))
    (hx : IsPMat a X) (hx' : IsPMat a X')
    (hy : IsPMat b Y) (hy' : IsPMat b Y') (hz' : IsPMat c Z')
    (hl : ∀ t, (τ.left t).Rays b c) (hr : ∀ u, (τ.right u).Rays a c) :
    S'.Matches m θ' φ' ψ' := by
  apply matches_high hx' hy' hz' hl hr
  filter_upwards [hx.conc_high, hx.repr_high, ef] with t cx rx ef
  filter_upwards [hy.repr_high, eg] with u ry eg
  obtain ⟨_,⟨r⟩⟩ := RepBy.exists_repBy rx
  obtain ⟨_,⟨s⟩⟩ := RepBy.exists_repBy ry
  let w := r.viaStack S s
  intro _ _ _ r' s' w'
  apply (m.square (hf.act r r') (hg.act s s')).cancel_left.mp
  rw [S.repIso_sq r s w S' r' s' w' (sq t u)]
  exact (h.matched_left cx u r s w).comp (hk.act w w')

end Stack
end BSD.P2

end
end OAI.NumberTheory.BirchSwinnertonDyer
