module

public import OAI.NumberTheory.Langlands.AG.Twist
public import OAI.NumberTheory.Langlands.AG.Gr.Linear
public import OAI.NumberTheory.Langlands.AG.AffSpace.Basic
public import OAI.NumberTheory.Langlands.AG.QC.Total
public import OAI.NumberTheory.Langlands.AG.QC.FreeRank
import OAI.NumberTheory.Langlands.AG.Cocycle
import OAI.NumberTheory.Langlands.AG.BundleDesc
import OAI.NumberTheory.Langlands.AG.Gr.List

/-! # Twisting a linear representation gives a vector bundle -/

noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.Gr
open Space QC

variable {k : Type} [Field k] {G : Space k} [Gr G]
  {P X : Space k} {b : Ac G P} {p : P ⟶ X}
  {ι : Type} (r : Rep G ι)

@[expose] public def Rep.affine : Ac G (AffSpace (pt k) ι) where
  act g x := (x.1,r.act g x.2)
  one_act _ := Prod.ext rfl (r.one _)
  mul_act _ _ _ := Prod.ext rfl (r.mul ..)
  natural _ _ _ := Prod.ext rfl (r.map ..).symm

variable [Finite ι]

lemma twisted (hb : b.IsTorsor p) :
    ∃ (E : QC X) (i : table P ι ≅ (pull p).obj E),
      E.HasRank (Nat.card ι) ∧
      ∀ ⦃A⦄ (g : G A) (x : P A) (v : ι → A),
        E.move (hb.inv g x).symm (i.hom.app x v) =
          i.hom.app (b.act g x) (r.act g v) := by
  choose d hd u using fun {A} (x y : P A) e => hb.unique x y e
  let c : Cocycle (fun _ : Unit => p) (fun _ => table P ι) := {
    tr := fun x y e => r.act (d x y e)
    refl := fun x v => by rw [← u x x rfl _ (b.one_act x)]; exact r.one v
    trans := by
      intros i j l A x y z a b' v
      exact (r.mul _ _ v).symm.trans (congrArg (fun g => r.act g v) (u _ _ _ _
        ((b.mul_act ..).trans ((congrArg _ (hd ..)).trans (hd ..)))))
    naturality := by
      intros i j A B x y φ e v
      exact (r.map φ _ v).symm.trans (congrArg (fun g => r.act g (φ ∘ v))
        (u _ _ _ _ ((b.natural ..).symm.trans (congrArg _ (hd ..))))) }
  obtain ⟨E,a,ha⟩ := c.exists_glue hb.surj.joint.fpqc
  refine ⟨E,(a ()).symm,hb.surj.joint.fpqc.hasRank (fun i => fun A x => ?_), ?_⟩
  · exact (table_rank _ _ x).equiv (appEquiv (a i) x).symm
  · intro A g x v
    let e := (hb.inv g x).symm
    let y := b.act g x
    let w := appEquiv (a ()) x
    let w' := appEquiv (a ()) y
    apply w'.injective
    refine (ha () () x y e (w.symm v)).symm.trans ?_
    change r.act (d x y e) (w (w.symm v)) = w' (w'.symm _)
    rw [← u x y e g rfl]
    exact (congrArg _ (w.apply_symm_apply v)).trans (w'.apply_symm_apply _).symm

public lemma rep_total (hb : b.IsTorsor p) :
    ∃ E : QC X, E.HasRank (Nat.card ι) ∧
      ∃ t, b.IsTwist r.affine p E.totalProj t := by
  obtain ⟨E,i,h,hi⟩ := twisted r hb
  let a : P ×ₛ AffSpace (pt k) ι ⟶ (table P ι).total :=
    ⟨fun z => ⟨z.1,z.2.2⟩, fun _ _ => rfl⟩
  let m := a ≫ totalMap i.hom
  have : IsIso m := by
    rw [Space.isIso_iff_bijective]
    intro A
    constructor
    · rintro ⟨x,_,v⟩ ⟨y,_,w⟩ e
      change @Sigma.mk _ (fun x => ((pull p).obj E).obj x) x ((appEquiv i x) v) = Sigma.mk y ((appEquiv i y) w) at e
      obtain rfl : x = y := congrArg Sigma.fst e
      exact Prod.ext rfl (Prod.ext rfl ((appEquiv i x).injective (Sigma.mk.inj e).2.eq))
    · rintro ⟨x,w⟩
      obtain ⟨v,rfl⟩ := (appEquiv i x).surjective w
      exact ⟨(x,⟨⟩,v),rfl⟩
  have s : IsPullback m prod.fst ((pull p).obj E).totalProj (𝟙 P) := .of_horiz_isIso ⟨rfl⟩
  refine ⟨E,h,m ≫ totalPull p E,hb,?_,(s.paste_horiz (isPullback_total ..)).flip⟩
  rintro A g ⟨x,_,v⟩
  exact (total_ext (hb.inv g x).symm (hi g x v)).symm

end OAI.NumberTheory.Langlands.AG.Gr
