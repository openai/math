module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Psh.Sheafify

/-! # Stalks for a sheaf -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory Site

variable {S : Site} {X U : Spc} {u : U ⟶ X}

namespace Sh

variable (F : Sh S X)

/-- Identify the stalk of the underlying presheaf with the given stalk. -/
def atPoint (p : S.Pt X) : F.psh.stalk S p.x →+ F.pt p where
  toFun a := (F.psh.specialize S p.x a).1 ⟨_, 𝟙 _⟩
  map_zero' := congrArg (fun s => s.1 ⟨_, 𝟙 _⟩) (map_zero (F.psh.specialize S p.x))
  map_add' x y := congrArg (fun s => s.1 ⟨_, 𝟙 _⟩) (map_add (F.psh.specialize S p.x) x y)

lemma atPoint_eval (hu : S.Chart u) (q : S.Pt U) (s : F.psh.val u) :
    F.atPoint (q.map u) (F.psh.eval hu q s) = s.1 q :=
  congrArg (fun t => t.1 ⟨_, 𝟙 _⟩)
    (F.psh.specialize_germ ((Nhd.last hu).pre q.x) s)

def ε : (F.psh.sh S).Hom F :=
  F.psh.shDesc F.atPoint fun _ hu s =>
    (congrArg (F.Mem _) (funext fun q => F.atPoint_eval hu q s)).mpr s.property

lemma injective_atPoint (p : S.Pt X) : Function.Injective (F.atPoint p) := by
  apply (injective_iff_map_eq_zero _).mpr
  revert p
  apply F.psh.eval_induction
  intro V v hv q s e
  rw [atPoint_eval] at e
  obtain ⟨_, f,hf,k,p,rfl⟩ := F.zero_local s.property q e
  rw [← F.psh.eval_pull hv (S.comp hf hv) p]
  have : F.psh.r v f s = 0 := Subtype.ext (funext k)
  rw [this, map_zero]
  rfl

lemma surjective_atPoint (p : S.Pt X) : Function.Surjective (F.atPoint p) := by
  revert p
  unfold Function.Surjective
  apply F.induction_pt
  intro U u hu s hs q
  exact ⟨_, F.atPoint_eval hu q ⟨s,hs⟩⟩

lemma bijective_ε : F.ε.Bijective := fun p =>
  ⟨F.injective_atPoint p, F.surjective_atPoint p⟩

end Sh

namespace Psh

variable (A : Psh X)

/-- The comparison via cart induces an isomorphism on stalks. -/
lemma bijective_ι (p : S.Pt X) :
    Function.Bijective ((A.ι S).stalk S p.x) := by
  have e (x) :
      (A.sh S).atPoint p ((A.ι S).stalk S p.x x) = (A.ε S).stalk S p.x x := by
    revert p
    apply (A.cart S).eval_induction
    intro U u hu q a
    change (A.sh S).atPoint _ (((A.ι S).sh S).pt _ _) = ((A.ε S).sh S).pt _ _
    rw [Hom.sh_eval, Hom.sh_eval, Sh.atPoint_eval]
    exact (A.eval_specialize hu q a).symm
  have b := (A.ε S).stalk_bijective S p.x fun M => A.cart_ε_chart S M.chart
  constructor
  · intro x y h; exact b.1 ((e x).symm.trans (by rw [h, e]))
  · intro y
    obtain ⟨x, hx⟩ := b.2 ((A.sh S).atPoint p y)
    exact ⟨x, (A.sh S).injective_atPoint p ((e x).trans hx)⟩

/-- A map from presheaf to sheaf gives a map from the sheafification. -/
def Hom.lift {A : Psh X} {F : Sh S X} (f : A.Hom F.psh) : (A.sh S).Hom F :=
  F.ε.comp (f.sh S)

lemma Hom.lift_eval {A : Psh X} {F : Sh S X} (f : A.Hom F.psh)
    (hu : S.Chart u) (p : S.Pt U) (a) :
    f.lift.pt (p.map u) (A.eval hu p a) = (f.app u a).1 p :=
  (congrArg (F.atPoint _) (f.sh_eval hu p a)).trans (F.atPoint_eval hu p _)

end Psh
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
