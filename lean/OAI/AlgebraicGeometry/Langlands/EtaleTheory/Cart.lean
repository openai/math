module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.CoeffStalk

/-! # A cartesian replacement of a presheaf -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory Site

variable {S : Site} {X Y Z W : Spc} {u : Y ⟶ X}

/-- If u itself is a chart, a final neighborhood. -/
def Site.Nhd.last (hu : S.Chart u) : S.Nhd u :=
  ⟨_, _, hu, 𝟙 _, rfl⟩

def Site.Nhd.pre (M : S.Nhd u) (f : Z ⟶ Y) : S.Nhd (f ≫ u) :=
  ⟨_, _, M.chart, f ≫ M.t, congrArg (f ≫ ·) M.w⟩

namespace Psh

open NumberTheory.Langlands

variable (A : Psh X) (S u)

def stalkRes (f : Z ⟶ Y) : A.stalk S u →+ A.stalk S (f ≫ u) :=
  (A.colim S u).lift (fun M => A.germ (M.pre f)) fun M N g =>
    A.germ_res (show M.pre f ⟶ N.pre f from ⟨_,g.over, congrArg (f ≫ ·) g.under⟩)

variable {S u}
lemma stalkRes_germ (f : Z ⟶ Y) (M : S.Nhd u) (a) :
    A.stalkRes S u f (A.germ M a) = A.germ (M.pre f) a :=
  Colim.lift_apply ..

/-- Kan extend from charts by the generalized stalk formula. -/
@[instance_reducible]
def cart (S : Site) : Psh X where
  val v := A.stalk S v
  r v := A.stalkRes S v
  laws.r_id v s := by
    obtain ⟨M,a,rfl⟩ := A.exists_germ s
    exact A.stalkRes_germ _ _ _
  laws.r_r v f g s := by
    obtain ⟨M,a,rfl⟩ := A.exists_germ s
    erw [stalkRes_germ,stalkRes_germ,stalkRes_germ]; rfl

def specialize (S : Site) (u : Y ⟶ X) : A.stalk S u →+ A.val u :=
  (A.colim S u).lift (fun M => A.res _ M.w) fun M N g a => by
    unfold germTransitions
    rw [A.res_res]
    exact DFunLike.congr_fun (A.res_congr g.under) a

lemma specialize_germ (M : S.Nhd u) (a) :
    A.specialize S u (A.germ M a) = A.res _ M.w a :=
  Colim.lift_apply ..

lemma specialize_bijective (hu : S.Chart u) :
    Function.Bijective (A.specialize S u) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨A.germ (.last hu), ?_, ?_⟩
  · intro s
    obtain ⟨M,a,rfl⟩ := A.exists_germ s
    rw [specialize_germ]
    exact A.germ_res (show M ⟶ .last hu from ⟨_, M.w, rfl⟩) a
  · intro a; erw [specialize_germ]; exact A.res_id a

/-- Comparison to the original presheaf, an isomorphism on charts. -/
def ε (S : Site) : (A.cart S).Hom A where
  app v := A.specialize S v
  natural v f s := by
    change _ = A.specialize S _ (A.stalkRes S v f _)
    obtain ⟨M,a,rfl⟩ := A.exists_germ s
    erw [specialize_germ, stalkRes_germ, specialize_germ]
    exact A.res_res M.t f M.w rfl a

lemma cart_res (M : S.Nhd u) (a) (f : Z ⟶ Y) :
    (A.cart S).r u f (A.germ M a) = A.germ (M.pre f) a :=
  stalkRes_germ ..

/-- Vanishing at a generalized point means vanishing near it in cart. -/
lemma cart_zero {f : Z ⟶ Y} (s : (A.cart S).val u)
    (h : (A.cart S).r u f s = 0) :
    ∃ N : S.Nhd f, (A.cart S).r u N.u s = 0 := by
  obtain ⟨M,a,rfl⟩ := A.exists_germ s
  rw [cart_res] at h
  obtain ⟨K,g,hg⟩ := (A.germ_eq_zero _ _).mp h
  -- g : M.pre f → K. Pull K.U → M.U back to Y along M.t.
  let K' : S.Nhd (f ≫ M.t) := ⟨_, _, Nhd.Hom.chart g, K.t, g.under⟩
  let N := K'.pull M.t f rfl
  use N
  rw [cart_res]
  let q : N.U ⟶ K.U := AG.Space.pb.snd ..
  have hq : q ≫ g.map = N.u ≫ M.t := (AG.Space.pb.condition ..).symm
  let L : S.Nhd (N.u ≫ u) :=
    ⟨_, _, K.chart, q,
      (congrArg (q ≫ ·) g.over.symm).trans
        ((congrArg (· ≫ M.u) hq).trans (congrArg (N.u ≫ ·) M.w))⟩
  exact (A.germ_eq_zero _ _).mpr ⟨L, ⟨_, g.over, hq⟩, hg⟩

/-- A generalized stalk element lifts locally into cart. -/
lemma cart_lift (f : Z ⟶ Y) (a : (A.cart S).val (f ≫ u)) :
    ∃ (N : S.Nhd f) (b : _), (A.cart S).res (u := N.u ≫ u) N.t
      (congrArg (· ≫ u) N.w : N.t ≫ N.u ≫ u = f ≫ u) b = a := by
  obtain ⟨M,a,rfl⟩ := A.exists_germ a
  let N := M.pull u f rfl
  let K : S.Nhd (N.u ≫ u) :=
    ⟨_, _, M.chart, AG.Space.pb.snd .., (AG.Space.pb.condition ..).symm⟩
  exact ⟨N, A.germ K a, A.cart_res K a N.t⟩

variable (S)

lemma cart_ε_chart (hu : S.Chart u) : Function.Bijective ((A.ε S).app u) :=
  A.specialize_bijective hu

variable {A} {B C : Psh X}

def Hom.cart (f : A.Hom B) : (A.cart S).Hom (B.cart S) where
  app v := f.stalk S v
  natural v g s := by
    obtain ⟨M,a,rfl⟩ := A.exists_germ s
    erw [f.stalk_germ, cart_res, cart_res, f.stalk_germ]
    rfl

def Pair.cart (p : A.Pair B C) : (A.cart S).Pair (B.cart S) (C.cart S) where
  app v := p.stalk S v
  natural v g s t := by
    obtain ⟨M,a,b,rfl,rfl⟩ := (A.colim S v).rep₂ (B.colim S v) s t
    erw [p.stalk_germ, cart_res, cart_res, cart_res, p.stalk_germ]
    rfl

variable (A)

def cartBase (u : Y ⟶ X) : ((A.cart S).pull u).Hom ((A.pull u).cart S) where
  app v := A.base S u (y := v) rfl
  natural v g s := by
    change _ = A.base S u (y := g ≫ v) rfl ((A.cart S).r (v ≫ u) g s)
    obtain ⟨M,a,rfl⟩ := A.exists_germ s
    erw [A.base_germ_pull, cart_res, cart_res, A.base_germ_pull]
    rfl

lemma cartBase_ε (v : Z ⟶ Y) (s : (A.cart S).val (v ≫ u)) :
    ((A.pull u).ε S).app v ((A.cartBase S u).app v s) = (A.ε S).app (v ≫ u) s := by
  obtain ⟨M,a,rfl⟩ := A.exists_germ s
  change (A.pull u).specialize S v (A.base S u rfl _) = A.specialize S _ _
  erw [A.base_germ_pull, specialize_germ, specialize_germ]
  exact A.res_res _ _ _ rfl _

variable {A}

lemma Hom.cart_ε (f : A.Hom B) (s : (A.cart S).val u) :
    (B.ε S).app u ((f.cart S).app u s) = f.app u ((A.ε S).app u s) := by
  obtain ⟨M,a,rfl⟩ := A.exists_germ s
  change B.specialize S _ (f.stalk S _ _) = f.app _ (A.specialize S _ _)
  rw [f.stalk_germ, specialize_germ, specialize_germ]
  exact f.res _ _ _

lemma Pair.cart_ε (p : A.Pair B C) (s : (A.cart S).val u) (t : (B.cart S).val u) :
    (C.ε S).app u ((p.cart S).app u s t) = p.app u ((A.ε S).app u s) ((B.ε S).app u t) := by
  obtain ⟨M,a,b,rfl,rfl⟩ := (A.colim S u).rep₂ (B.colim S u) s t
  change C.specialize S _ (p.stalk S _ _ _) = p.app _ (A.specialize S _ _) (B.specialize S _ _)
  rw [p.stalk_germ, specialize_germ, specialize_germ, specialize_germ]
  exact p.res _ _ _ _

end Psh
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
