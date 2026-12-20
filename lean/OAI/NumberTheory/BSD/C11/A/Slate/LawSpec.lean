module

public import OAI.NumberTheory.BSD.C11.A.Slate.Data
public import OAI.NumberTheory.BSD.C11.A.Bridge.Defs
public import OAI.NumberTheory.BSD.Cat.Grid.CutDefs
public import OAI.NumberTheory.BSD.Prob.Degree.LawDefs

/-!
# Requirements for the bundle slope laws
-/

@[expose] public section
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

namespace OAI.NumberTheory.BSD.C11.Slate

variable {G : Stage} [G.Tensor] [G.Full] {X : G.Obj} {ι : Type}

/--
The bundle law does not need coherent models across words. We only need

* one Bridge comparison model at a time (for the variance bound), and
* binary identities of laws (permutation and tensor cell).

Importantly, we do *not* assert that further realizations (Twins)
must have these same laws.
-/
structure LawSpec (S : Slate X ι) (β : Set.Ioc (0:ℝ) 1) : Prop where
  model (w : Word X ι) (x : QCol w.axis) :
    ∃ (M : Type 1) (_ : RankLat M) (i : w.obj.Cut → M) (H : Degree M),
      Embed 1 i ∧ H.Closed ∧
      Matches i ((S.col w).base.probe x) H ∧
      Bridge i (S.col w).base.reg ((S.col w).base.probe x) H β (S.c w x) ∧
      ∀ A B, (S.col w).base.reg A → (S.col w).base.reg B → A ≤ B →
        S.bLaw w x A B = H.lawBetween (i A) (i B)
  perm (w v : Word X ι) (p : w.idx ≃ v.idx) (x : QCol v.axis)
    {A B} (hA : (S.col w).base.reg A) (hB : (S.col w).base.reg B) (h : A ≤ B) :
    S.bLaw w (x.submatrix (w.permAxis v p) id) A B =
      S.bLaw v x ((w.permObj v p).cut A) ((w.permObj v p).cut B)
  tensor (w v : Word X ι) (x : QCol w.axis) (y : QCol v.axis)
    {a b c d} (ha : (S.col w).base.reg a) (hb : (S.col w).base.reg b) (hab : a ≤ b)
    (hc : (S.col v).base.reg c) (hd : (S.col v).base.reg d) (hcd : c ≤ d) :
    S.bLaw (w.add v) (Matrix.fromRows x y) (a ⊗ₛ d ⊔ b ⊗ₛ c) (b ⊗ₛ d) =
      S.bLaw w x a b * S.bLaw v y c d

namespace LawSpec

variable {S : Slate X ι} {β : Set.Ioc (0:ℝ) 1}
variable (hs : S.LawSpec β)
include hs

lemma perm_of_localize (w v : Word X ι) (p : w.idx ≃ v.idx)
    {x : QCol w.axis} {y : QCol v.axis}
    (hxy : ∀ i, w.localize x i = v.localize y (p i))
    {A B} (hA : (S.col w).base.reg A) (hB : (S.col w).base.reg B) (h : A ≤ B) :
    S.bLaw w x A B = S.bLaw v y ((w.permObj v p).cut A) ((w.permObj v p).cut B) := by
  have eq : x = y.submatrix (w.permAxis v p) id :=
    w.localize_ext fun i => (hxy i).trans (w.localize_perm v p y i).symm
  rw [eq]
  exact hs.perm w v p y hA hB h

variable [Word.Coherence]

lemma group_one (hc : S.Covariant) (w : Word X ι)
    (x : QCol w.axis) {A B} (hA : (S.col w).base.reg A)
    (hB : (S.col w).base.reg B) (h : A ≤ B) :
    (S.group w).bLaw (.one ..) x A B = S.bLaw w x A B := by
  rw [← hc.group_base] at hA hB
  have e := hs.perm_of_localize (w.bind (.one ..)) w (Equiv.punitProd _)
    (x := x) (y := x) (fun _ => rfl) hA hB h
  rw [w.bind_one_permObj, Stage.Obj.Iso.cut_refl] at e
  exact e

lemma group_add (hc : S.Covariant) (w : Word X ι) (u v : Word w.obj w.axis)
    (x : QCol (u.add v).axis)
    {A B} (hA : (S.col ((w.bind u).add (w.bind v))).base.reg A)
    (hB : (S.col ((w.bind u).add (w.bind v))).base.reg B) (h : A ≤ B) :
    (S.group w).bLaw (u.add v) x A B = S.bLaw ((w.bind u).add (w.bind v)) x A B := by
  rw [← hc.group_add] at hA hB
  have e := hs.perm_of_localize (w.bind (u.add v)) ((w.bind u).add (w.bind v))
    (Equiv.sumProdDistrib ..) (x := x) (y := x) (by rintro ⟨_ | _, _⟩ <;> rfl) hA hB h
  rw [w.bind_add_permObj, Stage.Obj.Iso.cut_refl] at e
  exact e

lemma group_perm (w : Word X ι) (u v : Word w.obj w.axis)
    (p : u.idx ≃ v.idx) (x : QCol v.axis)
    {A B} (hA : ((S.group w).col u).base.reg A) (hB : ((S.group w).col u).base.reg B)
    (h : A ≤ B) :
    (S.group w).bLaw u (x.submatrix (u.permAxis v p) id) A B =
      (S.group w).bLaw v x ((u.permObj v p).cut A) ((u.permObj v p).cut B) := by
  have he := hs.perm (w.bind u) (w.bind v) (p.prodCongr (.refl _)) x hA hB h
  have haxis : (w.bind u).permAxis (w.bind v) (p.prodCongr (.refl _)) =
      u.permAxis v p := Shape.bind_permAxis _ _ _ p
  rw [haxis, Word.bind_permObj] at he
  exact he

end LawSpec
end OAI.NumberTheory.BSD.C11.Slate
