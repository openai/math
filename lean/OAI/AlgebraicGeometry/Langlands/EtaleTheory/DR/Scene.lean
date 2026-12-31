module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.DFlag
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Cx.Edge

/-! # De Rham excision on a square -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR

open CategoryTheory NumberTheory.Langlands.AG Cx

variable {K : Type} [Field K] {X Y B E : Over (spec K)}

structure Scene (Y : Over (spec K)) where
  X : Over (spec K)
  B : Over (spec K)
  E : Over (spec K)
  i : X ⟶ Y
  π : B ⟶ Y
  j : E ⟶ B
  p : E ⟶ X
  pb : IsPullback j.left p.left π.left i.left

def edge (I : Band) (i : X ⟶ Y) : Edge := ⟨(chain I Y).cx,(chain I X).cx,(pullChain I i).f⟩

lemma pull_f_comp (I) (π : B ⟶ Y) (j : E ⟶ B) (n x) :
    (pullChain I j).f.f n ((pullChain I π).f.f n x) = (pullChain I (j ≫ π)).f.f n x :=
  congrArg (fun h => Cx.Hom.f h n x)
    (Raw.pull_comp I (.id K) (.id K) π.left j.left (v:=B.hom) (w:=E.hom)
      (Over.w π) (Over.w j))

lemma pull_f_sq (I) {i : X ⟶ Y} {π : B ⟶ Y} {j : E ⟶ B} {p : E ⟶ X}
    (w : j ≫ π = p ≫ i) (n x) :
    (pullChain I j).f.f n ((pullChain I π).f.f n x) =
      (pullChain I p).f.f n ((pullChain I i).f.f n x) := by
  rw [pull_f_comp,pull_f_comp,w]

def edgeMap (I) {i : X ⟶ Y} {j : E ⟶ B} (π : B ⟶ Y) (p : E ⟶ X)
    (w : j ≫ π = p ≫ i) :
    (edge I i).Map (edge I j) :=
  ⟨(pullChain I π).f,(pullChain I p).f,pull_f_sq I w⟩

def edgeZip {I J : Band} (l : J ≤ I) (i : X ⟶ Y) :
    (edge I i).Map (edge J i) :=
  ⟨(lowerChain l Y).f,(lowerChain l X).f,fun _ => pull_downT l i⟩

lemma edge_ses {I J L} (c : Cut I J L) (i : X ⟶ Y) :
    SES (edgeZip c.left i).rel (edgeZip c.right i).rel :=
  Edge.ses (zip_ses Y.hom c) (zip_ses X.hom c)

lemma pull_f_gap_low (I) (i : X ⟶ Y) (n) (hn : n < I.lo) : (pullChain I i).f.Gap n :=
  ⟨fun x y _ => (H_zero (X:=Y) hn x).trans (H_zero hn y).symm,
   fun e z => ⟨0,(map_zero _).trans (H_zero (X:=X) (I:=I) (by omega) z).symm⟩⟩

namespace Scene

lemma w (S : Scene Y) : S.j ≫ S.π = S.p ≫ S.i := Over.OverMorphism.ext S.pb.w

def map (S : Scene Y) (I) := edgeMap I S.π S.p S.w

def Pass (S : Scene Y) (I) := (S.map I).Q

variable {S : Scene Y}

lemma zip_comm (S : Scene Y) {I J : Band} (l : J ≤ I) :
    Edge.Comm (edgeZip l S.i) (edgeZip l S.j) (S.map I) (S.map J) :=
  ⟨fun _ => pull_downT l S.π,fun _ => pull_downT l S.p⟩

lemma spot_tail (h : ∀ a, S.Pass (spot a)) (a) : S.Pass (tail a) := by
  unfold Pass Edge.Map.Q at *
  rw [Hom.qi_iff]
  intro n
  generalize hz : n+1-a = z
  induction z generalizing a with
  | zero =>
    exact Edge.Map.gap (pull_f_gap_low (tail a) S.π n (show n < a by omega))
      (fun i e => pull_f_gap_low (tail a) S.p i (show i < a by omega))
  | succ z ih =>
    have c : Cut (tail (a+1)) (tail a) (spot a) := cut_tail _ _ (by omega)
    exact (edge_ses c S.i).gap (edge_ses c S.j)
      (u:=(S.map _).rel) (w:=(S.map _).rel)
      (fun i x => ((S.zip_comm c.left).rel i x).symm)
      (fun i x => ((S.zip_comm c.right).rel i x).symm)
      (ih _ (by omega)) ((Hom.qi_iff _).mp (h a) _)

lemma iso_qi (I) (i : X ⟶ Y) (h : IsIso i.left) : (pullChain I i).f.QI := by
  have : IsIso ((Over.forget _).map i) := h
  have : IsIso i := isIso_of_reflects_iso i (Over.forget _)
  intro n
  change Function.Bijective (pull I i n)
  exact Function.bijective_iff_has_inverse.mpr ⟨pull I (inv i) n,
    fun x => by rw [← pull_comp,IsIso.inv_hom_id,pull_id],
    fun x => by rw [← pull_comp,IsIso.hom_inv_id,pull_id]⟩

lemma pass_iso (I) (h : IsIso S.π.left) : S.Pass I :=
  Edge.Map.qi (iso_qi I S.π h) (iso_qi I S.p (S.pb.isIso_snd_of_isIso h))

end Scene
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR
