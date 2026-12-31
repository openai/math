module
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Assessment
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Loop
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.BranchJoint
public import OAI.NumberTheory.Langlands.Price.SeqDefs
import OAI.NumberTheory.Langlands.Price.SRC
import OAI.NumberTheory.Langlands.Price.Complete
import OAI.NumberTheory.Langlands.DG.SeqPost
import OAI.NumberTheory.Langlands.DG.Exact

/-!
# Static assessment through presentations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rees

open DG Peak _root_.CategoryTheory Filter Topology

variable {ι σ : Type} {S : Test ι} {L : Lab σ} {b : Branch S L} {M N : Metal}

variable {C : DGCat.{0}}

def Ahead (b : Branch S L) {M N : Metal} (X : (S.Rep M.C).Obj) (Y : (S.Rep N.C).Obj) : Prop :=
  ∀ a : b.Plan, b.Fits a → ∀ f g,
    Dominated (a M f) ((b.showRep M f).obj X) (a N g) ((b.showRep N g).obj Y)

def assay (a : b.Plan) (f : S.Feasible M.C) : Assay S.T.bar M.C where
  D := (b.face M f).C
  read := (b.showRep M f).rep
  price := a M f

namespace Ahead

lemma iso {X X' : (S.Rep M.C).Obj} {Y Y' : (S.Rep N.C).Obj} (h : Ahead b X Y)
    (i : X ≅ X') (j : Y ≅ Y') : Ahead b X' Y' :=
  fun a ha f g => (Dominated.iso ((b.showRep M f).h.mapIso i.symm)).trans
    ((h a ha f g).trans (Dominated.iso ((b.showRep N g).h.mapIso j)))


lemma through [BUP.Law] {T : Type} {U : UFrame T} [U.CI] {K : BUP U (fun _ => N.C)}
    {k : K.MatchesNow (fun _ => N.price)} {W : Enh M.C N.C}
    (m : M.price.Complete) (n : N.price.Complete) (mid : S.Feasible N.C)
    (v : M.price.Display N.price W.h)
    {X : (S.Rep M.C).Obj} {Y : (S.Rep K.cat).Obj}
    (h : ∀ (A : Assay S.T.bar M.C) (B : Assay S.T.bar K.cat), (Loop.rally k W).Agree A B →
      Dominated A.price (A.read.ob X) B.price (B.read.ob Y)) :
    Ahead b (N := Loop.apex k) X Y := by
  intro a fits f g
  exact h (assay a f) (assay a g) ⟨assay a mid,
    fun p x => (fits.display M N m n W v f mid x p).symm,
    fun p y => fits.ul (U := U) (fun _ => N) (fun _ => n) K k (fun _ => mid) g y p⟩


variable [Stable C] {X : Diag seq C}

lemma strong {D E : DGCat.{0}} [Stable D] [Stable E]
    {P : Price D.triCat} {Q : Price E.triCat} {F : Enh C D} {G : Enh C E}
    (h : ∀ x, Dominated P (F.ob x) Q (G.ob x)) (s : Q.StrongSeq (G.comp X)) :
    P.StrongSeq (F.comp X) where
  cauchy p ε hp := by
    filter_upwards [s.cauchy p ε hp] with i hi j hij
    refine lt_of_le_of_lt ?_ (hi hij)
    rw [F.comp_go, G.comp_go]
    obtain ⟨_, _, t⟩ := C.triCat.cone (X.go hij)
    rw [P.rcost_eq _ (F.exact t), Q.rcost_eq _ (G.exact t)]
    exact (h _).rank _
  compact := by
    obtain ⟨a,b',z⟩ := s.compact
    refine ⟨a,b',fun p hp => ?_⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (z p hp)
      (fun i => P.r_nonneg _ _) (fun i => (h _).rank _)

lemma _root_.OAI.NumberTheory.Langlands.Price.SRC.also {P Q : Price C.triCat} {Y : Diag seq C} {u : X ⟶ Y}
    (hu : P.SRC u) (h : ∃ c, P.Close Q c) : Q.SRC u :=
  ⟨hu.1, hu.2.map (F := 𝟭 _) (fun _ _ _ _ _ t => t) h.choose_spec.mapBounded⟩


variable {F : Enh C (S.Rep M.C)} {G : Enh C (S.Rep N.C)}
  {f : S.Feasible M.C} {g : S.Feasible N.C} {H : σ → ℚ}

lemma apex (pb : b.Plumb H)
    (h : ∀ x, Ahead b (F.ob x) (G.ob x))
    (m : M.price.Complete) (n : N.price.Complete)
    {Z : Diag seq (b.face N g).C} {v : (b.showRep N g).rep.comp (G.comp X) ⟶ Z}
    (s : (b.primary H N g Complex.I).SRC v) :
    ∃ Y, ∃ u : (b.showRep M f).rep.comp (F.comp X) ⟶ Y, (b.primary H M f Complex.I).SRC u ∧
      (∀ z, 0 < z.im → Dominated (b.primary H M f z) (Y.ob 0) (b.primary H N g z) (Z.ob 0)) := by
  have hi : 0 < Complex.I.im := by simp
  have str := s.strong
  rw [← DGCat.Obj.comp_assoc] at str
  have source : (b.primary H M f Complex.I).StrongSeq ((b.showRep M f).rep.comp (F.comp X)) := by
    rw [← DGCat.Obj.comp_assoc]
    refine strong ?_ str
    exact fun x => h x _ (pb.primary_fits _ hi) f g
  obtain ⟨Y,u,sy⟩ := source.exists_src (pb.complete M m f _ hi).direct
  refine ⟨Y,u,sy,?_⟩
  have dom (a : b.Plan) (t : b.Fits a)
      (c : ∃ r, (b.primary H M f Complex.I).Close (a M f) r)
      (d : ∃ r, (b.primary H N g Complex.I).Close (a N g) r) :
      Dominated (a M f) (Y.ob 0) (a N g) (Z.ob 0) :=
    Dominated.limit (A := fun _ => _) (B := fun _ => _)
      (R := fun _ => a M f) (S := fun _ => a N g)
      (fun p => (sy.also c).r p 0) (fun p => (s.also d).r p 0)
      (.of_forall fun i => h (X.ob i) a t f g)

  have pri (z : ℂ) (hz : 0 < z.im) := dom _ (pb.primary_fits _ hz)
    (pb.access M m f _ hz) (pb.access N n g _ hz)
  exact pri

end Ahead
end OAI.NumberTheory.Langlands.LatticeModifications.Rees
