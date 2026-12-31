module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.BAPI
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Residue.ResidueEval
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.WingImage
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.Noetherian
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.CohomSplit
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Contraction
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.ClosedPoint
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Focus
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.GAlg.Span

/-!
# Geometric-fiber diagonal class gives `Wide`
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

set_option autoImplicit false

open CategoryTheory NumberTheory.Langlands.AG Space Sh

abbrev residueDouble {C X : Spc} (f : C ⟶ X) (ℓ : ℕ) :
    (residue etale C ℓ).DoublePair f (residue etale (pb f f) ℓ) :=
  residueMul etale (pb f f) ℓ

namespace Residue

abbrev head (ℓ : ℕ) := alg etale ℓ

variable {X Y Z : Spc}

abbrev feet (ℓ : ℕ) (f : Y ⟶ X) := pull etale ℓ f

lemma feet_comp (ℓ : ℕ) (g : Z ⟶ Y) (f : Y ⟶ X) (i x) :
    feet ℓ g i (feet ℓ f i x) = feet ℓ (g ≫ f) i x := by unfold feet; rw [pull_comp]; rfl

variable {C : Spc} {ℓ : ℕ} {K : Type} [Field K] {f : C ⟶ spec K}

/-- Diagonal class supported on diagonal, nonzero on each vertical slice. -/
structure Beat (z : head ℓ (pb f f) 2) : Prop where
  off {U : Spc} (j : U ⟶ pb f f) (hj : OpenImm j)
    (d : Disjoint (Set.range (ptMap (diagonal f))) (Set.range (ptMap j))) :
    feet ℓ j 2 z = 0
  nonzero {s : spec K ⟶ C} (e : s ≫ f = 𝟙 _)
    {i : C ⟶ pb f f} (l : i ≫ pb.fst f f = f ≫ s) (r : i ≫ pb.snd f f = 𝟙 _) :
    feet ℓ i 2 z ≠ 0

namespace Beat

variable {z : head ℓ (pb f f) 2} (hz : Beat z) (hf : Proper f)

include hz hf in
private lemma central [IntegralBC] {a} (v : head ℓ C a) :
    (head ℓ (pb f f)).cup rfl (feet ℓ (pb.fst f f) a v) z =
      (head ℓ (pb f f)).cup (Nat.add_comm _ _) z (feet ℓ (pb.snd f f) a v) := by
  have := hf.finiteType.noetherian
  have := (hf.base (pb.isPullback f f)).finiteType.noetherian
  rw [(head ℓ _).cup_comm (Nat.add_comm 2 a),pow_mul]
  norm_num
  rw [← sub_eq_zero, ← LinearMap.sub_apply, ← map_sub]
  have ci := hf.separated.diagonal
  let U := (pb f f).onSet (Set.range (ptMap (diagonal f)))ᶜ
  have hj : OpenImm U.ι := openImm_onSet ci.pt.isClosed_range.isOpen_compl
  refine (residueMul etale (pb f f) ℓ).cup_zero ci hj ?_ _ ?_ (hz.off _ hj ?_)
  · rw [range_ptMap_onSet]
    exact fun _ => em _
  · change feet ℓ (diagonal f) a _ = 0
    rw [map_sub,feet_comp,feet_comp,sub_eq_zero]
    rfl
  · rw [range_ptMap_onSet]
    exact disjoint_compl_right

variable [Fact ℓ.Prime] [IsAlgClosed K] [Concrete]

include hz in
private lemma slice {s : spec K ⟶ C} (e : s ≫ f = 𝟙 _) (q : etale.Pt (spec K)) :
    ∃ S : GAlg.Slice (feet ℓ (pb.fst f f)) (feet ℓ (pb.snd f f)) z, S.ev = eval (q.map s) := by
  let i := pb.lift (f ≫ s) (𝟙 C) (f := f) (g := f) (by rw [Category.assoc,e];rfl)
  have l : i ≫ pb.fst f f = f ≫ s := rfl
  have r : i ≫ pb.snd f f = 𝟙 _ := rfl
  refine ⟨⟨_, eval_mul _, eval_one _, feet ℓ i, ?_, ?_, ?_, hz.nonzero e l r⟩, rfl⟩
  · rintro (_|a) h v
    · exact (h rfl).elim
    let p : etale.Pt (spec K) := ⟨GeoFld.of K,𝟙 _⟩
    have : Subsingleton (head ℓ (spec K) (a+1)) :=
      (residue etale (spec K) ℓ).split_vanish p (fun N => ⟨N.t,rfl,N.w⟩) a
    rw [feet_comp,l,← feet_comp,show feet ℓ s _ v = 0 from this.allEq ..,map_zero]
  · intro x
    rw [feet_comp,l,← feet_comp]
    unfold feet
    have : Subsingleton (spec K).Pt := (ptSpec _).injective.subsingleton
    rw [eval_smul q (pull _ ℓ s 0 x), eval_pull,map_smul,GAlg.Hom.map_one]
  · intro a x
    rw [feet_comp,r]
    unfold feet
    rw [pull_id]
    rfl

variable [NeZero (ℓ : K)] [IntegralBC] [ResidueKunneth]
include hz hf

lemma wide : ((residueDouble f ℓ).wings 2).Wide z := by
  have := hf.finiteType.noetherian
  have k := ResidueKunneth.pb ℓ hf hf
  constructor
  · intro P h
    exact k.induction (motive := (· ∈ P)) P.zero_mem (fun e => h e) (fun _ _ => P.add_mem) z
  · intro i M s v
    refine GAlg.span_of_diagonal k (hz.central hf) ?_
      (AddSubgroup.toZModSubmodule ℓ M) s v
    intro x hx
    let q : etale.Pt (spec K) := ⟨GeoFld.of K,𝟙 _⟩
    refine rational hf.finiteType.locallyFiniteType q x (fun s e => ?_)
    obtain ⟨S,h⟩ := hz.slice e q
    rw [← h]
    exact hx S

lemma top (hc : ConnectedSpace C.Pt) : Nat.card ((residue etale C ℓ).H 2) = ℓ := by
  obtain ⟨s,e⟩ := has_rational hf.finiteType.locallyFiniteType hc.toNonempty
  obtain ⟨S,_⟩ := hz.slice e ⟨GeoFld.of K,𝟙 _⟩
  have h := GAlg.IsDiagonal.mk connected (ResidueKunneth.pb ℓ hf hf)
    (fun v => (hz.central hf v).symm) S.pl S.pr S.ne
  exact (Nat.card_congr (Equiv.ofBijective _ h.orientation_bijective)).trans
    (by rw [Nat.card_eq_fintype_card,ZMod.card])

end Beat
end Residue
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
