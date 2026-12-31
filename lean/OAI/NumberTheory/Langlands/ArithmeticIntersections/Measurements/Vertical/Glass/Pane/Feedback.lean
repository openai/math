module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass.Pane
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Process
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass.Splice

/-!
Feedback price bound via a gate patch and causal row permutation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass

open OC Oscillator Literal Filter

variable {p : ℕ} [Fact p.Prime] {s : Scale} {N L : Type}

namespace Pane

private def twice (Z : Bundle s) : Iso Z.opp.opp Z where
  slot := .refl _
  grade _ := rfl
  time _ := rfl
  wire _ _ := .refl _
  row _ := .refl _
  reads _ _ _ := rfl
  score _ _ := by simp

variable (P : Pane) (f : Frame s) (M : Osc p L) (d : Penalty) (c : Caps) (G : Gate s p L)

private abbrev returnBand :=
  let Z := P.band f M d P.new
  Z.rescore (if P.low then Z.opp.scores else Z.scores)

private theorem route (h : P.bank ⊆ M.dom) :
    let H := P.plug f M d c G
    let Z := P.returnBand f M d
    ∃ (u : Iso ((f.lhs M d c ⊗ᵦ G.src) ⊗ᵦ Z.opp) (f.lhs M d (P.caps c) ⊗ᵦ H.src))
      (v : Iso ((f.rhs M d c ⊗ᵦ G.dst) ⊗ᵦ Z) (f.rhs M d (P.caps c) ⊗ᵦ H.dst)),
      Separated u v ∧
      ∀ i y x z,
        let y' := v.row i (y,z)
        let x' := u.row i (x,z)
        let Y := f.foot _ _ _ y.1
        let X := f.foot _ _ _ x.1
        let b := P.index f z
        f.foot _ _ _ y'.1 = P.newY Y b ∧
        f.foot _ _ _ x'.1 = P.newX X b ∧
        H.path i y'.2 x'.2 = ⟨y.2,x.2,P.oldIx Y X,b⟩ := by
  rcases P with ⟨_|_,S,n⟩
  · let P : Pane := ⟨false,S,n⟩
    let Z := P.band f M d P.new
    obtain ⟨v,hv,hv'⟩ := P.active f M d c h G.dst
    refine ⟨Iso.assoc (f.lhs M d c) G.src Z.opp, v, .inr (fun k ↦ ⟨rfl,hv k⟩), ?_⟩
    intro i y x z
    obtain ⟨a,g,r⟩ := hv' i y.1 y.2 z
    exact ⟨a,rfl,congrArg₂ (fun v e ↦ (⟨v,x.2,e,P.index f z⟩ : Path G i)) g r⟩
  · let P : Pane := ⟨true,S,n⟩
    let Z := P.band f M d P.new
    obtain ⟨u,hu,hu'⟩ := P.active f M d c h G.src
    refine ⟨((Iso.refl _).pair (twice Z)).trans u, Iso.assoc (f.rhs M d c) G.dst Z.opp,
      .inl (fun k ↦ ⟨hu k,rfl⟩), ?_⟩
    intro i y x z
    obtain ⟨a,g,r⟩ := hu' i x.1 x.2 z
    exact ⟨rfl,a,congrArg₂ (fun v e ↦ (⟨y.2,v,e,P.index f z⟩ : Path G i)) g r⟩

variable {P f M d c G}
section
variable {A X B Y C D E F Z : Bundle s}

private def openLeft (A U X : Bundle s) :
    Iso ((A ⊗ᵦ U) ⊗ᵦ X) (U ⊗ᵦ (A ⊗ᵦ X)) :=
  ((Iso.comm A U).pair (.refl X)).trans (.assoc ..)

/-- Carry rack ports unchanged through a separator. -/
private def carry (U : Bundle s) (u : Iso ((A ⊗ᵦ X) ⊗ᵦ Z) (C ⊗ᵦ D)) :
    Iso (((A ⊗ᵦ U) ⊗ᵦ X) ⊗ᵦ Z) ((C ⊗ᵦ U) ⊗ᵦ D) :=
  ((openLeft A U X).pair (.refl Z)).trans
    ((Iso.assoc ..).trans (((Iso.refl U).pair u).trans (openLeft ..).symm))

private lemma carry_slots (U : Bundle s) (u : Iso ((A ⊗ᵦ X) ⊗ᵦ Z) (C ⊗ᵦ D)) (j) :
    let before := u.slot.symm (.inr j)
    let after := (carry U u).slot.symm (.inr j)
    after.isLeft = before.isLeft ∧ after.isRight = before.isRight := by
  let after := (openLeft C U D).slot (.inr (u.slot.symm (.inr j)))
  change after.isLeft = _ ∧ after.isRight = _
  unfold after
  cases u.slot.symm (.inr j) <;> exact ⟨rfl,rfl⟩

private lemma carry_sep (U V : Bundle s)
    {u : Iso ((A ⊗ᵦ X) ⊗ᵦ Z.opp) (C ⊗ᵦ D)}
    {v : Iso ((B ⊗ᵦ Y) ⊗ᵦ Z) (E ⊗ᵦ F)} (h : Separated u v) :
    Separated (carry U u) (carry V v) := by
  unfold Separated
  simp only [(carry_slots _ _ _).1,(carry_slots _ _ _).2]
  exact h
end

theorem Bridge.feedback [Process] [Finite L] {D : ProbeData.{1}}
    {r : Reader s (QpBar p) N D} {T : Stamp s p N L} {E : Patch G}
    {e : Entries (QpBar p) L (f.src M d c T ⊗ᵦ G.src) (f.dst M d c T ⊗ᵦ G.dst)
      (T.tag ⊗ₜₛ G.tag)}
    (bridge : P.Bridge f M d c T E e)
    (law : r.Law (localBudget f p)) (hm : M.Valid) (ht : T.Legal M)
    (h : P.bank ⊆ M.dom)
    (legal : ((P.plug f M d c G).make E).Legal M) :
    Valid (localBudget f p) (f.src M d c T ⊗ᵦ G.src) (f.dst M d c T ⊗ᵦ G.dst)
      (T.tag ⊗ₜₛ G.tag) e ∧
    r.read (f.src M d c T ⊗ᵦ G.src) (f.dst M d c T ⊗ᵦ G.dst) (T.tag ⊗ₜₛ G.tag) e ≤
      f.dampGate r M d T ((P.plug f M d c G).make E) := by
  obtain ⟨u,v,sep,route⟩ := P.route f M d c G h
  refine (Process.feedback law d (P.caps c) hm ht legal
    _ _ (carry_sep T.rack.src T.rack.dst sep) e ?_).imp_right
    (le_trans · (le_iSup (fun c' ↦ f.capGate r M d c' T _) _))
  rintro l ⟨t,g⟩
  filter_upwards [bridge l t g] with i hi y x
  refine (hi y x).trans ?_
  unfold contract
  refine finsum_congr fun z ↦ ?_
  obtain ⟨a,b,j⟩ := route i (y.1.1,y.2) (x.1.1,x.2) z
  have ee := congr (congrArg₂
    (fun Y X path ↦ M.extract l Y X (T.tile l t i y.1.2 x.1.2 * E l g i path))
    a.symm b.symm) j.symm
  exact ee

end Pane
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass
