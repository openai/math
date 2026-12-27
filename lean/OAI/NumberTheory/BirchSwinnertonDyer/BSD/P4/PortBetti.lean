module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SumFrame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Beta
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Docks.Pass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.TightPole.Tight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.FrameModel

/-!
# The compact Betti port
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

universe v u₀
open CategoryTheory BSD.Bound Wide

variable {V : Type} [Nontrivial V] {v : V}
variable {C : Type u₀} [Category.{v} C] [Preadditive C]

open Depth Laurent Docks

section
variable [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]

namespace XTide
variable (X : XTide v C) (q : ℝ)

def bar : ((X.X q).band v).LA ≅ X.port.B.LA where
  hom := DSeq.diag (fun i => X.port.betaBand q i (↑(i+1)))
  inv := DSeq.diag (fun i => inv (X.port.betaBand q i (↑(i+1))))
  hom_inv_id := by simp
  inv_hom_id := by simp

lemma bar_hom_drop : (X.bar q).hom.Drop 0 := DSeq.diag_drop _
lemma bar_inv_drop : (X.bar q).inv.Drop 0 := DSeq.diag_drop _

end XTide

/-- Remove the unary sigma. -/
abbrev Wide.peel (X : Wide V C) (v : V) : X.LA {v} ≅ (X.band v).LA where
  hom := DSeq.σπ (X.areas {v}) ⟨v,by simp⟩
  inv := DSeq.σι (X.areas {v}) ⟨v,by simp⟩
  hom_inv_id := DSeq.σι_ext (by rintro ⟨i,hi⟩; simp only [Finset.mem_singleton] at hi; subst i; simp)
  inv_hom_id := DSeq.σι_σπ ..


/-- Compact Betti data. -/
def XTide.pass (X : XTide v C) (q : ℝ) : Pass ((X.X q).LA {v}) X.port.B.LA where
  β := (X.X q).peel v ≪≫ ⟨X.betaLA q, X.invBetaLA q, X.betaLA_inv q, X.inv_betaLA q⟩
  δ := (X.X q).peel v ≪≫ X.bar q
  bh := ((DSeq.σπ_drop ..).comp (X.betaLA_drop q)).mono (by simp)
  bi := ((X.invBetaLA_drop q).comp (DSeq.σι_drop ..)).mono (by simp)
  dh := ((DSeq.σπ_drop ..).comp (X.bar_hom_drop q)).mono (by simp)
  di := ((X.bar_inv_drop q).comp (DSeq.σι_drop ..)).mono (by simp)

/-- Canonical compact model. -/
abbrev XTide.home (X : XTide v C) (P : Pack C) (q : ℝ) (a : Pole V) :=
  (X.frame q).model P {v} a (by simp)

end


variable {I : Type} {u : I → ℝ} {h : V → ℝ} {X : I → XTide v C} {a : I → Pole V}

omit [Nontrivial V] in
lemma Wide.TightPole.fill (ha : TightPole u a) (v : V) {x} (mx : Poly u x) :
    TightPole u (fun i => Laurent.fill {v} (a i) (x i)) := by
  apply ha.piece (.single v mx)
  intro i w
  by_cases h : w = v
  · subst w; simp
  · simp [h]

namespace XTide


variable [RankCat C] {T : TameSys C} [T.Law]
variable (q : ℝ)

lemma Tight.home_H (hX : Tight u X) (P : Pack C) (ma : TightPole u a) :
    Poly u (fun i => ((X i).home P q (a i)).H) := by
  have m := ((hX.ceil q).max (hX.floor q).neg).add (ma.fill v (.const _ 0)).degree.abs
  refine ((Poly.const _ 1).max (m.add (.const _ 1))).of_le' fun i => ?_
  rw [abs_of_nonneg (Int.cast_nonneg ((X i).home P q (a i)).pos.le)]
  exact radius_upper ..

lemma Tame.home (t : Tame T h u X) (P : Pack C) [T.Packs P] (ma : TightPole u a) :
    Model.Tame T h u (fun i => (X i).home P q (a i)) :=
  (t.frame (.const _ q)).model P (.const ..) (ma.small h) _

lemma Tame.bar (t : Tame T h u X) :
    DSeq.Tame T u (fun i => ((X i).bar q).hom) ∧
    DSeq.Tame T u (fun i => ((X i).bar q).inv) := by
  have b := t.betaLA (.const _ q)
  let w : (Σ _ : I, ℤ) → ℝ := fun p => |u p.1| + ell p.2
  have pu : Poly w (u ∘ Sigma.fst) := (Poly.refl w).of_le' fun _ =>
    le_add_of_nonneg_right (ell_nonneg _)
  have m : Moderate w (fun p => p.2) := (Poly.refl w).of_le' fun _ =>
    by rw [abs_of_nonneg (ell_nonneg _)]; exact le_add_of_nonneg_left (abs_nonneg _)

  have n := m.int_add (.const _ (1:ℤ))
  constructor
  · exact .diag b.source b.target (((t _ pu).beta (.const _ q)).app m n m n _ _)
  · refine .diag b.target b.source ((t _ pu).inv (.const _ q) m n ?_)
    push_cast
    simp
    exact .const ..


variable [T.RankComplete]

lemma Tame.pass (t : Tame T h u X) :
    Pass.Cost T u (fun i => (X i).pass q) := by
  have b := t.betaLA_rwt (.const _ q)
  have j : ZeroLag T .G u (fun i => (X i).invBetaLA q) := t.invBetaLA_rwt (.const ..) (.const ..)
  have l := (t.frame (.const _ q)).obj.LA (.const _ _ {v})
  have p : ZeroLag T .L u (fun i => (((X i).X q).peel v).hom) :=
    .of_drop (.level l b.source (fun _ => DSeq.σπ_level _ _)) (.const _ 0) (fun _ => DSeq.σπ_drop ..)
  have i : ZeroLag T .L u (fun i => (((X i).X q).peel v).inv) :=
    .of_drop (.level b.source l (fun _ => DSeq.σι_level _ _)) (.const _ 0) (fun _ => DSeq.σι_drop ..)
  have d := ZeroLag.of_drop (t.bar q).1 (.const _ 0) (fun _ => bar_hom_drop ..)
  have e := ZeroLag.of_drop (t.bar q).2 (.const _ 0) (fun _ => bar_inv_drop ..)
  exact ⟨p.comp b, j.comp i.up, p.comp d, e.comp i⟩

lemma Tame.docked (t : Tame T h u X) (w : Tight u X) (P : Pack C) [T.Packs P] (ma : TightPole u a) :
    Pass.Docked T u (fun i => ((X i).home P q (a i)).toContent)
      (fun i => (X i).pass q) :=
  (t.pass q).docked (t.home q P ma) (w.home_H q P ma)


lemma Single.docked {Z : XTide v C} (t : Single T h Z) (P : Pack C) [T.Packs P] (a : Pole V) :
    Pass.Docked T 0 (fun _ : Unit => (Z.home P q a).toContent)
      (fun _ => Z.pass q) :=
  Tame.docked q t ⟨fun _ => .const .., fun _ => .const ..⟩ P (.const ..)

end XTide


namespace Docks.Pass.Docked
variable [RankCat C] {T : TameSys C} [T.Law] [T.RankComplete]
variable {Z : Wide V C} {c : Z.Coords} {s : Finset V} {p : Pole V} {L : Layout Z s p}
variable {M : Content c L} {B : DSeq C} {P : Pass (Z.LA s) B}
variable (t : Docked T 0 (fun _ : Unit => M) (fun _ => P))

abbrev frame :
    SumFrame (RCat.of L.Γ t.i.source : RCat T .H)
      (RCat.of L.Y t.s.source) (RCat.of B t.bh.target) where
  fst := t.ret.isRMap.toHom
  snd := t.proj.isRMap.toHom
  inl := t.incl.up.isRMap.toHom
  inr := t.sec.up.isRMap.toHom
  inl_fst := MatSystem.hom_ext (congrArg DSeq.Hom.mat (P.incl_ret M))
  inl_snd := MatSystem.hom_ext (congrArg DSeq.Hom.mat (P.incl_proj M))
  inr_fst := MatSystem.hom_ext (congrArg DSeq.Hom.mat (P.splitting M).s_r)
  inr_snd := MatSystem.hom_ext (congrArg DSeq.Hom.mat (P.sec_proj M))
  total := MatSystem.hom_ext (congrArg DSeq.Hom.mat (P.total M))

end Docks.Pass.Docked
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
