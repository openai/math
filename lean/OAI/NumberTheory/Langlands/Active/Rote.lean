module

public import OAI.NumberTheory.Langlands.Law.Port
public import OAI.NumberTheory.Langlands.ActionA.Internal
public import OAI.NumberTheory.Langlands.Zoom
public import OAI.NumberTheory.Langlands.ActionA.ModuleRestrict
import OAI.NumberTheory.Langlands.LawObservations
import OAI.NumberTheory.Langlands.Law.Pair
import OAI.NumberTheory.Langlands.ActionA.InternalBasic
import OAI.NumberTheory.Langlands.AcReassociation
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! # Admissibility on active wires -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Active

open Law
open scoped Ac

variable {A B C : Ac.{0}} [Tensor A] [Tensor B]
  {F : AF A C} (d : Active F) (r : TFun B A)

def trial {n : ℕ} {x y : A} (g : Fin n → Mor (F x) (F y)) (q : Fmt B (Fin n)) :=
  ∑ i, d.wr (g i) (r q.src) ≫ₐ F.map (y ◁ₐ r.map (q.arr i))

variable [Abel B] [Measured B] [Abel C] [Measured C]

def Rote : Prop :=
  ∀ ⦃x : A⦄ (n : ℕ) (g : Fin n → Mor (F x) (F x)),
    AdmissiblePort B (len C (F x)) (len C (F x)) (fun q => (len C).rk (d.trial r g q))

variable {d} {l} (z : d.Zoom l)

omit [Abel B] [Measured B] in
lemma trial_rk {n} {x y : A} (g : Fin n → Mor (F x) (F y)) (q : Fmt B (Fin n)) :
    (len C).rk (d.trial r g q) = (z.act.restrict r).law ⟨_,⟨_,_,g⟩,q⟩ := by
  change _ = (len C).rk (∑ i, z.act.map (g i) (r.map (q.arr i)))
  rw [← (len C).rk_epic_seq (z.zip.move _ _).hom_epic,
    ← (len C).rk_seq_monic (∑ i, _) (z.zip.move _ _).hom_monic]
  refine congrArg (len C).rk ?_
  unfold trial
  change Mor.preHom _ _ = Mor.postHom _ _
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change _ ≫ₐ _ ≫ₐ _ = _ ≫ₐ _
  have u := z.zip.natural (aid y) (r.map (q.arr i))
  change z.act.map _ _ ≫ₐ _ = _ ≫ₐ F.map (y ◁ₐ _) at u
  rw [← raₐ% z.wr,← u,← raₐ% z.act.map_seq,F.map_aid,Mor.seq_aid,Mor.aid_seq]

variable {r} [PortCriterion] [TensorMeasured B]

lemma rote (h : (z.act.restrict r).IsRealizable) : d.Rote r := by
  intro x n g
  have k := PortCriterion.admissible h ⟨_,_,g⟩
  simp only [ActionA.law_mass] at k
  simp only [trial_rk r z]
  exact k

lemma Rote.real (h : d.Rote r) (c : F.EssSurj) : (z.act.restrict r).IsRealizable := by
  refine (PortCriterion.of_endo _ _ (len C).respectsSplit ?_).realizable
  intro x n f
  obtain ⟨y,⟨i⟩⟩ := c x
  let p : Fmt C (Fin n) := ⟨_,_,fun k => i.hom ≫ₐ f k ≫ₐ i.inv⟩
  let e : p.Iso ⟨_,_,f⟩ :=
    ⟨i,i,fun _ => by simp [p]⟩
  rw [(len C).rk_aid,← (len C).iso i]
  convert h n p.arr using 1
  funext q
  rw [trial_rk r z]
  let S := (z.act.restrict r).toBiAF
  change (len C).rk (Fmt.pair S _ _) = (len C).rk (Fmt.pair S p _)
  rw [← (len C).rk_epic_seq (S.iso e.src (Fmt.Iso.refl q).src).hom_epic,← Fmt.pair_iso,
      (len C).rk_seq_monic _ (IsoA.hom_monic _)]

end OAI.NumberTheory.Langlands.Active
