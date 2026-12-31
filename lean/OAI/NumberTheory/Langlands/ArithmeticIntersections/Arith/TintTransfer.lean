module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.FormPair
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Tint.TintLoss
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodBridge.GoodSub
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Diagonal.Diagonal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithTensor

/-!
# Negative forms occluding old torsion
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open Filter
open scoped Ac Topology

variable {I : Type} {U : UFrame I} {S : Arith}

section

variable {R : Arith} {p : Passage U (fun _ => R) S} {m : Map R S}

-- diagonal on a coherent object

theorem Diagonal.exists_goodBridge (d : Diagonal p m) (g : GoodModel p) (X : R.C) :
    Nonempty (GoodBridge g (fun _ => X) (m.c X)) := by
  have pres : ∃ A B : R.Bundle, ∃ a : Mor A.obj B.obj, ∃ b : Mor B.obj X, ShortExactA a b := by
    obtain ⟨B,b,hB,hb⟩ := R.cover' X
    have : IsBundle B := ⟨hB⟩
    exact ⟨.of b.ker.obj, .of B,_,_, b.ker.incl_monic, b.exact_ker,hb⟩
  obtain ⟨A,B,a,b,h⟩ := pres
  let k := g.bridge (A := fun _ => X)
    ⟨_,_,(d.bridge A).ui,(d.bridge B).ui,.of_forall fun _ => ⟨_,_,h⟩⟩
  have h₁ := ((d.bridge A).good g).mor_short ((d.bridge B).good g) k
    (f := fun _ => a) (g := fun _ => b) (.of_forall fun _ => h)
  rw [Bridge.good_mor,d.mor] at h₁
  have h₂ := m.exactC h
  exact ⟨k.via (h₁.epic.iso h₂.epic (h₁.exact.range.symm.trans h₂.exact.range))⟩

end

private theorem eclipse {a : S.UnitForm} (X : S.C) (f : Mor a.rep.obj (tUnit S.C))
    (hf : a.rep.map S.unit f = aid _) :
    a.eclipse (⊤ : Sb X) = ((f ⊗ₐ aid X) ≫ₐ (tLUnit _).hom).range := by
  have h := (S.unit.shadow_reframe a.rep (.refl _) f hf).2
  rw [Form.reframe_refl, Form.form_rep] at h
  rw [Form.eclipse,h,Mor.range_seq,Mor.range_tensor]
  simp

namespace GoodBridge

variable {R : I → Arith} {p : Passage U R S} {g : GoodModel p}
  {a : ∀ i, (R i).UnitForm} {b : S.UnitForm}
  {A : ∀ i, (R i).C} {B : S.C} {q : GoodBridge g A B}

theorem Tor.eclipse_sub (h : q.Tor) (hab : p.unit.FormPair a b)
    (ha : ∀ i, a i ≤ 0) :
    q.sub (fun i => (a i).eclipse ⊤) = b.eclipse ⊤ := by
  obtain ⟨r,k⟩ := hab
  have h₁ (i) : (a i).rep.Integral (R i).unit (aid _) := by
    rw [← Bundle.integral_form, Form.form_rep]
    exact (Form.le_iff ..).mp (ha i)
  choose f hf using h₁
  have h₂ : b.rep.map S.unit ((r.good g).mor g.unit f) = aid _ := by
    rw [← Bridge.good_unit,Bridge.good_mor]
    have m := k.seq ((r.GenMor_mor p.unit f).congr (.of_forall hf))
    simp only [Mor.aid_seq] at m
    exact m.unique p.unit.GenMor_aid
  rw [eclipse B _ h₂, show (fun i => (a i).eclipse (⊤ : Sb (A i))) =
    (fun i => ((f i ⊗ₐ aid (A i)) ≫ₐ (tLUnit _).hom).range) from
      funext fun i => eclipse _ _ (hf i)]
  rw [(h.tensor_left (r.good g)).sub_range h, mor_seq _ (g.unit.tensor q),
    mor_tMap, mor_aid, mor_tLUnit]

theorem Tor.tint_loss (h : q.Tor) (hab : p.unit.FormPair a b) (ha : ∀ i, a i ≤ 0) :
    Tendsto (fun i => Tint.loss (a i) (A i)) U.f (𝓝 (Tint.loss b B)) := by
  rw [Tint.loss, ← h.eclipse_sub hab ha]
  exact q.deg.sub (q.tendsto_deg_sub (h.good _))

end GoodBridge

theorem Diagonal.eclipse_old [GoodModelAPI]
    {R : Arith} {p : Passage U (fun _ => R) S} {m : Map R S} (d : Diagonal p m)
    {a : I → R.UnitForm} {b : S.UnitForm} (hab : p.unit.FormPair a b)
    (ha : ∀ i, a i ≤ 0) (hf : ∀ i, ∀ᶠ j in U.f, Tint.Apart (a i) (a j))
    (X : R.C) [IsTorsion X] :
    b.eclipse (⊤ : Sb (m.c X)) = ⊤ := by
  obtain ⟨g⟩ := GoodModelAPI.model p
  obtain ⟨q⟩ := d.exists_goodBridge g X
  have h : q.Tor := .of_forall fun _ => inferInstance
  have := h.torsion
  exact (Tint.loss_zero_iff _ _).mp (tendsto_nhds_unique (h.tint_loss hab ha)
    (Tint.loss_tendsto X a _ (.of_forall hf)))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
