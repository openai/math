module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Bits.Inflate
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HullAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EC
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.QAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SmallHullPoint
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReturnLMS
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SlopesIn

/-!
# Returning sign stocks to an EC system
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Bits
open Filter MeasureTheory
open scoped _root_.Topology ENNReal

open Cardinal Arith

variable [LMS.CompletionTheory.{0}] {R : Arith} {Λ : Cardinal} {J : Type}

omit [LMS.CompletionTheory] in
private lemma cast {C : Ac.{0}} [Tensor C] [Rows C] {S : LMS C} {A B : Row C}
    {x : J → S A} (h : SignStock S x) (e : A = B) :
    SignStock S (fun j => e ▸ x j : J → S B) := by
  cases e
  exact h

private lemma descent [HullAPI] (hc : R.EC Λ) (v : R.Place)
    {S : Arith} [Full S] [Trimmed S] (m : Map R S) (hm : m.Strong)
    (hj : #J ≤ Λ) {w : S.Place} (e : m.place v = w) (h : Vault w.system J) :
    Vault v.system J := by
  obtain ⟨x,hx⟩ := h.cast m.bundleR.unitIso
  have := SmallHull.neBot S hc.large
  obtain ⟨u, ⟨g,hg,rfl⟩, hu⟩ := ((SmallHull.eventually_map hc.size m hm).and
    (SmallHull.eventually_forall hj fun j => SmallHull.eventually_local w (x j))).exists
  let v' := g.place v
  have e' : u.m.place v' = w := (g.seq_place ..).symm.trans e
  let B := g.bundleR.row 1
  have eB : (g.seq u.m).bundleR.row 1 = u.m.bundleR.row B := by
    apply Row.ext
    · exact g.seq_bundle u.m.toAddMap _
    · rfl
  choose y hy using fun j => hu j v' e' B eB

  have hy' : SignStock v'.system y := by
    apply (signStock_emb (u.m.loc e') y).mp
    simp_rw [hy]
    exact cast hx eB
  have p : Vault v'.system J := ⟨_, (signStock_act g.bundleR.unitIso.symm y).mpr hy'⟩
  obtain ⟨f⟩ := hc.returns g hg inferInstance u.size
  obtain ⟨r, k⟩ := (f.place_eq (show g.place v = v' from rfl) hc.large.cof_gt).exists
  exact (p.map (r.loc k)).of_pull

lemma vault_ec [HullAPI] [QExtendAPI] [LMS.HaveAggregation.{0,0}]
    (hc : R.EC Λ) (hr : R.Abounds) (v : R.Place) (hj : #J ≤ Λ) :
    Vault v.system J := by
  have := hc.full
  have := hc.trimmed
  obtain ⟨T,⟨e⟩,h⟩ := inflate (v.system.pull R.bs.inclR) J
  obtain ⟨S, _, _, m, hm, f, _⟩ := QExtendAPI.extend hr e
  exact descent hc v m hm hj rfl (h.map f).of_pull

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Bits
