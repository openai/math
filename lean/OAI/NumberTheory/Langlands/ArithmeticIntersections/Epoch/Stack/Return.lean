module

public import OAI.NumberTheory.Langlands.AmpStack
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HullAPI
import OAI.NumberTheory.Langlands.ArithPortBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BackCut
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReturnFilter.ReturnPlace
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SmallHull
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TokenRange
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.TokenExt
import OAI.NumberTheory.Langlands.Port.Laws

/-!
# Reflecting a stack link

If the ground arithmetic is EC, a link on ≤𝔠 many cuts found
in an extension is already available over the ground arithmetic.
Here the extension is full trimmed. We shrink by a hull containing
exactly the data needed for the two ports; then EC gives a return
which can remember all the cuts tested simultaneously.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Epoch.Stack

open Arith Cardinal Filter
open scoped Ac

variable {R S : Arith} {m : Map R S} {θ Λ : Cardinal.{0}}
  {I : Type} {a b : Stack R I}

private theorem by_iso (e : IsoA b.bundle.inB a.bundle.inB)
    (h : ∀ i, (R.gen.map e.hom).push (b.x i) = a.x i) :
    a.Runs b := by
  refine ⟨Port.ofIso e.symm,fun i => ?_⟩
  have h' : (Port.ofIso e).cut (b.x i) = a.x i := by rw [Port.cut_ofIso]; exact h i
  rw [← h', ← Port.cut_trans, ← Port.ofIso_trans]
  simp

private theorem eventually_runs (F : ReturnFilter m θ) (a : Stack R I) (h : #I < θ) :
    ∀ᶠ r in F.l, a.Runs ((a.map m).map r.toMap) := by
  have h₁ : ∀ᶠ r in F.l, ∀ i, r.backCut a.bundle (m.g.sub (a.x i)) = a.x i :=
    (eventually_cardinal_forall h).mpr fun i => F.backCut_sub _ _
  filter_upwards [h₁, F.isoC a.bundle.obj, F.bundle_square a.bundle] with r hr iso sq
  apply by_iso (isoObj iso.iso)
  intro i
  have hh := hr i
  unfold Return.backCut at hh
  rw [← sq] at hh
  exact hh

theorem via_return (F : ReturnFilter m θ) (h : #I < θ)
    (link : (a.map m).Link (b.map m)) : a.Link b := by
  obtain ⟨r,ha,hb⟩ := ((eventually_runs F a h).and (eventually_runs F b h)).exists
  exact (link.image r.strong).runs ha hb

private def caught (h : S.SmallHull Λ) {A B : S.Bundle} (p : BPort A B) : Prop :=
  ∃ (D : S.Bundle) (e : IsoA (A.inB ⊗ₒ D.inB) B.inB), p = .mk _ e ∧
    D ∈ Set.range h.m.bundle ∧
    Token.mul .c (S.obj.iso e) ∈ Set.range h.m.token

private theorem eventually_caught (Λ : Cardinal.{0}) {A B : S.Bundle} (p : BPort A B) :
    ∀ᶠ h in S.hullFilter Λ, caught h p := by
  obtain ⟨D,e,rfl⟩ := p.exists_mk
  filter_upwards [SmallHull.eventually_bundle Λ D,
    SmallHull.eventually_token Λ (.mul .c (S.obj.iso e))]
  exact fun _ hd he => ⟨D,e,rfl,hd,he⟩

private theorem caught_lift (h : S.SmallHull Λ) {A B : h.S.Bundle}
    {p : BPort (h.m.bundle A) (h.m.bundle B)} (hp : caught h p) :
    ∃ u : BPort A B, u.map h.m.bundleT = p := by
  obtain ⟨_,e,rfl,⟨D,rfl⟩,he⟩ := hp
  obtain ⟨f,hf⟩ := (h.m.mul_mem_range_iff h.inj .c (X := A.obj) (Y := D.obj) (Z := B.obj)
    (S.obj.iso e)).mp he
  refine ⟨Port.mk D.inB (isoObj f), ?_⟩
  rw [Port.map_mk]
  have f' := congrArg IsoA.hom hf
  exact congrArg (Port.mk _) (IsoA.ext f')

private theorem hull_lift (Λ : Cardinal.{0}) {x y : Stack S I} (link : x.Link y) :
    ∀ᶠ h in S.hullFilter Λ, ∀ a b : Stack h.S I,
      a.map h.m = x → b.map h.m = y → a.Link b := by
  obtain ⟨C,p,q,n,r,H⟩ := link
  filter_upwards [SmallHull.eventually_bundle Λ C, eventually_caught Λ p,
    eventually_caught Λ q] with h hc hp hq a b ha hb
  subst x y
  obtain ⟨C,rfl⟩ := hc
  exact lift_link h.strong (caught_lift h hp) (caught_lift h hq) n r H

theorem reflect_full [HullAPI] [Full S] [Trimmed S]
    (ec : R.EC Λ) (h : #I ≤ 𝔠) (hm : m.Strong)
    (link : (a.map m).Link (b.map m)) : a.Link b := by
  let := SmallHull.neBot S ec.large
  obtain ⟨H,lift,g,strong,fac⟩ := ((hull_lift Λ link).and
    (SmallHull.eventually_lift_tokens ec.size m hm)).exists
  have fac' : g.seq H.m = m := Map.token_ext fun t => (g.token_seq H.m t).trans (fac t)
  obtain ⟨F⟩ := ec.returns g strong H.trimmed H.size
  apply via_return F (h.trans_lt ec.large.cof_gt)
  apply lift
  · rw [← map_seq, fac']
  · rw [← map_seq, fac']

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Epoch.Stack
