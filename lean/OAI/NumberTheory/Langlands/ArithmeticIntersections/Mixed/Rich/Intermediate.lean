module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Splitting
public import OAI.NumberTheory.Langlands.TFun
public import OAI.NumberTheory.Langlands.TensorTransformations
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.SbFactor

/-!
# Even intermediate collections: a bridge for splitting
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Rich

open Arith
open scoped Ac

variable {R : Arith} [R.NeutralTensor]

/-- Intermediate collection closed under neutral predicates, linear systems
and projections, tensor. (Technically using just right tensor with spectator.)
No completion hypothesis. -/
abbrev Collection (R : Arith) [R.NeutralTensor] := R.nGenT.wireSys.Sub

/-- Realize splitting for this collection by using this Realm. -/
structure Midpoint (S : Collection R) where
  realm : R.Realm
  covers : ∀ X, realm.functor.Covered X
  G : TFun realm.K R.G
  scales : G.Scales 1
  compare : TI (realm.functor.seq G) R.nGenT
  cuts (V : R.N) (s : Sb (R.nGenT V)) :
    S.mem s ↔ ∃ t, (compare.app V).hom.push (G.sub t) = s

private theorem graph_lift {C D : Ac} [Abel C] [Abel D] (F : AF C D) (h : F.Exact)
    (hf : F.Faithful) {X Y : C} (f : Mor (F X) (F Y)) (s : Sb (bip X Y))
    (hs : (F.bipIso _ _).hom.push (F.sub s) = f.graph) :
    ∃ g, F.map g = f := by
  let e := F.bipIso X Y
  have m := (h.map_monic s.incl_monic).seq e.hom_monic
  have r : (F.map s.incl ≫ₐ e.hom).range = (bip.lift (aid _) f).range := by
    rw [Mor.range_seq, bip.range_graph]
    exact hs
  let p := m.iso (bip.monic_graph f) r
  have fac := m.iso_hom (bip.monic_graph f) r
  have a : F.map (s.incl ≫ₐ bip.fst) = p.hom := by
    rw [AF.map_seq, ← AF.bipIso_hom_fst, ← Mor.seq_assoc, ← fac,
      Mor.seq_assoc, bip.lift_fst, Mor.seq_aid]
  have b : F.map (s.incl ≫ₐ bip.snd) = F.map (s.incl ≫ₐ bip.fst) ≫ₐ f := by
    rw [a, AF.map_seq, ← AF.bipIso_hom_snd, ← Mor.seq_assoc, ← fac,
      Mor.seq_assoc, bip.lift_snd]
  have k : Mor.IsIso (s.incl ≫ₐ bip.fst) := hf.of_map_isIso (a.symm ▸ p.hom_isIso)
  refine ⟨k.iso.inv ≫ₐ s.incl ≫ₐ bip.snd, ?_⟩
  rw [AF.map_seq, b, ← Mor.seq_assoc, ← AF.map_seq]
  rw [show k.iso.inv ≫ₐ s.incl ≫ₐ bip.fst = _ from k.iso.inv_hom]
  rw [AF.map_aid, Mor.aid_seq]

namespace Midpoint

variable {S : Collection R} (m : Midpoint S)

theorem faithful : m.G.Faithful := m.scales.faithful_one

/-- Every allowed interval can be interpreted by taking a subquotient in the Realm.
Here its endpoints are realized; as usual take the subquotient via inclusions
and cokernel projection. -/
theorem endpoints (V : R.N) (s t : Sb (R.nGenT V)) (h : s ≤ t) (hs : S.mem s) (ht : S.mem t) :
    ∃ x y : Sb (m.realm.functor V), x ≤ y ∧
      (m.compare.app V).hom.push (m.G.sub x) = s ∧
      (m.compare.app V).hom.push (m.G.sub y) = t := by
  obtain ⟨x,rfl⟩ := (m.cuts V s).mp hs
  obtain ⟨y,rfl⟩ := (m.cuts V t).mp ht
  refine ⟨x,y,m.faithful.sub_le_sub.mp ?_,rfl,rfl⟩
  exact (m.compare.app V).hom_monic.push_le_push.mp h

theorem interval (V : R.N) (s t : Sb (R.nGenT V)) (h : s ≤ t)
    (hs : S.mem s) (ht : S.mem t) :
    ∃ (D X : m.realm.K) (i : Mor D (m.realm.functor V)) (q : Mor D X),
      i.Monic ∧ q.Epic ∧
      (m.G.map i ≫ₐ (m.compare.app V).hom).push (m.G.map q).ker = s ∧
      (m.G.map i ≫ₐ (m.compare.app V).hom).range = t := by
  obtain ⟨x,y,k,rfl,rfl⟩ := m.endpoints V s t h hs ht
  refine ⟨_,_,y.incl,(y.incl.pull x).proj,y.incl_monic,Sb.proj_epic _, ?_, ?_⟩
  · rw [Mor.seq_push, ← m.scales.exact.sub_ker, ← m.scales.exact.sub_push, Sb.ker_proj,
      Mor.push_pull, Sb.range_incl, inf_eq_left.mpr k]
  · rw [Mor.range_seq]; rfl

theorem short {X Y Z : m.realm.K} (f : Mor X Y) (g : Mor Y Z) :
    ShortExactA (m.G.map f) (m.G.map g) ↔ ShortExactA f g :=
  ⟨m.faithful.of_map_shortExact, fun h => m.scales.exact h⟩

/-- For any interval object, allowed generic cuts via preimage ↔ interval cuts. -/
theorem via {V : R.N} {D X : m.realm.K}
    {i : Mor D (m.realm.functor V)} {q : Mor D X}
    (hi : i.Monic) (hq : q.Epic) (s : Sb (m.G X)) :
    S.mem ((m.G.map i ≫ₐ (m.compare.app V).hom).push ((m.G.map q).pull s)) ↔
      ∃ t, m.G.sub t = s := by
  rw [m.cuts, Mor.seq_push]
  have e := m.scales.exact
  constructor
  · rintro ⟨t,h⟩
    exact ⟨q.push (i.pull t), by rw [e.sub_push, e.sub_pull,
      (m.compare.app V).hom_monic.push_injective h,
      (e.map_monic hi).pull_push, (e.map_epic hq).push_pull]⟩
  · rintro ⟨t,rfl⟩
    exact ⟨i.push (q.pull t), by rw [e.sub_push, e.sub_pull]⟩

/-- Arrow criterion via *any* presentation of direct sum in neutral V
(in particular via the direct sum of presentations).
Pulling through the direct-sum comparison to take preimage. -/
theorem arrow {X Y : m.realm.K} (f : Mor (m.G X) (m.G Y))
    {V : R.N} {D : m.realm.K} {i : Mor D (m.realm.functor V)} {q : Mor D (bip X Y)}
    (hi : i.Monic) (hq : q.Epic) :
    S.mem ((m.G.map i ≫ₐ (m.compare.app V).hom).push
      ((m.G.map q ≫ₐ (m.G.bipIso _ _).hom).pull f.graph)) ↔
      ∃ g, m.G.map g = f := by
  rw [Mor.seq_pull, m.via hi hq]
  let e := m.G.bipIso X Y
  constructor
  · rintro ⟨t,h⟩
    exact graph_lift _ m.scales.exact m.faithful f t
      (by rw [h, e.hom_epic.push_pull])
  · rintro ⟨g,rfl⟩
    exact ⟨g.graph, by rw [← AF.sub_graph, e.hom_monic.pull_push]⟩

end Midpoint

end Rich

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
