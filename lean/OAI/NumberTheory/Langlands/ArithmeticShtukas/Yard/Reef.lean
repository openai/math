module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Atoll.Coconut
public import OAI.NumberTheory.Langlands.AF.Faithful.AFFullSub

/-!
# Burst-wide posting as the nested assembly
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard

open scoped Ac ENNReal Topology
open Depths LatticeModifications Filter

variable [Serre.Available.{0}]

section
variable {I : Type} {U : UFrame I} {D : I → Ac.{0}} [∀ i, Abel (D i)]
variable (ℓ : ∀ i, Length (D i) ℝ≥0∞)

/-! Mapping to the opposite assembly. -/

variable {A : Ac.{0}} [Abel A] (H : ∀ i, AF A (D i).op)

@[instance_reducible] def oppose : AF A (U.huge ℓ).cat.op :=
  ((U.huge ℓ).into (D := A.op) (fun i => (H i).op) (fun _ => trivial)).op

omit [Abel A] in
lemma oppose_map {X Y} (f : Mor X Y) :
    (oppose (U := U) ℓ H).map f =
      ((U.huge ℓ).map _ _ (fun i => ((H i).map f).unop)).op := rfl

lemma oppose_exact (h : ∀ i, (H i).Exact) : (oppose (U := U) ℓ H).Exact := by
  intro X Y Z f g d
  rw [oppose_map, oppose_map]
  exact ShortExactA.op_iff.mpr ((U.huge ℓ).map_short _ _ _ (.of_forall fun i =>
    ShortExactA.unop_iff.mpr (h i d)))

lemma oppose_sub {X} (p : Sb X) :
    ((oppose (U := U) ℓ H).sub p).unop =
      (U.huge ℓ).sub _ (fun i => ((H i).sub p).unop) := by
  simp only [AF.sub, Sb.unop_range]
  exact ((U.huge ℓ).sub_ker _ ((oppose (U := U) ℓ H) p.obj).unop _).symm

end

namespace Atoll

variable {I : Type} (s : Atoll I)

abbrev raw (i : I) : AF s.post.plan.Seq s.nut.cat.op :=
  oppose _ (fun j => s.post.plan.eval ⟨i,j⟩)

lemma raw_exact (i) : (s.raw i).Exact :=
  oppose_exact _ _ (fun _ => s.post.plan.eval_exact _)

lemma raw_mass (X : s.post.plan.Seq) (i) :
    Tendsto (fun j => s.post.weight ⟨i,j⟩ (s.post.plan.eval ⟨i,j⟩ X))
      s.c.V.f (𝓝 (s.pulp i (s.raw i X))) :=
  ENNReal.Tendsto.const_mul (s.nut.tendsto_elen (s.raw i X).unop) (.inr ENNReal.ofReal_ne_top)

lemma reef_pass : s.post.plan.Pass s.shell s.raw where
  ok _ := trivial
  exact := .of_forall s.raw_exact
  mass X := by
    refine tendsto_nhds_unique ?_ (s.post.plan.tendsto_seqLength X)
    rw [tendsto_nhds]
    intro t ht hm
    exact ((s.shell.tendsto_mass (fun i => s.raw i X)).eventually
      (ht.eventually_mem hm)).mono fun i hi =>
        s.raw_mass X i (ht.mem_nhds hi)

@[instance_reducible] def reef := s.post.plan.send _ _ s.reef_pass

lemma reef_exact : s.reef.Exact := s.post.plan.send_exact _ _ s.reef_pass

lemma reef_faithful : s.reef.Faithful := s.post.plan.send_faithful _ _ s.reef_pass

lemma reef_elen (X) : elen _ (s.reef X) = elen _ X :=
  s.post.plan.elen_send _ _ s.reef_pass X

lemma reef_map (X Y : s.post.plan.cat) (f : ∀ k, Mor (X.rep k) (Y.rep k)) :
    s.reef.map (s.post.plan.map X Y f) =
      s.shell.map (s.reef X) (s.reef Y) (fun i =>
        (s.nut.map ((s.reef Y).rep i).unop ((s.reef X).rep i).unop
          (fun j => (f ⟨i,j⟩).unop)).op) :=
  s.post.plan.send_map _ _ s.reef_pass X Y f

lemma reef_sub (X : s.post.plan.cat) (p : ∀ k, Sb (X.rep k)) :
    s.reef.sub (s.post.plan.sub X p) =
      s.shell.sub (s.reef X) (fun i =>
        (s.nut.sub ((s.reef X).rep i).unop (fun j => (p ⟨i,j⟩).unop)).op) := by
  refine (s.post.plan.send_sub _ _ s.reef_pass X p).trans (s.shell.sub_congr _ fun i => ?_)
  refine (Sb.op_unop _).symm.trans (congrArg Sb.op ?_)
  exact (oppose_sub _ _ _).trans (s.nut.sub_congr _ fun j =>
    congrArg Sb.unop (s.post.plan.eval_rawSub X p ⟨i,j⟩))

lemma reef_full : s.reef.Full := by
  apply s.reef_faithful.full_of_sub_surjective
  intro X u
  obtain ⟨p,rfl⟩ := s.shell.sub_surjective _ u
  choose r hr using fun i => s.nut.sub_surjective _ (p i).unop
  refine ⟨s.post.plan.sub _ (fun k => (r k.1 k.2).op), (s.reef_sub X _).trans
    (s.shell.sub_congr _ fun i => ?_)⟩
  exact (congrArg Sb.op ((s.nut.sub_congr _ fun _ => Sb.unop_op _).trans (hr i))).trans
    (Sb.op_unop _)

end Atoll
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
