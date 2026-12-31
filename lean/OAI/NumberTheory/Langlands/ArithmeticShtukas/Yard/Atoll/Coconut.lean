module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Atoll

/-!
# Posting via the nested unlimited assembly
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard

open scoped Ac ENNReal Topology
open Depths LatticeModifications Filter

variable [Serre.Available.{0}]

namespace Atoll

variable {I : Type} (s : Atoll I)

abbrev jar := s.c.V.jar s.base

abbrev nut := s.c.V.huge (fun _ => (len s.A.C).en)

abbrev pulp (i) :=
  (elen s.nut.cat).op.eScale (ENNReal.ofReal (s.scale i))

abbrev shell := s.U.huge s.pulp

omit [Serre.Available] in
lemma jar_pass : s.jar.Pass s.nut s.jar.eval :=
  s.jar.pass_reindex (.id _) s.nut (fun _ => rfl) fun _ _ => trivial

@[instance_reducible] def jam : AF s.jar.cat s.nut.cat :=
  s.jar.send _ _ s.jar_pass

lemma jam_exact : s.jam.Exact := s.jar.send_exact _ _ s.jar_pass

lemma jam_map (X Y) (f : ∀ j, Mor (X.rep j) (Y.rep j)) :
    s.jam.map (s.jar.map X Y f) = s.nut.map (s.jam X) (s.jam Y) f :=
  s.jar.send_eval_map id _ s.jar_pass X Y f

lemma jam_sub (X) (p : ∀ j, Sb (X.rep j)) :
    s.jam.sub (s.jar.sub X p) = s.nut.sub (s.jam X) p :=
  s.jar.send_eval_sub id _ s.jar_pass X p

lemma jam_elen (X) :
    elen _ (s.jam X) = ENNReal.ofReal (len _ X) :=
  (s.jar.elen_send _ _ s.jar_pass X).trans (s.jar.ofReal_len X).symm

variable [Brew]

abbrev wide {i} (X : s.yr i) : s.jar.cat := (Aperture.incl X).unop

abbrev reach (i) : AF (s.yr i) s.nut.cat.op :=
  Aperture.incl.seq s.jam.op

lemma reach_exact (i) : (s.reach i).Exact :=
  (Aperture.exact _ _).seq ((AF.exact_op _).mpr s.jam_exact)


lemma d_pass :
    s.d.plan.PassFamily s.shell id s.reach := by
  refine s.d.plan.pass_family _ _ _ tendsto_id (fun _ _ => trivial)
    (.of_forall s.reach_exact) (.of_forall fun i X => ?_)
  exact (congrArg (ENNReal.ofReal (s.scale i) * ·) (s.jam_elen (s.wide X))).trans
    (s.weight_eq i _)

@[instance_reducible] def coconut := s.d.plan.sendFamily _ _ _ s.d_pass

lemma coconut_exact : s.coconut.Exact := s.d.plan.send_exact _ _ s.d_pass

lemma coconut_faithful : s.coconut.Faithful := s.d.plan.send_faithful _ _ s.d_pass

lemma coconut_elen (X) : elen _ (s.coconut X) = elen _ X :=
  s.d.plan.elen_send _ _ s.d_pass X

lemma coconut_map (X Y) (f : ∀ i, Mor (X.rep i) (Y.rep i)) :
    s.coconut.map (s.d.plan.map X Y f) =
      s.shell.map (s.coconut X) (s.coconut Y) (fun i => (s.reach i).map (f i)) :=
  s.d.plan.sendFamily_map _ _ _ s.d_pass X Y f

lemma coconut_sub (X) (p : ∀ i, Sb (X.rep i)) :
    s.coconut.sub (s.d.plan.sub X p) =
      s.shell.sub (s.coconut X) (fun i => (s.reach i).sub (p i)) :=
  s.d.plan.sendFamily_sub _ _ _ s.d_pass X p

end Atoll

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
