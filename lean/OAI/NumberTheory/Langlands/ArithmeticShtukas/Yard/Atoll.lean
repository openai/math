module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Hold
public import OAI.NumberTheory.Langlands.LatticeModifications.Bulk
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Policy
public import OAI.NumberTheory.Langlands.ULPlan.Family

/-!
# Posting on the atoll
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard

open scoped Ac ENNReal Topology
open Depths LatticeModifications Filter

structure Atoll (I : Type) where
  U : UFrame I
  c : Cabin
  A : Cloud
  [central : A.Central]
  w : I → {x : ℝ // 0 < x}
  factor : I → ℝ
  nonneg : ∀ i, 0 ≤ factor i

attribute [instance] Atoll.central

namespace Atoll

variable {I : Type} (s : Atoll I)

abbrev J := s.c.J
abbrev IJ := s.c.Rows I
abbrev V := s.c.burst s.U
abbrev base (_ : s.J) := s.A
abbrev hold (i : I) : Hold := ⟨s.J,s.c.V,s.A,s.w i⟩

def scale (i) := s.factor i / s.w i

lemma scale_nonneg (i) : 0 ≤ s.scale i :=
  div_nonneg (s.nonneg i) (s.w i).prop.le

lemma weight_eq (i) (x : ℝ) :
    ENNReal.ofReal (s.scale i) * ENNReal.ofReal x =
      ENNReal.ofReal (s.factor i) * ENNReal.ofReal (x / s.w i) := by
  rw [← ENNReal.ofReal_mul (s.scale_nonneg _), ← ENNReal.ofReal_mul (s.nonneg _)]
  congr 1
  unfold scale
  ring

variable [Serre.Available.{0}] [Brew]

abbrev B := s.c.V.brew s.base
abbrev N := s.B.N.op

abbrev yr (i : I) := Aperture s.B.op.C (s.w i)


abbrev ac (k : s.IJ) := Aperture s.A.op.C (s.w k.1)

abbrev d : Bulk s.U s.yr := ⟨s.factor,s.nonneg⟩

abbrev a : Bulk s.V s.ac :=
  ⟨fun k => s.factor k.1,fun _ => s.nonneg _⟩

abbrev post : Bulk s.V (fun _ => s.A.op.C) :=
  ⟨fun k => s.scale k.1,fun _ => s.scale_nonneg _⟩

omit [Brew]

omit [Serre.Available] in
lemma a_pass :
    s.a.plan.PassFamily s.post.plan id (fun _ => Aperture.incl) :=
  s.a.plan.pass_family _ _ _ tendsto_id (fun _ _ => trivial)
    (.of_forall fun _ => Aperture.exact _ _)
    (.of_forall fun k X => s.weight_eq k.1 (len s.A.op.C (Aperture.incl X)))

@[instance_reducible]
def G : AF s.a.plan.cat s.post.plan.cat :=
  s.a.plan.sendFamily _ _ _ s.a_pass

lemma G_exact : s.G.Exact := s.a.plan.send_exact _ _ s.a_pass

lemma G_faithful : s.G.Faithful := s.a.plan.send_faithful _ _ s.a_pass

lemma G_elen (X) : elen _ (s.G X) = elen _ X := s.a.plan.elen_send _ _ s.a_pass X

lemma G_map (X Y) (f : ∀ k, Mor (X.rep k) (Y.rep k)) :
    s.G.map (s.a.plan.map X Y f) = s.post.plan.map (s.G X) (s.G Y)
      (fun k => Aperture.incl.map (f k)) :=
  s.a.plan.sendFamily_map _ _ _ s.a_pass X Y f



lemma G_sub (X) (p : ∀ k, Sb (X.rep k)) :
    s.G.sub (s.a.plan.sub X p) =
      s.post.plan.sub (s.G X) (fun k => Aperture.incl.sub (p k)) :=
  s.a.plan.sendFamily_sub _ _ _ s.a_pass X p

end Atoll

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
