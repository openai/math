module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Lisse
public import OAI.NumberTheory.Transcendence.Deep.Et.Gen
public import OAI.NumberTheory.Transcendence.Deep.Et.Site
public import Mathlib.AlgebraicGeometry.Noetherian
import OAI.NumberTheory.Transcendence.Deep.Lisse.CellEtLisse
import OAI.NumberTheory.Transcendence.Deep.Lisse.EtFieldPath
import OAI.NumberTheory.Transcendence.PeriodRelations.PoitouTate.FiniteGroups
import Mathlib.Algebra.FiveLemma

/-!
# Generizations and finite local systems

Some applications of the generization criterion on a locally noetherian scheme.
-/

public section
noncomputable section
open _root_.AlgebraicGeometry Function

namespace OAI.NumberTheory.Transcendence.AbSh

lemma Lisse.gen {S : Site} {A : AbSh S} (h : A.Lisse) {x y : S.pt}
    (g : S.Gen x y) : Bijective (g.act A.sheets) :=
  g.bijective_of_local h.isLocal

variable {X : Scheme.{0}} [IsLocallyNoetherian X]
  {A : AbSh (EtSite X)} {B : AbSh (EtSite X)} {C : AbSh (EtSite X)}
  {f : A.Hom B} {g : B.Hom C}

lemma Lisse.of_gen
    (h : ∀ ⦃x y⦄ (g : (EtSite X).Gen x y), Bijective (g.act A.sheets))
    (fin : ∀ x, Finite (A.stalk x)) :
    A.Lisse := by
  apply EtSite.lisse_of_gen h
  rintro _ _ ⟨x,hx⟩
  obtain ⟨x,rfl⟩ := OverPoint.center_surjective x
  exact ⟨x,hx,fin x⟩


lemma ShortExact.lisse (s : ShortExact f g) (ha : A.Lisse) (hc : C.Lisse) : B.Lisse := by
  apply Lisse.of_gen
  · have left z : Exact (0 : ℤ →+ _) (f.app z) := fun a => by
      rw [map_eq_zero_iff _ (s.inj z)]
      simp [eq_comm, Set.mem_range]
    have right z : Exact (g.app z) (0 : _ →+ ℤ) := fun a =>
      iff_of_true rfl (s.surj z a)
    intro x y G
    exact AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
      0 (f.app x) (g.app x) 0 0 (f.app y) (g.app y) 0
      (.id ℤ) (G.actAdd A.sheets) (G.actAdd B.sheets) (G.actAdd C.sheets) (.id ℤ)
      (by simp) (by ext; exact (G.act_map f.map _).symm)
      (by ext; exact (G.act_map g.map _).symm) (by simp)
      (left x) (s.exact x) (right x)
      (left y) (s.exact y) (right y)
      surjective_id (ha.gen G) (hc.gen G) injective_id
  · intro x
    have := ha.finite x
    have := hc.finite x
    exact OAI.NumberTheory.Transcendence.PeriodRelations.PoitouTate.fin_exact (s.exact x)


lemma lisse_left (hi : ∀ x, Injective (f.app x)) (h : ∀ x, Exact (f.app x) (g.app x))
    (hb : B.Lisse) (hc : C.Lisse) : A.Lisse := by
  apply Lisse.of_gen
  · intro x y G
    exact AddMonoidHom.bijective_of_bijective_of_injective_of_left_exact
      _ _ _ _ (G.actAdd A.sheets) (G.actAdd B.sheets) (G.actAdd C.sheets)
      (by ext; exact (G.act_map f.map _).symm) (by ext; exact (G.act_map g.map _).symm)
      (h x) (h y) (hb.gen G) (hc.gen G).1 (hi x) (hi y)
  · intro x
    have := hb.finite x
    exact Finite.of_injective _ (hi x)

lemma Lisse.kernel (hb : B.Lisse) (hc : C.Lisse) (g : B.Hom C) : g.kernel.Lisse :=
  lisse_left g.kernelι_injective g.kernelι_exact hb hc

end OAI.NumberTheory.Transcendence.AbSh
