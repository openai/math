module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.BoundStep
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.BoundExists
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBasic
import OAI.NumberTheory.Transcendence.Geo.Proj.AmpleQC

/-!
# Effective generation and evaluation kernel
-/

public section

open _root_.AlgebraicGeometry CategoryTheory Function Filter

namespace OAI.NumberTheory.Transcendence
open ModSh

variable {X : Scheme.{0}} {M : X.Mod} {L : X.Line}

lemma ModSh.FP.exists_free_sections {A : Type} [CommRing A] [IsNoetherianRing A]
    (h : M.FP) (f : X ⟶ Sp A) [IsProper f] :
    ∃ (n : ℕ) (u : (X.𝒪.free (Fin n)).Hom M), Surjective u.sections := by
  let := Module.compHom M.Sections f.spSections
  let := f.spSections.toAlgebra
  have := h.finite_sections f
  obtain ⟨n,s,hs⟩ := Module.Finite.exists_fin (R := A) (M := M.Sections)
  refine ⟨n,fromFree s, fun x => ?_⟩
  have : IsScalarTower A X.𝒪.Sections M.Sections :=
    .of_algebraMap_smul fun _ _ => rfl
  have le : ⊤ ≤ (fromFree s).sections.range.restrictScalars A := by
    rw [← hs, Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    refine ⟨Sheets.mkGlobal _ _ (Sheets.global_of_regAt fun y =>
      RingSh.free_regAt_single (X.𝒪.regAt_one y) i), ?_⟩
    ext y t
    change Finsupp.linearCombination _ (fun i => s i y ()) (Finsupp.single i 1) = s i y ()
    rw [Finsupp.linearCombination_single, one_smul]
  exact le Submodule.mem_top

lemma ModSh.ShortExact.equiv_mid {N N' P : X.Mod} {u : M.Hom N} {v : N.Hom P}
    (s : ShortExact u v) (e : N.Equiv N') :
    ShortExact (e.toHom.comp u) (v.comp e.symm.toHom) where
  inj x := (e x).injective.comp (s.inj x)
  exact x := ((e x).conj_exact_iff_exact _ _).mpr (s.exact x)
  surj x := (s.surj x).comp (e x).symm.surjective

namespace LineBundle.Polarized

lemma regular_eval (pol : L.Polarized) :
    ∃ C : ℤ, 0 ≤ C ∧ ∀ {M : X.Mod}, M.FP → M.Regular L (-C) →
      ∀ (ι : Type) [Finite ι] (u : (X.𝒪.free ι).Hom M), Surjective u.sections →
        (∀ x, Surjective (u x)) ∧ u.ker.mod.Regular L C := by
  have := pol.noetherian
  obtain ⟨a,ha,pa⟩ := pol.regular_propagate
  obtain ⟨b,hb,rb⟩ := X.𝒪.vbOfRank_self.fp.exists_regular pol
  refine ⟨max a b, by omega, ?_⟩
  intro M h r ι _ u hu
  have p := pa h.qc (r.mono (by omega)) u hu
  have sur : ∀ x, Surjective (u x) := by
    obtain ⟨n,g,hn⟩ := ((pol.ample.eventually_generated h.qc h.ft).and
      (eventually_ge_atTop a.toNat)).exists
    rw [← zpow_natCast] at g
    exact g.surjective_of_sections _ (p n (by omega))
  exact ⟨sur, (u.shortExact_ker sur).regular_left
    ((rb.free ι).mono (by omega)) (r.mono (by omega)) (fun n hn => p n (by omega))⟩

lemma regular_generated (pol : L.Polarized) :
    ∃ C : ℤ, 0 ≤ C ∧ ∀ {M : X.Mod} {b : ℤ}, M.FP → M.Regular L b →
      ∀ a ≥ b+C, (M.twist (L^a)).Generated := by
  obtain ⟨_,_,_,f,_⟩ := pol.proper
  obtain ⟨C,hC,eval⟩ := pol.regular_eval
  refine ⟨C,hC, ?_⟩
  intro M b h r a ha
  obtain ⟨n,u,hu⟩ := (h.twist (L^a)).exists_free_sections f
  have g : (X.𝒪.free (Fin n)).Generated :=
    (X.𝒪.freeOn_free _ _).genOn.generatedOn
  exact g.of_surjective u (eval (h.twist _) ((r.twist a).mono (by omega)) _ u hu).1

lemma regular_resolution_step (pol : L.Polarized) :
    ∃ C : ℤ, 0 ≤ C ∧ ∀ {M : X.Mod} {b : ℤ}, M.FP → M.Regular L b →
      ∀ a ≥ b+C, ∃ (n : ℕ) (K : X.Mod)
        (u : K.Hom (powerTerm L a n)) (v : (powerTerm L a n).Hom M),
        ShortExact u v ∧ K.FP ∧ K.Regular L (a+C) := by
  have := pol.noetherian
  obtain ⟨_,_,_,f,_⟩ := pol.proper
  obtain ⟨C,hC,eval⟩ := pol.regular_eval
  refine ⟨C,hC, ?_⟩
  intro M b h r a ha
  obtain ⟨n,u,hu⟩ := (h.twist (L^a)).exists_free_sections f
  obtain ⟨sur,rk⟩ := eval (h.twist _) ((r.twist a).mono (by omega)) _ u hu
  let e : ((X.𝒪.free (Fin n)).twist (L^(-a))).Equiv (powerTerm L a n) :=
    ((freePi ..).twist _).trans <| (twistPi ..).trans
      (ModSh.Equiv.piCongrRight fun _ => twistSelf _)
  let d : ((M.twist (L^a)).twist (L^(-a))).Equiv M := by
    rw [twist_twist, zpow_neg, inv_mul_cancel, twist_one]
    exact .refl _
  have s := (((u.shortExact_ker sur).twist _).equiv_mid e).equiv_right d
  exact ⟨n,_,_,_,s,s.fp_left (vb_powerTerm _ _ _).fp h.qc,
    (rk.twist _).mono (by omega)⟩

lemma regular_resolution (pol : L.Polarized) (d : ℕ) :
    ∃ C : ℤ, 0 ≤ C ∧ ∀ {M : X.Mod} {b : ℤ}, M.FP → M.Regular L b →
      HasResolution L (Set.Icc b (b+C)) d M := by
  induction d with
  | zero => exact ⟨0,le_rfl, fun _ _ => .zero _⟩
  | succ d ih =>
    obtain ⟨C,hC,step⟩ := pol.regular_resolution_step
    obtain ⟨D,hD,ih⟩ := ih
    refine ⟨C+C+D,by omega, ?_⟩
    intro M b h r
    obtain ⟨_,_,_,_,s,fk,rk⟩ := step h r (b+C) le_rfl
    exact .step ⟨by omega,by omega⟩ s
      ((ih fk rk).mono (Set.Icc_subset_Icc (by omega) (by omega)))

end LineBundle.Polarized
end OAI.NumberTheory.Transcendence
