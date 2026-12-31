module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Burn
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Primitive
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.FlameMap
import OAI.NumberTheory.Langlands.EquivBasic

/-! # Guarding collision kits after primitive strong extension -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open CategoryTheory.Langlands

open scoped Ac
open Law

theorem mirror_observe {A B D : Ac.{0}} [Tensor D] [Abel D] [Measured D]
    (F : AF A D) (G : AF B D) (t : Test A B) :
    observe F G t = observe G F t.swap :=
  congrFun (observeBi_iso (K := ((tensorBi D).pre G F).flip)
    (H := (tensorBi D).pre F G) ⟨fun _ _ => tBraid .., fun _ _ => tBraid_nat ..⟩) t

open ArithmeticIntersections Arith

variable {R : Arith} [R.NeutralTensor]
  {N M : Ac.{0}} [Tensor N] [Tensor M]
  {m : TFun N M} {c : Corner R m} {U V : N} {g : Mor (m U) (m V)}

private theorem gen_sc : R.nGenT.Scales 1 :=
  AF.scales_one_iff.mpr ⟨R.exact_nGen,fun _ => rfl⟩

theorem report_gen {J : Ac.{0}} (ψ : AF J R.N) :
    report R (ψ.seq R.nGen) = observe (.id _) ψ :=
  by
    have h := observe_post (.id _) ψ (gen_sc (R := R))
    exact h

variable [Abel M] [Measured M]

namespace Kit

/-- Active law: second-slot agreement with the horizontal generics. -/
@[expose] def Shines (k : Kit c g) (ψ : AF k.p.J R.N) : Prop :=
  observe (.id _) ψ = report R (k.p.book.incl.seq c.emb.toAF)

variable {k : Kit c g} {ψ : AF k.p.J R.N}

theorem Shines.of_iso (h : k.Shines ψ) {ψ' : AF k.p.J R.N} (i : AI ψ' ψ) :
    k.Shines ψ' :=
  (observe_iso (.refl _) i).trans h


theorem Shines.charged (h : k.Shines ψ) (sc : c.emb.Scales 1) : k.Charged ψ := by
  let j := k.p.book.incl
  calc
    observe m.toAF j = observe (m.toAF.seq c.emb.toAF) (j.seq c.emb.toAF) :=
      (observe_post _ _ sc).symm
    _ = observe (c.wire.toAF.seq R.nGen) (j.seq c.emb.toAF) :=
      observe_iso c.iso.toAI (.refl _)
    _ = observe c.wire.toAF ψ := congrArg (fun l => TLaw.pull l c.wire.toAF) (Eq.symm h)

theorem Shines.of_own
    (h : own ψ = observe (k.p.book.incl.seq c.emb.toAF) R.nGen) :
    k.Shines ψ := by
  funext t
  rw [report,mirror_observe _ _ t,mirror_observe R.nGen _ t]
  exact congrFun h _

theorem exists_shines (ext : R.nGenT.External) (v : Vista R)
    (e : c.wire.toAF.IsEquiv) (k : Kit c g) :
    ∃ χ : AF k.p.J N, k.Shines (χ.seq c.wire.toAF) := by
  obtain ⟨ψ,h⟩ := v.attains.realize (ext.realizable (k.p.book.incl.seq c.emb.toAF))
  have hψ : k.Shines ψ := Shines.of_own h
  exact ⟨ψ.seq e.equiv.inverse,hψ.of_iso (e.equiv.counit.pre ψ)⟩

variable {S : Arith} [S.NeutralTensor] {d : Map R S} (s : d.Strong)


theorem Shines.advance (h : k.Shines ψ) (r : Primitive d) :
    (k.advance s).Shines (ψ.seq s.neutralAF) := by
  unfold Shines
  rw [← report_gen]
  refine (observe_iso (.refl _) (s.neutralGenTI.toAI.pre ψ)).trans ?_
  have a := r ((report_gen ψ).trans h)
  exact a

variable [Abel N] [Measured N]

structure Burns (k : Kit c g) (δ : ℝ) : Prop where
  shines : ∃ χ : AF k.p.J N, k.Shines (χ.seq c.wire.toAF)
  fuel {ψ : AF k.p.J R.N} : k.Shines ψ → ∃ f : Flame k ψ, f.Fueled δ

variable [CaptureAPI] [ModelAPI] [RankGenerationAPI]

theorem Ready.burns [LengthComplete R.N]
    (v : Vista R) (e : c.wire.toAF.IsEquiv) (ext : R.nGenT.External)
    (sc : c.emb.Scales 1) {δ : ℝ} (hk : k.Ready δ) : k.Burns δ where
  shines := exists_shines ext v e k
  fuel h := by
    have i := h.charged sc
    obtain ⟨f⟩ := Flame.inhabited i
    exact ⟨f,v.burn e hk i f⟩


theorem Burns.advance [LengthComplete S.N] {δ : ℝ} (hk : k.Burns δ)
    (sc : c.emb.Scales 1) (v : Vista S) (r : Primitive d)
    (fr : ∀ T : S.C, IsTorsion T → IsZeroA (T ⊗ₒ T) → (Map.id S).IsFresh T) :
    (k.advance s).Burns δ := by
  obtain ⟨χ,h⟩ := hk.shines
  refine ⟨⟨χ,h.advance s r⟩, ?_⟩
  intro θ hθ
  obtain ⟨f⟩ := Flame.inhabited (hθ.charged (c.advance_emb s sc))
  obtain ⟨_,hf⟩ := hk.fuel h
  exact ⟨f, v.fueled (hf.advance s fr) (Eq.trans (h.advance s r) (Eq.symm hθ))⟩

end Kit
end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
