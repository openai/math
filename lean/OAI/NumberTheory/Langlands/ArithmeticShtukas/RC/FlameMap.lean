module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Flame
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.CombMap
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Corner.Advance
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.BiATBasic

/-! # Transport of flames by strong extension -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open scoped Ac

variable {N M : Ac.{0}} {U V : N}

namespace Pocket.Card.Takes

open CategoryTheory.Langlands

variable {D E : Ac.{0}} [Tensor D] [Abel D] [Measured D] [Tensor E] [Abel E] [Measured E]
  {F : TFun D E} {p : Pocket N M} {c : p.Card U V} {w : AF N D} {ψ : AF p.J D}

theorem forward {g : Mor (w U ⊗ₒ ψ p.h) (w V ⊗ₒ ψ p.h)}
    (h : c.Takes w ψ g) (sc : F.Scales 1) :
    c.Takes (w.seq F.toAF) (ψ.seq F.toAF) (forward F g) := by
  refine Decodes.forward (K := (tensorBi E).pre ((p.wires.incl.seq w).seq F.toAF) (ψ.seq F.toAF))
    h.decode sc (BiAI.symm ⟨fun _ _ => F.mul .., fun _ _ => F.mul_nat ..⟩) ?_
  change F.map g ≫ₐ (F.mul ..).inv = (F.mul ..).inv ≫ₐ RC.forward F g
  simp [RC.forward]


theorem turnForward {g : Mor (ψ p.h ⊗ₒ w U) (ψ p.h ⊗ₒ w V)}
    (h : c.Takes w ψ (turn g)) (sc : F.Scales 1) :
    c.Takes (w.seq F.toAF) (ψ.seq F.toAF) (turn (RC.forward F g)) := by
  have e : turn (RC.forward F g) = RC.forward F (turn g) := by
    unfold turn RC.forward; strings [F]
  rw [e]
  exact h.forward sc

theorem rewire {w' : AF N D} {g : Mor (w U ⊗ₒ ψ p.h) (w V ⊗ₒ ψ p.h)}
    (h : c.Takes w ψ g) (i : AI (p.wires.incl.seq w) (p.wires.incl.seq w'))
    {g' : Mor (w' U ⊗ₒ ψ p.h) (w' V ⊗ₒ ψ p.h)}
    (comm : g ≫ₐ (i.app c.tgt).hom ▷ₐ ψ p.h =
      (i.app c.src).hom ▷ₐ ψ p.h ≫ₐ g') :
    c.Takes w' ψ g' :=
  h.decode.forward (AF.scales_id D) ((tensorBi D).preAI i (.refl ψ)) comm

end Pocket.Card.Takes

open ArithmeticIntersections Arith

variable {R S : Arith} [R.NeutralTensor] [S.NeutralTensor]
  [Tensor N] [Tensor M] [Abel M] [Measured M]
  {m : TFun N M} {c : Corner R m} {g : Mor (m U) (m V)}
  {d : Map R S} (s : d.Strong)


abbrev Kit.advance (k : Kit c g) : Kit (c.advance s) g where
  atom := k.atom.advance s
  roof := k.roof.advance s
  p := k.p
  mass := k.mass
  E := k.E
  G := k.G
  readsE := k.readsE
  readsG := k.readsG

variable {k : Kit c g} {ψ : AF k.p.J R.N}

namespace Flame

@[expose] def advance (f : Flame k ψ) :
    Flame (k.advance s) (ψ.seq s.neutralAF) where
  ε := forward s.neutral f.ε
  γ := forward s.neutral f.γ
  e := f.e.forward (Corner.advance_neutral s)
  gT := f.gT.turnForward (Corner.advance_neutral s)

theorem advance_comb (f : Flame k ψ) : (f.advance s).comb = f.comb.map d.cT := rfl


variable [Abel N] [Measured N]

theorem Fueled.advance {f : Flame k ψ} {δ : ℝ} (h : f.Fueled δ)
    (fr : ∀ T : S.C, IsTorsion T → IsZeroA (T ⊗ₒ T) → (Map.id S).IsFresh T) :
    (f.advance s).Fueled δ := by
  let i : IsoA (f.advance s).Z (d.c f.Z) := f.comb.mapZ d.cT d.exactC.rightExact
  have hd : (f.advance s).d = f.d := (S.deg_iso i).trans (d.deg_eq _)
  constructor
  · exact h.exchange.map f.comb d.cT
  · have := h.fresh.toIsTorsion
    apply fr
    · exact ⟨(d.g.map_isZero IsTorsion.zero).of_iso ((S.η.iso i).trans (d.fiber.app _))⟩
    · have hz : IsZeroA (f.Z ⊗ₒ f.Z) := h.fresh.zero_tensor f.Z
      exact (d.c.map_isZero hz).of_iso ((i.tensor i).trans (d.cT.mul ..))
  · rw [hd]; exact h.pos
  · let j : IsoA (f.advance s).comb.jointCo (d.c f.comb.jointCo) :=
      f.comb.mapJoint d.cT d.exactC.rightExact
    rw [hd,S.deg_iso j,d.deg_eq]
    exact h.growth

end Flame
end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
