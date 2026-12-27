module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Engrave
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Columns
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.GlobalPush
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Elements
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Connect
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Aural

/-!
# Ink (étale archimedean formula)

Integral label evaluation compatible with the integral presentation of
the mark lift on the ribbon.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Opposite BSD.Common

namespace BSD.P4.Marking

open P3.Raw Pin

variable {Y : Primary} (B : Marking Y)

/-- Mark colour at archimedean place. -/
def pinPigment (p : Nat.Primes) (n : ℕ) (g : GalAbs ℚ) : (B.E.obj.floe p n).obj :=
  ((B.E.obj.ice p n).spin g).hom
    (ModPow.mk p n (fun i => (B.lift i : ℤ_[p])))

variable {C : Context}

lemma pigment_label (a : Wheel C (.laur (.infinite ratInf))) (p n) :
    (Node.laur (.infinite ratInf)).Label a.val.face
      (fun x => B.pinPigment p n (x a.val.root)) := by
  constructor
  · have h : IsLocallyConstant (B.pinPigment p n) :=
      (B.E.obj.ice p n).lc_spin.comp (fun t => t.hom _)
    exact h.comp_continuous
      (@continuous_apply ℝ (fun _ => GalAbs ℚ) (fun _ => inferInstance) a.val.root)
  rintro x y ⟨d,hd,h⟩
  obtain ⟨d,rfl⟩ := hd
  rw [pinPigment,pinPigment, ← Node.Agree.laur_iff.mp (h _ a.val.root_mem), FRep.spin_mul]
  let x₀ : B.E.obj.rep p := fun i => (B.lift i : ℤ_[p])
  have hv : (B.E.obj.rep p).ρ (ratInf.loc d) x₀ = x₀ :=
    Coeff.invariant_cast (p := p) _ B.conj_lift d
  have e : ModPow.mk p n x₀ =
      ((B.E.obj.rep p).modPow n).ρ (ratInf.loc d) (ModPow.mk p n x₀) := by
    rw [CRep.modPow_ρ_mk, hv]
  exact congrArg (fun v => ((B.E.obj.ice p n).spin (x a.val.root)).hom v) e

/-- Archimedean mark column on the actual deck. -/
abbrev inkFrost (D : Sheet C) (a : Spokes) (c : ℝ) (p : Nat.Primes) (n : ℕ) :
    (eval C p n).obj D.lamp ⟶ ((D.deck a B.E c p n).band (.infinite ratInf)).L :=
  ((B.inkAt D (D.ribbon a) c).push _
    (((D.insert a B.E c).canFreeze C p n).band _)).toLaurent

end BSD.P4.Marking

end OAI.NumberTheory.BirchSwinnertonDyer
