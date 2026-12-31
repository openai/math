module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEngineCleanDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketPurity

/-!
# Clean variations: implications for the low prescription

The low prescription differs from the actual field to extremely high
accuracy in low derivatives (through a fixed fraction of regularity).
Thus clean directions carry over directly.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] public section
noncomputable section

open ER Fifth

variable [Epoch]

/-- Clean low prescription; gain also in many derivatives. -/
structure LowClean (a m : ℝ) (l : ℋ LF) (M : ℋ (ℤ → ℝ)) : Prop
    extends EulerClean a m l where
  z : Ev (∀ x, Raw.z ((frozen l).a x) = X.cons (-1 + scaleZ M (x 0)) 0)
  acc : (workV a).Low (root/8) m ((frozen l).F (metric l))
  gauge : (workV a).Low (root/8) m ((frozen l).C (metric l))
  ein : (workV a).Low (root/8) m ((frozen l).ein (metric l))
  f : (workV a).Low (root/8) m (frozen l).f

structure CleanKit : Prop where
  zero : Clean 0
  add {h g : ℋ TenF} : Clean h → Clean g → Clean (h + g)
  smul {t : ℋ ℝ} {h : ℋ TenF} : K.Bd 0 t → Clean h → Clean (t • h)
  echo (i : ℋ ℤ) {h : ℋ TenF} : Clean h → Clean (fun x => h (x + X.cons (mark i) 0))

  nominal : LowClean 55 (-50*theta) 0 0
  nominal20 : LowClean 20 (-50*theta) 0 0
  f_null : (workV 55).Null (frozen 0).f

  /-- Low prescription on a small clean variation. -/
  actual {v : ℝ} {h : ℋ TenF} :
    1.69*b ≤ v → v ≤ uBudget → Clean ((K.val ^ v) • h) →
    LowClean 20 (-(v + 0.14*b)) (lowLF h) (scaleCoeff h)

  /-- Also works on the line in the corresponding LF tangent direction. -/
  line {v : ℝ} {t : ℋ ℝ} {h : ℋ TenF} :
    1.69*b ≤ v → v ≤ uBudget → K.Bd (-v) t → Clean h →
    LowClean 20 (-(v + 0.14*b)) (t • linLowLF h) (t • scaleCoeff h)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
