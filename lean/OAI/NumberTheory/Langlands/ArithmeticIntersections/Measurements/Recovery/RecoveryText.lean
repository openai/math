module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RecoveryAPI.KraftAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Scale
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCut

/-! # Recovery in the setup of measurements:S:recovery -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Recovery

open Arith

variable {I : Type}

def Plan (c : Clock I) {A : I → Arith}
    (J : (i : I) → Ribbon (A i).B) : Prop :=
  -- The plain limit A₀ exists.
  (∃ (A₀ L : Arith) (_ : Full A₀) (_ : Trimmed A₀)
    (s : Map A₀ L), Nonempty (ALim c.U A s)) ∧
  -- In any such limit...
  ∀ {A₀ L : Arith} [Full A₀] [Trimmed A₀]
    {s : Map A₀ L} (l : ALim c.U A s),
    -- ... realize the wire arrays;
    (∃ F : Frame c A₀.B, F.Ground ∧ Nonempty (F.Realization J l.pass)) ∧
    -- in such a realization, a strong extension with recovery.
    ∀ {F : Frame c A₀.B} (_ : F.Ground) (_ : F.Realization J l.pass)
      (k : ℕ) (_ : 0 < k),
      ∃ (S : Arith) (_ : Full S) (_ : Trimmed S) (m : Map A₀ S),
        m.Strong ∧ HasRecovery (F.push m.bundleT) k

abbrev Speed := {x : ℝ // 0 < x}

variable {D : Arith}

def pulled (J : Ribbon D.B) (v : Speed) : Ribbon (D.scale v).B where
  obj x := (J.bun x).scale v
  mul x y := let e := J.mul x y; ⟨e.hom,e.inv,e.hom_inv,e.inv_hom⟩
  unit := let e := J.unit; ⟨e.hom,e.inv,e.hom_inv,e.inv_hom⟩
  change := J.change
  change_self := J.change_self
  change_ne := J.change_ne
  assoc := J.assoc
  braid := J.braid
  lunit := J.lunit
  runit := J.runit

def reciprocal (c : Clock I) (i : I) : Speed :=
  ⟨(c.n i : ℝ)⁻¹, inv_pos.mpr (Nat.cast_pos.mpr (c.pos i))⟩

/-- Recovery of charges, both normalizations. We include any varying
positive rescaling (in particular v = reciprocal c). -/
def Both (J : Ribbon D.B) : Prop :=
  ∀ {I : Type} (c : Clock I),
    Plan c (A := fun _ => D) (fun _ => J) ∧
    ∀ v : I → Speed, Plan c (A := fun i => D.scale (v i)) (fun i => pulled J (v i))

/-- From separation in R. We allow any full strong extension to supply
ribbons (including simply being equipped with them already). -/
def RecoveryOfCharges : Prop :=
  ∀ (R : Arith) [Full R]
    (v : ℕ → R.Place) (_ : Pairwise fun i j => (v i).Coprime (v j))
    (_ : Separating R.N)
    (D : Arith) [Full D]
    (m : Map R D) (_ : m.Strong)
    (J : Ribbon D.B) (_ : J.Valid),
    Both J

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Recovery
