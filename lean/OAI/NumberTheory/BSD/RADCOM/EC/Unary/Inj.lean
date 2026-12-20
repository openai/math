module
public import OAI.NumberTheory.BSD.RADCOM.EC.Unary.Cover
public import OAI.NumberTheory.BSD.RADCOM.EC.H.Defs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open CategoryTheory AG AG.Space Function

class UnaryCoh : Prop where
  injective {ι m : Type} [Finite ι] [Fintype m] [DecidableEq m]
    (E : ι → Curve) {F : Type} [Field F] [IsAlgClosed F] [∀ i, (E i).Smooth F]
    {n : ℤ} (hn : (n:F) ≠ 0) (V : Bundle (pi fun i => (E i).X F) m) (q : ℕ) :
    Injective (V.Hpull (n • 𝟙 _) q)

theorem AG.Line.injective_Hpull_zsmul_pi [UnaryCoh]
    {ι : Type} [Finite ι] (E : ι → Curve) {F : Type} [Field F] [IsAlgClosed F]
    [∀ i, (E i).Smooth F] {n : ℤ} (hn : (n:F) ≠ 0)
    (L : Line (pi fun i => (E i).X F)) (q : ℕ) :
    Injective (L.Hpull (n • 𝟙 _) q) :=
  UnaryCoh.injective E hn L.bundle q

end OAI.NumberTheory.BSD.RADCOM
