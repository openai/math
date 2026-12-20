module
public import OAI.NumberTheory.BSD.RADCOM.C11.Interp.Match
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.PowerData
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Sample

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11
open Sheet Filter Energy C11EC
open scoped Topology

variable {C : Sheet} [C.Tensor] [C.Linear KB]

structure PiData (W : C.Ob) where
  Ω : Type
  power : PowerData W Ω
  y : Ω → Fin 2 → Γ
  gauge : (Fin 2 → Γ) → W.Endˣ

namespace PiData

def point {W : C.Ob} (P : PiData W) : GaugeOp W (Fin 2) :=
  piGaugeOp P.y P.power.act P.gauge

structure Valid {W : C.Ob} (P : PiData W) {U : Type} (w : Words W U) : Prop where
  functorial : P.power.Functorial
  integral : P.power.Integral w
  iso (p : U) (t) : (w.letter p).Isom W.oneCol W.oneCol (P.gauge t).val.arr

variable [C.Length] {β : Beta}

structure ValidSeq (u : Ultrafilter ℕ) (S : Finset TBin) (s : ℕ → Sample C β)
    (P : (i : ℕ) → PiData (s i).W) : Prop where
  symm : ∀ T ∈ S, T.IsSymm
  valid (i) : (P i).Valid (s i).raw.words
  tendsto_loss (a w L d V) :
    IsCoprime (w 0) (w 1) → IsTwist L d → Large (fun t : S => t.val) w d V →
    ∀ R : TBin → Finset Γ,
      (∀ T ∈ S, R T ⊆ V) →
      (∀ T ∈ S, ((R T).card : ℤ) = d + qval T w) →
      Tendsto (fun i =>
        ∑ j, siteLoss (s i).W V ((P i).point.sec a w L d V) (R ((s i).t j))
          ((s i).chain.lo j) ((s i).chain.hi j)) u (𝓝 0)

end PiData
end OAI.NumberTheory.BSD.RADCOM.C11
