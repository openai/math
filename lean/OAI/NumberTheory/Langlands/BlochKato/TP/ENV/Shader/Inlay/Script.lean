module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Shader.Inlay.Ledger
public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Shader.Inlay.Readout
import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.CongMat
import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.ShaderMul

/-!
# Obligation between coefficients of a quoted matrix
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Shader.Inlay

open Local
open scoped LiftChain
open Studio DC BKF

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {R : Type} [Ring R]
  {p : ℕ} [Fact p.Prime] {W : Warp R (Paint K)}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {V : Venue p W} {S : Shader p ι} {I J : Gap p} {w : ℤ}


variable {A : Type} [CommRing A]

abbrev yw (T : Test p A) (w : ℤ) :=
  T.y.comp (phi p (-w)).toRingHom

variable (S) in
def bill (T : Test p A) (w : ℤ) (a b e f : Cut) : Ledger ι A where
  P := (S.pm a).map T.x
  U := (S.um e).map (yw T w)
  B := yw T w (S.bm e)
  x := T.x (S.qm b)
  y := yw T w (S.qm f)

private lemma adj {T : Test p A} (u : Ledger ι A) (Y : Matrix ι ι A)
    (inv : Y * u.U = u.B • 1)
    (L : Matrix ι ι ℤ) (c : A) (M : Matrix ι ι A) (s b : T.S)
    (h : CongMat b
      (s • T.loc u.x • (M.map T.loc * Y.map T.loc))
      (s • T.loc c • T.loc u.y • (u.P.map T.loc * (Ledger.text L).map T.loc))) (i j) :
    b ∣ s * (T.loc (u.due * M i j) - T.loc (u.amount L i j * c)) := by
  have k := h.mul (CongMat.refl (A:=u.U.map T.loc))
  simp only [Matrix.smul_mul, ← Matrix.map_mul] at k
  rw [Matrix.mul_assoc M,inv,Matrix.mul_smul,Matrix.mul_one,mmap_smul] at k
  have k := k.entry i j
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at k
  simp only [Ledger.due,Ledger.amount,Ledger.page,map_mul]
  convert k using 1
  ring

lemma debt {T : Test p A} {a b e f : Cut} {c : A} {M : Matrix ι ι A}
    (g : S.Good) (h : S.Quotes T w a b e f c M)
    {n} (o : Readout S n) (i j) :
    let u := bill S T w a b e f
    (p:T.S)^n ∣ T.mask o.zone *
      (T.loc (u.due * M i j) - T.loc (u.amount o.L i j * c)) := by
  refine adj _ ((S.pm e).map (yw T w)) ?_ _ _ _ _ _ ?_ i j
  · simp only [bill,← Matrix.map_mul,g.pm_mul_um,mmap_smul,mmap_one]
  · have eq : ((Ledger.text o.L).map T.loc) =
        (o.L.map (Int.castRingHom _)).map T.coeff := by
      ext; simp [Ledger.text]
    rw [eq]
    exact h n o.zone _ (fun z hz => o.ok z (o.mem_zone.mp hz))

end OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Shader.Inlay
