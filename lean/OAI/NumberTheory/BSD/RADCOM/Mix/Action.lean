module
public import OAI.NumberTheory.BSD.RADCOM.Mix.Basic
public import OAI.NumberTheory.BSD.RADCOM.LitMult.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Here

/-!
# Fundamental laws of the literal action in mixed systems

Formulated with `M.mult b Q d m`, primal orientation, Q target.
The laws make no PSD assumptions; multipliers at non-PSD increments
are eventually zero.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Mix
open Sheet Filter LitMult

variable {T : Tower} {W : Coh} {a : ℕ} (M : Mix T W a)

/-- Basic literal action. -/
class Action [W.Here] : Prop where
  integral {b Q d m c} :
    Frame.Fits b Q d → Good d m c →
    W.Integral (M.obj b (Q-d)) ((W.place none).shift c (M.obj b Q)) (M.mult b Q d m)
  mult_congr {b Q d m n} :
    Frame.Fits b Q d → Adm d m → m =ᶠ[divFilter] n →
    M.mult b Q d m = M.mult b Q d n
  mult_one {b Q} :
    Frame.OK b Q → M.mult b Q 0 1 = (W.η.ob (M.obj b Q)).id
  mult_mul {b Q d e m n} :
    Frame.Fits b Q d → b.Fits (Q-d) e → Adm d m → Adm e n →
    M.mult b Q (d+e) (m*n) = M.mult b Q d m ⊚ M.mult b (Q-d) e n
  mult_zero {b Q d} :
    Frame.Fits b Q d →
    M.mult b Q d 0 = (W.η.ob (M.obj b (Q-d))).zero (W.η.ob (M.obj b Q))
  mult_add {b Q d m n} :
    Frame.Fits b Q d → Adm d m → Adm d n →
    M.mult b Q d (m+n) = M.mult b Q d m + M.mult b Q d n

  mult_natural {b Q R d m s} :
    Frame.Fits b Q d → b.Fits R d → Adm d m → s ∈ T.H (R-Q) →
    W.η.arr ((M.pen b).map Q R s) ⊚ M.mult b Q d m =
      M.mult b R d m ⊚ W.η.arr ((M.pen b).map (Q-d) (R-d) s)
  mult_tensor {b c Q R d e m n} :
    Frame.Apart b c → b.Fits Q d → c.Fits R e → Adm d m → Adm e n →
    M.mult (b⊔c) (Q+R) (d+e) (m*n) = M.mult b Q d m * M.mult c R e n

variable [W.Here] [M.Action]

lemma integral {b Q d m c} :
    Frame.Fits b Q d → Good d m c →
    W.Integral (M.obj b (Q-d)) ((W.place none).shift c (M.obj b Q)) (M.mult b Q d m) :=
  Action.integral (M := M)

lemma mult_congr {b Q d m n} :
    Frame.Fits b Q d → Adm d m → m =ᶠ[divFilter] n →
    M.mult b Q d m = M.mult b Q d n :=
  Action.mult_congr (M := M)

lemma mult_one {b Q} :
    Frame.OK b Q → M.mult b Q 0 1 = (W.η.ob (M.obj b Q)).id :=
  Action.mult_one (M := M)

lemma mult_mul {b Q d e m n} :
    Frame.Fits b Q d → b.Fits (Q-d) e → Adm d m → Adm e n →
    M.mult b Q (d+e) (m*n) = M.mult b Q d m ⊚ M.mult b (Q-d) e n :=
  Action.mult_mul (M := M)

lemma mult_zero {b Q d} :
    Frame.Fits b Q d →
    M.mult b Q d 0 = (W.η.ob (M.obj b (Q-d))).zero (W.η.ob (M.obj b Q)) :=
  Action.mult_zero (M := M)

lemma mult_add {b Q d m n} :
    Frame.Fits b Q d → Adm d m → Adm d n →
    M.mult b Q d (m+n) = M.mult b Q d m + M.mult b Q d n :=
  Action.mult_add (M := M)

lemma mult_natural {b Q R d m s} :
    Frame.Fits b Q d → b.Fits R d → Adm d m → s ∈ T.H (R-Q) →
    W.η.arr ((M.pen b).map Q R s) ⊚ M.mult b Q d m =
      M.mult b R d m ⊚ W.η.arr ((M.pen b).map (Q-d) (R-d) s) :=
  Action.mult_natural (M := M)

lemma mult_tensor {b c Q R d e m n} :
    Frame.Apart b c → b.Fits Q d → c.Fits R e → Adm d m → Adm e n →
    M.mult (b⊔c) (Q+R) (d+e) (m*n) = M.mult b Q d m * M.mult c R e n :=
  Action.mult_tensor (M := M)

end OAI.NumberTheory.BSD.RADCOM.Mix
