module
public import OAI.NumberTheory.BSD.C11.G.Lens
public import OAI.NumberTheory.BSD.C11.G.Stall
public import OAI.NumberTheory.BSD.C05.Energy.EI
import OAI.NumberTheory.BSD.C05.Energy.Optimize
import OAI.NumberTheory.BSD.C05.Energy.Limit.StaticAPI
import OAI.NumberTheory.BSD.Prob.Energy.Area
import OAI.NumberTheory.BSD.C11.B.Rinse

/-! # Charged optimizers after rebasing -/

noncomputable section
namespace OAI.NumberTheory.BSD.C11.G
open HeckeWeil.AR Paints
open scoped Quaternion

variable {L : Type*} [RankLat L]

lemma attains_view {P : Paint} {D : MatrixDegree P L} {e : P.Euler}
    (h : D.EI e) (c : D.Closed) {X} (hx : 0 ≤ X) : Attains (D.view X) := by
  intro w hw x hr
  have hb : 0 ≤ fun _ : Unit => w := fun _ => hw
  rw [MatrixDegree.reg_view] at hr
  have on := D.on_bid (U := fun _ => x) (fun _ => hr) hx hb
  have a := h.toBasic.attains c (on.mono fun _ hy => hy.simple.regular)
  rw [boost, ← D.channel_bid _ hx hb]
  exact a.channel.opt_ae.mono fun _ k => ⟨_,k⟩

variable {β : Set.Ioc (0 : ℝ) 1} {ι J : Type} [Fintype ι] [Fintype J]

lemma attains_scalar {D : QDegree ι L} {e : (qPaint ι β).Euler}
    (h : (D.real β).EI e) (c : (D.real β).Closed)
    {X} (hx : 0 ≤ X) : Attains (D.scalar X hx) := by
  rw [← D.view_real_rinse β hx]
  exact attains_view h c (QHerm.rinse_nonneg β hx)

public lemma attains_plane {D : QDegree ι L} {e : (qPaint ι β).Euler}
    (h : (D.real β).EI e) (c : (D.real β).Closed)
    (M : Matrix ι (J × Fin 2) ℍ) (flip : Bool) :
    Attains (((D.rebase M).plane β).pp (Plane.A flip)) := by
  have hx := Plane.sw_nonneg β (Plane.A_pd flip).nonneg
  rw [MatrixDegree.pp, QDegree.plane, MatrixDegree.view_rebase _ _ hx,
      QDegree.view_real _ (monoPush_nonneg _ _ hx), QDegree.scalar_rebase]
  exact attains_scalar h c _

end OAI.NumberTheory.BSD.C11.G
