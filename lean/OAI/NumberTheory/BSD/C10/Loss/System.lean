module

public import OAI.NumberTheory.BSD.C10.Loss.Stage
public import OAI.NumberTheory.BSD.C10.Stage.Template
import OAI.NumberTheory.BSD.C09.Quaternion.Basic

public section

namespace OAI.NumberTheory.BSD.C10

open ShaFiniteness Stage Transport
open scoped ShaFiniteness.Stage.Transport.External Quaternion Matrix

variable {Ω Λ : Sample} {I J : Idx}
variable {e : Engine} {E F : e.External}
variable [e.Good] [e.N.Master] [e.Queryable] [QueryAPI]

theorem XStage.Aligned.W_tr_sub_pt {s : XStage I Ω} {r : XStage J Λ}
    {f : s.p.Emb r.p} {π : Λ → Ω} {a : I → J} (h : s.Aligned r f (qpush a)ᴴ π)
    {Z} (hZ : r.Legal Z) (x : QCol J) (t : ℝ)
    (P : Penalty (Formula e s.cfg E)) (ω : Λ) :
    r.p.W (r.varX Z ω) (r.B*x) t (P.push (Formula.tr f.hom)) =
      s.p.W (s.varX (Z.submatrix a) (π ω)) (s.B*x.submatrix a id) t P := by
  rw [h.W_tr_pt hZ, cong_qpushH, qpushH_mul]

namespace XSystem

variable (S : XSystem e Ω) {i j : S.Sel}

theorem W_lift_pt (h : i ≤ j) {Z} (hZ : (S.space j I).Legal Z)
    (x : QCol I) (t : ℝ) (P : Penalty (S.Tpl i I E)) (ω) :
    (S.space j I).p.W ((S.space j I).varX Z ω) ((S.space j I).B*x) t (P.push (S.lift h)) =
      (S.space i I).p.W ((S.space i I).varX Z ω) ((S.space i I).B*x) t P := by
  rw [funext (S.lift_apply h), ← Penalty.push_push, PConfig.W_grow _ (hZ ω) (r := 1),
    mul_one, (S.stepPow h I).W_tr_pt hZ]
  simp only [total_vol, mul_one]

theorem W_lift (h : i ≤ j) {Z} (hZ : (S.space j I).Legal Z)
    (x : QCol I) (t : ℝ) (P : Penalty (S.Tpl i I E)) :
    (S.space j I).W Z x t (P.push (S.lift h)) = (S.space i I).W Z x t P :=
  (Ω.pow I).mean_congr (S.W_lift_pt h hZ x t P)

theorem W_push_pt (a : I ↪ J) (p : E.Slot F) {Z} (hZ : (S.space i J).Legal Z)
    {r : ℝ} (hv : F.lim.vol = E.lim.vol * r) (x : QCol J) (t : ℝ)
    (P : Penalty (S.Tpl i I E)) (ω) :
    (S.space i J).p.W ((S.space i J).varX Z ω) ((S.space i J).B*x) t (P.push (S.push i a p)) =
      (S.space i I).p.W ((S.space i I).varX (Z.submatrix a) (fun n => ω (a n)))
        ((S.space i I).B*x.submatrix a id) t P * r := by
  rw [funext (S.push_apply a p), ← Penalty.push_push, PConfig.W_grow _ (hZ ω),
    ((S.stage i).aligned_inj I J a).W_tr_sub_pt hZ]
  simpa only [total_vol] using hv

theorem W_push (a : I ↪ J) (p : E.Slot F) {Z} (hZ : (S.space i J).Legal Z)
    {r : ℝ} (hv : F.lim.vol = E.lim.vol * r) (x : QCol J) (t : ℝ)
    (P : Penalty (S.Tpl i I E)) :
    (S.space i J).W Z x t (P.push (S.push i a p)) =
      (S.space i I).W (Z.submatrix a) (x.submatrix a id) t P * r := by
  rw [funext (S.push_apply a p), ← Penalty.push_push, XStage.W_grow _ hZ,
    ((S.stage i).aligned_inj I J a).W_tr_sub hZ]
  simpa only [total_vol] using hv

namespace Widen

variable {S} {s : XStage I (Ω.pow I)}
    {f : (S.space i I).Emb s} (w : S.Widen f F)

theorem W_capture_pt {Z} (hZ : (S.space w.j I).Legal Z) (x : QCol I) (t : ℝ)
    (P : Penalty (Formula e s.cfg (S.total i I E ⊗ₓ F))) (ω) :
    (S.space w.j I).p.W ((S.space w.j I).varX Z ω) ((S.space w.j I).B*x) t
      (P.push w.capture) =
      s.p.W (s.varX Z ω) (s.B*x) t P / F.lim.vol := by
  rw [funext w.capture_apply, ← Penalty.push_push, div_eq_mul_inv,
    PConfig.W_grow _ (hZ ω) _ _ (w.vol E), w.emb.W_tr_pt hZ]

theorem W_capture {Z} (hZ : (S.space w.j I).Legal Z) (x : QCol I) (t : ℝ)
    (P : Penalty (Formula e s.cfg (S.total i I E ⊗ₓ F))) :
    (S.space w.j I).W Z x t (P.push w.capture) = s.W Z x t P / F.lim.vol := by
  rw [funext w.capture_apply, ← Penalty.push_push, div_eq_mul_inv,
    XStage.W_grow _ hZ _ _ (w.vol E), w.emb.W_tr hZ]

end Widen
end XSystem
end OAI.NumberTheory.BSD.C10
