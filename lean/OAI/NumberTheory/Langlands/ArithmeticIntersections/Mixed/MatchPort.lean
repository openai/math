module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Powered
public import OAI.NumberTheory.Langlands.ArithPortBasic
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.MapTensor

/-!
# Extracting powered slot isomorphism from matching ports
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith
open scoped Ac

variable {R : Arith} {K : Set GField} {x y : Hub R} {M : R.Bundle}

private theorem extract_port {X : R.Bundle} (p : BPort X M)
    (hx : X.Neutral) (pos : 0 < X.rank) (hm : M.Neutral) (eq : M.rank = X.rank) :
    ∃ D : R.Bundle, D.Neutral ∧ D.rank = 1 ∧
      ∃ e : IsoA (D.tensor X).obj M.obj, ∀ U,
        ((D.tensor X).map M e.hom).push ((tLeft D.gen).sub U) = p.cut U := by
  obtain ⟨D, f, rfl⟩ := p.exists_bmk
  exact ⟨D, Port.passive_neutral hx pos hm f, by
      rw [Port.passive_rank pos f, eq, div_self pos.ne'],
    (tBraid _ _).trans f, fun U => by
      rw [IsoA.trans_hom, Bundle.map_seq _ (X.tensor D), Bundle.map_tBraid_hom,
        Mor.seq_push, ← Sb.top_tensor, Sb.braid_push_tensor, Sb.tensor_top, Port.cut_bmk]
      rfl⟩

theorem match_port [R.NeutralTensor] {w : ℝ} (hw : 0 < w)
    (nx : x.X.Neutral) (ny : y.X.Neutral)
    (rx : x.X.rank = w) (ry : y.X.rank = w)
    (hm : M.Neutral) (one : M.rank = 1)
    (p : BPort x.X M) (q : BPort y.X M)
    (h : ∀ F ∈ K, ∀ f, p.cut (x.slot F f) = q.cut (y.slot F f)) :
    ∃ Y Z : R.Bundle, Y.Neutral ∧ Y.rank = 1 ∧ Z.Neutral ∧ Z.rank = 1 ∧
      Nonempty (Hub.SlotIso (x.amp Y) (y.amp Z) K) := by
  let z := Port.binl M x.X
  have eq : (M.tensor x.X).rank = x.X.rank := by
    calc
      _ = M.rank * x.X.rank := R.rank_tensor ..
      _ = _ := by rw [one, one_mul]
  obtain ⟨Y,nY,rY,i,hi⟩ := extract_port (p.trans z) nx (rx.symm ▸ hw) (hm.tensor nx) eq
  obtain ⟨Z,nZ,rZ,j,hj⟩ := extract_port (q.trans z) ny (ry.symm ▸ hw) (hm.tensor nx)
    (eq.trans (rx.trans ry.symm))
  refine ⟨Y,Z,nY,rY,nZ,rZ,⟨⟨i.trans j.symm, ?_⟩⟩⟩
  intro F hF f
  change ((Y.tensor x.X).map (Z.tensor y.X) (i.hom ≫ₐ j.inv)).push
    ((tLeft Y.gen).sub (x.slot F f)) = (tLeft Z.gen).sub (y.slot F f)

  rw [Bundle.map_seq _ (M.tensor x.X), Mor.seq_push, hi, Port.cut_trans,
    h F hF, ← Port.cut_trans, ← hj, ← Mor.seq_push, ← Bundle.map_seq, IsoA.hom_inv,
    Bundle.map_aid, Mor.aid_push]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
