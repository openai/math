module

public import OAI.NumberTheory.BSD.C10.Twins.Device.Mid.Cell
public import OAI.NumberTheory.BSD.C10.Twins.Device.Mid.Setup

/-!
# Inner traces of lifted cuts

Given cuts on the mask side agreeing asymptotically with some outer
clear representatives, the same is true of any facet rotations.
Consequently the cuts on the mask side still represent a fixed target in
the joint generic fiber. Moreover, assuming vertical constancy or horizontal
rowwise agreement instead of just joint agreement, we show that the
corresponding row trace on the inner generic fibers is synchronized
across rotations.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.C10.Mid.Setup

variable {G : PhaseGroup} {B D : Deck G} {z : B.Ext D}
variable {I : Type} {u : Ultrafilter I}
variable {C : AC} [C.Tensor] {P : AC.Transport u (fun _ => D.A) C}
variable (p : Setup z P)
variable {a : I → B.A.N.Obj} {d : I → D.A.N.Obj} {y : C.G.Obj} {U : y.Cut}
variable (g : ∀ i, z.F.Link (B.A.nb (a i)) (D.A.nb (d i)))
variable (h : P.G.Link (fun i => D.A.nG.obj (d i)) y)
variable (V : ∀ i, ℕ → (B.A.nG.obj (a i)).Cut)
variable (c : ∀ i, (a i).Cut)
variable (code : ∀ i j, B.Code (B.A.nb (a i)) (V i j))
variable (close : Tendsto (fun ij : (_ : I) × ℕ =>
  dist (V ij.1 ij.2) (B.A.nG.cut (c ij.1))) (plusJ u) (𝓝 0))

def trace (i : I) (w : Z G) : (D.A.nG.obj (d i)).Cut :=
  (p.row (g i).fiber).cut fun j => B.tr (B.A.nb (a i)) (V i j) w

include code close

theorem rotate_relCut (hc : h.relCut (fun i => (g i).fiber.cut (B.A.nG.cut (c i))) U)
    (w : I → Z G) :
    (p.joint (fun i => (g i).fiber) h).relCut
      (fun ij => B.tr (B.A.nb (a ij.1)) (V ij.1 ij.2) (w ij.1)) U := by
  apply (p.R.limit.eq_iff (Transport.Link.rel_cut _ _)
    (p.joint_relCut hc)).mpr
  refine close.congr fun ⟨i,j⟩ => ?_
  have t := B.A.clear_nG_cut (c i)
  rw [Pi.one_apply, one_mul, ← dist_eq_d1]
  simpa only [B.tr_clear t] using (B.dist_tr (code i j) (B.code_clear t) (w i)).symm

include h

theorem sync_trace [UFree u] {r : BareRate u} (hr : r = BareRate.base u)
    (f : Facet) (ver : f = .ver → ∀ i j, V i j = V i 0)
    (hor : f = .hor → ∀ i, Tendsto (V i) free (𝓝 (B.A.nG.cut (c i)))) :
    D.Sync r f (fun i => D.A.nb (d i)) (fun i w => p.trace g V i (f.label w)) := by
  cases f with
  | hor =>
    refine Deck.Sync.hor_iff.mpr fun i => ?_
    suffices p.trace g V i 1 = (g i).fiber.cut (B.A.nG.cut (c i)) by
      change (D.A.nb (d i)).Clear (p.trace g V i 1)
      rw [this]
      exact push_clear (g i) (B.A.clear_nG_cut _)
    refine (p.Q.limit.eq_iff ((p.row (g i).fiber).rel_cut _)
      (p.row_relCut ((g i).fiber.rel_cut _))).mpr ?_
    refine (tendsto_iff_dist_tendsto_zero.mp (hor rfl i)).congr fun j => ?_
    rw [B.tr_one (code i j), Pi.one_apply, one_mul, dist_eq_d1]
  | ver =>
    refine (push_sync g h hr (fun i => V i 0) (fun i => B.A.nG.cut (c i))
      (fun i => code i 0) (fun i => B.A.clear_nG_cut _) ?_).congr ?_
    · exact (tendsto_uSum_iff (.of_forall fun i =>
        tendsto_const_nhds.congr fun j => by rw [ver rfl i j])).mp close
    · intro i w
      refine Eq.symm ?_
      unfold trace
      rw [show V i = fun _ => V i 0 from funext (ver rfl i)]
      exact (p.row_relCut ((g i).fiber.rel_cut _)).eq

end OAI.NumberTheory.BSD.C10.Mid.Setup
