module
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Unary.Seed
public import OAI.NumberTheory.BSD.RADCOM.C06.QGram.API
import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Rank
import OAI.NumberTheory.BSD.RADCOM.C06.Euler.UL
import OAI.NumberTheory.BSD.RADCOM.Pencil.SoundAPI

/-!
# Mixed Gram entry in the rotation

Apply the polynomial move identity at each finite stage; take UL.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Rot

open Sheet Pen Filter Topology
open scoped Quaternion

set_option maxHeartbeats 60000

open Eul

namespace Gear.Seed
variable {T : Tower} {C : Sheet} {r : Recipe}
  [T.Laws] [Laws] [C.Tensor] [C.Linear KB] [C.Ab] [C.Length] [C.Rectangle] [C.Biexact] [C.Compatible KB] [C.ProductLength] [GramTheory]
  {g : Gear T C r} {D} {F H : Pen T C}
  (h : g.Seed D F H) (hp : H = F.prod g.test)
include h hp

private theorem move {d z} (hd : d ∈ D) (hz : z ∈ F.supp) (c : ℚ) (n : ℕ) :
    H.gram g.Y Ob.rk (r.geo.move d c n) r.b z =
      (Geo.N n : ℝ) • (g.e.q * F.gram g.Y Ob.rk d r.x z) := by
  have he : Disjoint F.supp g.e.supp := h.supp_edge ▸ h.joint.disjoint
  have hm := (h.good.rank_tensorial h.old).gram_move h.good.test
    (h.good.rank_positive h.old (h.subset hd)) (h.grid.width hd).on he h.axis
    (h.a ▸ r.geo.color) hz c (Geo.N n)
  rw [hp, Gear.test, h.good.tuned.gram_bind h.old.sound_true (Fresh.singleton.mpr he)]
  simpa [Geo.move, Recipe.geo, LinkRay.axis, Geo.offset,
    h.a, h.b, Pen.gram, Rat.cast_smul_eq_qsmul] using hm

private theorem swing_gram {d z} (hd : d ∈ D) (hz : z ∈ F.supp) (hne : z ≠ r.x)
    {n} (hn : (g.swing F.supp H n).dom.Nonempty) :
    (g.swing F.supp H n).gram g.Y Ob.rk d r.x z =
      ((Geo.N n : ℝ) * Geo.normalize n) • (g.e.q * F.gram g.Y Ob.rk d r.x z) := by
  have hi : (H.renAdd F.supp r.send (r.geo.offset n)).Fine :=
    h.ext.renAdd (r.color_send _) h.sends hn
  have hs : r.swing n d = r.geo.move d (r.stake d) n := ((h.swing hd).hi n).symm
  rw [Gear.swing, h.good.gram_tensR hi, h.normalize,
    h.good.gram_renAdd h.ext (r.color_send _) h.sends hn (h.grid.width hd).on,
    HMat.mat_smul, QMat.smul_apply,
    ← HMat.rowPair_unitRow, HMat.push_rowPair,
    QMat.unitRow_mul_selectOn h.axis, QMat.unitRow_mul_selectOn hz, HMat.rowPair_unitRow,
    show r.send r.x = r.b from ite_eq_left rfl, show r.send z = z from ite_eq_right hne,
    ← Recipe.swing, hs, h.move hp hd hz, smul_smul, mul_comm]

theorem gram [UPTheory] {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ atTop)
    {G : Pen T (UP u (fun _ => C))} (hg : G.Fine)
    (hs : G.supp = F.supp) (sub : D ⊆ G.dom) {a} (ht : g.Turn D F H G a)
    {d z} (hd : d ∈ D) (hz : z ∈ F.supp) (hne : z ≠ r.x) :
    G.gram (g.Y.push (UP.diag u C)) Ob.rk d r.x z =
      g.e.q * F.gram g.Y Ob.rk d r.x z := by
  have conv : Conv u (g.swing F.supp H) G := by
    refine ⟨.of_forall (fun _ => hs.symm), ?_⟩
    rw [hs]
    exact ⟨D,h.grid,h.nonempty,sub,ht.fit,_,ht.iso⟩
  have hc := conv.tendsto_gram
    ((ht.fit.mem hd).mono fun n hn => g.fine_swing h.ext h.sends n ⟨_,hn⟩)
    hg (.of_forall fun _ => h.good.toValid)
    (h.good.toValid.pushT (UP.diag u C))
    (fun _ hb => .const (h.good.fine hb).domain.grid (h.good.fine hb).nonempty u)
    (tendsto_const_nhds (x := d))
  have continuous : Continuous (fun w : HMat ℕ => w r.x z) := by fun_prop
  refine tendsto_nhds_unique (continuous.continuousAt.tendsto.comp hc) ?_
  have hr := (Geo.ratioN_tendsto.mono_left hu).smul_const
    (g.e.q * F.gram g.Y Ob.rk d r.x z)
  rw [one_smul] at hr
  exact hr.congr' ((ht.fit.mem hd).mono fun _ hn =>
    (h.swing_gram hp hd hz hne ⟨_,hn⟩).symm)

end Gear.Seed
end OAI.NumberTheory.BSD.RADCOM.Rot
