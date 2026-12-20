module
public import OAI.NumberTheory.EllipticRank.Oscillator.Laminate
public import OAI.NumberTheory.EllipticRank.Oscillator.Shed
public import OAI.NumberTheory.RankCircuits.Archive.ClonePM

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
set_option synthInstance.maxSize 4096

open scoped Classical

namespace Params
variable (z : Params)

theorem table_pm (f : HPerm z.L) :
    z.table (z.k.pm f) = z.prism (pprod f 1) := by
  have h := z.k.ok_pm f
  zstd z with h
  refine kit.table_eq fun x => ?_
  funext i
  obtain ⟨⟨a,b⟩,rfl⟩ := (f.prodCongr (Equiv.refl _)).surjective i
  have e := congrFun (Track.coe_act h x) (f a)
  simp [Matrix.mulVec,dotProduct] at e ⊢
  exact congrArg (fun y => kit.b.equivFun y b) e.symm

@[internal] def role (d : IPred z.L) : IPred z.coords := ★(fun i => d i.1)

theorem table_panelMask (d : IPred z.L) :
    z.table (z.k.panelMask d) = z.slat (z.role d) := by
  have h := z.k.ok_panelMask d
  zstd z with h
  refine kit.table_eq fun x => ?_
  funext i
  rcases i with ⟨a,b⟩
  have e := congrFun (Track.coe_act h x) a
  by_cases g : d a <;> simp [Matrix.mulVec_diagonal,g] at e ⊢
  · exact congrArg (fun y => kit.b.equivFun y b) e.symm
  · simp [Kit.coord,e]

end Params

namespace Station
variable (z : Station) {s : Slot} (hs : s.Good z.u)

theorem ver_table {A} (g : z.Pass s.mu s.mu A) (t : z.Thin (z.table A)) :
    z.ver s A = (z.windowScope hs).head (z.table A) := by
  have live := z.live hs.1
  have e := z.ev_vx live g
  rw [z.ev_self live, Hom.comp_id, Hom.id_comp] at e
  rw [← e]
  ext x
  rw [← Zone.val_inj,z.vx_val g, ← z.grid.strut_table g.ok]
  exact (z.windowScope hs).head_thin t x

theorem play_pm (f : HPerm z.L) :
    z.ver s (z.k.pm f) = ((z.windowScope hs).tint (pprod f 1)).hom := by
  have live := z.live hs.1
  rw [Scope.tint_hom, ← z.table_pm]
  refine z.ver_table hs ⟨live.mu,live.mu,z.k.ok_pm f,?_⟩ (by rw [z.table_pm]; exact z.prism_thin _)
  unfold Params.ht; rw [z.k.ht_pm]; trop

theorem play_panel (d : IPred z.L) :
    z.ver s (z.k.panelMask d) = (z.windowScope hs).shade (z.role d) := by
  have live := z.live hs.1
  rw [Scope.shade, ← z.table_panelMask]
  refine z.ver_table hs ⟨live.mu,live.mu,z.k.ok_panelMask d,?_⟩
    (by rw [z.table_panelMask]; exact z.slat_thin _)
  unfold Params.ht; rw [z.k.ht_panelMask]; trop

end Station
end OAI.NumberTheory.RankCircuits.Square
