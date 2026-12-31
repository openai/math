module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.RespondCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.BellCatalog

/-!
# Response under widening of dictionaries
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Respond

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

open ZoomCalc Profile Bell
open scoped FastAdd

variable [Zoom] [Profile.Theory] {I I₀ : Type} [Reps I I₀]
variable {d : Day} {c c' : Concert} {P : Pad I} {l l' : I → Label K} {p : ℝ}

section

variable {F F₀ : Type} [AddCommGroup F] [Module K F] [Prices F] [Arcs F] [Cart F] [Reps F F₀]
  [AddCommGroup F₀] [Module ℝ F₀] [RepsCart F F₀]

theorem Order.widen {W : I → Cmd F} (w : Order d c P l p W) (b : d.Catalog)
    (h : d.Visible c P l) (h' : d.Visible c' P l')
    (e : ∀ i ∈ P.s, Unfold c (l i) c' (l' i)) :
    Order d c' P l' p W := by
  by_cases n : P.s.Nonempty
  · obtain ⟨i,t⟩ := n
    have r := (e i t).rate h.ok
    refine ⟨Bell.grow w.μ (b.sound h).wall (b.sound h').wall
      (Mesh.cord_mono r le_rfl le_rfl)
      (fun i t => (b.wider (h.valid i t) (h'.valid i t) (e i t)).wall),
      w.β.restrict (Pad.prod_mono le_rfl (Mesh.pad_mono (Mesh.cord_mono r le_rfl le_rfl))),
      w.a.restrict (Pad.prod_mono le_rfl (Mesh.pad_mono (Mesh.disc_mono r le_rfl))),
      w.q.restrict (Pad.prod_mono le_rfl (Mesh.pad_mono (Mesh.disc_mono r le_rfl))),
      w.symm,w.foam⟩
  · exact Order.zero.congr (fun i t => (n ⟨i,t⟩).elim)

theorem Hemline.widen {W : I → Report F} (w : Hemline d c P l p W)
    (d0 : d.Sound) (b : d.Catalog)
    (h : d.Visible c P l) (h' : d.Visible c' P l')
    (e : ∀ i ∈ P.s, Unfold c (l i) c' (l' i)) :
    Hemline d c' P l' p W := by
  by_cases n : P.s.Nonempty
  · obtain ⟨j,t⟩ := n
    have r := (e j t).rate h.ok
    have z i t := b.wider (h.valid i t) (h'.valid i t) (e i t)
    have m : d.ret ∈ Set.Icc d.ret 1 := ⟨le_rfl,d0.ground.mem.2⟩
    exact ⟨Bell.grow w.yard (b.sound h).yard (b.sound h').yard
        (Mesh.cord_mono r le_rfl le_rfl) (fun i t => (z i t).yard),
      Bell.grow w.ice ((b.sound h).ice m) ((b.sound h').ice m)
        (Mesh.cord_mono r le_rfl le_rfl) (fun i t => (z i t).ice),
      Bell.grow w.reel ((b.sound h).reel m) ((b.sound h').reel m)
        (Mesh.disc_mono r le_rfl) (fun i t => (z i t).reel)⟩
  · exact Hemline.zero.congr (fun i t => (n ⟨i,t⟩).elim)

theorem Order.widen_one {l l' : Label K} {W : Cmd F} (w : Allowed d c l p W)
    (b : d.Catalog) (h : d.Valid c l) (h' : d.Valid c' l') (e : Unfold c l c' l') :
    Allowed d c' l' p W := w.widen b h.visible h'.visible (fun _ _ => e)

theorem Hemline.widen_one {l l' : Label K} {W : Report F} (w : Hemmed d c l p W)
    (d0 : d.Sound) (b : d.Catalog)
    (h : d.Valid c l) (h' : d.Valid c' l') (e : Unfold c l c' l') :
    Hemmed d c' l' p W := w.widen d0 b h.visible h'.visible (fun _ _ => e)

end

/-- Compatibility of the response under passing to a larger dictionary.
Jointly in families, both input regularity and output regularity
pass as well (`Order.widen`, `Hemline.widen`). -/
theorem act_compat [Respond.Theory] {l l' : Label K}
    (d0 : d.Sound) (big : 10^200 ≤ d.k) (b : d.Catalog)
    (h : d.Valid c l) (h' : d.Valid c' l') (e : Unfold c l c' l')
    {W : Cmd K} (w : Ordered d c l W) :
    d.act c l W = d.act c' l' W :=
  have r := Respond.Theory.works d0 big h
  r.compat (Respond.Theory.works d0 big h') w (w.widen_one b h h' e)
    ((r.reply w).hem.widen_one d0 b h h' e)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Respond
