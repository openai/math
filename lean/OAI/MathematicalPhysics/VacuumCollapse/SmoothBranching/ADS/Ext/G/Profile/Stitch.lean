module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.FringeSpool
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Profile.Theory

/-!
# Gluing profiles across overlapping regions
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Profile.Stitch

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped FastAdd

variable [Zoom] {I I₀ B B₀ : Type} [Reps I I₀] [Reps B B₀]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B]
  {P : Pad I} {p r : ℝ}

theorem glue_split {X X₀ : Type} [Reps X X₀] [Arcs X]
    {M : Mesh X} {L R : Set X} {m : X → K} {c d : K}
    {a : I → Prism X} {g : I → Ang → X → B}
    (s : M.pad.Still L) (l : LiftsOn m M.s) (e : c < d)
    (u : ∀ x ∈ M.s, m x < d → x ∈ L)
    (v : ∀ x ∈ M.s, c < m x → x ∈ R)
    (h : Stitch P (M.cut L) a p g)
    (k : Stitch P (M.cut R) a p g) :
    Stitch P M a p g := by
  have cover {x} (hx : x ∈ M.s) : x ∈ (M.cut L).s ∨ x ∈ (M.cut R).s := by
    rcases lt_or_ge (m x) d with t|t
    · exact .inl ⟨hx,u x hx t⟩
    · exact .inr ⟨hx,v x hx (e.trans_le t)⟩
  refine ⟨?_, fun i t x hx => (cover hx).elim (h.periodic i t x) (k.periodic i t x),
    fun i t x hx => (cover hx).elim (h.permission i t x) (k.permission i t x),
    fun i t x hx => (cover hx).elim (h.thin i t x) (k.thin i t x)⟩
  have map : (P.prod (air.pad.prod M.pad)).Map M.pad (fun t => t.2.2) :=
    .comp .right .right
  refine .glue_split (R := (fun t : I × Ang × X => t.2.2) ⁻¹' R) (s.preimage map)
    (l.comp map.lift map.maps) e (fun _ t => u _ t.2.2) (fun _ t => v _ t.2.2)
    (h.strip.restrict ?_) (k.strip.restrict ?_)
  all_goals
    exact fun _ z => ⟨z.plot,fun _ t =>
      let a := z.maps t
      ⟨a.1.1,a.1.2.1,a.1.2.2,a.2⟩⟩

variable [SpoolTheory] {b : Ticks K} {e d : K}
  {a : I → Prism (KV 4)} {g : I → Ang → KV 4 → B}

theorem glue_foam (hd : 1/8 < d) (dp : Price 0 d)
    (h : Stitch P (Mesh.wall r (b.Ice e ∩ Foam d)) a p g)
    (k : Stitch P (Mesh.wall r (b.Sea e)) a p g) :
    Stitch P (Mesh.wall r (b.Ice e)) a p g :=
  glue_split (R := b.Sea e) (sat_foam dp).still (lifts_z .id)
    (mul_lt_mul_of_pos_right hd wallUnit_pos)
    (fun _ _ w => mem_foam w.le) (fun _ t w => mem_sea t w.le)
    h (k.restrict (Mesh.cord_mono le_rfl le_rfl Set.inter_subset_right))

theorem glue_yard (hd : d < 8)
    (h : Stitch P (Mesh.wall r Yard) a p g)
    (k : Stitch P (Mesh.wall r (b.Ice e ∩ {x | d * wallUnit < z x})) a p g) :
    Stitch P (Mesh.wall r (b.Ice e)) a p g :=
  glue_split (R := {x | d * wallUnit < z x}) sat_yard.still (lifts_z .id)
    (mul_lt_mul_of_pos_right hd wallUnit_pos)
    (fun _ t w => ice_mem_yard t w.le) (fun _ _ => id)
    (h.restrict (Mesh.cord_mono le_rfl le_rfl Set.inter_subset_right)) k

theorem of_yard_sea
    (h : Stitch P (Mesh.wall r Yard) a p g)
    (k : Stitch P (Mesh.wall r (b.Sea e)) a p g) :
    Stitch P (Mesh.wall r (b.Ice e)) a p g :=
  glue_foam (by norm_num) (.ofNat _)
    (h.restrict (Mesh.cord_mono le_rfl le_rfl ice_foam_yard)) k

theorem curtain [Theory] [ArcTheory] [ElemTheory]
    [Cart B] [AddCommGroup B₀] [Module ℝ B₀] [RepsCart B B₀]
    (h : Stitch P (Mesh.wall r Yard) a p g)
    (hr : r ∈ Set.Icc 0 wallFee) :
    Stitch P (Mesh.wall r (b.Ice e)) a p (fun i θ x => yardCurtain x • g i θ x) := by
  have k : Fringe (Mesh.wall r Yard).pad 0 yardCurtain :=
    ((Fringe.const (.ofNat _)).sub (fringe_yard_ratio hr)).smoothTransition
  apply glue_yard (d := 3) (by norm_num)
  · exact ((Stitch.soft (f := fun _ => yardCurtain) k.right).smul h).mono (zero_add p).ge
  · refine Stitch.zero.congr fun i _ θ x hx => ?_
    rw [yardCurtain_zero hx.2.le, zero_smul]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Profile.Stitch
