module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Box.CRT
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Halve
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Away
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ForestValid
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.ArmGlide

/-!
# Band CRT at a color split

Halving the leaf and restricting gives an isomorphism onto the direct sum.
Use CRT with slides: the guard acts in place of the complementary half
and was chosen away from the band marker (hence invertible on the marked slot).
See `ColorGlobal` for passage to Wide bands and estimates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat LegTwist

variable {C : Context} {W : WX C}

private lemma marked_iso {x : W.Tray} (hx : x.Blank)
    {i j : W.I} (ne : i ≠ j) (r s : Cut W.S) (g : W.P)
    (er : edge r.val) (es : edge s.val)
    (h : ∀ k, Guards (Rx.ofSeam (r.val k)) (Rx.ofSeam (s.val k)) (g k))
    (hp : edgeCut i j r ∈ x.ps)
    (v : W.Plc) (t : W.Depth)
    (hm : W.pin j v t ∈ x.ps)
    (ha : ∀ k, apart (g k) (Pole.atBase (v k))) :
    IsIso (QSlot.increase x.slot (edgeCut i j s)) := by
  let G : Cut W.P := ⟨g,fun k => (h k).nonneg⟩
  apply glide_isIso (pinCut j G)
    (Tray.slides_parallel hx.valid ne r s G er es h hp)
  have nn : 0 ≤ (v.single (t ⊔ 0)).uniform := by
    rw [← Ctrl.uniform_zero,Ctrl.uniform_le_uniform]
    simp
  refine hx.iso_pin (p := ⟨_,nn⟩) hm G ?_
  change apart g (v.single (t ⊔ 0)).uniform
  intro k z
  rw [Ctrl.uniform_apply, Places.single_apply, Pole.uniform_single, Pole.smul_apply]
  exact (ha k z).imp_right (fun e => by rw [e,mul_zero])

namespace Pose.Lays

variable {p : W.Pose} {X Y Z : W.α → Ribbon}
variable (hx : p.Lays X) (hy : p.Lays Y) (hz : p.Lays Z)

/-- The section isomorphism in a window. -/
lemma halves_isIso {i : W.I} (m : i ∈ p.leaves) (g : W.P) (v : W.Plc)
    (h : ∀ j, (X j).Halves (Y j) (Z j) (W.k j i) (g j) (v j))
    (k l : W.Depth) :
    IsIso (biprod.lift
      ((hx.shrink_refines hy (fun j => (h j).left)).boxB v k l).hom
      ((hx.shrink_refines hz (fun j => (h j).right)).boxB v k l).hom) := by
  have ex := hx.same_peel m v k l
  have ey := hy.same_peel m v k l
  have ez := hz.same_peel m v k l
  rw [hx.halves_cut_add hy hz m g v h] at ex
  rw [← hx.peel_eq hy (fun j => (h j).left) (fun j => (h j).left_off)] at ey
  rw [← hx.peel_eq hz (fun j => (h j).right) (fun j => (h j).right_off)] at ez
  apply Box.crt _ ex ey ez
  refine marked_iso ((hy.valid_layout.blankB ..).same ey.toSame)
    (p.ne_root m) ⟨_,hy.seam_nonneg i⟩ ⟨_,hz.seam_nonneg i⟩ g
    (hy.geo.edge _).short (hz.geo.edge _).short ?_
    List.mem_cons_self v (l-k) (List.mem_cons.mpr (.inr List.mem_cons_self)) (fun j => (h j).away)
  intro j
  simpa only [hy.seam_apply m, hz.seam_apply m] using (h j).guard

end Pose.Lays

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
