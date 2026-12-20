module

public import OAI.NumberTheory.BSD.C15.Drop.Geometry
public import OAI.NumberTheory.BSD.C15.Drop.Depth
public import OAI.NumberTheory.BSD.C15.Correction.Correction
import OAI.NumberTheory.BSD.C15.Correction.Preserves
import OAI.NumberTheory.BSD.C03.Coord.Twist

/-!
# Comparison pushes

Apply zero-energy correction to the geometric comparison from Qv to
Qw-δ. Composing with the difference test back into Qw, using splitting
on both sides, gives arrows between tensors at the two widths. They cost
`e` times a fixed budget. If the difference test doesn't go into a given
cut, also one of these arrows doesn't.

The arrows preserve all multiplier images, and there's more. On any
multiplier image in the domain (with codomain Qv), they land in the
multiplier image at Qw, *restricted to first having depth e in difference
direction*. Used later for rectangle tests.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.Mixed.Trade

open ShaFiniteness Stage Obj Horiz FMat

variable {X : Case} {S : ArithSys} (T : Trade X)

abbrev xv := T.x.z.row
abbrev yv := T.y.z.row

lemma xwall (a : ℚ) : WallRow (T.xL a).z .E T.xv :=
  .axis_uniform (T.ux a).mem (T.ux a).unif_z

lemma ywall (a : ℚ) : WallRow (T.yL a).z .E T.yv :=
  .axis_uniform (T.uy a).mem (T.uy a).unif_z

lemma wx : WallRow T.Qw.z .E T.xv :=
  .axis_uniform T.x_mem T.gw.unif_z

lemma wy : WallRow T.Qw.z .E T.yv :=
  .axis_uniform T.y_mem T.gw.unif_z

lemma wd : WallRow T.Qw.z .E T.dz := by
  refine T.wx.sub T.wy (fun h => T.apart.z ?_)
  simpa [xv, yv, Axis.support_row] using congrArg Finsupp.support h

abbrev Qd := T.Qw.dec T.delta
abbrev fee := (T.e : ℝ) • logSlack X.E

variable (F : Bank X S)

abbrev Arrow := F.obj T.Qv ⟶ᵦ F.obj T.Qd

lemma exists_arrows [Correction] :
    ∃ (ι : Type) (f : ι → T.Arrow F),
      JointEpi (fun i => (f i).fiber) ∧ ∀ i, F.Preserves T.Qv T.Qd (f i).fiber := by
  obtain ⟨r, hr, h⟩ := T.comparison
  have he : energy X (r • outer T.du) = 0 := by
    rw [map_rat_smul, T.du_energy, smul_zero]
  obtain ⟨ι, _, f, hf⟩ := F.exists_correction T.gv T.gd.toValid ⟨rfl, rfl⟩
    T.du_row hr.le he h
  exact ⟨ι, f, hf⟩

abbrev Bv := F.obj (T.xL T.v₁) ⊗ᵦ F.obj (T.yL T.v₂)
abbrev Bw := F.obj (T.xL T.w₁) ⊗ᵦ F.obj (T.yL T.w₂)

variable [SplitAPI]

abbrev sv := F.splitIso (T.join T.v₁ T.v₂)
abbrev sw := F.splitIso (T.join T.w₁ T.w₂)

def push (f : T.Arrow F) : (T.Bv F).fiber ⟶ₒ (T.Bw F).fiber :=
  (T.sw F).fiber.hom ∘ₒ F.short T.Qd T.Qw T.dz 0 T.e ∘ₒ f.fiber ∘ₒ (T.sv F).fiber.symm.hom


lemma exists_push [Correction] (U : (T.Bw F).Cut)
    (h : ¬ (T.sw F).fiber.hom.map (F.depth T.Qw T.dz T.e) ≤ U) :
    ∃ f : T.Arrow F, F.Preserves T.Qv T.Qd f.fiber ∧ ¬ (T.push F f).range ≤ U := by
  obtain ⟨ι, f, hf, hf'⟩ := T.exists_arrows F
  by_contra! h'
  apply h
  rw [F.depth_eq T.he.le, ← Hom.map_top]
  change (T.sw F).fiber.hom.map ((F.short T.Qd T.Qw T.dz 0 T.e).map ⊤) ≤ U
  rw [Hom.gc, Hom.gc]
  refine (hf _ fun i => ?_).ge
  rw [← Hom.gc, ← Hom.gc]
  have hi := h' _ (hf' i)
  rwa [push, Hom.range_comp, Hom.range_comp, Hom.range_comp, Iso.range_hom,
    Hom.map_top] at hi

variable [MulAPI] [TorsAPI]

lemma integral_push (f : T.Arrow F) :
    (T.Bv F).form.Integral ((S.coord.line T.fee).twist (T.Bw F).form) (T.push F f) := by
  rw [← S.coord.form_tw, AC.Bundle.form_integral]
  exact ((T.sw F).hom.integral.tw _).comp
    ((F.short_integral T.step_delta T.wd T.he.le).comp
      (f.integral.comp (T.sv F).symm.hom.integral))

variable {f : T.Arrow F}

lemma push_range (hf : F.Preserves T.Qv T.Qd f.fiber)
    {d g b} (hd : GoodWidthIn T.Qw.z d) (hg : OK X.E d g b) :
    (T.push F f).map ((T.sv F).fiber.hom.map (F.mul (T.Qv.dec d) T.Qv g).range) ≤
      (T.sw F).fiber.hom.map ((F.mul (T.Qw.dec d) T.Qw g).map
        (F.depth (T.Qw.dec d) T.dz T.e)) := by
  rw [push, Hom.comp_map, Hom.comp_map, Hom.comp_map, Iso.symm_hom_map]
  refine (T.sw F).fiber.hom.map_mono
    (((F.short ..).map_mono (hf.map_range hd hg)).trans_eq ?_)
  have sq := F.sq_mul_mul_dec T.step_delta
    (ok_tors X.E T.wd.row (0 : Dyad).isOfFinAddOrder T.he.le) hd hg
  have h := T.step_delta.unshift (hd.mono T.Qw.sub_z)
  rw [F.depth_eq T.he.le, h.dec_eq, Bank.short, ← Hom.range_comp, ← Hom.range_comp, sq.w]

variable [OKAPI]

lemma push_range_left (hf : F.Preserves T.Qv T.Qd f.fiber)
    {d g b} (hd : GoodWidthIn (T.xL T.w₁).z d) (hg : OK X.E d g b) :
    (T.push F f).map ((F.mul ((T.xL T.v₁).dec d) (T.xL T.v₁) g).range ⊗ₛ ⊤) ≤
      (F.mul ((T.xL T.w₁).dec d) (T.xL T.w₁) g).range ⊗ₛ ⊤ := by
  rw [← F.map_split_mul_left (T.join T.v₁ T.v₂) hd hg,
    ← F.map_split_mul_left (T.join T.w₁ T.w₂) hd hg]
  exact (T.push_range F hf (hd.mono (T.join ..).z_left) hg).trans
    ((T.sw F).fiber.hom.map_mono ((F.mul ..).map_le_range _))

end OAI.NumberTheory.BSD.Mixed.Trade
