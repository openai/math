module
public import OAI.NumberTheory.BSD.Cat.Cyl.AmbientBasic
import OAI.NumberTheory.BSD.Cat.Grid.CutFlat
import OAI.NumberTheory.RankCircuits.Cash.Field

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Cat.Ambient
open ShaFiniteness Stage Obj
open scoped ShaFiniteness.AddSeed
open HeckeWeil.AR

variable {S : AddSeed} {G : Stage} [G.Tensor] {M : S.Model G} (A : Ambient M)
variable {x x' y y' z : S.Obj}

variable [S.Tensor] [M.Monoidal]

theorem map_rightIso_rect_old (U : (A.obj x).Cut) (V : (M.obj y).Cut) :
    (A.rightIso x y).hom.map (A.right y U ⊓ A.left x (A.old V)) =
      U ⊗ₛ A.F.cut V := by
  rw [Iso.hom_map_inf, map_rightIso_right_tens, map_rightIso_left_old_tens, ← Cut.tens_eq_inf]

theorem len_rect_old (U : (A.obj x).Cut) (V : (M.obj y).Cut) :
    len (A.right y U ⊓ A.left x (A.old V)) = len U * len V := by
  rw [← (A.rightIso x y).hom_len_map, map_rightIso_rect_old, Cut.len_tens, A.F.len_cut]

theorem disc_old (hb : A.b.vol = 1) (U : (A.obj x).Cut) (V : (M.obj y).Cut) :
    A.disc U (A.old V) = 0 := by
  rw [disc, len_rect_old, len_old, hb, one_mul, sub_self]

theorem map_right (U : (A.obj x).Cut) (g : M.obj y ⟶ₒ M.obj y') :
    (A.act.map (M.tensMap (M.obj x).id g)).map (A.right y U) =
      A.right y' U ⊓ A.left x (A.old g.range) := by
  apply (A.rightIso x y').hom_map_injective
  rw [map_rightIso_map_right, map_rightIso_rect_old]

theorem disc_inf_old (hb : A.b.vol = 1) (U : (A.obj x).Cut) (V : (A.obj y).Cut)
    (T : (M.obj y).Cut) :
    A.disc U (V ⊓ A.old T) =
      len U * gap (A.old T) V - gap (A.right y U ⊓ A.left x (A.old T)) (A.left x V) := by
  rw [disc, gap_eq, len_old, hb, one_mul, gap_eq, len_rect_old,
    inf_assoc, ← left_inf, inf_comm V (A.old T)]
  cash

theorem disc_eq_gap (hb : A.b.vol = 1) (U : (A.obj x).Cut) (V : (A.obj y).Cut) :
    A.disc U V = len U * gap ⊤ V - gap (A.right y U) (A.left x V) := by
  simpa only [old_top, left_top, inf_top_eq] using A.disc_inf_old hb U V ⊤

theorem disc_comap (hb : A.b.vol = 1) (U : (A.obj x).Cut)
    (g : M.obj y ⟶ₒ M.obj y') (V : (A.obj y').Cut) :
    A.disc U ((A.act.map g).comap V) = A.disc U (V ⊓ A.old g.range) := by
  rw [A.disc_eq_gap hb, A.disc_inf_old hb, left_comap, ← Hom.gap_map, ← Hom.gap_map,
    Hom.map_top, map_right, old_range]

theorem disc_map (hb : A.b.vol = 1) (U : (A.obj x).Cut)
    (g : M.obj y ⟶ₒ M.obj y') (V : (A.obj y).Cut) :
    A.disc U ((A.act.map g).map V) = A.disc U (V ⊔ A.old g.ker) := by
  rw [sup_comm, old_ker, ← Hom.comap_map, A.disc_comap hb, old_range,
    inf_eq_left.mpr (Hom.map_le_range ..)]

/-! ## Symmetry and invariance -/

theorem disc_symm (U : (A.obj x).Cut) (V : (A.obj y).Cut) :
    A.disc U V = A.disc V U := by
  unfold disc
  let e := A.model.mapIso (S.braid x y)
  have er : e.hom.map (A.right y U) = A.left y U := rfl
  have el : e.hom.map (A.left x V) = A.right x V := A.braid_left ..
  rw [← e.hom_len_map, Iso.hom_map_inf, er, el, inf_comm, mul_comm]

theorem disc_iso (U : (A.obj x).Cut) (g : M.obj y ≅ₒ M.obj y') (V : (A.obj y).Cut) :
    A.disc U ((A.act.map g.hom).map V) = A.disc U V := by
  let e := A.act.mapIso (M.tensMapIso (.refl (M.obj x)) g)
  have er : e.hom.map (A.right y U) = A.right y' U :=
    A.map_right_of_surjective U g.bijective.2
  have el : e.hom.map (A.left x V) = A.left x ((A.act.map g.hom).map V) :=
    (A.left_map x g.hom V).symm
  have hl : len ((A.act.map g.hom).map V) = len V := (A.act.mapIso g).hom_len_map V
  unfold disc
  rw [hl, ← e.hom_len_map (A.right y U ⊓ A.left x V), Iso.hom_map_inf, er, el]

theorem disc_iso_model (U : (A.obj x).Cut) (g : y ≅ₚ y') (V : (A.obj y).Cut) :
    A.disc U ((A.model.map g.hom).map V) = A.disc U V :=
  A.disc_iso U (M.mapIso g) V

theorem disc_right (U : (A.obj x).Cut) (V : (A.obj y).Cut) (z : S.Obj) :
    A.disc U (A.right z V) = A.disc U V * (M.obj z).vol := by
  let e := A.model.mapIso (S.associator x y z)
  have er : e.hom.map (A.right z (A.right y U)) = A.right (y ⊗ₚ z) U := A.right_assoc ..
  have el : e.hom.map (A.right z (A.left x V)) = A.left x (A.right z V) := A.middle_assoc ..
  rw [disc, ← er, ← el, ← Iso.hom_map_inf, Iso.hom_len_map,
    ← right_inf, len_right, len_right, disc, sub_mul, mul_assoc]

theorem disc_left (U : (A.obj x).Cut) (y : S.Obj) (V : (A.obj z).Cut) :
    A.disc U (A.left y V) = A.disc U V * (M.obj y).vol := by
  rw [left, disc_iso_model, disc_right]

/-! ## Optimization -/

private theorem super_len_inf {L : Type*} [ValLat L] (a b c : L) :
    len (a ⊓ b) + len (a ⊓ c) ≤ len (a ⊓ (b ⊓ c)) + len (a ⊓ (b ⊔ c)) := by
  rw [← len_val]
  exact add_le_add (len_mono (le_inf (inf_le_left.trans inf_le_left)
    (inf_le_inf inf_le_right inf_le_right)))
    (len_mono (sup_le (inf_le_inf le_rfl le_sup_left) (inf_le_inf le_rfl le_sup_right)))

theorem disc_super (U : (A.obj x).Cut) (V V' : (A.obj y).Cut) :
    A.disc U V + A.disc U V' ≤ A.disc U (V ⊓ V') + A.disc U (V ⊔ V') := by
  unfold disc
  rw [left_inf, left_sup,
    sub_add_sub_comm, sub_add_sub_comm _ _ (_ : ℝ) (len U * len (V ⊔ V')),
    ← mul_add, ← mul_add, len_val]
  exact sub_le_sub (super_len_inf ..) le_rfl

@[fun_prop] theorem continuous_disc :
    Continuous (fun p : (A.obj x).Cut × (A.obj y).Cut => A.disc p.1 p.2) :=
  (((A.continuous_right y).comp continuous_fst).inf
    ((A.continuous_left x).comp continuous_snd)).len.sub (continuous_fst.len.mul continuous_snd.len)

/-! ## Weaves -/

variable (P Q : (A.obj x).Cut) (U : (M.obj y).Cut)

theorem weave_self : A.weave P P U = A.right y P :=
  sup_eq_left.mpr inf_le_left

theorem weave_bot_top :
    A.weave (x := x) ⊥ ⊤ U = A.left x (A.old U) := by
  simp [weave]

theorem map_rightIso_weave :
    (A.rightIso x y).hom.map (A.weave P Q U) =
      P ⊗ₛ ⊤ ⊔ Q ⊗ₛ A.F.cut U := by
  rw [weave, Hom.map_sup, map_rightIso_right_tens, map_rightIso_rect_old]

theorem len_weave {P Q : (A.obj x).Cut} (h : P ≤ Q) (U : (M.obj y).Cut) :
    len (A.weave P Q U) =
      len P * (M.obj y).vol + (len Q - len P) * len U := by
  have hv := len_val (A.right y P) (A.right y Q ⊓ A.left x (A.old U))
  rw [← inf_assoc, inf_eq_left.mpr (A.right_mono _ h),
    len_rect_old, len_right, len_rect_old] at hv
  unfold weave
  cash only [hv]

theorem weave_sup (P Q P' Q' : (A.obj x).Cut) (U : (M.obj y).Cut) :
    A.weave (P ⊔ P') (Q ⊔ Q') U = A.weave P Q U ⊔ A.weave P' Q' U := by
  apply (A.rightIso x y).hom_map_injective
  rw [Hom.map_sup, map_rightIso_weave, map_rightIso_weave, map_rightIso_weave,
    Cut.sup_tens, Cut.sup_tens, sup_sup_sup_comm]

theorem map_rightIso_weave' {P Q : (A.obj x).Cut} (h : P ≤ Q) (U : (M.obj y).Cut) :
    (A.rightIso x y).hom.map (A.weave P Q U) =
      Q ⊗ₛ ⊤ ⊓ P.cross (A.F.cut U) := by
  rw [map_rightIso_weave, Cut.tens_inf_cross, inf_eq_right.mpr h, top_inf_eq]

theorem weave_inf {P Q P' Q' : (A.obj x).Cut} (h : P ≤ Q) (h' : P' ≤ Q') (U : (M.obj y).Cut) :
    A.weave (P ⊓ P') (Q ⊓ Q') U = A.weave P Q U ⊓ A.weave P' Q' U := by
  apply (A.rightIso x y).hom_map_injective
  rw [Iso.hom_map_inf, A.map_rightIso_weave' (inf_le_inf h h'),
    A.map_rightIso_weave' h, A.map_rightIso_weave' h',
    Cut.inf_tens, Cut.inf_cross, inf_inf_inf_comm]

theorem weave_sup_right (T : (A.obj x).Cut) :
    A.weave P Q U ⊔ A.right y T = A.weave (P ⊔ T) (Q ⊔ T) U := by
  rw [weave_sup, weave_self]

theorem weave_inf_right {P Q : (A.obj x).Cut} (h : P ≤ Q) (U : (M.obj y).Cut) (T : (A.obj x).Cut) :
    A.weave P Q U ⊓ A.right y T = A.weave (P ⊓ T) (Q ⊓ T) U := by
  rw [A.weave_inf h le_rfl, weave_self]

theorem map_weave (e : M.obj y ≅ₒ M.obj y') (U : (M.obj y).Cut) :
    (A.act.map (M.tensMap (M.obj x).id e.hom)).map (A.weave P Q U) =
      A.weave P Q (e.hom.map U) := by
  have hi := (A.act.mapIso (M.tensMapIso (.refl (M.obj x)) e)).hom_map_inf
  change ∀ U V, (A.act.map (M.tensMap (M.obj x).id e.hom)).map (U ⊓ V) =
    (A.act.map (M.tensMap (M.obj x).id e.hom)).map U ⊓
    (A.act.map (M.tensMap (M.obj x).id e.hom)).map V at hi
  rw [weave, Hom.map_sup, hi,
    A.map_right_of_surjective P e.bijective.2, A.map_right_of_surjective Q e.bijective.2,
    ← left_map, ← old_map, weave]

end OAI.NumberTheory.BSD.Cat.Ambient
