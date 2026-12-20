module
public import OAI.NumberTheory.BSD.RADCOM.C05.Couple.Ledger
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Approximation
import OAI.NumberTheory.BSD.RADCOM.C05.Couple.Binary
import OAI.NumberTheory.BSD.RADCOM.C05.Couple.Mark
import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Matched
import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Score

/-!
# Conditioning padded grids

* Subgrid and quotient give a mixture upper-bounding responses
  and balanced scores.
* Conditioning subgrid: compute marker fraction and portion in
  terms of the subgrid.
* Conditioning preserves padding; conclude service.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05
open OAI.NumberTheory.HeckeWeil.AR Sheet Couple
open scoped Classical

variable {k : Kinds} {L R Z : Slot k} {s : Shape k}
  {T : Tower} {C : Sheet} {m n : ℝ} {D : Duo T}

namespace Grid

variable {W V : Grid T C} {U : Face → HMat ℕ → C.Cut}

private theorem weight {m n x y z : ℝ} (p : 0 < m)
    (h : m*x ≤ n*y + (m-n)*z) :
    x ≤ (n/m)*y + (1-n/m)*z := by
  apply le_of_mul_le_mul_left _ p
  rwa [mul_add, ← mul_assoc, mul_div_cancel₀ _ p.ne', ← mul_assoc m, mul_sub, mul_one,
    mul_div_cancel₀ _ p.ne']

variable [Ambient C] [HMat.RegionTheory]

theorem StableGrid.rebase (u : W.StableGrid L.shape false n U) (h : L.Same R) :
    W.StableGrid R.shape false (n * L.width.relDelta R.width) U where
  toStable := by rw [← h.shape.dom]; exact u.toStable
  sub := u.sub.rebase h.shape

theorem StableGrid.after (u : W.StableGrid (L+R).shape false n U)
    (i : (L+R).Independent) :
    (W.after L).StableGrid R.shape false n
      (fun F A => U (L.anchor ∪ F) (L.width+A)) := by
  have z := u.freeze i.apart i.left.point L.valid_width
  rwa [i.left.cap,mul_one] at z

variable [T.Laws] [SectionsTheory]

theorem IsGrid.dens_vol (g : W.IsGrid L.shape false m) (i : L.Independent) :
    m * W.dens L = W.vol L.shape ∅ L.width := by
  rcases eq_or_ne m 0 with rfl | h
  · exact (zero_mul _).trans ((g.vol_le L.shape.face_empty L.valid_width).trans_eq
      (zero_mul _) |>.antisymm (W.vol_nonneg ..)).symm
  rw [dens, g.massAt i, mul_div_cancel₀ _ h]

namespace StableGrid

theorem estimate
    (u : W.StableGrid Z.shape false n U) (g : W.Runs Z)
    (h : Z.Same (R+L)) :
    let a := n / W.massAt Z
    W.response L R ≤ a * (W.sub U).response L R + (1-a) * (W.quot U).response L R ∧
    ∀ {S : ScoreTest}, S.Balanced L.shape →
      W.scoreAt S L R ≤ a * (W.sub U).scoreAt S L R + (1-a) * (W.quot U).scoreAt S L R := by
  have t := g.change h
  have v := (u.rebase h).after t.ind
  have f := t.after
  have q := v.quot f.toIsGrid
  have e : n * Z.width.relDelta (R+L).width / (W.after R).massAt L = n / W.massAt Z := by
    rw [massAt_after, g.mass_change h, mul_div_mul_right _ _ h.relDelta_pos.ne']
  rw [← e]
  simp only [response, scoreAt, Grid.after, sub_freeze, quot_freeze]
  rw [← Grid.after]
  constructor
  · apply weight f.pos
    rw [f.dens_vol f.ind, v.sub.dens_vol f.ind, q.dens_vol f.ind]
    exact v.vol_le_add f.toIsGrid L.shape.face_empty L.valid_width
  · intro S hs
    rw [v.sub.massAt f.ind, q.massAt f.ind]
    exact weight f.pos (hs.filtration f.toIsGrid v)

theorem mix (u : W.StableGrid L.shape false n U) (g : W.Runs L) :
    Mix W (W.sub U) (W.quot U) L (n/W.massAt L) (1-n/W.massAt L) where
  left := div_nonneg u.sub.mass_nonneg g.pos.le
  right := sub_nonneg.mpr ((div_le_one g.pos).mpr
    (sub_nonneg.mp (u.quot g.toIsGrid).mass_nonneg))
  sum := add_sub_cancel ..
  response h := (u.estimate g (by rw [add_comm]; exact h)).1
  score h := (u.estimate g (by rw [add_comm]; exact h)).2

theorem cut_piece (u : W.StableGrid L.shape false n U) (g : W.Runs L) :
    len (W.sectionCut L ⊓ U L.anchor L.width) = n * (W.sub U).dens L := by
  rw [u.sub.dens_vol g.ind, ← u.sub.cut_len g.ind, sectionCut, evalAt,
    ← u.map_im_res g.toIsGrid g.ind.critical.large L.valid_width]
  exact (W.incl_mono ..).len_map (u.sub.cut_le g.ind)

theorem portion
    (u : (W.after L).StableGrid R.shape false n U)
    (g : W.Runs (L+R)) (r : W.Reads L R.shape D U) :
    (W.after R).fraction L D = n / (W.after L).massAt R ∧
      W.portion L R D = n / (W.after L).massAt R * ((W.after L).sub U).dens R := by
  have i := g.ind.right
  have e : U R.anchor R.width = (W.after R).markedCut L D :=
    r.point i.point R.valid_width
  constructor
  · rw [fraction, ← e, u.len_eq i.node R.valid_width, i.cap, mul_one,
      massAt_after, massAt_after, add_comm]
  · rw [Grid.portion, g.len_piece, ← e, u.cut_piece g.after, massAt_after, div_mul_eq_mul_div]

theorem frozen_portion
    (u : (W.after L).StableGrid (R+Z).shape false n U)
    (g : W.Runs (L+(R+Z))) (r : W.Reads L (R+Z).shape D U) :
    ((W.after Z).after R).fraction L D = n / (W.after L).massAt (R+Z) ∧
      (W.after Z).portion L R D = n / (W.after L).massAt (R+Z) *
        ((W.after L).sub U).response R Z := by
  rw [add_comm R Z] at u g r ⊢
  have i := g.ind.right
  have v := u.after i
  rw [after_comm] at v
  have f := r.freeze i.apart i.left.point Z.valid_width
  rw [add_left_comm] at g
  have h := v.portion g.after f
  rw [after_comm W Z L, massAt_after] at h
  simp only [response, Grid.after, sub_freeze]
  exact h

end StableGrid

/-! ## Tensoring the marked cut -/

variable [VolumeTheory]

theorem Iso.map_markedCut {X : C.Ob} {f}
    (i : (W.tensorRight X).Iso (L.shape.dom false) V f)
    (g : W.Sound L) (h : V.Sound L) (d : D.Fits L) :
    (f L.anchor L.width).map (W.markedCut L D * X.full) = V.markedCut L D := by
  have p := g.ind.node
  have a := L.valid_width.sub_mark d.allows
  have e : (f L.anchor _).map (W.atNode _ _ _ * X.full) = V.atNode _ _ _ :=
    i.map_im_res_tensorRight g.toIsGrid h.toIsGrid L.shape.face_empty p
      (Face.refines_empty _) a
  rw [markedCut, evalAt, g.image_marked p L.valid_width d.toValid,
    markedCut, evalAt, h.image_marked p L.valid_width d.toValid,
    Cut.sup_mul_cut, Arr.map_sup]
  have t {z} (hz : z ∈ T.H D.grade) :
      (f L.anchor L.width).map
        ((W.mark L.anchor D.grade (L.width-D.grade) z).map
          (W.atNode L.shape L.anchor (L.width-D.grade)) * X.full)
        = (V.mark L.anchor D.grade (L.width-D.grade) z).map
          (V.atNode L.shape L.anchor (L.width-D.grade)) := by
    have m := i.mark p a d.allows hz
    rw [sub_add_cancel, tensorRight_mark] at m
    rw [← Arr.map_mul_id _ le_rfl, ← Arr.map_comp, m, Arr.map_comp, e]
    rw [((g.mark p).on a d.allows hz).src]
    exact g.atNode_le p a
  rw [t d.left, t d.right]

end Grid

/-! ## Matching across padding levels -/

namespace PadGrid

open Grid

variable {W Y : PadGrid T C} {p a b : Finset ℕ}
  {U : Finset ℕ → Face → HMat ℕ → C.Cut} {P Q : Face} {A B : HMat ℕ}

variable [Ambient C] [T.Laws] [HMat.RegionTheory] [SectionsTheory] [VolumeTheory]

namespace Sound

variable (g : W.Sound p Y (L+R)) (d : D.Fits L)
include g

omit [T.Laws] [SectionsTheory] [VolumeTheory] in
theorem with_level (ha : a ⊆ p) :
    ∃ S : Slot k, R.shape + k.coord a = S.shape ∧ (W.grid a).Sound (S+L) := by
  have z := g.level ha
  rw [add_assoc, add_comm L] at z
  exact ⟨_, by simp, z⟩

include d

theorem matched
    (reads : ∀ {a}, a ⊆ p → (W.grid a).Reads L (R.shape + k.coord a) D (U a))
    (ha : a ⊆ p) (hb : b ⊆ p) (disj : Disjoint a b)
    (hp : (R.shape + k.coord a).Point P) (hq : (k.coord b).Point Q)
    (u : (R.shape + k.coord a).Valid false A) (v : (k.coord b).Valid false B) :
    (W.after L).Match Y U a b P Q A B := by
  have r := g.right ha hb disj hq v
  have hab := Finset.union_subset ha hb
  have hpq : (R.shape + k.coord (a ∪ b)).Point (P ∪ Q) := by
    rw [k.coord_union disj, ← add_assoc]
    exact (g.after.apart.padding ha hb disj).point hp hq
  have uv : (R.shape + k.coord (a ∪ b)).Valid false (A+B) := by
    rw [k.coord_union disj, ← add_assoc]
    exact u.add_add v
  rw [Match, PadGrid.after, freeze_mul, (reads ha).point hp u, (reads hab).point hpq uv,
    Finset.union_comm L.anchor, add_comm L.width]
  obtain ⟨_,e,x⟩ := g.with_level ha
  obtain ⟨_,h,y⟩ := g.with_level hab
  rw [e] at hp u
  rw [h] at hpq uv
  rw [Slot.shape_add, add_assoc, e, add_comm] at r
  have i := r.freeze (x.ind.apart.dom_freeze hp (u.mono (Shape.fits_add_left ..)))
  rw [tensorRight_freeze, Grid.freeze_freeze, Finset.union_comm Q, add_comm B] at i
  exact i.map_markedCut (x.freeze hp u) (y.freeze hpq uv) d

theorem condition :
    ∃ n U, (W.after L).StableGrid R.shape p Y n U ∧
      W.ground.Reads L R.shape D (U ∅) := by
  have level (a : Finset ℕ) (ha : a ⊆ p) :
      ∃ U, (∃ n, ((W.after L).grid a).StableGrid (R.shape + k.coord a) false n U) ∧
        (W.grid a).Reads L (R.shape + k.coord a) D U := by
    obtain ⟨_,e,x⟩ := g.with_level ha
    rw [e]
    obtain ⟨_,_,u,h⟩ := x.flip.exists_reads d
    exact ⟨_,⟨_,u⟩,h⟩
  choose! U stable reads using level
  have ex : ∃ n, (W.after L).StableGrid R.shape p Y n U := by
    refine g.after.stableGrid_of_match g.after.apart g.trail.toTail (fun a ha => stable a ha) ?_
    intro a b ha hb disj
    obtain ⟨P,hp,-⟩ := (R.shape + k.coord a).exists_point
    obtain ⟨Q,hq,-⟩ := (k.coord b).exists_point
    exact ⟨_,_,_,_,hp,hq,.zero,.zero,g.matched d (reads _ ·) ha hb disj hp hq .zero .zero⟩
  obtain ⟨_,u⟩ := ex
  exact ⟨_,_,u,by simpa [ground] using reads _ (Finset.empty_subset p)⟩

end Sound
end PadGrid

namespace Couple
open Grid

public theorem condition [HMat.RegionTheory] [SectionsTheory] [VolumeTheory] :
    Conditioning where
  unit g := g.unit
  condition {_} _ {_} _ {W Y} _ {L R Z} {p} g _ d := by
    rw [add_assoc] at g
    obtain ⟨n,U,u,h⟩ := g.condition d
    have v := u.level (Finset.empty_subset p)
    rw [Kinds.coord_empty,add_zero] at v
    change (W.ground.after L).StableGrid _ _ _ _ at v
    have t := g.toSound.after
    refine ⟨(W.after L).sub Y U, (W.after L).quot Y U, _,_,
      v.mix g.ground.after, ?_, ?_, v.frozen_portion g.ground h⟩
    · rw [div_pos_iff_of_pos_right g.ground.after.pos]
      exact (t.sub t.apart t.trail.toTail u).runs t.ind t.apart t.trail
    · rw [sub_pos, div_lt_one g.ground.after.pos]
      intro hn
      exact (t.quot t.apart t.trail.toTail u).runs t.ind t.apart t.trail (sub_pos.mpr hn)

end Couple
end OAI.NumberTheory.BSD.RADCOM.C05
