module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dress.Kanon.Kanon
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SpectatorPair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WeftCoherence

/-!
# Peel implementation: coherence

Proved by a common scene and local coherence.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dress.Kanon

open Log WX
variable {C : Context} {X Y Z : Dress C}

lemma clear_vec {W : WX C} {L M : W.Limb}
    {x : L.wx.Box} {y : M.wx.Box} {z : W.Box} {i : W.α}
    (b : L.PeelBox M x y z)
    (hx : x.Sees i X) (hy : y.Sees i Y) (hz : z.Sees i Z)
    (v : Vec x.sec) (w : Vec y.sec) :
    (knot X Y Z).vec (hx.vec v) (hy.vec w) =
      hz.vec (b.vec hx.blank hy.blank hz.blank v w) :=
  clear hx hy hz b v w

theorem swap (h : Peel X Y Z) (hw : X.cell.w = 1) (i j) :
    (knot X Y Z).vec (X.raw.dot i) (Y.raw.dot j) =
      (knot Y X Z).vec (Y.raw.dot j) (X.raw.dot i) := by
  apply h.scene
  intro W t L M x y z one hx hy hz b
  have b' : M.PeelBox L y x z := .of_peel hy hx hz one b.apart.symm (h.swap hw)
  obtain ⟨v,hv⟩ := hx.dot_sound (hx.sound one) i
  obtain ⟨w,kw⟩ := hy.dot_sound (hy.sound one) j
  rw [← hv, ← kw, clear_vec b hx hy hz, clear_vec b' hy hx hz, b'.vec_swap b]

theorem regauge (h : Peel X Y Z) {g : Gauge Z.raw} (hg : g.Over (C.inBlock Z.support)) :
    knot X Y (Z.regauge g) = (knot X Y Z).post g.hom g.inv := by
  have h' : Peel X Y (Z.regauge g) :=
    ⟨h.x,h.y,h.z.regauge hg,h.disjoint,h.scalar,h.cell⟩
  apply (global h').tight.vec_ext ((global h).tight.post hg.hom_inv hg.inv_hom)
  intro i j
  apply h.scene
  intro W t L M x y z one hx hy hz b
  obtain ⟨v,hv⟩ := hx.dot_sound (hx.sound one) i
  obtain ⟨w,kw⟩ := hy.dot_sound (hy.sound one) j
  rw [← hv, ← kw, Knot.post_vec,
      clear_vec b hx hy (hz.regauge hg), clear_vec b hx hy hz]
  exact hz.vec_regauge hg _

theorem assoc {A B D AB BD ABD : Dress C}
    (hl : Peel A B AB) (hm : Peel B D BD) (hn : Peel AB D ABD) (hp : Peel A BD ABD)
    (d : Disjoint A.support D.support) :
    Knot.Rotates (knot A B AB) (knot B D BD) (knot AB D ABD) (knot A BD ABD) := by
  apply hl.scene_assoc hm hn hp d
  intro W i _ _ _ _ _ u v t s _ _ _ _ _ _ one ha hb hd hx hy hz f k l m r j o
  obtain ⟨_,e⟩ := ha.dot_sound (ha.sound one) r
  obtain ⟨_,e'⟩ := hb.dot_sound (hb.sound one) j
  obtain ⟨_,e''⟩ := hd.dot_sound (hd.sound one) o
  rw [← e, ← e', ← e'', clear_vec f ha hb hx, clear_vec k hb hd hy,
      clear_vec l hx hd hz, clear_vec m ha hy hz, Limb.PeelBox.vec_assoc u v t s f l k m
        _ _ _ _ hy.blank]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dress.Kanon
