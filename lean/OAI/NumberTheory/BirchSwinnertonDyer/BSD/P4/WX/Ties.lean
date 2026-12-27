module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VP.KnotTensor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.PeelBox
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb.Weft
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Box.CapturesG.CaptureVec
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.IntRectRank

/-!
# Knot coordinates in a window

A knot is tied by the spectator comparison of a sighting triple
if compatible on section vectors. For actual captures the comparison
of section objects has coordinates in VP; these give a tight knot at
each index, the unique tight one tied by this sighting.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open P2 Log _root_.CategoryTheory CategoryTheory

variable {C : Context} {W : WX C} {g : Glass C.R} {i : W.α}

namespace Box.SeesG
variable {x : W.Box} {X : Dress C}

/-- Projected columns are visible at sound sightings (clear coefficients). -/
lemma dot_sound (h : x.Sees i X) (hx : x.Sound) (a) :
    ∃ v, h.vec v = X.raw.dot a :=
  h.mem_vec hx (h.raw_over.dot a)

/-- Also after coefficient push in singleton windows (where the
integral sighting/group is automatically available). -/
lemma dot (h : x.SeesG g i X) (one : Subsingleton W.α) (a) :
    ∃ v, h.vec v = (X.rawG g).dot a := by
  have k := h.valid.sees X ⟨one,h.subset⟩ h.addr
  obtain ⟨v,hv⟩ := k.dot_sound (k.sound one) a
  exact ⟨x.pushVec g v, (k.vec_more g v).trans (congrArg (Vec.push g.push) hv)⟩

end Box.SeesG

namespace Limb.PeelBox
variable {L M : W.Limb} {x : L.wx.Box} {y : M.wx.Box} {z : W.Box}
variable (b : PeelBox L M x y z)

section
variable {X Y Z : Dress C}
variable (hx : x.SeesG g i X) (hy : y.SeesG g i Y) (hz : z.SeesG g i Z)

include b hx hy hz in
lemma peel : Dress.Peel X Y Z :=
  ⟨hx.valid,hy.valid,hz.valid,
    (b.apart i).mono
      (hx.subset.trans (Set.range_subset_iff.mpr (L.B i).mem))
      (hy.subset.trans (Set.range_subset_iff.mpr (M.B i).mem)),
    by rw [← hy.addr]; exact b.scalar_addr _,
    by rw [← hx.addr, ← hy.addr, ← hz.addr]; exact b.addr _⟩

include hx hy hz in
lemma of_peel (one : Subsingleton W.α) (a : L.Apart M)
    (h : Dress.Peel X Y Z) : PeelBox L M x y z :=
  .of_addr one a i (by rw [hy.addr,h.scalar]) (by rw [hx.addr,hy.addr,hz.addr,h.cell])

def Ties (K : Knot (X.rawG g) (Y.rawG g) (Z.rawG g)) : Prop :=
  ∀ v w, K.vec (hx.vec v) (hy.vec w) = hz.vec (b.vec hx.blank hy.blank hz.blank v w)

end

section
variable {X Y Z : W.α → Dress C}
variable (hx : x.CapturesG g X) (hy : y.CapturesG g Y) (hz : z.CapturesG g Z)

/-- The tensor isomorphism of captured representatives. -/
def vpIso : (b.apart.tensorG g).obj hx.vp hy.vp ≅ hz.vp :=
  (hx.rep.day hy.rep _).sendIso hz.rep (b.iso hx.sound.blank hy.sound.blank hz.sound.blank)

lemma vpIso_rel :
    (hx.rep.day hy.rep _).Rel hz.rep
      (b.iso hx.sound.blank hy.sound.blank hz.sound.blank).hom (b.vpIso hx hy hz).hom :=
  RepBy.rel_send ..

lemma vpIso_vec (v w) :
    (Vec.prod (b.apart.tensorG g) (hx.vec v) (hy.vec w)).ap (b.vpIso hx hy hz).hom =
      hz.vec (b.vec hx.sound.blank hy.sound.blank hz.sound.blank v w) := by
  rw [Box.CapturesG.vec, Box.CapturesG.vec, ← RepBy.vec_day, (b.vpIso_rel hx hy hz).ap_vec]
  rfl

lemma vpIso_ties (j) :
    b.Ties (hx.sees j) (hy.sees j) (hz.sees j) (VP.knot (b.vpIso hx hy hz) j) := by
  intro v w
  rw [← hx.eval_vec, ← hy.eval_vec]
  exact (VP.knot_vec _ _ _ _).trans
    ((congrArg _ (b.vpIso_vec hx hy hz v w)).trans (hz.eval_vec j _))

lemma vpIso_knot {K : Knot ((X i).rawG g) ((Y i).rawG g) ((Z i).rawG g)}
    (tk : K.Tight) (e : b.Ties (hx.sees i) (hy.sees i) (hz.sees i) K) :
    VP.knot (b.vpIso hx hy hz) i = K := by
  apply VP.knot_eq _ tk
  intro v w
  obtain ⟨v,rfl⟩ := hx.vec_surjective v
  obtain ⟨w,rfl⟩ := hy.vec_surjective w
  rw [hx.eval_vec, hy.eval_vec]
  exact (b.vpIso_ties hx hy hz i v w).trans (e v w).symm

private lemma vpIso_exists (j) :
    ∃ K, b.Ties (hx.sees j) (hy.sees j) (hz.sees j) K ∧
      K.Tight ∧ K.Over (g.live (W.support j)) :=
  ⟨_, b.vpIso_ties hx hy hz j,
    VP.knot_tight (b.vpIso hx hy hz) j, VP.knot_over (b.vpIso hx hy hz) j⟩

end

lemma exists_ties {X Y Z : Dress C} (one : Subsingleton W.α)
    (hx : x.SeesG g i X) (hy : y.SeesG g i Y) (hz : z.SeesG g i Z) :
    ∃ K, b.Ties hx hy hz K ∧ K.Tight ∧ K.Over (g.live (W.support i)) :=
  vpIso_exists (X := fun _ => X) (Y := fun _ => Y) b
    (.of_sees (W := L.wx) one hx) (.of_sees (W := M.wx) one hy) (.of_sees one hz) i

end Limb.PeelBox
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
