module

public import OAI.NumberTheory.Langlands.Wires.RunPort
public import OAI.NumberTheory.Langlands.WireTransverse
import OAI.NumberTheory.Langlands.Active.ActiveBasic
import OAI.NumberTheory.Langlands.Wires.Lattice
import OAI.NumberTheory.Langlands.Length.Sec
import OAI.NumberTheory.Langlands.RankPP.Transport
import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-!
# Rectangular independence for passive split cuts

Suppose a cut at a controlled porthole has empty support and is the
image of a wire embedded as a direct summand by an *active* arrow.
Then it has independent rectangle rank against every other cut. We move
the presentation by a split injection to fresh support, away from the
support of the other cut. Then that other cut and its cylinders do not
interfere with the presentation.

In particular, at a width of a running system, this applies to passive cuts
flat at that width.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

universe u

namespace Porthole

variable {K C : Ac.{u}} [Tensor K] [Abel C] [Measured C]
    {F : AF K C} (p : Porthole F)
    {S : Store} (D : p.ten.Controller S)
    {Y Z : K} (i : Mor (F Y) (F Z))

theorem lcyl_range (X : K) :
    p.ten.lcyl X i.range = ((p.active.wl X i).range : Sb (F (X ⊗ₒ Z))) := by
  change (F.map (tBraid Z X).hom).push (p.ten.cylSb X i.range) = (p.ten.active.wl X i).range
  rw [Active.wl, ← Mor.push_top, TensorPP.cyl_push,
    show p.ten.cylSb X (⊤ : Sb (F Y)) = ⊤ from p.ten.cyl_top _,
    Mor.push_top, ← Mor.range_seq, tBraid_inv]
  exact ((F.iso (tBraid X Y)).hom_epic.range_seq _).symm

/-- A split presentation computes the rectangle against any cut disjoint
in storage. -/
theorem rectangle_apart {X : K} (a : Sb (F X))
    (g : Mor (F Z) (F Y)) (e : i ≫ₐ g = aid _)
    {r t} (ha : D.Supports r a) (hi : D.stored.Supports t i)
    (hg : D.stored.Supports t g) (hd : Disjoint r t) :
    p.ten.rect a i.range = (p.ten.active.wl X i).push (p.ten.cylSb Y a) := by
  have he : (p.ten.active.wl X i).pull (p.ten.cylSb Z a) = p.ten.cylSb Y a := by
    refine le_antisymm ?_ (Mor.push_le_iff.mp (D.apart ha hi hd))
    refine le_trans (Mor.pull_mono _ (Mor.push_le_iff.mp (D.apart ha hg hd))) ?_
    rw [← Mor.seq_pull, ← Active.wl_seq, e, Active.wl_aid, Mor.aid_pull]
  rw [← he, Mor.push_pull]
  unfold TensorPP.rect
  rw [p.lcyl_range]
  rfl

theorem rank_rect_apart {X : K} (a : Sb (F X))
    (g : Mor (F Z) (F Y)) (e : i ≫ₐ g = aid _)
    {r t} (ha : D.Supports r a) (hi : D.stored.Supports t i)
    (hg : D.stored.Supports t g) (hd : Disjoint r t) :
    rk (p.sys.ten.rect (p.tag a) (p.tag i.range)) =
      rk (p.tag a) * rk (p.tag i.range) := by
  have m : i.Monic := Mor.Monic.of_seq (g := g) (by rw [e]; exact (IsoA.refl _).hom_monic)
  have m' : (p.ten.active.wl X i).Monic :=
    Mor.Monic.of_seq (g := p.ten.active.wl X g) (by
      rw [← Active.wl_seq, e, Active.wl_aid]; exact (IsoA.refl _).hom_monic)
  change (len _).sb (p.ten.rect a i.range) / p.W = _
  rw [p.rectangle_apart D i a g e ha hi hg hd, (len _).sb_push_monic m', p.sz,
    rk_tag, rk_tag]
  have he : (len _).sb i.range = len _ (F Y) := Length.rk_monic _ m
  rw [he, mul_div_right_comm]

/-- A cut supported on bottom, split-mono represented by a wire, is flat. -/
theorem flat_of_split (g : Mor (F Z) (F Y)) (e : i ≫ₐ g = aid _)
    (hi : D.Supports ⊥ i.range) :
    p.sys.Flat (p.tag i.range) := by
  intro X a
  rw [← p.sys.ten.braid_rect a, p.sys.rk_map_hom, mul_comm]
  obtain ⟨r,hr,ha⟩ := (D.storage X).exists_tiny' a
  obtain ⟨m,hm⟩ := S.fresh 1 hr
  have he : (D.stored.move m i).range = i.range := by
    have : (D.run m).wireSb i.range = i.range := hi.fix (by
      intro r h
      rw [le_bot_iff.mp h, S.act_bot, S.act_bot])
    rw [← Mor.push_top, RawPP.Hom.wireSb_push, RawPP.Hom.wireSb_top,
      Mor.push_top, Mor.push_top] at this
    exact this
  rw [← he]
  apply rank_rect_apart p D _ a (D.stored.move m g)
    _ (@ha) (D.stored.supports_move m i) (D.stored.supports_move m g)
  · exact disjoint_sdiff_self_right.mono_right hm
  · rw [← Stored.move_seq, e, Stored.move_aid]

end Porthole

namespace Wires.Running

variable {N C : Ac.{u}} [Tensor N] [Abel C] [Depths C] [Measured C]
  [ExtensionKit.{u,u}] {W : Wires N C} [W.Rich]
  {S : Store} (R : W.Running S)

theorem flat_port {d : ℝ} (hd : 0 < d) {X : N} (a : Sb (W.eval d X))
    (hs : (R.controller d).Supports ⊥ a) (hf : (len C).Flat d a.obj) :
    (R.port hd).sys.Flat ((R.port hd).tag a) := by
  have := W.depthBounded
  obtain ⟨Y,hY⟩ := W.has_rank _ ((len C).profile_nonneg a.obj 0)
  obtain ⟨e⟩ := W.iso_eval_of_flat Y hf hY
  obtain ⟨g,hg⟩ := W.injective (W.killed_eval d X) a.incl_monic e.inv
  have h : (e.hom ≫ₐ a.incl).range = a := by
    rw [e.hom_epic.range_seq, Sb.range_incl]
  rw [← h]
  apply (R.port hd).flat_of_split (R.controller d) _ g
  · rw [Mor.seq_assoc, hg, e.hom_inv]
  · rwa [h]

end Wires.Running
end OAI.NumberTheory.Langlands
