module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Unfold
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Soften
import OAI.ArithmeticGeometry.Langlands.BareProduct.BareScore
import OAI.NumberTheory.Langlands.CAT0Sector
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ApartBasic

/-!
# Sector inequalities from ordinary potential change and sweep
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

open ArithmeticIntersections.Packet _root_.Filter _root_.Topology

namespace Fam

open Langlands

variable {D : DivSys} {F : Fam D} [Scene F]
  {x y z : Score2 F.Generic}

theorem apart_add (h : Apart x y) (k : Apart x z) : Apart x (y+z) :=
  (h.prod k).map (fun p => p.1+p.2) fun g => (Score2.smul_add g y z).symm

variable (s : F.SweepFacts)

include s in
theorem add_square (a : Apart x y) (b : Apart x z) (c : Apart y z) :
    x+z + (y+z) = x+y + dilate 2 z := by
  have t : z+z = dilate 2 z := by
    rw [← Score2.coneAdd_eq, coneAdd, interp_self]
  have e : z+(y+z) = y+(z+z) := by rw [add_comm, s.bare.assoc (c.prod c)]
  rw [s.bare.assoc (b.prod (apart_add a b)), e,
    ← s.bare.assoc (a.prod (apart_add b b)), t]

variable [F.Sound] [RRAPI] [Degree.EnergyAPI.{0}] [Degree.GridAPI.{0}]

include s in
theorem sweep_sector (a : Apart x y) (b : Apart x z) (c : Apart y z)
    (hx : F.BothSmooth x) (hy : F.BothSmooth y) (hz : F.BothSmooth z) (i) :
    F.free.pot i (x+z + (y+z)) = F.free.pot i (x+z) + F.free.pot i (y+z) := by
  have t : Apart (x+y) (dilate 2 z) :=
    apart_scale (apart_add b.symm c.symm).symm 2
  rw [add_square s a b c,
    (s.tensor t (s.regular a hx hy) (hz.dilate _) i).1,
    F.free.pot_dilate i z (by norm_num),
    (s.tensor a hx hy i).1, (s.tensor b hx hz i).1, (s.tensor c hy hz i).1]
  ring

variable [OrdinaryAPI] [Scope.SunAPI]
  {d : D} (hd : 0 ≤ d) {i} (hm : 0 < D.deg d i)
  (p : (F.axisScope d F.free i).Room)

include hd hm in
omit [Scene F] in
theorem J_add_le (hx : x ∈ (F.free.pot i).dom) (hy : y ∈ (F.free.pot i).dom)
    (eq : F.free.pot i (x+y) = F.free.pot i x + F.free.pot i y) :
    (F.axisScope d F.free i).J x p + (F.axisScope d F.free i).J y p ≤
      (F.axisScope d F.free i).J (x+y) p := by
  have c := (F.ord.concave hd F.free i p).2 hx hy
    (by norm_num : 0 ≤ (1:ℝ)/2) (by norm_num)
  rw [← Score2.coneAdd_eq, coneAdd] at eq ⊢
  rw [F.free.pot_dilate i _ (by norm_num)] at eq
  rw [(F.valid_axisScope hd F.free hm).sf.J_dilate _ _ (by norm_num)]
  apply le_of_mul_le_mul_left _ hm
  linarith

include s hd hm

private theorem sector_joint (a : Apart x y) (b : Apart x z) (c : Apart y z)
    (hx : F.BothSmooth x) (hy : F.BothSmooth y) (hz : F.BothSmooth z) :
    let R := F.axisScope d F.free i
    R.J (x+z) p + R.J (y+z) p ≤ R.J (x+y + dilate 2 z) p := by
  rw [← add_square s a b c]
  obtain ⟨_,rx⟩ := s.regular b hx hz i
  obtain ⟨_,ry⟩ := s.regular c hy hz i
  exact J_add_le hd hm p rx.mem ry.mem
    (sweep_sector s a b c hx hy hz i)

private theorem axis_build [AxisAPI] [ReserveAPI] :
    (F.axisScope d F.free i).Unfolds where
  sector {x y z} a b c p := by
    have j := ((F.valid_axisScope hd F.free hm).sf.lip_J_left p).continuous
    have add {u v : ℝ → Score2 F.Generic} {x y}
        (t : Tendsto u (𝓝[>] 0) (𝓝 x)) (t' : Tendsto v (𝓝[>] 0) (𝓝 y)) :
        Tendsto (fun r => u r + v r) (𝓝[>] 0) (𝓝 (x+y)) := by
      simp_rw [← Score2.coneAdd_eq]
      exact t.coneAdd t'
    have tx := soften_tendsto x
    have ty := soften_tendsto y
    have tz := soften_tendsto z
    refine le_of_tendsto_of_tendsto
      (((j.tendsto _).comp (add tx tz)).add ((j.tendsto _).comp (add ty tz)))
      ((j.tendsto _).comp (add (add tx ty) (tendsto_const_nhds.dilate tz))) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact sector_joint s hd hm p (apart_soften ht a) (apart_soften ht b) (apart_soften ht c)
      (soften_joint ht x) (soften_joint ht y) (soften_joint ht z)

omit s hd hm in
theorem unfoldAPI [AxisAPI] [ReserveAPI] : UnfoldAPI where
  axis s _ _ hd hm := axis_build s hd hm

end Fam

end OAI.NumberTheory.Langlands.BlochKato.Section
