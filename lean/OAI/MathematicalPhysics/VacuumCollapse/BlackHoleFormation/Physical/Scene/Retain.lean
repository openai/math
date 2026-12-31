module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Scene.Scene
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.VIPhysicalExit
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorCone

/-!
# The retained set

Discard the future in L of the filled cap on the seam. The retained set D
(including Scri) is itself an open past set relative to A.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Scene

set_option autoImplicit false
public section
noncomputable section

open Set Filter Topology
open SmoothBranching.Lor
open scoped Matrix

variable (S : Scene)

@[expose] def D := S.E0 ∪ (S.L \ S.h.future S.L S.cap)
@[expose] def R := S.D ∩ S.W

structure Retain : Prop extends S.Shape where
  closedCap : closure (S.h.future S.L S.cap) ∩ S.L ⊆ S.h.future S.L S.cap
  late : ∀ p, ¬ S.h.reverse.Ray S.L p

lemma EA : S.E ⊆ S.A := subset_union_left
lemma LA : S.L ⊆ S.A := subset_union_right
lemma E0D : S.E0 ⊆ S.D := subset_union_left
lemma RD : S.R ⊆ S.D := inter_subset_left

lemma D_early {x : S.N} (hx : x ∈ S.E) : x ∈ S.D ↔ x ∈ S.E0 :=
  ⟨fun hxD => by
    by_contra hn
    obtain ⟨hl, hf⟩ := hxD.resolve_left hn
    exact hf ⟨x, ⟨⟨hx, hl⟩, hn⟩, .refl hl⟩,
   fun h0 => S.E0D h0⟩

variable {S} {x y : S.N}

namespace Geometry
open SmoothBranching
variable (h : S.Geometry)
include h

lemma goodOn : S.h.GoodOn S.A :=
  let ⟨_, s, hr⟩ := h.nbd; hr.toGoodOn.mono s

lemma normal_bil (hx : x ∈ S.A) (v : V 4) :
    bil (S.h.mat x) (S.normal x) v = (jac S.N line S.Ω x *ᵥ v) 0 :=
  (h.goodOn.good _ hx).toLorentz.bil_raise_left _ _

lemma outflow : S.h.Outflow S.A S.Ω where
  half := h.side
  cd _ hx := (h.cd _ hx).of_le (by decide)
  reg := h.nbd
  exit _ hx hΩ v hv := by
    rw [← h.normal_bil hx]
    have hl := h.light _ ⟨hx, not_lt.mpr hΩ.le⟩
    exact (h.goodOn.good _ hx).bil_causal_time hl.1 hv hl.2.2

lemma pastW [PathTheory] [PushAPI] : S.h.PastSet S.A S.W :=
  fun _ _ hxy hy => (h.outflow.interior_iff.mp <|
    h.outflow.past hxy (h.outflow.mem_interior hxy.right_mem hy)).2

end Geometry

private lemma compl_mem {s : Set S.N} (hx : x ∉ closure s) : sᶜ ∈ 𝓝 x :=
  mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds hx)
    (compl_subset_compl.mpr subset_closure)

namespace Shape
variable (h : S.Shape)
include h

lemma E0A : S.E0 ⊆ S.A := h.subE0.trans S.EA

lemma DA : S.D ⊆ S.A := union_subset h.E0A (sdiff_subset.trans S.LA)
lemma RA : S.R ⊆ S.A := S.RD.trans h.DA

lemma emit_R (d : Bool) : MapsTo (S.emit d) (S.I d) S.R :=
  fun _ ht => ⟨S.E0D (h.emit_mem _ ht).1.1, (h.emit_mem _ ht).2⟩

lemma D_late (hx : x ∈ S.L) : x ∈ S.D ↔ x ∉ S.h.future S.L S.cap := by
  refine ⟨?_, fun hn => .inr ⟨hx, hn⟩⟩
  rintro (hx0|hxl)
  · rintro ⟨z, hz, hzx⟩
    exact hz.2 ((h.acausalG.eq hz.1 ⟨h.subE0 hx0, hx⟩ (hzx.mono S.LA)).symm ▸ hx0)
  · exact hxl.2

lemma pastE0A : S.h.PastSet S.A S.E0 :=
  fun _ _ hxy hy => h.pastE0 (h.pastE.causal hxy (h.subE0 hy)) hy

lemma nhds_notE (hx : x ∈ S.A) (hn : x ∉ S.E) : S.Eᶜ ∈ 𝓝 x :=
  compl_mem (fun he => hn (h.closedE ⟨he, hx⟩))

lemma nhds_notL (hx : x ∈ S.A) (hn : x ∉ S.L) : S.Lᶜ ∈ 𝓝 x :=
  compl_mem (fun he => hn (h.closedL ⟨he, hx⟩))

lemma hitsG {p : ℝ → S.N} {a b : ℝ} (hab : a ≤ b)
    (cp : ContinuousOn p (Icc a b)) (m : MapsTo p (Icc a b) S.A)
    (ha : p a ∈ S.E) (hb : p b ∈ S.L) : ∃ t ∈ Icc a b, p t ∈ S.G := by
  obtain ⟨_, ⟨t, ht, rfl⟩, he, hl⟩ := isPreconnected_closed_iff.mp
    (isPreconnected_Icc.image _ cp) _ _ isClosed_closure isClosed_closure
    (m.image_subset.trans (union_subset_union subset_closure subset_closure))
    ⟨_, ⟨_, left_mem_Icc.mpr hab, rfl⟩, subset_closure ha⟩
    ⟨_, ⟨_, right_mem_Icc.mpr hab, rfl⟩, subset_closure hb⟩
  exact ⟨t, ht, h.closedE ⟨he, m ht⟩, h.closedL ⟨hl, m ht⟩⟩

variable [PathTheory]

lemma causalL (hxy : S.h.Causal S.A x y) (hx : x ∈ S.L) : S.h.Causal S.L x y :=
  (h.futureL.causal hxy.reverse hx).of_reverse

lemma chronL (hxy : S.h.Chron S.A x y) (hx : x ∈ S.L) : S.h.Chron S.L x y :=
  hxy.restrict h.goodOn (fun _ hxz _ => h.futureL hxz.reverse hx)

lemma causal_split (hxy : S.h.Causal S.A x y) (hx : x ∈ S.E) (hy : y ∈ S.L) :
    ∃ z ∈ S.G, S.h.Causal S.E x z ∧ S.h.Causal S.L z y := by
  obtain ⟨p, hp, m, rfl, rfl⟩ := hxy
  obtain ⟨t, ht, hm⟩ := h.hitsG zero_le_one hp.continuousOn m hx hy
  exact ⟨_, hm,
    h.pastE.causal (hp.causal_of_le m ht.1 (Icc_subset_Icc_right ht.2)) hm.1,
    h.causalL (hp.causal_of_le m ht.2 (Icc_subset_Icc_left ht.1)) hm.2⟩

lemma pastD : S.h.PastSet S.A S.D := by
  rintro x y hxy (hy | ⟨hy, hn⟩)
  · exact S.E0D (h.pastE0A hxy hy)
  · rcases hxy.left_mem with hx | hx
    · obtain ⟨z, hz, hxz, hzy⟩ := h.causal_split hxy hx hy
      refine S.E0D (h.pastE0 hxz ?_)
      by_contra hz0
      exact hn ⟨z, ⟨hz, hz0⟩, hzy⟩
    · exact .inr ⟨hx, fun hz => hn ((h.causalL hxy hx).mem_future hz)⟩

lemma pastR [PushAPI] : S.h.PastSet S.A S.R :=
  fun _ _ hxy hy => ⟨h.pastD hxy hy.1, h.pastW hxy hy.2⟩

end Shape

namespace Retain
variable (h : S.Retain)
include h

lemma nhdsD (x) (hx : x ∈ S.D) : S.D ∈ 𝓝[S.A] x := by
  have he : ∀ᶠ y in 𝓝 x, y ∈ S.E → y ∈ S.E0 := by
    by_cases hxe : x ∈ S.E
    · exact eventually_nhdsWithin_iff.mp (h.nhdsE0 _ ((S.D_early hxe).mp hx))
    · exact mem_of_superset (h.nhds_notE (h.DA hx) hxe)
        fun _ hn hy => (hn hy).elim
  have hl : x ∉ closure (S.h.future S.L S.cap) := by
    intro hc
    have hxl := h.closedL ⟨closure_mono S.h.future_subset hc, h.DA hx⟩
    exact (h.D_late hxl).mp hx (h.closedCap ⟨hc, hxl⟩)
  refine eventually_nhdsWithin_iff.mpr ?_
  filter_upwards [he, compl_mem hl] with _ he' hl'
  exact Or.imp he' (fun hy => ⟨hy, hl'⟩)

lemma outD : S.h.Outflow S.D S.Ω :=
  h.outflow.restrict h.DA h.nhdsD

lemma openR : IsOpen S.R := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  exact inter_mem (mem_interior_iff_mem_nhds.mp (h.outD.mem_interior hx.1 hx.2))
    ((h.cd _ (h.RA hx)).continuousAt (lt_mem_nhds hx.2))

lemma regularR : S.g.Regular 40 S.R :=
  h.regular.mono h.openR (inter_subset_inter_left _ h.DA)

end Retain

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Scene
