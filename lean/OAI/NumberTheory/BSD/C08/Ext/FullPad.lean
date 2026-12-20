module

public import OAI.NumberTheory.BSD.C08.Ext.SyncPose
public import OAI.NumberTheory.BSD.C12.Diag.Core
import OAI.NumberTheory.BSD.C03.Place.ShiftSlope
public import OAI.NumberTheory.BSD.Prob.Law.Dirac
import OAI.NumberTheory.BSD.Cat.Neutral.Semistable
import OAI.NumberTheory.BSD.C03.Slope.Crop
import OAI.NumberTheory.BSD.C03.Slope.Law
import OAI.NumberTheory.BSD.Prob.Degree.Law
import OAI.NumberTheory.BSD.Cat.Ultra.LimitMore

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj Filter Topology OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.Deck

variable {G : PhaseGroup} (D : Deck G)
variable {I : Type} {u : Ultrafilter I}

/-- Data for a vertical padding line with shift sequence `b` and limiting slope
`t` at the identity. -/
structure FullPad (r : BareRate u) (C : I → D.A.Bundle) (U : ∀ i, (C i).Cut)
    (b : I → ℝ) (t : ℝ) : Prop where
  code (i) : D.Code (C i) (U i)
  rank : Tendsto (fun i => (C i).rank) u (𝓝 1)
  tiny : r.Tiny (fun i => (C i).rank - len (U i))
  centered : Tendsto (fun i => (((C i).D.lawOn (U i)).shift (b i - t)).absMean) u (𝓝 0)

namespace FullPad

variable {D} {r : BareRate u} {C : I → D.A.Bundle} {U : ∀ i, (C i).Cut}
variable {b : I → ℝ} {t : ℝ}
variable (p : D.FullPad r C U b t)
include p

theorem len_lim : Tendsto (fun i => len (U i)) u (𝓝 1) := by
  simpa using p.rank.sub p.tiny.tendsto

theorem sync : D.Sync r .ver C (fun i => D.tr (C i) (U i)) := by
  refine Sync.ver (r.of_tendsto p.rank) ?_ ?_ ?_
  · simpa only [D.tr_one (p.code _)] using p.code
  · intro i z; rw [D.tr_one (p.code i)]
  · refine ⟨fun _ => ⊤, fun i => (p.code i).neutral.clear_top, ?_⟩
    exact p.tiny.congr (Eventually.of_forall fun i => by
      dsimp only
      rw [D.tr_one (p.code i)]
      rw [dist_eq_d1, d1_eq, gap_eq, gap_eq, inf_top_eq, top_inf_eq, sub_self, zero_add]
      rfl)

theorem tendsto_law :
    Tendsto (fun i => ((C i).D.lawOn (U i)).shift (b i)) u (𝓝 (Law.dirac t)) := by
  apply Law.tendsto_dirac_iff.mpr
  constructor
  · refine p.len_lim.congr fun i => ?_
    rw [Law.mass_shift]
    exact ((C i).closed_D.mass_lawOn (p.code i).good).symm
  · simpa only [Law.shift, mul_assoc, ← Law.dirac_add, ← sub_eq_add_neg] using p.centered

@[implicit_reducible] def base (i : I) (z : Z G) : D.A.Bundle :=
  (C i).sub (D.tr (C i) (U i) z) (p.sync.good i z)

theorem tendsto_law_base (z : ZSeq I G) :
    Tendsto (fun i => (p.base i (z i)).law.shift (b i * (z i : Z G).freq)) u
      (𝓝 (Law.dirac ((z.lim u).freq * t))) := by
  rw [← Law.scale_dirac]
  refine (p.tendsto_law.law_scale ((Z.continuous_freq.tendsto _).comp
    (z.tendsto_lim u))).congr fun i => ?_
  unfold base
  rw [AC.Bundle.law_sub, D.lawOn_tr (p.code i), Law.scale_shift,
    mul_comm (b i)]
  rfl

open AC Bundle.Pose

def val (i : I) (z : Z G) : D.A.Bundle :=
  D.v.tw (b i * z.freq) (p.base i z)

theorem exists_fiber_link {A : AC} [A.Tensor]
    (tr : AC.Transport u (fun _ => D.A) A) {Y : A.G.Obj}
    (ℓ : tr.G.Link (fun i => (C i).fiber) Y) (z : ZSeq I G) :
    Nonempty (tr.G.Link (fun i => (p.val i (z i)).fiber) Y) := by
  let W i := D.tr (C i) (U i) (z i)
  have hy := tendsto_nhds_unique (tr.limit.tendsto_vol_one ℓ) p.rank
  have hw := tendsto_nhds_unique (tr.limit.tendsto_len_one (ℓ.rel_cut W))
    (p.len_lim.congr fun i => (D.len_tr (p.code i) _).symm)
  have rk : (ℓ.cut W).incl.rk = Y.vol := by rw [Cut.rk_incl, hw, hy]
  let e : (ℓ.cut W).sub ≅ₒ Y := ⟨_, (ℓ.cut W).incl_injective, Hom.rk_eq_tgt.mp rk⟩
  exact ⟨(ℓ.sub (ℓ.rel_cut W)).relink e⟩

def pose (i : I) (z : Z G) : (C i).Pose (p.base i z) :=
  (full (C i)).sub _ (p.sync.good i z)

theorem pose_lo (i) (z) : (p.pose i z).lo = ⊥ := by
  rw [pose, Bundle.Pose.sub_lo, full_lo]

theorem syncPose : D.SyncPose r .ver p.pose := by
  refine p.sync.base.full.sub ?_
  exact p.sync.congr fun _ _ => (full_pre ..).symm

theorem tendsto_law_val (z : ZSeq I G) :
    Tendsto (fun i => (p.val i (z i)).law) u
      (𝓝 (Law.dirac ((z.lim u).freq * t))) := by
  simpa only [val, AC.BarePlace.law_tw, D.v_n, one_mul] using p.tendsto_law_base z

end FullPad

namespace Screen
open AC

variable {D} (s : D.Screen I)
variable {C : I → D.A.Bundle} {U : ∀ i, (C i).Cut}
variable {b : I → ℝ} {t : ℝ} {Y : s.B.G.Obj}

/-- Produce a padding diagram. -/
theorem exists_fullPad (p : D.FullPad s.rate C U b t)
    (ℓ : s.tr.G.Link (fun i => (C i).fiber) Y) :
    ∃ r : s.Rep .ver Y, r.Valid b ∧
      (∀ z, (r.bundle z).Semistable ((z.lim s.u).freq * t)) ∧
      (∀ z, (r.bundle z).rank = 1) ∧
      r.amb = C ∧ ∀ i z, (r.pose i z).lo = ⊥ := by
  have hy := tendsto_nhds_unique (s.tr.limit.tendsto_vol_one ℓ) p.rank
  have hout (z : ZSeq I G) :
      ∃ out : s.B.RawForm Y, Nonempty (s.tr.Link (fun i => p.val i (z i)) out.bundle) := by
    obtain ⟨f⟩ := p.exists_fiber_link s.tr ℓ z
    have h : UI s.u (fun i => p.val i (z i)) := (p.tendsto_law_val z).law_ui
    let c := s.tr.C.root (s.tr.adm_ui h)
    exact ⟨(s.tr.image h c f).raw, ⟨s.tr.imageLink h c f⟩⟩
  choose out h using hout
  let r : s.Rep .ver Y := {
    amb := C
    val := p.val
    base i z := (p.base i z).raw
    pose := p.pose
    out := out
    link z := Classical.choice (h z)
    sync := p.syncPose
  }
  have hr (z) : (r.bundle z).rank = 1 := hy
  refine ⟨r, ⟨fun _ i z => D.v.form_tw _ (p.base i z)⟩, fun z => ?_, hr, rfl, p.pose_lo⟩
  rw [Bundle.semistable_iff_law, hr, Law.amp, Real.toNNReal_one, one_smul]
  exact tendsto_nhds_unique (r.link z).tendsto_law (p.tendsto_law_val z)

end Screen
end OAI.NumberTheory.BSD.Deck
