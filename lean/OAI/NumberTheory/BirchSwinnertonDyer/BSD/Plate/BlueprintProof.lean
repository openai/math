module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Blueprint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.MHSResonance
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.MH.IsMHC.Theorem
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SNC.Closed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Construction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.KahlerCompact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Fibered

/-!
# Weight purity via logarithmic residue
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Plate

namespace SNC

open BSD.Common CategoryTheory Filter Set _root_.Topology Topology
open scoped BSD.Common.Analytic

variable {R : Type} [CommRing R] (K : SNC R) (r : R →+* ℂ)
  {L : SNC R} {x : K.X.space.pt r} {y : K.U.space.pt r}

private theorem pure_prismTarget {m} (i : K.Station m) : (K.prismTarget r i).Pure 0 := by
  have := K.station_proj i
  obtain ⟨g⟩ := (K.station i).nonempty_kahler r
  exact (K.siteScene r i).pure_iff_aura.mp g.pure

variable [GoodBase R]

/-- The logarithmic graded layer is pure. -/
theorem pure_broadcast (m) : ((K.broadcast r).band m).Pure m := by
  let := K.D.anyOrder
  exact (K.prism r m).pure (K.clear r) (K.pure_prismTarget r)

/-- For a diagram with compactification,
the direct-image model gives a mixed Hodge complex. -/
theorem Cadence.isMHC (D : Dia (SNC R)) : ((mh r).eval D).IsMHC :=
  isMHC_of_band r D fun i => (D.X i).pure_broadcast r

end SNC

end BSD.Plate

/-!
# Bounds for printed structures
-/

namespace BSD.Plate

namespace DG.Print.Vivid

variable {A B : DG} [Module ℂ A] [A.Linear ℂ] [Module ℂ B] [B.Linear ℂ]
    {P : Print A B} (h : P.Vivid)
include h

theorem g_top {p} (e : P.F p = ⊤) : P.ink.G p = ⊤ :=
  top_unique fun _ _ => P.mem_G.mpr (h.f_top e ▸ Sub.mem_top)

theorem bounds
    (f : P.F 0 = ⊤)
    (v : ∀ p, (P.F p).dg.GE p)
    (w : ∀ n, n < 0 → P.W n = ⊥) :
    P.ink.Bounds where
  f_top := h.f_top f
  g_top := h.g_top f
  f_bot lt := h.f_zero (v _ lt)
  g_bot lt := h.g_zero (v _ lt)
  w_bot lt := h.w_zero (w _ (sub_neg.mpr lt))
  w_top {i _ _} le := h.w_bound (p := i) (v _ (by omega)) le

theorem projBound (w : ∀ n, 0 ≤ n → P.W n = ⊤) :
    P.ink.ProjBound :=
  fun le => h.w_mem (w _ (sub_nonneg.mpr le))

end DG.Print.Vivid

end BSD.Plate

/-!
# Rules for the compact print
-/

namespace BSD.Plate

namespace Dia

open Function SNC Cadence
local notation "r" => RingHom.id ℂ

variable (D : Dia (SNC ℂ))

/-- Comparison from Cadence to Betti. -/
@[instance_reducible]
def day :
    (D.ev (Cadence r)).Hom ((D.inside.pt r).B ℂ) :=
  (Sm.period.ev (D.map (wind r))).comp ((toSm r).ev D)

theorem day_bijective : Bijective D.day :=
  (Sm.period_bijective _).comp ((toSm r).eval_qi D (fun _ => toSm_qi _ _)).bijective

private theorem day_lift {T : Theory (SNC ℂ)}
    {u : T.Hom (Cadence r)} {v : T.Hom (Sm.pre (wind r))}
    (e : (toSm r).comp u = v) (x) :
    D.day (u.ev D x) = Sm.period.ev (D.map (wind r)) (v.ev D x) := by
  rw [← e,Theory.Hom.ev_comp]; rfl

theorem day_bar (x) :
    D.compactPrint.bar (D.day x) = D.day ((bar r).ev D x) := by
  rw [D.day_lift (toSm_bar r),Theory.Hom.ev_comp]
  exact (Sm.period_bar (D.map (wind r)) ((toSm r).ev D x)).symm

theorem day_resonance (x) : D.day (HolLog.resonance.ev D x) = D.holLogPer x :=
  D.day_lift HolLog.resonance_toSm x

theorem day_cast (x) :
    D.day ((Cadence.cast r).ev D x) = (D.map (wind r)).globPer x :=
  (D.day_lift (toSm_cast r) x).trans (Dia.smPer_fromGlob (D.map (wind r)) x)

theorem vivid_impl : D.compactPrint.Vivid :=
  D.compactPrint.of_model ((mh r).eval D)
    (isMHC r D).coh (isMHC r D).adapted_f
    _ (HolLog.resonance_w D) (HolLog.resonance_f D)
    _ (c_invol r D).bijective (c_w r D) (c_f r D)
    _ D.day_bijective D.day_bar (fun x => (D.day_resonance x).symm)

private theorem f_top : D.compactPrint.F 0 = ⊤ := by
  change (HolLog.F 0).eval D = _
  rw [HolLog.F_zero, Theory.Sub.eval_top_eq]

open scoped BSD.Common.Analytic in
theorem rules_impl : MHS.blueprint.val.Rules := by
  rw [MHS.blueprint.prop]
  exact {
    good D := D.vivid_impl.good
    real D := D.vivid_impl.swap
    pull := compactPrint_pull
    product := compactPrint_product
    f_top D := D.vivid_impl.f_top D.f_top
    g_top D := D.vivid_impl.g_top D.f_top
    bounds K := by
      apply (of K).vivid_impl.bounds (of K).f_top
      · intro p
        let s := (K.D.forms .analytic).tail p
        have h : s.sheaf.GE p := Sheaf.ge_tail_sheaf _ _
        exact h.RΓ.of_surjective s.RΓComparison s.RΓComparison_bijective.2
      · intro n neg
        change (HolLog.W n).obj K = ⊥
        rw [HolLog.W_neg neg]; rfl
    projBound K proj := (of K).vivid_impl.projBound fun n h => by
      have e : (HolLog.W 0).obj K = ⊤ := by
        change (K.D.W (.hol r) 0).RΓ = _
        rw [K.W_zero_of_proj r proj, Sheaf.Sub.RΓ_top]
      exact top_unique (e.ge.trans (HolLog.W.mono h K))
  }

end Dia

end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
