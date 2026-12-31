module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery.Provision
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery.Spool
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery.Promote
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery.Crown
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery.Weaving.WxFinish
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Companion
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Stock.Packets
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationHigh
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Assembly for stocked surgery

`deliver`: given the wedge/front machinery and its estimates, get an
actual Station (with its horizon) with decay and feedback stability.
Combines the WKB construction with the general return mechanism
of Promote, using the packet criterion in Stock.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery

open scoped Accelerate FastAdditive

noncomputable section

set_option autoImplicit false

open scoped Source.Config

open Set Filter
open scoped Topology

open Cyl ER Focus Aug Weaving Stock

lemma cv_eq {x : ℋ (X 4)} {z : X 4} {f g : ℋ TenF} {b d : TenF}
    (hf : CvJet 2 f x b z)
    (he : Ev (g =ᶠ[𝓝 x] f)) (je : JEq z 2 d b) :
    CvJet 2 g x d z := by
  have u := hf.congr he (by rfl)
  refine ⟨u.uc, je.left, fun w hw => ?_⟩
  rw [je.jets w hw]
  exact u.cv w hw

lemma packet_eq {D : ℋ (Set (X 4))} {y} {f g : ℋ TenF} {b d : TenF}
    (hf : Packet f D b y)
    (h : ∀ᶠ z in 𝓝 y, ∀ x : ℋ (X 4), Ev (x ∈ D) → Cv x z →
      Ev (g =ᶠ[𝓝 x] f) ∧ JEq z 2 d b) :
    Packet g D d y := by
  obtain ⟨k, p, v, hg⟩ := hf
  refine ⟨k, p, v, ?_⟩
  filter_upwards [hg, h] with z a b x hx hc
  exact (a x hx hc).imp_right fun u => cv_eq u ((b x hx hc).1.mono fun e =>
    e.sub (by rfl)) (b x hx hc).2

variable {c : Source.Config} [c.Ready] {j : Job c} {v : j.Venue}
  {K : Scale} {a p : ℋ (Play c)} {x : ℋ (X 4)}
variable {η : ℝ} {r : Rim} {f e : ℋ TenF}
local notation "allg" => (r.glue f e)
local notation "gi" => (allg Side.inner)
local notation "gi0" => (j.root.g Side.inner)

/-- Early, i.e., through rim (and some room to spare). -/
def early (r : Rim) := {x ∈ tube 1 | r.R - r.d / 8 < r.ρ x}

namespace Quilt

variable (h : Quilt j v K a p η r f e)
include h
variable {y z : X 4}

lemma outerEq (hx : Ev (x ∈ tube 1)) (hz : Cv x z) :
    Ev (allg .outer =ᶠ[𝓝 x] e) ∧ JEq z 2 (j.root.g .outer) (r.metric j.root.toCoreModel) := by
  refine ⟨?_, (h.base_outer (hz.mem_closed (tube_closed 1) hx)).lower (by budget c [])⟩
  evt [hx, h.seam] with hx s
  exact s.outer hx

-- Inner packets after rim, from exterior WKB.

lemma later (prod : Rack.Product j r K (r.trace f) e) (hy : y ∈ tube 1)
    (late : r.ρ y < r.R) :
    Packet gi (tube 1) gi0 y := by
  have b := h.atlas
  have around : ∀ᶠ z in 𝓝 y, ∀ x : ℋ (X 4), Ev (x ∈ tube 1) → Cv x z →
      z ∈ r.fore ∧ Ev (x ∈ r.fore) := by
    have g : ∀ᶠ z in 𝓝 y, z ∈ tube 1 → z ∈ r.fore := by
      filter_upwards [(b.reg _ hy).continuousAt.eventually (gt_mem_nhds late)] with z hz hu
      exact ⟨hu, hz.le⟩
    filter_upwards [g.eventually_nhds] with z gz x hx hc
    refine ⟨gz.self_of_nhds (hc.mem_closed (tube_closed _) hx), ?_⟩
    evt [hx, hc.ev gz] with hx hh
    exact hh hx
  refine packet_eq ((prod.packet (r.out y)).pull
    (φ := r.out) (φ₀ := r.out)
    ((b.reg_out _ (b.fore_near ⟨hy, late.le⟩)).continuousAt) ?_) ?_
  · filter_upwards [around] with z g x hx hc
    obtain ⟨hz, he⟩ := g x hx hc
    exact ⟨CvJet.fixed ((b.reg_out _ (b.fore_near hz)).lower le_top) hc,
      he.mono fun u => (b.out_skirt u).2⟩
  · filter_upwards [around] with z g x hx hc
    obtain ⟨hz, he⟩ := g x hx hc
    refine ⟨?_, (h.base_fore hz).lower (by budget c [])⟩
    evt [he, h.seam] with he s
    exact s.fore he

omit [c.Ready] in
lemma coreEarly : early r ⊆ r.core := fun _ hx =>
  ⟨hx.1, by linarith [hx.2, h.good.width]⟩

lemma cvEarly (hx : Ev (x ∈ early r \ p.domain)) (hc : Cv x y) :
    CvJet 2 gi x gi0 y := by
  have hy := hc.mem_closed (tube_closed 1) (hx.mono fun u => u.1.1)
  have a := (h.toPatch.cavity (hx.mono fun u => ⟨h.coreEarly u.1, u.2⟩)).lower
    (show 2 ≤ _ by budget c [])
  have cv := a.cv (by unfold reserve; split <;> norm_num) hc
    ((h.deck.good.mid _ _ hy).lower (by budget c []))
  refine cv.congr ?_ (by rfl)
  evt [hx, h.seam] with hx s
  exact s.inner_more hx.1.1 hx.1.2

lemma sharp_of_early (prod : Rack.Product j r K (r.trace f) e) {δ : ℝ} (hδ : 0 < δ)
    (u : ∀ y ∈ tube 1, -δ ≤ gap (j.root.H .inner) y → Packet gi (early r) gi0 y) :
    Sharp j.root.toBackground allg K := by
  refine ⟨⟨δ, hδ, ?_⟩, ?_, ?_⟩
  · intro y hy hg
    rcases lt_or_ge (r.ρ y) r.R with hl|hl
    · exact h.later prod hy hl
    apply (u y hy hg).mono
    have he : r.R - r.d / 8 < r.ρ y := by linarith [h.good.width]
    filter_upwards [((h.good.reg _ hy).continuousAt.eventually
      (lt_mem_nhds he)).eventually_nhds] with z g x hx hc
    exact hx.and (hc.ev g)
  · intro y _
    refine packet_eq ((prod.packet y).mono (.of_forall fun z x hx _ =>
      hx.mono fun v => le_trans v h.good.one.le)) ?_
    exact .of_forall fun _ _ => h.outerEq
  · intro x hx hn y hc
    exact cv_eq (prod.clear _ (hx.mono fun v => le_trans v h.good.one.le) hn y hc)
      (h.outerEq hx hc).1 (h.outerEq hx hc).2

end Quilt

-- Prepare for return: to get the early inner packets from K and fill,
-- we need rim close enough and cavity small enough.

lemma Provision.early_return (h : Provision j v K a p) :
    ∃ δ > (0:ℝ), ∀ {η r} {f e : ℋ TenF}, η ≤ δ → Patch j v K a p η r f →
      Rack.Product j r K (r.trace f) e →
        ∃ T : Station c, T.Good ∧ T.Stable ∧ T.v = j.root.v := by
  obtain ⟨δ, hδ, u⟩ := h.companion.packets
  refine ⟨δ, hδ, ?_⟩
  intro η r f e he b w
  have q : Quilt j v K a p η r f e := ⟨b, w.toAddon⟩
  have sharp : Sharp j.root.toBackground (r.glue f e) K := by
    refine q.sharp_of_early w hδ (u _ _ ?_ fun _ hx _ => q.cvEarly hx)
    evt [q.accord, q.filled, q.allReg 2 (by budget c [])] with agree filled reg
    exact ⟨agree, fun _ hx => reg .inner _ hx.1, fun _ hx =>
      (filled.small _ ⟨q.coreEarly hx.1, hx.2⟩).le.trans he⟩
  obtain ⟨_, _, res⟩ := q.restore (.inr sharp)
  apply Ev.const_iff.mp
  evt [res.result, h.rates] with g hr
  exact ⟨_, g.good, g.stable, g.rates.trans hr⟩

/-- Provision → full stable station. The WKB argument requires
a sufficiently large regularity budget `c.r` depending on `c.M`. -/
public theorem deliver (M : ℕ) :
    ∃ floor : ℕ, ∀ {c : Source.Config} [c.Ready], M = c.M → floor ≤ c.r →
      ∀ {j : Job c} {v : j.Venue} {K : Scale} {a p : ℋ (Play c)},
      Provision j v K a p → j.order = 1 →
      ∃ T : Station c, T.Good ∧ T.Stable ∧ T.v = j.root.v := by
  obtain ⟨n, big, weave⟩ := weaves (6*M+400)
  have npos : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨d, dpos, fine⟩ := exists_fine
  let ε := min d (1 / n)
  have pos : 0 < ε := lt_min dpos (by positivity)
  obtain ⟨m, setup⟩ := pipes n (by omega) (show 0 < (2:ℝ)*n by positivity) pos
  refine ⟨Robust.required + 4*n + m, ?_⟩

  intro c _ hM high j v K a p h ord
  subst M
  obtain ⟨_, hv⟩ := h.central ord
  obtain ⟨δ, hδ, early⟩ := h.early_return
  obtain ⟨η, hη, launch⟩ := setup (by omega) h.deck hv
  obtain ⟨r, f, patch⟩ := h.patch (by omega) (lt_min hη hδ)
  obtain ⟨rail, spec⟩ := launch patch.good fun x hx =>
    (patch.close x hx).trans_le (min_le_left ..)

  let rack : Rack j := ⟨n, ε, rail⟩
  have ready : rack.Ready r :=
    ⟨patch.atlas, show 220 ≤ n by omega, show n ≤ _ by omega, pos,
      (le_div_iff₀ npos).mp (min_le_right ..), spec⟩
  obtain ⟨im, rep⟩ := h.image
  let spool : Spool j := ⟨K, rack, v, a, p, _, r, f, im, patch, ord, ready, rep⟩
  obtain ⟨_, start⟩ := spool.start
  obtain ⟨_, prod⟩ := start.finish ⟨d, min_le_left .., fine⟩ weave
  exact early (min_le_right ..) patch prod

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery
