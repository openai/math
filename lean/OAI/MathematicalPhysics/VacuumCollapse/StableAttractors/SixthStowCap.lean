module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondESetup
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowCompat
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowEscape
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsRepeat -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Ports

-- internal

/-!
# Cap collars (V E3)

Transfer agreement to full overlap. The periodic exterior cap
setting is bare there. This also gives bare transfer from a compatible
interior setting in that region (`Compatible.corresponds`).
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

open scoped Accelerate FastAdditive
set_option autoImplicit false

section
namespace ER
open Cyl Set

namespace Settings

variable {s : Settings} {D : Set (X 4)} {k : ℕ∞} {g h : TenF}

lemma RegBase.cOn_a (hr : s.RegBase k D) : COn k s.base.a D := /-impl-/
  fun _ hx => Ports.base_a hr hx

lemma RegBase.regOn (hr : s.RegBase k D) (hk : 2 ≤ k)
    (hg : COn 2 g D) (ht : ∀ x ∈ D, Temporal (tensor g x)) :
    s.base.RegOn g D := /-impl-/ by
  have hk1 : 1 ≤ k := le_trans (by decide) hk
  exact ⟨ht, hg, hr.cOn_a.lower hk, fun _ hx => (Ports.base_lam hr hx).lower hk1, hr.f.lower hk1⟩

-- begin internal

private lemma not_room_gap {H : Horizon} (hs : ∀ x, H x < 0.5) {x : X 4} (hx : x ∈ over) :
    ¬ gap H x < 0 :=
  not_lt_of_ge (sub_nonneg.mpr ((hs x).le.trans hx.1))

-- end internal

namespace Cap

variable {a L : ℝ} {H : Horizon}
  (hc : s.Cap a L H)
include hc

lemma freeze_a (g : TenF) :
    ((s.repeated a L).freeze g).a = s.base.a := /-impl-/ by
  change s.base.a + responseRep a L s.auxCh g = _
  rw [auxCh_def, hc.scale, hc.gauge]
  funext x
  simp [responseRep, shift, response_nil]

variable (hs : ∀ x, H x < 0.5)
include hs

lemma f_over (x) (hx : x ∈ over) : s.f x = 0 := /-impl-/ by
  exact image_eq_zero_of_notMem_tsupport (fun h => not_room_gap hs hx (hc.supported h))

lemma bare_over (hl : COn 1 s.ell over) (g : TenF) :
    ((s.repeated a L).freeze g).Bare s over s.ell s.Lambda := /-impl-/ by
  obtain ⟨_, _, hw⟩ := hc.channels
  apply hw.repeated_bare hc.scale a L _ hl (hc.f_over hs)
  exact fun x hx _ hw => not_room_gap hs ((echo_over (s := .inner)).mpr hx) hw.2

lemma F_over (hl : COn 1 s.ell over) (g : TenF) :
    EqOn ((s.repeated a L).F g) (s.base.F g) over := /-impl-/ by
  intro x hx
  have hb := hc.bare_over hs hl g
  unfold Law.F Frozen.F
  rw [hc.freeze_a, hb.lam x hx, hb.f x hx, show s.base.f x = 0 from hc.f_over hs x hx]
  rfl

lemma agree_over (hr : s.RegBase k over) (hk : 2 ≤ k)
    (hg : COn 2 g over) (htg : ∀ x ∈ over, Temporal (tensor g x))
    (hh : COn 2 h over) (hth : ∀ x ∈ over, Temporal (tensor h x))
    (sw : ∀ x ∈ over, SwitchTime (tensor g) .outer x)
    (fg : ∀ x ∈ over, (s.repeated a L).F g x = 0)
    (fh : ∀ x ∈ over, (s.repeated a L).F h x = 0)
    (hz : ∃ b < 1, ∀ x ∈ over, b < rad x → g x = h x) :
    EqOn g h over := /-impl-/ by
  have hl : COn 1 s.ell over := hr.ell.lower (le_trans (by decide) (hk.trans le_self_add))
  have e : EqOn (s.base.F g) (s.base.F h) over := fun x hx => by
    rw [← hc.F_over hs hl g hx, ← hc.F_over hs hl h hx, fg x hx, fh x hx]
  have hom := (hr.regOn hk hg htg).sub_hom hh hth e
  intro x hx
  apply sub_eq_zero.mp (hom.collar .outer sw _ x hx)
  obtain ⟨b, hb, hz⟩ := hz
  exact ⟨1.5 - b, by linarith only [hb], fun y hy hr =>
    sub_eq_zero.mpr (hz y hy (sub_lt_sub_iff_left _ |>.mp hr))⟩

end Cap

lemma Inner.freeze_a {a L : ℝ} {H : Horizon} (hi : s.Inner a L H) (hL : 0 < L)
    (hr : s.RegBase k D) (g : TenF) :
    COn k ((s.repeated a L).freeze g).a D := /-impl-/ by
  obtain ⟨d, _, hw⟩ := hi.channels
  have hs : s.Seamed ⊤ (room a L H) d a L :=
    ⟨hL, fun _ hx => hx.1, hw, by simp [ScaleEnds, hi.scale]⟩
  exact fun x hx => (hr.cOn_a x hx).add
    (CAt.lower (hs.aux.cd g).contDiffAt le_top)

lemma Inner.bare_over {a L : ℝ} {H : Horizon} (hi : s.Inner a L H)
    (hs : ∀ x, H x < 0.5) (hl : COn 1 s.ell over) (g : TenF) :
    ((s.repeated a L).freeze g).Bare s over s.ell s.Lambda := /-impl-/ by
  obtain ⟨_, _, hw⟩ := hi.channels
  apply hw.repeated_bare hi.scale a L _ hl (by simp [hi.f])
  exact fun x hx _ hw => not_room_gap hs ((echo_over (s := .inner)).mpr hx) hw.2.1

end Settings
end ER
end

namespace Cyl
open ER Set

lemma Setup.corresponds_over {L : ℝ} {H : Side → Horizon} {p : Side → Settings}
    {k : ℕ∞} {gi ge : TenF}
    (h : Setup L H p) (hL : 0 < L) (hs : ∀ s x, H s x < 0.5)
    (hr : ∀ s, (p s).RegBase k over) (hk : 1 ≤ k)
    (hgi : COn 2 gi over) (hti : ∀ x ∈ over, Temporal (tensor gi x))
    (hge : COn 2 ge over) (hte : ∀ x ∈ over, Temporal (tensor ge x))
    (he : EqOn ge (pullTen (cross .outer) gi) over) :
    Frozen.Corresponds (((p .outer).repeated 0 L).freeze ge)
      (((p .inner).repeated 0 L).freeze gi) ge gi over over (cross .outer) := /-impl-/ by
  have hl : ∀ s, COn 1 (p s).ell over := fun s =>
    (hr s).ell.lower (hk.trans le_self_add)
  have be := h.cap.bare_over (hs _) (hl _) ge
  have bi := h.inner.bare_over (hs _) (hl _) gi
  rw [h.cap.periodic.Lambda, h.ell] at be
  rw [h.inner.periodic.Lambda, h.ell] at bi
  apply h.compatible.corresponds be bi over_thick Subset.rfl (fun _ hx => cross_over hx) _ _ _ he
  · intro x hx
    exact (ell_good ⊤ L).agree_side .outer hx
  · exact ⟨hge, by rw [h.cap.freeze_a]; exact (hr .outer).cOn_a.lower hk, hte⟩
  · exact ⟨hgi, (h.inner.freeze_a hL (hr .inner) gi).lower hk, hti⟩

end Cyl

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
