module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Probe
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Cover

/-!
# Guard transfer

Sufficient criterion (bounded pin torsion on the slot in the original
fabric) for arbitrary guards to persist under unary surgery.
Torsion-unbounded cases are not needed for the transfer. This is helpful
because we do not make Hausdorff assumptions on these persistence modules.

We give elementary criteria to put the torsion hypothesis to use,
including the diversion to an easier last cut.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

open Function DC

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {F G H : Fabric R D} {e : ℝ →+o D} {K L : Set D} {a b : ℝ}

/-- Pin torsion of the slot dies within r. -/
structure PinBound (F : Fabric R D) (e : ℝ →+o D) (K : Set D) (r : ℝ) : Prop where
  nonneg : 0 ≤ r
  dies {d : D} (a : ℝ) (ha : 0 ≤ a) (z : F.slot K d) :
    (F.up K (le_add_of_nonneg_right (map_nonneg e ha))).f z = 0 →
    (F.up K (le_add_of_nonneg_right (map_nonneg e nonneg))).f z = 0

def PinBounded (F : Fabric R D) (e : ℝ →+o D) (K : Set D) : Prop :=
  ∃ r, F.PinBound e K r

namespace PinBound

variable {r : ℝ}

theorem zero (h : F.PinBound e K r) {d : D} {a : ℝ} (ha : 0 ≤ a)
    (z : F.slot K d) (hz : (F.up K (le_add_of_nonneg_right (map_nonneg e ha))).f z = 0)
    (hd : (F.cut K (e r) d).f z = 0) : z = 0 := by
  obtain ⟨y, rfl⟩ := (F.exact_cut K (map_nonneg e h.nonneg) d z).mp hd
  have h0 : (F.up K (le_add_of_nonneg_right (map_nonneg e h.nonneg))).f y = 0 := by
    apply h.dies (r + a) (add_nonneg h.nonneg ha)
    have hk : d + e a ≤ (d - e r) + e (r + a) := by rw [map_add, ← add_assoc, sub_add_cancel]
    rw [up_up] at hz
    have h0 : d - e r ≤ d + e a := (sub_le_self _ (map_nonneg e h.nonneg)).trans
      (le_add_of_nonneg_right (map_nonneg e ha))
    rw [← F.up_up K h0 hk, hz, map_zero]
  rw [← F.up_up K (le_add_of_nonneg_right (map_nonneg e h.nonneg)) (sub_add_cancel ..).le, h0, map_zero]

end PinBound

theorem PinBounded.of_monic (h : ∀ a, 0 ≤ a → F.Monic K (e a)) :
    F.PinBounded e K := by
  refine ⟨0, le_rfl, ?_⟩
  intro d a ha z hz
  rw [(h a ha).inj_add d (hz.trans (map_zero _).symm)]
  exact map_zero _

namespace Probe.OK

variable {p : Probe F G e b} (s : p.OK)
include s

theorem pinBound {r : ℝ} (h : F.PinBound e K r) :
    G.PinBound e K (b + r + b) where
  nonneg := add_nonneg (add_nonneg s.nonneg h.nonneg) s.nonneg
  dies {d} a ha z hz := by
    let f := p.peekAt K
    let i := le_add_of_nonneg_right (a := d + e b) (map_nonneg e h.nonneg)
    have u : (F.up K i).f ((f.map le_rfl).f z) = 0 := by
      apply h.dies a ha
      rw [f.post_apply, ← f.pre_apply (le_add_of_nonneg_right (map_nonneg e ha))
        (add_right_comm d (e a) (e b)).le, hz, map_zero]
    rw [Op.post_apply] at u
    have k : d + e b + e r + e b ≤ d + e (b + r + b) := by simp [add_assoc]
    rw [← s.vp_apply i k z, u, map_zero]

theorem pinBounded (h : F.PinBounded e K) : G.PinBounded e K := by
  obtain ⟨_, h⟩ := h
  exact ⟨_, s.pinBound h⟩

theorem guard (h : F.PinBounded e K) {c : D} (hg : F.Guard K c) :
    G.Guard K c := by
  obtain ⟨r, hr⟩ := s.pinBounded h
  refine ⟨hg.nonneg, fun d x hx => ?_⟩
  let hd : d ≤ d + c := le_add_of_nonneg_right hg.nonneg
  let z := (G.rf K d).f ⟨x, hx⟩
  suffices (G.up K hd).f z = 0 from (G.rf_zero _ _ _).mp this
  apply hr.zero (add_nonneg s.nonneg s.nonneg)
  · have k : d + c + e b + e b ≤ d + c + e (b + b) := by simp [add_assoc]
    have i := add_le_add_left hd (e b)
    rw [← s.vp_apply le_rfl k, Op.pre_apply, ← Op.post_apply _ le_rfl i,
      hg.zero i (add_right_comm d (e b) c).le, map_zero]
  · rw [cut_up]
    let L := insert (e r) K
    have hg' : F.Guard L c := (F.covers_subset (Set.subset_insert ..)).guard hg
    apply (s.decode_bij K hr.nonneg _).injective
    change ((p.decode K r hr.nonneg _).comp (G.up L hd)).f _ = _
    rw [p.decode_up, Hom.comp_f, LinearMap.comp_apply, hg'.zero hd le_rfl, map_zero]

end Probe.OK

/-- In a square of monic increases, a compatible pair on the two sides
descends from the bottom - left corner iff either datum descends.
The one - direction criterion needs just one of the increases monic. -/
private theorem corner {c g d s t : D} (hc : F.Monic K c) (hg : 0 ≤ g)
    (fc : t ≤ d) (fg : s ≤ d) (ec : t + c = d) (eg : s + g = d)
    {x : F.slot K s} {y : F.slot K t} (h : (F.up K fg).f x = (F.up K fc).f y)
    (hz : (F.cut K c s).f x = 0) : (F.cut K g t).f y = 0 := by
  obtain ⟨z, rfl⟩ := (F.exact_cut K hc.nonneg _ _).mp hz
  have ee : s - c = t - g := by
    rw [eq_sub_iff_add_eq, sub_add_eq_add_sub, eg, sub_eq_iff_eq_add, ec]
  apply (F.exact_cut K hg _ _).mpr
  refine ⟨(F.up K ee.le).f z, hc.inj_of fc ec.ge ?_⟩
  rw [← h]
  simp only [up_up]

theorem square_zero {c g d s t : D} (hc : F.Monic K c) (hg : F.Monic K g)
    (fc : t ≤ d) (fg : s ≤ d) (ec : t + c = d) (eg : s + g = d)
    {x : F.slot K s} {y : F.slot K t} (h : (F.up K fg).f x = (F.up K fc).f y)
    : (F.cut K c s).f x = 0 ↔ (F.cut K g t).f y = 0 :=
  ⟨corner hc hg.nonneg fc fg ec eg h, corner hg hc.nonneg fg fc eg ec h.symm⟩

theorem square_zero_up {c g d s t w : D} (hc : F.Monic K c) (hg : F.Monic K g)
    (fc : t ≤ d) (fg : s ≤ d) (ec : t + c = d) (eg : s + g = d)
    {x : F.slot K s} {y : F.slot K t} (h : (F.up K fg).f x = (F.up K fc).f y)
    (hw : 0 ≤ w) :
    (F.up _ (le_add_of_nonneg_right hw)).f ((F.cut K c s).f x) = 0 ↔
      (F.up _ (le_add_of_nonneg_right hw)).f ((F.cut K g t).f y) = 0 := by
  rw [← cut_up, ← cut_up]
  apply square_zero hc hg (add_le_add_left fc w) (add_le_add_left fg w)
    (by rw [add_right_comm, ec]) (by rw [add_right_comm, eg])
  have hd : d ≤ d + w := le_add_of_nonneg_right hw
  rw [up_up, up_up, ← F.up_up K fg hd, ← F.up_up K fc hd, h]

theorem PinBounded.divert {c g : D}
    (hg : F.Monic K g) (h : F.Guard (insert c K) g)
    (hc : F.Monic K c) (hb : F.PinBounded e (insert g K)) :
    F.PinBounded e (insert c K) := by
  obtain ⟨r, hr⟩ := hb
  refine ⟨r, hr.nonneg, ?_⟩
  intro d a ha z hz
  obtain ⟨x, rfl⟩ := F.cut_surj K c d z
  have fg : d ≤ d + g := le_add_of_nonneg_right hg.nonneg
  obtain ⟨y, hy⟩ := (F.exact_cut K hc.nonneg _ ((F.up K fg).f x)).mp
    (by rw [cut_up, h.zero _ le_rfl])
  have hw := fun {w : D} => square_zero_up (w := w) hc hg
    (sub_le_self _ hc.nonneg) fg (sub_add_cancel ..) rfl hy.symm
  exact (hw (map_nonneg e hr.nonneg)).mpr (hr.dies a ha _ ((hw (map_nonneg e ha)).mp hz))

/-- If a guard can be covered by a pin and a cut disjoint from pins,
pin torsion is bounded. -/
theorem PinBounded.of_crt (hK : K.Finite) (hs : F.Reg K)
    {g c : D} (hg : F.Guard K g) {r : ℝ} (hr : 0 ≤ r) (h : g ≤ e r + c)
    (hc : ∀ a, 0 ≤ a → F.CRT (e a) c) : F.PinBounded e K := by
  refine ⟨r, hr, ?_⟩
  intro d a ha z hz
  apply ((hc a ha).square hK hs _).inj
  · have h : d + e a ≤ d + e r + e a := by
      rw [add_right_comm d (e r) (e a)]
      exact le_add_of_nonneg_right (map_nonneg e hr)
    rw [up_up, ← F.up_up K (le_add_of_nonneg_right (map_nonneg e ha)) h, hz, map_zero]
  · rw [up_up]
    apply hg.zero
    rw [add_assoc]
    exact add_le_add le_rfl h

/-- Spin a hypothetical nonzero class after cut c killed by two raises g, w:
there would also be one after cut g killed by c, w. -/
private theorem spin {c g w : D} (hc : F.Monic K c) (hg : F.Monic K g) (hw : 0 ≤ w)
    (h : ∀ (d : D) (y : F.slot (insert g K) d),
      (F.up _ (le_add_of_nonneg_right hc.nonneg)).f y = 0 →
      (F.up _ (le_add_of_nonneg_right hw)).f y = 0 → y = 0)
    (d : D) (x : F.slot (insert c K) d)
    (hz : (F.up _ (le_add_of_nonneg_right hg.nonneg)).f x = 0)
    (hz' : (F.up _ (le_add_of_nonneg_right hw)).f x = 0) : x = 0 := by
  obtain ⟨x, rfl⟩ := F.cut_surj K c d x
  rw [← cut_up] at hz
  obtain ⟨y, hy⟩ := (F.exact_cut K hc.nonneg _ _).mp hz
  have fg : d ≤ d + g := le_add_of_nonneg_right hg.nonneg
  have fc := sub_le_self (d + g) hc.nonneg
  apply (square_zero hc hg fc fg (sub_add_cancel ..) rfl hy.symm).mpr
  apply h
  · rw [← cut_up, ← F.up_up K fc (sub_add_cancel ..).ge, hy, cut_up]
    have h0 := (F.exact_cut K hg.nonneg (d + g) _).mpr
      ⟨(F.up K (add_sub_cancel_right d g).ge).f x, (F.up_up ..)⟩
    rw [h0, map_zero]
  · exact (square_zero_up hc hg fc fg (sub_add_cancel ..) rfl hy.symm hw).mp hz'

namespace Probe.OK

variable {p : Probe F G e b} (s : p.OK)
include s

/-- Arbitrary pair monicity persists. No forest or regular - against - pin
assumptions. -/
theorem monic_singleton {c w : D} (hc : 0 ≤ c) (hw : F.Monic {c} w) :
    G.Monic {c} w := by
  rw [← show insert c (∅ : Set D) = {c} by simp] at hw ⊢
  suffices h : ∀ (d : D) (x : G.slot (insert c ∅) d),
      (G.up _ (le_add_of_nonneg_right hw.nonneg)).f x = 0 → x = 0 by
    refine ⟨hw.nonneg, fun d => ?_⟩
    rw [injective_iff_map_eq_zero]
    intro x hx
    apply h
    rw [← G.up_up _ (sub_le_self _ hw.nonneg) (sub_add_cancel ..).ge, hx, map_zero]
  intro d x hx
  have pk : ((p.peekAt (insert c ∅)).map (le_refl (d + e b))).f x = 0 := by
    apply hw.inj_add
    rw [map_zero, Op.post_apply,
      ← Op.pre_apply _ (le_add_of_nonneg_right hw.nonneg) (add_right_comm d w (e b)).le, hx, map_zero]
  have ha := add_nonneg s.nonneg s.nonneg
  have hp : (G.up _ (le_add_of_nonneg_right (map_nonneg e ha))).f x = 0 := by
    have k : d + e b + e b ≤ d + e (b + b) := by rw [map_add, add_assoc]
    rw [← s.vp_apply le_rfl k, pk, map_zero]
  refine spin (G.monic_empty hc) (G.monic_empty (map_nonneg e ha)) hw.nonneg ?_ d x hp hx
  intro t y hy hy'
  apply (s.decode_bij ∅ ha _).injective
  rw [map_zero]
  refine spin (F.monic_empty (map_nonneg e ha)) (F.monic_empty hc) hw.nonneg
    (fun v z _ hz => hw.inj_add v (hz.trans (map_zero _).symm)) _ _ ?_ ?_
  · exact (congrArg (fun f => Hom.f f y) (p.decode_up ∅ ha (le_add_of_nonneg_right hc)).symm).trans (by
      simp only [Hom.comp_f, LinearMap.comp_apply, hy, map_zero])
  · exact (congrArg (fun f => Hom.f f y) (p.decode_up ∅ ha (le_add_of_nonneg_right hw.nonneg)).symm).trans (by
      simp only [Hom.comp_f, LinearMap.comp_apply, hy', map_zero])

theorem crt {c w : D} (h : F.CRT c w) : G.CRT c w where
  left := h.left
  right := h.right
  inf d := by
    have hm := (G.monic_iff h.left _).mp (s.monic_singleton h.right h.monic)
      (d + c + w)
    rw [G.den_singleton h.right, G.den_singleton h.right,
      add_sub_cancel_right, add_right_comm d, add_sub_cancel_right, add_sub_cancel_right] at hm
    exact le_antisymm ((inf_comm ..).trans_le hm)
      (le_inf (G.mono (le_add_of_nonneg_right h.left)) (G.mono (le_add_of_nonneg_right h.right)))
  sup d := by
    rw [← G.den_singleton h.right, ← G.den_insert h.left]
    have hb : F.PinBounded e {c, w} :=
      ⟨0, le_rfl, fun _ _ z _ => h.guard.zero _ (by simp) z⟩
    have h' := (s.guard hb h.guard).le d
    rw [add_zero] at h'
    exact le_antisymm (G.den_le_w _ _) h'

end Probe.OK

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
