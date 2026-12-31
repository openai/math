module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.PulseChartSpec
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Clockwork.Bind
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.TankBasic
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Marker
import Mathlib.Analysis.Calculus.Deriv.Mul
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps

/-!
# Making the books

Choose in order:
1. the reading lift L (to realize nearby readings);
2. reserve slots R (to handle the energy constraint while preserving readings);
3. markers r (with their linear readout ℓ; include a slot φ for the energy
   change of variables).

Each choice uses a later time window. Finally add a multiple t of r to the
given center. At any nonzero t, this center admits charts; and as t goes to
zero, the cost of the marker addition goes to zero smoothly.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false

noncomputable section
section
namespace Pulse.Clockwork
open SmoothBranching SmoothBranching.Extensions

open _root_.Set _root_.Filter SNews
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise

lemma I_smul (t : ℝ) (v : SNews) : I (t • v) = t^2 • I v := News.energy_smul ..

lemma bracket_self {φ y : SNews} (h : ∀ p, y.val p = φ.val p ∨ φ.val p = 0) :
    B φ y = I φ := by
  have diff : B φ (y-φ) = 0 :=
    News.bracket_disjoint fun p => (h p).imp_left fun e => sub_eq_zero.mpr e
  exact sub_eq_zero.mp ((map_sub (B φ) _ _).symm.trans diff)

lemma slope {m : Mode} {g : ℝ → ℝ} (hg : m.Slope g) {t : ℝ} (ht : 0 < t) :
    m.Slope (fun b => t * g b) := by
  cases m with
  | line =>
    refine ⟨contDiff_const.mul hg.1, fun b hb => ?_⟩
    rw [deriv_const_mul_field]
    exact mul_pos ht (hg.2 b hb)
  | curve =>
    obtain ⟨_, rfl⟩ := hg
    exact ⟨_, rfl⟩

lemma faint {r : Param → SNews} {a b : ℝ} (hr : PulseFamily univ (fun z => (r z).val))
    (supp : ∀ z, r z ∈ window (Icc b a)) {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0)) :
    Faint a (fun i z => (t i • r z).val) where
  eventual := .of_forall fun i => hr.smul (t i)
  confined := ⟨b, .of_forall fun _ z => (window _).smul_mem _ (supp z)⟩
  tends z p hp := by
    have h := (tendsCAt_const ht).smul (hr.cd z trivial p hp).tendsCAt
    simp only [zero_smul] at h
    exact h

public theorem api : NewsBookAPI where
  augment := by
    intro m q T n family reading memory energy line a c hc hp
    -- Reading lift; choose hi later than both L and n.
    obtain ⟨L, P, lift, right⟩ := reading_lift m T
    obtain ⟨N, hN⟩ := family.support
    obtain ⟨hi, h⟩ := exists_lt (min (min (-P) (-N)) a)
    obtain ⟨h, ha⟩ := lt_min_iff.mp h
    obtain ⟨hl, hn⟩ := lt_min_iff.mp h
    have win_n z : n z ∈ window (Ioi hi) :=
      window_mono (fun _ h => hn.trans_le h.1) (window_of_radius (hN z trivial))
    have win_L δ : L δ ∈ window (Ioi hi) :=
      window_mono (fun _ h => hl.trans_le h.1) (lift δ).2

    -- Reserve; then marker windows inside [b, d].
    obtain ⟨lo, lh, R, res⟩ := reserved T hi
    obtain ⟨d, hd⟩ := exists_lt lo
    obtain ⟨u, hu⟩ := exists_lt d
    obtain ⟨v, hv⟩ := exists_lt u
    obtain ⟨b, hb⟩ := exists_lt v
    obtain ⟨r, ψ, k, g, mk⟩ := Marker.make 3 m T hc hp hb hv hu
    have adj : Icc b v ⊆ Icc b d := Icc_subset_Icc le_rfl (hv.trans hu).le
    have mar : Icc u d ⊆ Icc b d := Icc_subset_Icc (hb.trans hv).le le_rfl
    have win_r z : r z ∈ window (Icc b d) :=
      window_mono (union_subset mar adj) (mk.support z)
    have mr : Disjoint (Icc b d) (Icc lo hi) :=
      disjoint_left.mpr fun _ hx hy => hd.not_ge (hy.1.trans hx.2)
    have rn : Disjoint (Icc lo hi) (Ioi hi) :=
      disjoint_left.mpr fun _ hx hy => not_lt.mpr hx.2 hy
    have dh := hd.trans lh
    have mn : Disjoint (Icc b d) (Ioi hi) :=
      disjoint_left.mpr fun _ hx hy => not_lt.mpr (hx.2.trans dh.le) hy
    have ignores (w) (hw : w ∈ window (Ioi hi)) : k w.val = 0 :=
      mk.ignores _ fun p hp => hw _ (disjoint_left.mp mn (mar hp))

    -- Adding t times the markers.
    suffices make : ∀ t : ℝ, 0 < t → ∃ (C : NewsBook) (U : Set SNews),
        C.base = (fun z => (n z + t • r z).val) ∧ Augments m T n a c C U by
      let t (i : ℕ) := 1 / (i+1 : ℝ)
      choose C U be aug using fun i => make (t i) (by unfold t; positivity)
      refine ⟨C, ?_, fun i => ⟨_, aug i⟩⟩
      simp only [be, val_add, add_sub_cancel_left]
      exact faint mk.family
        (fun z => window_mono (Icc_subset_Icc le_rfl (dh.trans ha).le) (win_r z))
        tendsto_one_div_add_atTop_nhds_zero_nat
    intro t ht
    let x (z : Param) := n z + t • r z
    let φ := t • ψ
    let ℓ := t⁻¹ • k
    have ts := pow_pos ht 2
    have fm : PulseFamily univ (fun z => (x z).val) :=
      family.add (mk.family.smul t)
    have plot : PlotOn x univ := plotOn fm isOpen_univ
    have win (z) : t • r z ∈ window (Icc b d) := (window _).smul_mem t (win_r z)
    have ph : φ ∈ window (Icc b d) :=
      (window _).smul_mem t (window_mono adj mk.φ_support)
    have proj (z) : ℓ (x z).val = z := by
      dsimp only [ℓ, x]
      rw [smul_apply, val_add, map_add, ignores _ (win_n z),
        zero_add, val_smul, map_smul, mk.proj, inv_smul_smul₀ ht.ne']
    have mm (z) : D (x z) = D (n z) := by
      dsimp only [x]
      rw [map_add, map_smul, show D (r z) = 0 from mk.memory z, smul_zero, add_zero]
    have rd (z) : T (x z) = T (n z) := by
      dsimp only [x]
      rw [map_add, map_smul, mk.silent, smul_zero, add_zero]
    have flat (z) : B φ (x z) = I φ := by
      dsimp only [x]
      rw [map_add, ortho ph (win_n z) mn, zero_add]
      refine bracket_self fun p => ?_
      by_cases hp : p 0 ∈ Icc b v
      · exact Or.inl (congrArg (t • ·) (mk.φ_agree z p hp))
      · exact Or.inr (by simp [φ, mk.φ_support p hp])

    have update z (hz : z ∈ params) N (h : N ∈ News.sky) :
        I (x z) N = I (n z) N + c N * (t^2 * g z.1) := by
      dsimp only [x]
      rw [I_add, ortho (win z) (win_n z) mn, smul_zero, add_zero, I_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, show I (r z) N = _ from mk.energy z hz N h, mul_left_comm]
    have common (hm : m = .curve) : ∀ w ∈ x '' params, I w = I (x 0) := by
      have sl := mk.slope
      rw [hm] at sl
      obtain ⟨_, hg⟩ := sl
      rintro _ ⟨z, hz, rfl⟩
      exact I_eq fun N h => by
        rw [update z hz N h, update 0 zero_mem_params N h,
          show I (n z) = I (n 0) from energy hm z hz, hg]

    -- Bend near all centers x.
    have dp : D φ = 0 := by
      dsimp only [φ]
      rw [map_smul, show D ψ = 0 from mk.φ_mem, smul_zero]
    have pos N (h : N ∈ News.sky) : 0 < I φ N := by
      dsimp only [φ]
      rw [I_smul, Pi.smul_apply, show I ψ N = c N from mk.φ_energy N h]
      exact mul_pos ts (hp N h)
    have ho : ∀ w ∈ x '' params, ∀ η, B w (R η) = 0 := by
      rintro _ ⟨z, -, rfl⟩ η
      dsimp only [x]
      rw [B_comm, map_add, ortho (res.support η) (win_n z) rn,
        ortho (res.support η) (win z) mr.symm, add_zero]
    obtain ⟨F, G, U, W, bend⟩ := Bend.make
      (isCompact_params.image (continuousOn_univ.mp plot.continuousOn))
      common res (hb.trans (hv.trans (hu.trans hd))).le ha.le
      (window_mono (Icc_subset_Icc le_rfl dh.le) ph) dp pos
      (fun η => ortho ph (res.support η) mr) ho

    have blank (δ) : ℓ (L δ).val = 0 ∧ B φ (L δ) = 0 :=
      ⟨by simp [ℓ, ignores _ (win_L δ)], ortho ph (win_L δ) mn⟩
    obtain ⟨C, A, be, hA, h0, valid, fam, conf, cost⟩ := bind fm ℓ proj
      (fun h => (line h).add (((mk.affine h).mono (subset_univ _)).smul t))
      (fun z hz => by rw [rd, rd, reading z hz]) (fun z hz => by rw [mm, mm]; exact memory z hz)
      (fun z _ => flat z) bend L P lift right blank
    refine ⟨C, A, be, valid, hA, h0, ?_, ?_, fam, ⟨b, conf⟩, cost⟩
    · rw [be]
      exact mm
    · rw [be]
      exact ⟨_, slope mk.slope ts, fun x _ => mul_nonneg ts.le (mk.nonneg x), update⟩

end Pulse.Clockwork
end

namespace Assembly.Main
attribute [scoped instance] BlackHoleFormation.Pulse.Clockwork.api
end Assembly.Main

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
