module

public import OAI.NumberTheory.BSD.C11.A.Bridge.Track
import OAI.NumberTheory.BSD.C11.A.Bridge.Visible
import OAI.NumberTheory.BSD.C11.A.Bridge.Transfer
public import OAI.NumberTheory.BSD.C05.Energy.Grad.Tilt
import OAI.NumberTheory.BSD.C09.Quaternion.Basic
import OAI.NumberTheory.BSD.C05.Energy.Limit.EnergyTransfer

/-!
# Passage through the rank limit

Transfer of Bridge, using convergence of energy at recovering tilts
as the separate analytical input.
-/

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Filter Topology

namespace OAI.NumberTheory.BSD.C11.Bridge

private lemma pressure_iff {L M : Type*} [RankLat L] [RankLat M]
    {f : L → M} {vis : L → Prop}
    {D : Degree L} {H : Degree M} {β c : ℝ} (hf : D.Finite) :
    Bridge f vis D H β c ↔ ∀ A, D.Simple A → ∀ T, On vis T → ∀ B, H.Simple B →
      ∀ t : ℝ, 0 < t → t < 1 →
      target f D H β c t A T B ≤ (1+t) * ((D.tilt A).energy - size A ^ 2 / 2) := by
  refine ⟨fun h A hA T hT B hB t ht ht' => h.target_le hA hT hB ht ht' ?_, fun h => ?_⟩
  · intro J hJ
    rw [D.gain_one _ hJ]
    exact sub_le_sub ((hf.tilt A).bound J (hJ.tilt A)) le_rfl
  · refine iff_competitor.mpr (fun A hA T hT B hB t ht ht' ε hε => ?_)
    obtain ⟨J,hJ,e⟩ := (D.tilt A).exists_obj_gt
      (sub_lt_self _ (div_pos hε (show 0 < 1+t by positivity)))
    rw [D.simple_tilt] at hJ
    refine ⟨J,hJ,(h A hA T hT B hB t ht ht').trans ?_⟩
    rw [D.gain_one _ hJ]
    rw [sub_lt_comm, lt_div_iff₀ (by positivity)] at e
    linarith only [e]

variable {ι κ : Type} [Fintype κ] {U : Ultrafilter ι}
    {L M : ι → Type 1} [∀ i, RankLat (L i)] [∀ i, RankLat (M i)]
    {K N : Type 1} [RankLat K] [RankLat N]
    {r : RLim U 1 L K} {p : RLim U 1 M N}
    {D : ∀ i, QDegree κ (L i)} {E : QDegree κ K}
    {H : ∀ i, Degree (M i)} {J : Degree N}
    {v : ι → QCol κ} {x : QCol κ}
    {β : Set.Ioc (0:ℝ) 1} {c : ι → ℝ}
    {f : ∀ i, L i → M i} {g : K → N}

public lemma pass
    (hD : QDegree.IsLimit r D E β) (hH : p.Relax H J)
    (hf : ∀ i, Embed 1 (f i)) (hg : Embed 1 g)
    (hfg : ∀ a, p.lim (fun i => f i (a i)) = g (r.lim a))
    (hm : ∀ i, Matches (f i) ((D i).probe (v i)) (H i))
    (hb : ∀ i, Bridge (f i) (D i).reg ((D i).probe (v i)) (H i) β (c i))
    (hv : Tendsto v U (𝓝 x)) (hc : Tendsto c U (𝓝 0))
    (hu : (E.probe x).RegularUSC)
    (hfin : ∀ᶠ i in U, ((D i).probe (v i)).Finite)
    (htilt : ∀ k A a, Track r k A a →
      (∀ j : Fin k.n, QDegree.Rec r D E (fun i => cut (A i) (k j.succ)) (cut a (k j.succ))) →
      Tendsto (fun i => (((D i).probe (v i)).tilt (A i)).energy) U
        (𝓝 (((E.probe x).tilt a).energy))) :
    Matches g (E.probe x) J ∧
    Bounds (Seen r (fun i => (D i).reg)) g (E.probe x) J ∧
    Bridge g (Seen r (fun i => (D i).reg)) (E.probe x) J β 0 := by
  let d i := (D i).probe (v i)
  let e := E.probe x
  let s := Seen r (fun i => (D i).reg)
  have fin : e.Finite := hD.finite_probe x
  have top : r.Rec d e ⊤ := hD.rec_top.probe_moving hv
  have br : Bridge g s e J β 0 := by
    refine (pressure_iff fin).mpr ?_
    intro a ha τ hτ b hb' t ht ht'
    obtain ⟨k,A,hA,sa,ra⟩ := Track.lift_q hD v (on_iff.mpr ha)
    obtain ⟨_,T,hT,st⟩ := Track.lift_seen d hτ
    obtain ⟨_,B,hB,sb,tb⟩ := Track.lift_relax hH hb'
    have ta := hA.tendsto_spread top (fun j => (ra j).probe_moving hv)
    have lt : Tendsto (fun i => target (f i) (d i) (H i) β (c i) t (A i) (T i) (B i)) U
        (𝓝 (target g e J β 0 t a τ b)) := by
      have l := hB.tendsto_dist_sq (hT.push hf hg hfg)
      exact (((ta.const_mul _).add (tb.sub (l.div_const _))).add (hc.const_mul _)).sub
        ((hA.tendsto_dist_sq hT).div_const _)
    refine le_of_tendsto_of_tendsto lt
      (((htilt k A a hA ra).sub (hA.tendsto_size_sq.div_const _)).const_mul _) ?_
    exact hfin.mono fun i hi => (pressure_iff hi).mp (hb i) _ (sa i) _
      (on_iff.mpr (st i)) _ (sb i) t ht ht'
  have hd (z) (hz : e.reg z) : s z ∧ J.reg (g z) ∧ e.d z ≤ J.d (g z) := by
    obtain ⟨a,ha⟩ := hD.recover hz
    have hr : r.Rec d e a := ha.probe_moving hv
    refine ⟨⟨a,ha.lim,ha.eventually_reg⟩,?_⟩
    rw [← J.coe_le_extd, ← ha.lim, ← hfg]
    apply hH.upper
    intro t ht
    filter_upwards [hr.pays t ht] with i hi
    refine ⟨(hm _ _ hi.1).1,?_⟩
    rw [(hm _ _ hi.1).2]
    exact hi.2
  have he : e.d ⊤ = J.d ⊤ := by
    have t := top.tendsto
    have u := hH.rec_top.tendsto
    rw [show r.lim ⊤ = ⊤ from r.lim_top] at t
    rw [p.lim_top] at u
    refine tendsto_nhds_unique t (u.congr (fun i => ?_))
    rw [← (hf i).top, (hm i _ ((d i).reg_top)).2]
    rfl
  obtain ⟨h₁,h₂⟩ := br.visible hg fin hu hd he
    (fun _ _ => Seen.inf (fun i _ _ => (D i).reg_inf))
    (fun _ _ => Seen.sup (fun i _ _ => (D i).reg_sup))
  exact ⟨h₁,h₂,br⟩


private lemma tilt_fee {L : Type*} [RankLat L] (d : Degree L) {k : Levels} {a : F L}
    (h : k.Supports a) :
    d.tilt a = (d.fee (k.sample a) k.jump).shift k.lo := by
  refine Degree.ext _ _ (fun _ => Iff.rfl) (fun x hx => ?_)
  rw [d.d_tilt hx, pair_comm, indic, h.pair_ind_eq, (d.fee ..).d_shift hx,
    d.d_fee _ (show 0 ≤ k.jump from fun i => (k.jump_pos i).le) hx]
  simp only [Levels.sample, inf_comm x]
  ring

private lemma tilt_energy {L : Type*} [RankLat L] {d : Degree L} {k : Levels} {a : F L}
    (h : k.Supports a) (hf : d.Finite) :
    (d.tilt a).energy = (d.fee (k.sample a) k.jump).energy +
      (k.lo * (d.fee (k.sample a) k.jump).d ⊤ + total L * k.lo ^ 2 / 2) := by
  rw [tilt_fee d h]
  exact Degree.energy_shift _ (hf.fee ..) _

open Paints

private lemma tendsto_tilt {P : Paint}
    {D : ∀ i, MatrixDegree P (L i)} {E : MatrixDegree P K}
    (h : MatrixDegree.IsLimit r D E)
    {T : ι → P.Swatch} {X} (ht : Tendsto T U (𝓝 X))
    (hp : ∀ᶠ i in (U : Filter ι), 0 ≤ T i) (hx : 0 ≤ X)
    (he : Tendsto (fun i => ((D i).view (T i)).energy) U (𝓝 0))
    {k A a} (hA : Track r k A a)
    (ha : ∀ j, MatrixDegree.Rec r D E (fun i => k.sample (A i) j) (k.sample a j)) :
    Tendsto (fun i => (((D i).view (T i)).tilt (A i)).energy) U
      (𝓝 (((E.view X).tilt a).energy)) := by
  rw [tilt_energy hA.support (h.finite_view hx)]
  have holds := h.keeps_of_zero hx (by simpa using he.sub (h.drift_energy ht hp))
  have e := (h.keeps_iff_fee ht hp ha k.jump).mp holds
  refine (e.add (((h.rec_top.d_view_fee ht hp hA.lim k.jump).const_mul _).add
    ((h.rec_top.len.mul_const _).div_const _))).congr' ?_
  exact (h.eventually_finite hp).mono fun i hi => (tilt_energy (hA.each i) hi).symm

open QHerm

private lemma probe_eq {K : Type*} [RankLat K]
    (D : QDegree κ K) (x : QCol κ) (β : Set.Ioc (0:ℝ) 1) :
    D.probe x = (D.real β).view (rinse β (rankOne x)) :=
  (D.view_real_rinse β (rankOne_nonneg x)).symm

public theorem bridgeLimit : BridgeLimit where
  pass := by
    intro ι κ iκ U L M iL iM K N iK iN r p D E H J v x β c f g hD hH hf hg hfg hm hb hv hc he
    let T i := rinse β (rankOne (v i))
    let X := rinse β (rankOne x)
    have ht : Tendsto T U (𝓝 X) := tendsto_rinse β ((continuous_rankOne.tendsto x).comp hv)
    have hp : ∀ᶠ i in (U : Filter ι), 0 ≤ T i :=
      .of_forall fun i => rinse_nonneg β (rankOne_nonneg (v i))
    have hx : 0 ≤ X := rinse_nonneg β (rankOne_nonneg x)
    apply pass hD hH hf hg hfg hm hb hv hc
    · rw [probe_eq _ _ β]; exact hD.real.rusc.view hx
    · simp only [probe_eq _ _ β]
      exact hD.real.eventually_finite hp
    · intro k A a hA ha
      simp only [probe_eq _ _ β] at he ⊢
      exact tendsto_tilt hD.real ht hp hx he hA (fun j => (ha j).real β)

end OAI.NumberTheory.BSD.C11.Bridge
