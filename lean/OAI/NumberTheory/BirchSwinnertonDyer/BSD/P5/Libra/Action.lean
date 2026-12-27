module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Libra.Second
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSpec.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.FontaineActual
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Compare
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.AlphaJet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.JetLaws

/-!
# Continuous action on second jets
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P5.Libra

open Common Hodge P4 P6.SampleSpec BSDSpec BSDSpec.Libra
open Filter Topology

abbrev sky (p : Nat.Primes) : Fontaine p (atlas.zeta p) := fontaine p

namespace Sky

section

/-! Via our period rings, smooth functions give continuous jets and back. -/

variable {p : Nat.Primes}

private lemma level (y : BDRPlus p) :
    algebraMap _ (BDR p) y / BDR.t p ^ 2 ∈ BDR.plus p ↔
      algebraMap _ (Jet p 2) y = 0 := by
  rw [Jet.eq_zero, ← BDR.mem_fil_nat, BDR.mem_fil, zpow_natCast]

private lemma small (p : Nat.Primes) {ε : ℝ} (h : 0 < ε) :
    ∃ m : ℕ, ‖(p : ℚ_[p]) ^ m‖ < ε := by
  simp only [norm_pow]
  exact ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _)
    Padic.norm_p_lt_one).eventually (gt_mem_nhds h)).exists

private lemma fine (m : ℕ) (y : BDRPlus p) :
    Fine (sky p) m (algebraMap _ (BDR p) y) ↔
      ‖algebraMap _ (Jet p 2) y‖ ≤ ‖(p : ℚ_[p]) ^ m‖ := by
  have init : Fine (sky p) m (algebraMap _ (BDR p) y) ↔
      ∃ a : AInf p, (algebraMap _ (BDR p) y - (p : BDR p) ^ m * algebraMap _ _ a)
        / BDR.t p ^ 2 ∈ BDR.plus p := Iff.rfl
  rw [init]
  have ne : (p : ℚ_[p]) ^ m ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr p.2.ne_zero)
  rw [← div_le_one (norm_pos_iff.mpr ne), div_eq_inv_mul, ← norm_inv, ← norm_smul,
    Jet.unitBall]
  refine exists_congr fun a => ?_
  have k := level (y - (p : BDRPlus p) ^ m * algebraMap _ _ a)
  simp only [map_sub, map_mul, map_pow, map_natCast, ← IsScalarTower.algebraMap_apply] at k
  rw [k, sub_eq_zero, eq_comm (a := algebraMap _ (Jet p 2) a), inv_smul_eq_iff₀ ne,
    Algebra.smul_def, map_pow, map_natCast]

/-- The continuous jet represented by x. -/
@[expose] def Rep (x : GalAbs ℚ → BDR p) (z : GJet p 2) : Prop :=
  ∀ g, ∃ a : BDRPlus p, algebraMap _ _ a = x g ∧ algebraMap _ _ a = z g

variable {x y : GalAbs ℚ → BDR p} {z w : GJet p 2}

lemma Rep.smooth (h : Rep x z) : Smooth (sky p) x := by
  constructor
  · intro g
    obtain ⟨a, ha, -⟩ := h g
    exact (BDR.mem_plus ..).mpr ⟨_, ha⟩
  · intro g m
    have pos : 0 < ‖(p : ℚ_[p]) ^ m‖ :=
      norm_pos_iff.mpr (pow_ne_zero _ (Nat.cast_ne_zero.mpr p.2.ne_zero))
    filter_upwards [Metric.tendsto_nhds.mp (z.continuous.tendsto g) _ pos] with j hj
    obtain ⟨a, ha, ea⟩ := h g
    obtain ⟨b, hb, eb⟩ := h j
    change Fine (sky p) m (x j - x g)
    rw [← hb, ← ha, ← map_sub, fine, map_sub, ea, eb, ← dist_eq_norm]
    exact hj.le

private lemma represented (h : Smooth (sky p) x) : ∃ z, Rep x z := by
  choose a ha using fun g => (BDR.mem_plus ..).mp (h.1 g)
  refine ⟨⟨fun g => algebraMap _ _ (a g), ?_⟩, fun g => ⟨_, ha g, rfl⟩⟩
  rw [continuous_iff_continuousAt]
  intro g
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨m, hm⟩ := small p hε
  filter_upwards [h.2 g m] with j hj
  rw [dist_eq_norm, ← map_sub]
  exact lt_of_le_of_lt ((fine m _).mp (by rw [map_sub, ha, ha]; exact hj)) hm

private lemma through (hz : Rep x z) (hw : Rep y w)
    (e : ∀ g, (x g - y g) / BDR.t p ^ 2 ∈ BDR.plus p) : z = w := by
  ext g
  obtain ⟨a, ha, ea⟩ := hz g
  obtain ⟨b, hb, eb⟩ := hw g
  rw [← ea, ← eb, ← sub_eq_zero, ← map_sub, ← level, map_sub, ha, hb]
  exact e g

private lemma compact (p : Nat.Primes) (P : GJet p 2 → Prop) (h : ∀ᶠ z in 𝓝 0, P z) :
    ∃ m, ∀ x z, Rep x z → (∀ g, Fine (sky p) m (x g)) → P z := by
  obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff.mp h
  obtain ⟨m, hm⟩ := small p hε
  refine ⟨m, fun x z r b => he ?_⟩
  rw [dist_zero_right]
  refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (norm_nonneg _)).mpr (fun g => ?_)) hm
  obtain ⟨a, ha, ea⟩ := r g
  rw [← ea, ← fine, ha]
  exact b g

end

/-! Transport the jet action of a bead to these functions and to rational towers. -/

open Log

variable {C : Context} (B : Bead C) (p : Nat.Primes)

private abbrev J (z : GJet p 2) :=
  liftF C p (B.jet p 2 z).coeHom

open Classical in
private def send (x : GalAbs ℚ → BDR p) :=
  if h : Smooth (sky p) x then J B p (represented h).choose else 0

private lemma send_eq {x : GalAbs ℚ → BDR p} {z} (r : Rep x z) :
    send B p x = J B p z := by
  rw [send, dite_eq_left r.smooth,
    through (represented r.smooth).choose_spec r (fun _ => by simp)]

private lemma close (n : ℕ) : ∀ᶠ z in 𝓝 (0 : GJet p 2), QTw.Close n (J B p z) := by
  have c : Tendsto (fun z : GJet p 2 => ((p : ℚ_[p]) ^ n)⁻¹ • z) (𝓝 0) (𝓝 0) := by
    have h := (tendsto_id (x := 𝓝 (0 : GJet p 2))).const_smul (((p : ℚ_[p]) ^ n)⁻¹)
    erw [smul_zero (A := GJet p 2) (((p : ℚ_[p]) ^ n)⁻¹)] at h
    exact h
  filter_upwards [c.eventually (B.jet_small p 2)] with z hz
  let w := ((p : ℚ_[p]) ^ n)⁻¹ • z
  obtain ⟨u, e⟩ := liftF_over C p (B.jet p 2 w).coeHom hz
  have d : p.val ^ n • w = z := by
    rw [← Nat.cast_smul_eq_nsmul ℚ_[p], Nat.cast_pow]
    exact smul_inv_smul₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr p.2.ne_zero)) z
  refine ⟨u, ?_⟩
  rw [← d, J, map_nsmul, ← e, ← map_nsmul (liftF C p)]
  rfl

private lemma split :
    Bead.Bipro ((B.layerT p).hom ≫ B.incH.finite p) (B.liftS.finite p)
      (B.projH.finite p ≫ (B.layerT p).inv) (B.shortS.finite p) := by
  have h : Bead.Bipro (B.incH.finite p) (B.liftS.finite p) (B.projH.finite p) (B.shortS.finite p) :=
    (B.layers.map (Raw.baseChange C.R.W.aAQ)).map (Raw.baseChange (C.R.af p))
  constructor
  · rw [Category.assoc, ← Category.assoc (B.incH.finite p), h.ir, Category.id_comp,
      Iso.hom_inv_id]
  · exact h.jp
  · rw [Category.assoc, h.ip, Limits.comp_zero]
  · rw [← Category.assoc, h.jr, Limits.zero_comp]
  · rw [Category.assoc, Iso.inv_hom_id_assoc, h.sum]

lemma section_eq :
    QTw.comp (liftF C p (B.liftS.finite p)) (liftF C p (B.shortS.finite p)) = QTw.id p _ := by
  rw [← liftF_comp, (split B p).jp, liftF_id]

def action :
    JetAction (sky p) (qDust C B.shortS.rational) (fun a => qDust C (B.alpha a 2)) where
  act := send B p
  through hx hy e := by
    obtain ⟨z, hz⟩ := represented hx
    obtain ⟨w, hw⟩ := represented hy
    rw [send_eq B p hz, send_eq B p hw, through hz hw e]
  one := by
    have : Rep (p := p) 1 1 := fun _ => ⟨1, map_one _, map_one _⟩
    refine (send_eq B p this).trans ?_
    rw [J, map_one]
    exact liftF_id ..
  mul {x y} hx hy := by
    obtain ⟨z, hz⟩ := represented hx
    obtain ⟨w, hw⟩ := represented hy
    have k : Rep (x * y) (z * w) := by
      intro g
      obtain ⟨a, ha, ea⟩ := hz g
      obtain ⟨b, hb, eb⟩ := hw g
      exact ⟨a * b, (map_mul ..).trans (congrArg₂ _ ha hb),
        (map_mul ..).trans (congrArg₂ _ ea eb)⟩
    rw [send_eq B p k, send_eq B p hz, send_eq B p hw, J, map_mul]
    exact liftF_comp ..
  add {x y} hx hy := by
    obtain ⟨z, hz⟩ := represented hx
    obtain ⟨w, hw⟩ := represented hy
    have k : Rep (x + y) (z + w) := by
      intro g
      obtain ⟨a, ha, ea⟩ := hz g
      obtain ⟨b, hb, eb⟩ := hw g
      exact ⟨a + b, (map_add ..).trans (congrArg₂ _ ha hb),
        (map_add ..).trans (congrArg₂ _ ea eb)⟩
    rw [send_eq B p k, send_eq B p hz, send_eq B p hw, J, map_add]
    exact map_add (liftF C p) _ _
  small n := by
    obtain ⟨m, hm⟩ := compact p _ (close B p n)
    refine ⟨m, fun x hx b => ?_⟩
    obtain ⟨z, r⟩ := represented hx
    rw [send_eq B p r]
    exact hm x z r b
  algebraic a := by
    have k : Rep (fun g => (sky p).ι (atlas.prolong p (g⁻¹ a))) (GJet.embed p 2 a) :=
      fun g => ⟨algebraMap (PadicAlgCl p) _ (atlas.prolong p (g⁻¹ a)),
        (IsScalarTower.algebraMap_apply ..).symm, rfl⟩
    refine (send_eq B p k).trans ?_
    rw [J, ← B.alpha_jet p (.inr rfl)]
    rfl
  layer := by
    have : (qDust C B.shortS.rational).fin p = liftF C p (B.shortS.finite p) := rfl
    rw [this]
    have h := split B p
    refine ⟨liftF C p ((B.layerT p).hom ≫ B.incH.finite p),
      liftF C p (B.projH.finite p ≫ (B.layerT p).inv), liftF C p (B.liftS.finite p),
      ?_, section_eq B p, ?_, ?_, ?_⟩
    · rw [← liftF_comp, h.ir, liftF_id]
    · rw [← liftF_comp, h.ip, map_zero]
    · rw [← liftF_comp, ← liftF_comp, ← map_add, h.sum, liftF_id]
    · have k : Rep (fun _ => (sky p).t) (GJet.t p 2) := fun _ => ⟨BDRPlus.t p, rfl, rfl⟩
      refine (send_eq B p k).trans ?_
      rw [J, B.jet_t, liftF_comp]

lemma act_eq {x : GalAbs ℚ → BDR p} {z} (r : Rep x z) :
    (action B p).act x = liftF C p (B.jet p 2 z).coeHom :=
  send_eq B p r

end Sky
end BSD.P5.Libra

end OAI.NumberTheory.BirchSwinnertonDyer
