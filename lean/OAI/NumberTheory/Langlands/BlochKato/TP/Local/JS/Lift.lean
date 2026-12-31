module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Pair
public import OAI.NumberTheory.Langlands.VisibleCp
public import OAI.NumberTheory.Langlands.Cyclo
import OAI.NumberTheory.Langlands.Tilt.TiltClosed
import OAI.NumberTheory.Langlands.LFieldCountable

/-!
# Lifting constants and probes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS

open _root_.NumberField

variable {p : ℕ} [Fact p.Prime] {α : ClosureHom ℚ ℚ_[p]}
    {K L : GField}

def Lift (α : ClosureHom ℚ ℚ_[p]) (K : GField) (c : TiltO p) : Prop :=
  ∃ a : 𝓞 K, K.localCp α a = c.val.sharp

namespace Lift

open ArithmeticGeometry.Langlands

variable {c d e : TiltO p}

lemma constant (α : ClosureHom ℚ ℚ_[p]) {q : ℕ} (hq : 1 < q)
    (hK : GField.cyclo (q-1) ≤ K) (hc : c ^ q = c) : Lift α K c := by
  have h : c.val.sharp ^ q = c.val.sharp := by
    rw [← map_pow, show c.val ^ q = c.val from congrArg Subtype.val hc]
  by_cases hz : c.val.sharp = 0
  · exact ⟨0, by rw [hz]; exact (K.localCp α).map_zero⟩
  have hp : c.val.sharp ^ (q-1) = 1 := by
    apply mul_right_cancel₀ hz
    rw [one_mul, ← pow_succ, Nat.sub_add_cancel hq.le, h]
  have : NeZero (q-1) := ⟨by omega⟩
  obtain ⟨ζ, hζ⟩ := (GField.cyclo_le _ _).mp hK
  obtain ⟨i, -, hi⟩ :=
    (hζ.map_of_injective (K.localCp α).injective).eq_pow_of_pow_eq_one hp
  exact ⟨⟨ζ^i, (hζ.isIntegral (by omega)).pow _⟩, (map_pow ..).trans hi⟩

lemma mono (h : Lift α K c) (hK : K ≤ L) : Lift α L c := by
  obtain ⟨a, ha⟩ := h
  exact ⟨⟨_, a.property.map (GField.incl hK).toIntAlgHom⟩,
    (GField.localCp_incl α L K hK _).trans ha⟩

lemma mul (h : Lift α K c) (g : Lift α K d) : Lift α K (c*d) := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := g
  exact ⟨a*b, (map_mul _ (a:K) b).trans ((congrArg₂ (·*·) ha hb).trans (map_mul ..).symm)⟩

/-- Match an affine probe up to p, allowing the badge offset. -/
lemma probe (s : K.G) (hc : Lift α K c) (hd : Lift α K d) (he : Lift α K e) :
    ∃ a : 𝓞 K, dist (d*c+e).val.sharp (K.localCp α (s⁻¹ a)) ≤ (p:ℝ)⁻¹ := by
  obtain ⟨a, ha⟩ := hd.mul hc
  obtain ⟨b, hb⟩ := he
  let z : K := (a:K) + b
  refine ⟨⟨s z, (a.property.add b.property).map s.toRingHom.toIntAlgHom⟩, ?_⟩
  change dist _ (K.localCp α (s.symm (s _))) ≤ _
  rw [s.symm_apply_apply]
  dsimp only [z]
  rw [map_add, ha, hb, dist_eq_norm]
  exact (Tilt.norm_sharp_add_sub_le (d*c).val e.val).trans
    (mul_le_of_le_one_right (by positivity) (max_le (d*c).property e.property))

private lemma sharp_inj {f : ℕ} (hq : 1 < p^f)
    (hc : c ^ p^f = c) (hd : d ^ p^f = d)
    (h : c.val.sharp = d.val.sharp) : c = d := by
  apply Subtype.ext
  let z := c.val - d.val
  have small : ‖z‖ ≤ (p : ℝ)⁻¹ := by
    have nd : ‖d.val.val 0‖ ≤ 1 := (Tilt.norm_sharp d.val).trans_le d.property
    simpa only [z, dist_eq_norm, mul_one, pow_zero, pow_one] using
      (Tilt.coord_close_iff c.val d.val 0 nd).mp (by
        change ‖c.val.sharp - d.val.sharp‖ ≤ _
        rw [h, sub_self, norm_zero]
        positivity)
  by_contra hn
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  have hlt : ‖z‖ < 1 := small.trans_lt (inv_lt_one_of_one_lt₀
    (by exact_mod_cast (Fact.out : p.Prime).one_lt))
  have lower : ‖z‖^(p^f) < ‖z‖^1 := pow_right_strictAnti₀ hpos hlt hq
  have hp : z ^ p^f = z := by
    change (c.val-d.val) ^ p^f = _
    rw [sub_pow_char_pow]
    exact congrArg₂ (·-·) (congrArg Subtype.val hc) (congrArg Subtype.val hd)
  rw [pow_one, ← norm_pow, hp] at lower
  exact lower.false

lemma cast_eq (h : Lift α K c) {g g' : Gp p} (he : K.localProj α g = K.localProj α g')
    {f : ℕ} (hq : 1 < p^f) (hc : c ^ p^f = c) :
    castBy g c = castBy g' c := by
  obtain ⟨a, ha⟩ := h
  refine sharp_inj hq (by rw [← map_pow, hc]) (by rw [← map_pow, hc]) ?_
  rw [castBy_val, castBy_val, Tilt.sharp_smul, Tilt.sharp_smul, ← ha,
    ← K.localCp_localProj, ← K.localCp_localProj, he]

open Filter

/-- At sufficiently high level, provide tests of precise rational depth. -/
lemma eventually_scale (α : ClosureHom ℚ ℚ_[p]) (H : ℕ) {m : ℕ} (hm : 0 < m) :
    ∀ᶠ K : GField in atTop,
      ∃ c : TiltO p, Lift α K c ∧ c ≠ 0 ∧ (m : ℝ) * tv c = H := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq ((p : AlgClosure ℚ)^H) hm
  obtain ⟨K, b, rfl⟩ := GField.exists_emb a
  have hb : b^m = p^H := K.emb.injective (by rw [map_pow, ha, map_pow, map_natCast])
  have hi : IsIntegral ℤ b := IsIntegral.of_pow hm (by rw [hb]; exact (isIntegral_natCast p).pow _)
  obtain ⟨x, hx⟩ := Tilt.surjective_sharp (p := p) (K.localCp α b)
  have dp : Depth p (p : Cp p) 1 := by
    rw [← Tilt.sharp_pFlat, Depth, Tilt.norm_sharp, ← Tilt.scale_one]
    simp
  have dx : Depth p (x^m) (H:ℝ) := by
    rw [Depth, ← Tilt.norm_sharp, map_pow, hx, ← map_pow, hb, map_pow, map_natCast]
    simpa only [mul_one, Depth] using dp.pow H
  have unit : ‖x‖ ≤ 1 := by
    refine le_of_pow_le_pow_left₀ hm.ne' zero_le_one ?_
    rw [← norm_pow, one_pow]
    exact deep_zero_iff.mp (dx.deep.mono (by positivity))
  let c : TiltO p := ⟨x,unit⟩
  have dc : Depth p (c^m) (H:ℝ) := dx
  have hc : c ≠ 0 := fun e => dc.ne_zero (by rw [e, zero_pow hm.ne'])
  have lift : Lift α K c := ⟨⟨b,hi⟩, hx.symm⟩
  filter_upwards [eventually_ge_atTop K] with L hL
  exact ⟨c, lift.mono hL, hc, ((depth_tv hc).pow m).unique dc⟩

end Lift
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS
