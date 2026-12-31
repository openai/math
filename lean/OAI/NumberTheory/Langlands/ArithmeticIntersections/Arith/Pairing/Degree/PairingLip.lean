module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Pairing.Pairing
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormPole
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PairingProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
import OAI.NumberTheory.Langlands.MorMetric

/-! Metric control for degree-compatible pairing -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Pairing.Degree

variable {R S : Arith} {g : AF R.G S.G} {P : Pairing R S g} {a b c : ℝ}
    {X Y : R.G} {L : Form X} {L' : Form (g X)}

public theorem pole_le {M : Form Y} {M' : Form (g Y)}
    (hd : P.Degree a b) (ha : P.Additive)
    (hl : P X L L') (hm : P Y M M') (hc : 0 < c) (hac : a ≤ c)
    (f : Mor X Y) :
    L'.pole M' (g.map f) ≤ ENNReal.ofReal c * L.pole M f := by
  rcases eq_or_ne (L.pole M f) ⊤ with ht | ht
  · rw [ht, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne']
    exact le_top
  obtain ⟨K,hK⟩ := Form.exists_domain (lt_top_iff_ne_top.mpr ht)
  have hr : R.rank f.graph.obj = R.rank X := f.rk_graph
  have he : (L'.bip M').d (g.map f).graph = ((a * K.deg + b * R.rank X : ℝ) : EReal) := by
    rw [← g.sub_graph]
    have h := hd (ha hl hm) f.graph (by rw [hK.d_graph]; simp)
    rw [Form.d_reframe, IsoA.pull_eq_push, hK.d_graph, EReal.toReal_coe, hr] at h
    exact h
  have ht' : L'.pole M' (g.map f) < ⊤ := by
    rw [Form.pole_lt_top, ← Form.d_ne_bot, he]
    exact EReal.coe_ne_bot _
  obtain ⟨K',hK'⟩ := Form.exists_domain ht'
  rw [hK'.d_graph, EReal.coe_eq_coe_iff] at he
  rw [hK'.pole_eq, he, hd.deg hl, add_sub_add_right_eq_sub, ← mul_sub,
    hK.pole_eq, ← ENNReal.ofReal_mul hc.le, ← hK.pole_toReal]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hac ENNReal.toReal_nonneg)

public theorem edist_le {M : Form X} {M' : Form (g X)}
    (hd : P.Degree a b) (ha : P.Additive)
    (hl : P X L L') (hm : P X M M') (hc : 0 < c) (hac : a ≤ c) :
    edist L' M' ≤ ENNReal.ofReal c * edist L M := by
  rw [Form.edist_eq, Form.edist_eq, mul_add, ← g.map_aid]
  exact add_le_add (hd.pole_le ha hl hm hc hac _) (hd.pole_le ha hm hl hc hac _)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Pairing.Degree
