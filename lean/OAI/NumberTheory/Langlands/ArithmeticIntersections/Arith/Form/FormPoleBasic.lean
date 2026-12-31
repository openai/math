module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormPole
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithFormBounds
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormBip
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Graph cut and pole degree

Finite pole means rational graph. The largest subform of the source on
which an arrow is integral exists iff the pole is finite; its degree
realizes the graph degree. The graph is integral exactly for pole zero
(i.e. the arrow is integral).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form

open scoped Ac

variable {R : Arith} {P Q : R.G} {L K : Form P} {M : Form Q} {f : Mor P Q}

/-- Largest subform on which an arrow is integral. -/
structure IsDomain (L : Form P) (M : Form Q) (f : Mor P Q) (K : Form P) : Prop where
  le : K ≤ L
  integral : K.Integral M f
  greatest ⦃I : Form P⦄ : I ≤ L → I.Integral M f → I ≤ K

theorem pole_lt_top : L.pole M f < ⊤ ↔ (L.bip M).Rational f.graph := by
  rw [pole, ← d_ne_bot, lt_top_iff_ne_top, EReal.toENNReal_ne_top_iff]
  generalize (L.bip M).d f.graph = x
  induction x <;> simp [← EReal.coe_sub, EReal.sub_bot]

theorem deg_le_d_graph (hle : K ≤ L) (hi : K.Integral M f) :
    (K.deg : EReal) ≤ (L.bip M).d f.graph := by
  have hj : K.Integral (L.bip M) (bip.lift (aid _) f) := by
    rw [integral_to_bip_iff, bip.lift_fst, bip.lift_snd, ← le_iff]
    exact ⟨hle, hi⟩
  have h := hj.d_le_d_push (bip.monic_graph f) ⊤
  rwa [d_top, Mor.push_top, bip.range_graph] at h

theorem pole_lt_of_integral (hle : K ≤ L) (hi : K.Integral M f) : L.pole M f < ⊤ := by
  rw [pole_lt_top, ← d_ne_bot]
  exact (lt_of_lt_of_le (by simp) (deg_le_d_graph hle hi)).ne'

theorem isDomain_of_deg (hle : K ≤ L) (hi : K.Integral M f)
    (hdeg : (L.bip M).d f.graph ≤ K.deg) : L.IsDomain M f K := by
  refine ⟨hle, hi, ?_⟩
  intro I hl' hi'
  obtain ⟨J, hj⟩ := exists_lub hle hl'
  have hji : J.Integral M f := .of_lub hj hi hi'
  have hjl : J ≤ L := hj.2 (by simp [upperBounds, hle, hl'])
  have hdeg' : J.deg ≤ K.deg :=
    EReal.coe_le_coe_iff.mp ((deg_le_d_graph hjl hji).trans hdeg)
  have hkj : K ≤ J := hj.1 (by simp)
  have e : K = J := hkj.eq_or_lt.resolve_right (fun h => (deg_strictMono h).not_ge hdeg')
  rw [e]
  exact hj.1 (by simp)

private theorem exists_sub {i : Mor P Q} (hi : i.Monic) (hr : M.Rational i.range) :
    ∃ K : Form P, K.Integral M i ∧ M.d i.range = K.deg := by
  let A := M.rep.sub (M.rep.sat i.range) i hi hr.fiber_sat
  have hj : A.form.Integral M.rep.form i :=
    (A.integral_form ..).mpr ⟨_, M.rep.sub_map ..⟩
  rw [form_rep] at hj
  refine ⟨A.form, hj, ?_⟩
  rw [A.deg_form]
  exact hr.d_eq

private theorem exists_domain_aux (hp : L.pole M f < ⊤) :
    ∃ K, L.IsDomain M f K ∧ (L.bip M).d f.graph = K.deg := by
  rw [pole_lt_top, ← bip.range_graph] at hp
  obtain ⟨K, hi, hdeg⟩ := exists_sub (bip.monic_graph f) hp
  rw [bip.range_graph] at hdeg
  rw [integral_to_bip_iff, bip.lift_fst, bip.lift_snd, ← le_iff] at hi
  exact ⟨_, isDomain_of_deg hi.1 hi.2 hdeg.le, hdeg⟩

theorem exists_domain (hp : L.pole M f < ⊤) : ∃ K, L.IsDomain M f K :=
  (exists_domain_aux hp).imp fun _ => And.left

namespace IsDomain

variable (h : L.IsDomain M f K)

include h

theorem unique {I} (h' : L.IsDomain M f I) : K = I :=
  le_antisymm (h'.greatest h.le h.integral) (h.greatest h'.le h'.integral)

theorem pole_lt : L.pole M f < ⊤ :=
  pole_lt_of_integral h.le h.integral

theorem d_graph : (L.bip M).d f.graph = K.deg := by
  obtain ⟨I, hi, hd⟩ := exists_domain_aux h.pole_lt
  rwa [h.unique hi]

theorem pole_eq : L.pole M f = ENNReal.ofReal (L.deg - K.deg) := by
  rw [pole, h.d_graph, ← EReal.coe_sub, EReal.real_coe_toENNReal]

theorem pole_toReal : (L.pole M f).toReal = L.deg - K.deg := by
  rw [h.pole_eq, ENNReal.toReal_ofReal (sub_nonneg.mpr (deg_mono h.le))]

end IsDomain

theorem pole_le (hle : K ≤ L) (hi : K.Integral M f) :
    L.pole M f ≤ ENNReal.ofReal (L.deg - K.deg) := by
  obtain ⟨I, h⟩ := exists_domain (pole_lt_of_integral hle hi)
  rw [h.pole_eq]
  exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (deg_mono (h.greatest hle hi)) _)

theorem Integral.isDomain (hi : L.Integral M f) : L.IsDomain M f L :=
  ⟨le_rfl, hi, fun _ h _ => h⟩

theorem pole_eq_zero : L.pole M f = 0 ↔ L.Integral M f := by
  constructor
  · intro hz
    obtain ⟨K, h⟩ := exists_domain (hz.trans_lt (by simp))
    rw [h.pole_eq, ENNReal.ofReal_eq_zero, sub_nonpos] at hz
    have e := h.le.eq_or_lt.resolve_right fun h => (deg_strictMono h).not_ge hz
    exact e ▸ h.integral
  · intro hi
    simp [hi.isDomain.pole_eq]

theorem d_graph_le : (L.bip M).d f.graph ≤ L.deg := by
  rcases eq_or_ne ((L.bip M).d f.graph) ⊥ with h | h
  · simp [h]
  · obtain ⟨K, h⟩ := exists_domain (pole_lt_top.mpr (d_ne_bot.mp h))
    rw [h.d_graph, EReal.coe_le_coe_iff]
    exact deg_mono h.le

theorem d_graph_eq : (L.bip M).d f.graph = L.deg ↔ L.Integral M f :=
  ⟨fun h => pole_eq_zero.mp (by rw [pole, h, ← EReal.coe_sub]; simp),
   fun h => h.isDomain.d_graph⟩

theorem coe_pole : (L.pole M f : EReal) = L.deg - (L.bip M).d f.graph :=
  EReal.coe_toENNReal ((EReal.sub_nonneg (by simp) (by simp)).mpr d_graph_le)

theorem pole_aid_eq_zero : L.pole K (aid P) = 0 ↔ L ≤ K :=
  pole_eq_zero.trans (le_iff L K).symm

@[simp] theorem pole_aid_self (L : Form P) : L.pole L (aid P) = 0 :=
  pole_aid_eq_zero.mpr le_rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form
