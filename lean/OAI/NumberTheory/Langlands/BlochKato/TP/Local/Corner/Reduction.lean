module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Corner.Probe
import OAI.ArithmeticGeometry.Langlands.PadicAlg
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Corner.Fresh
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Face.Integral

/-!
# Corner: mod-p contacts

Reduction mod p on tilt integers (via sharp) or algebraic integers
(via a face). Use this to test contact in the jump formula.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.Corner

open ArithmeticGeometry.Langlands

open Filter Topology
variable {p : ℕ} [Fact p.Prime]

local notation "O" => (unitBall (Cp p))

private def ev (w : Face p) : Intpt →+* O where
  toFun z := ⟨w.eval z,mem_integers_of_integral
    (IsIntegral.map w.eval.toIntAlgHom z.property)⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

abbrev Mod (p : ℕ) [Fact p.Prime] :=
  ↥(unitBall (Cp p)) ⧸ Ideal.span {(p : unitBall (Cp p))}

private def red : O →+* Mod p := Ideal.Quotient.mk _

private theorem red_eq {a b : O} : red a = red b ↔ ‖a.val - b.val‖ ≤ (p:ℝ)⁻¹ :=
  Ideal.Quotient.eq.trans (Ideal.mem_span_singleton.trans (PadicAlg.p_dvd _))

def place (w : Face p) : Intpt →+* Mod p := red.comp (ev w)

def ink : TiltO p →+* Mod p where
  toFun x := red (Tilt.sharpInt x)
  map_one' := by rw [map_one,map_one]
  map_mul' _ _ := by rw [map_mul,map_mul]
  map_zero' := by rw [map_zero,map_zero]
  map_add' x y := by
    rw [← map_add,red_eq]
    exact (Tilt.norm_sharp_add_sub_le x.val y.val).trans
      (mul_le_of_le_one_right (inv_pos.mpr (zero_lt_one.trans (p_one p))).le (max_le x.2 y.2))

theorem contact {w : Face p} {z : Intpt} {b : TiltO p} :
    place w z = ink b ↔ ‖w.eval z - Tilt.sharp b.val‖ ≤ (p:ℝ)⁻¹ :=
  red_eq (a:=ev w z) (b:=Tilt.sharpInt b)

theorem match_place (w : Face p) (b : TiltO p) : ∃ z, place w z = ink b := by
  have m : ‖Tilt.sharp b.val‖ ≤ 1 := (Tilt.sharpInt b).property
  obtain ⟨z,h⟩ := w.approximate _ m (inv_pos.mpr (zero_lt_one.trans (p_one p)))
  exact ⟨z,contact.mpr h.le⟩

theorem place_spot (w : Face p) (z : Intpt) :
    ∃ U : Spot p, w ∈ U ∧ ∀ w' ∈ U, place w' z = place w z := by
  let U : Spot p := ⟨{v | v.eval z = w.eval z}, (Face.step_eval p z).map (· = w.eval z)⟩
  refine ⟨U,rfl,fun v hv => congrArg red (Subtype.ext hv : ev v z = ev w z)⟩

private theorem ge {U : Spot p} {D} {z}
    (h : ∀ w ∈ U, place w z = 0) : (U.lens D).ge z 1 := by
  have pp := zero_lt_one.trans (p_one p)
  intro w hw
  rw [← w.norm_eval,neg_one_mul,Real.exp_neg,Real.exp_log pp]
  have e := red_eq.mp (show red (ev w z) = red 0 by rw [map_zero]; exact h w hw)
  rw [← sub_zero (w.eval _)]
  exact e

private theorem char : (p : Mod p) = 0 := by
  rw [← map_natCast red]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr dvd_rfl)

theorem mod_pow_add (a b : Mod p) (n : ℕ) : (a+b)^(p^n) = a^(p^n) + b^(p^n) := by
  cases subsingleton_or_nontrivial (Mod p)
  · exact Subsingleton.elim ..
  · have := (CharP.charP_iff_prime_eq_zero Fact.out).mpr (char (p:=p))
    exact add_pow_char_pow ..

theorem dvd_ge {U : Spot p} {D} {z} (h : (p : Intpt) ∣ z) : (U.lens D).ge z 1 := by
  obtain ⟨a,rfl⟩ := h
  exact ge fun w _ => by rw [map_mul,map_natCast,char,zero_mul]

theorem unit {U : Spot p} {f} (m : f ∈ U)
    {a b} (h : (p : Intpt) ∣ 1 - a*b) {D} : (U.lens D).unit a := by
  have k (w) (hw : w ∈ U) : 1 ≤ w.abv a := by
    have pp := p_one p
    have g := dvd_ge (D:=D) h w hw
    rw [← w.norm_eval,neg_one_mul,Real.exp_neg,Real.exp_log (zero_lt_one.trans pp)] at g
    change ‖(ev w (1 - a*b)).val‖ ≤ _ at g
    rw [map_sub,map_one,map_mul] at g
    rw [← w.norm_eval]
    let x := (ev w a).val
    let y := (ev w b).val
    by_contra! lt
    have j : ‖x*y‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (ev w b).property).trans_lt lt
    have e := IsUltrametricDist.norm_add_le_max (1-x*y) (x*y)
    rw [sub_add_cancel,norm_one] at e
    exact (max_lt (g.trans_lt (inv_lt_one_of_one_lt₀ pp)) j).not_ge e
  constructor
  · rintro rfl
    apply (not_le_of_gt (show (0:ℝ) < 1 from zero_lt_one)); simpa using k f m
  · simpa using k

theorem Probe.jump (T : Probe p)
    {s} (h : T.Beam s)
    {i l w l' w' r} (hi : T.L.x ≠ i) (fit : FitsMark i l w) (fit' : FitsMark i l' w')
    (band : ∀ b, s b ∈ (T.W.P.cut i).band l (l+w))
    {n : ℕ} (step : T.L.Step T.Δ (p^n) l w l' w' r)
    {β z} (hz : ∀ v ∈ T.U, place v β ^ (p^n) = place v z)
    (b) :
    T.W.P.read i z r (T.W.P.put i l' w' (s b)) = T.W.P.read i z r (s (b*β)) := by
  apply h.jump _ (dvd_ge (dvd_zero _)) hi fit fit' band ⟨n,rfl⟩ step
  · exact ge fun v hv => by rw [map_sub,map_pow,sub_eq_zero]; exact hz v hv
  intro a
  obtain ⟨x,y,xu,yu,e⟩ := center_sum a
  refine ⟨x,y,unit T.mem (b:=↑(xu.unit⁻¹)) ?_,unit T.mem (b:=↑(yu.unit⁻¹)) ?_,e.symm⟩
  · rw [show x * _ = _ from xu.unit.mul_inv, sub_self]; exact dvd_zero _
  · rw [show y * _ = _ from yu.unit.mul_inv, sub_self]; exact dvd_zero _

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.Corner
