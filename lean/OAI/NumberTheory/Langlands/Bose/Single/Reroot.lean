module

public import OAI.NumberTheory.Langlands.Bose.Single
public import OAI.NumberTheory.Langlands.Bose.CutMass
import OAI.NumberTheory.Langlands.Tensor.BasicOps

/-!
# Rank-one formula also with truncation and arbitrary fees

Use the symmetric readout from the top degree as in Paper VII, already in
rank one. When the top fee is strict, take its endpoint for the root; for
ties, monotone sandwiching by strict systems.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Bose.Single

open Tensor _root_.MeasureTheory MvPolynomial Filter Topology

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Field K]
  (σ : Stage E K) {q : ℕ}

open Roots in
private theorem swap (hq : q ≠ 0) (o : AffineEnd E) (x : Sheet E (MvPolynomial Unit K)) :
    bill σ.p (.singleton (extract q (fun _ => q-1))) (tap σ.b o (X ()) * x) =
      bill σ.p ((root q o).base K σ.b) x + ↑(((q : ℝ)-1)/σ.b * o.2) := by
  induction x using Sheet.inductionOn with | @mk α _ S v =>
  rw [bill, bill, Back.applyTo, Sheet.singleton_zipWith, tap, Sheet.mk_mul,
    Sheet.map_mk, base_apply, lower, Sheet.zipWith_mk, ← σ.sheet.shift,
    Sheet.shift_mk, σ.sheet.cost_mk, σ.sheet.cost_mk]
  let r (n : ℕ) := if n ≤ q-1 then q-1-n else n
  have hr : Function.Involutive r := by intro n; unfold r; split_ifs <;> omega
  let m : Unit → ℕ := fun _ => q-1
  have h (n : ℕ) (f : MvPolynomial Unit K) :
      extract q m (X () ^ n * f) = extract q (fun _ => r n) f ∧
      (extract q m (X () ^ n * f) ≠ 0 → n ≤ q-1) := by
    let k : Unit → ℕ := fun _ => n
    rw [show X () ^ n = (mon X k : MvPolynomial Unit K) by simp [mon, k], extract_mon]
    have a : allowed q m := fun _ _ => by unfold m; omega
    by_cases e : n ≤ q-1
    · rw [ite_eq_left ⟨a, fun _ => e⟩, show r n = q-1-n from ite_eq_left e]
      exact ⟨rfl, fun _ => e⟩
    · have : ¬allowed q k := fun h => by
        have h' : n < q := h hq ()
        omega
      rw [ite_eq_right (fun h => e (h.2 ())), show r n = n from ite_eq_right e, extract_apply, ite_eq_right this]
      simp
  refine σ.sheet.pad (fun i => (fun _ => r i.1, i.2)) ⟨?_, ?_, ?_⟩ ?_
  · simp [root, Roots.fmt, hr.injective.eq_iff]
  · exact fun _ => (h _ _).1.symm
  · rintro ⟨k, i⟩ hl
    exact (hl ⟨(r (k ()), i), Prod.ext (funext fun _ => hr _) rfl⟩).elim
  · rintro ⟨n, i⟩ hn
    have hn' := (h _ _).2 hn
    simp [finsum_eq_sum_of_fintype, root, Roots.fmt, r, hn', Nat.cast_sub,
      Nat.one_le_iff_ne_zero.mpr hq]
    ring

private def topPrice (σ : Stage E K) (q : ℕ) (F : Fan E) : EReal :=
  bill σ.p (.singleton (Roots.extract q (fun _ => q-1))) (F.sheet σ.b (X ()))

private theorem via (hq : q ≠ 0) {o : AffineEnd E} {F : Fan E} (ho : o ∈ F) :
    topPrice σ q F = price σ q o F + ↑(((q : ℝ)-1)/σ.b * o.2) := by
  rw [price_eq, ← swap σ hq, mul_comm]
  exact le_antisymm ((σ.tap_del _ _ _).del_right _).le (Covers.self _ ho).free.le

variable [FiniteDimensional ℝ E]

private theorem mono {F G : Fan E} (le : F.prof ≤ G.prof) :
    topPrice σ q F ≤ topPrice σ q G :=
  ((Covers.self.mono le).free.under (G.del σ _ _)).le

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    (hok : CutOK K q) (hd : σ.dist = fun v => ‖v‖)
include hok hd

private theorem peak (hq : q ≠ 0) {o : AffineEnd E} {F : Fan E} (ho : F.Peak o) :
    topPrice σ q F = ↑(∫ z, F.prof z ∂cutNu E σ.b q) := by
  rw [via σ hq ho.mem, formula σ q o hok hd ho, ← cutNu_aff σ.pos hq o,
    integral_sub (cutNu_pl σ.pos F.pl (fun h => (hq h).elim))
      (cutNu_pl σ.pos (.aff o) (fun h => (hq h).elim)), ← EReal.coe_add, sub_add_cancel]

private theorem top_formula (hq : q ≠ 0) (F : Fan E) :
    topPrice σ q F = ↑(∫ z, F.prof z ∂cutNu E σ.b q) := by
  obtain ⟨d, hm, he⟩ := F.exists_eq 0
  have le := Fan.le_prof hm
  let μ := cutNu E σ.b q
  have : IsFiniteMeasure μ := cutNu_finite σ.pos hq
  have i (G : Fan E) : Integrable G.prof μ :=
    cutNu_pl σ.pos G.pl (fun h => (hq h).elim)
  let M := μ.real Set.univ
  let Y := ∫ z, F.prof z ∂μ
  have l : Tendsto (fun ε => M * ε) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using h.const_mul M
  apply le_antisymm
  · have t : Tendsto (fun ε => Y + M * ε) (𝓝[>] 0) (𝓝 Y) := by
      simpa using l.const_add Y
    apply ge_of_tendsto (EReal.tendsto_coe.mpr t)
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε : 0 < ε := hε
    let e := d + ((0, ε) : AffineEnd E)
    have ea z : aff e z = aff d z + ε := by simp [e, aff, add_assoc]
    have hp : (Fan.single e ⊔ F).Peak e :=
      (Fan.peak_single e).max (by rw [he, Fan.prof_single, ea]; linarith)
    refine (mono σ (G := Fan.single e ⊔ F) (fun z => by simp)).trans ?_
    rw [peak σ hok hd hq hp, EReal.coe_le_coe_iff]
    have a : Y + M * ε = ∫ z, F.prof z + ε ∂μ := by
      rw [integral_add (i _) (integrable_const ε), integral_const]; rfl
    rw [a]
    refine integral_mono (i _) ((i F).add (integrable_const ε)) (fun z => ?_)
    rw [Fan.prof_max, Fan.prof_single, ea]
    exact max_le (by gcongr; exact le z) (by linarith)
  · have t : Tendsto (fun ε => Y - M * ε) (𝓝[>] 0) (𝓝 Y) := by simpa using l.const_sub Y
    apply le_of_tendsto (EReal.tendsto_coe.mpr t)
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε : 0 < ε := hε
    let G := F.move (0, -ε)
    have g z : G.prof z = F.prof z - ε := by simp [G, aff, sub_eq_add_neg]
    have hp : (Fan.single d ⊔ G).Peak d :=
      (Fan.peak_single d).max (by rw [g, he, Fan.prof_single]; linarith)
    refine le_trans ?_ (mono σ (F := Fan.single d ⊔ G) (fun z => by
      rw [Fan.prof_max, Fan.prof_single, g]; exact max_le (le z) (by linarith)))
    rw [peak σ hok hd hq hp, EReal.coe_le_coe_iff]
    have a : Y - M * ε = ∫ z, F.prof z - ε ∂μ := by
      rw [integral_sub (i _) (integrable_const ε), integral_const]; rfl
    rw [a]
    refine integral_mono ((i F).sub' (integrable_const ε)) (i _) (fun z => ?_)
    rw [Fan.prof_max, g]
    exact le_max_right ..

public theorem full {o : AffineEnd E} {F : Fan E} (ho : o ∈ F)
    (hp : q = 0 → F.Peak o) :
    price σ q o F = ↑(∫ z, F.prof z - aff o z ∂cutNu E σ.b q) := by
  rcases eq_or_ne q 0 with rfl|hq
  · exact formula σ 0 o hok hd (hp rfl)
  rw [integral_sub (cutNu_pl σ.pos F.pl (fun h => (hq h).elim))
      (cutNu_pl σ.pos (.aff o) (fun h => (hq h).elim)), cutNu_aff σ.pos hq o,
      EReal.coe_sub, ← top_formula σ hok hd hq F, via σ hq ho]
  rw [sub_eq_add_neg, add_assoc, ← EReal.coe_neg, ← EReal.coe_add, add_neg_cancel,
    EReal.coe_zero, add_zero]

end OAI.NumberTheory.Langlands.Bose.Single
