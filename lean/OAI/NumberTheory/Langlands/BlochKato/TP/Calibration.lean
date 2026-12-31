module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Layer.Dime

/-!
# Calibration on variable profiles

Suppose on constant levels that length is invariant when both the band
and the cost are multiplied by a positive integer n. Then the same holds
on Lipschitz profiles p→q with q(nr) = n • p(r).

For each ε>0 we compare p to a relaxation of q (and q to a relaxation
of p). On short subintervals this follows by going through constant profiles.
Then use additivity, then remove the relaxation by length continuity from above.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP

variable {I J : Band} {n : ℕ}

namespace Band

theorem scale_mono (h : J ≤ I) (a : ℝ) (ha : 0 < a) :
    J.scale a ha ≤ I.scale a ha :=
  ⟨mul_le_mul_of_nonneg_left h.1 ha.le, mul_le_mul_of_nonneg_left h.2 ha.le⟩

theorem stretch_mono (h : J ≤ I) (n : ℕ) (hn : 0 < n) :
    J.stretch n hn ≤ I.stretch n hn := scale_mono h _ _

theorem scale_range (I : Band) (a : ℝ) (ha : 0 < a) :
    (I.scale a ha).range = (fun r => a * r) '' I.range := by
  ext x
  constructor
  · intro hx
    refine ⟨x/a, ⟨?_,?_⟩, mul_div_cancel₀ _ ha.ne'⟩
    · rw [le_div_iff₀ ha, mul_comm]
      exact hx.1
    · rw [div_le_iff₀ ha, mul_comm]
      exact hx.2
  · rintro ⟨r,hr,rfl⟩
    exact ⟨mul_le_mul_of_nonneg_left hr.1 ha.le, mul_le_mul_of_nonneg_left hr.2 ha.le⟩

end Band

namespace Layer.Calibrated

variable {R : Type} [CommRing R] {A : Spectrum R}
  {E : Point} [Module E.R R] [A.Resonates E]
variable {U : Type} [AddCommGroup U] [Module ℝ U]

section

variable [PartialOrder U] [IsOrderedAddMonoid U] [PosSMulMono ℝ U]
variable {L : Layer A U} {p q : ℝ → U}

private theorem sandwich (k : L.Calibrated E) (m : L.Measured E)
    (hi : I.Pos) (hn : 0 < n) {d : U}
    (hp : I.LipBound p d) (hq : (I.stretch n hn).Lip q)
    (eq : ∀ r ∈ I.range, q (n*r) = n • p r) {ε : ℝ} (hε : 0 < ε) :
    E.dime (L.family I p) ≤
      E.dime (L.family (I.stretch n hn) (fun r => q r + ε • (n • (d+d)))) ∧
    E.dime (L.family (I.stretch n hn) q) ≤
      E.dime (L.family I (fun r => p r + ε • (d+d))) := by
  refine I.induction_small (fun J =>
      E.dime (L.family J p) ≤
        E.dime (L.family (J.stretch n hn) (fun r => q r + ε • (n • (d+d)))) ∧
      E.dime (L.family (J.stretch n hn) q) ≤
        E.dime (L.family J (fun r => p r + ε • (d+d)))) hε ?_ ?_
  · intro J h hδ
    have hj := hi.mono h
    have pp : J.Lip p := ⟨_, hp.mono h⟩
    have qq := hq.mono (Band.stretch_mono h _ _)
    let c := p J.lo + ε • d
    have p₁ : ∀ r ∈ J.range, p r ≤ c :=
      fun _ hr => (hp.mono h).small hδ hr J.lo_mem
    have p₂ : ∀ r ∈ J.range, c ≤ p r + ε • (d+d) := by
      intro r hr
      rw [smul_add, ← add_assoc]
      exact add_le_add ((hp.mono h).small hδ J.lo_mem hr) le_rfl
    have q₁ : ∀ r ∈ (J.stretch n hn).range, q r ≤ n • c := by
      rw [Band.stretch, Band.scale_range]
      rintro _ ⟨r,hr,rfl⟩
      rw [eq r (Band.range_mono h hr)]
      exact nsmul_le_nsmul_right (p₁ r hr) _
    have q₂ : ∀ r ∈ (J.stretch n hn).range, n • c ≤ q r + ε • (n • (d+d)) := by
      rw [Band.stretch, Band.scale_range]
      rintro _ ⟨r,hr,rfl⟩
      rw [eq r (Band.range_mono h hr), smul_comm ε n, ← smul_add]
      exact nsmul_le_nsmul_right (p₂ r hr) _
    have e : E.dime (L.level (J.stretch n hn) (n • c)) = E.dime (L.level J c) :=
      congrArg ENNReal.toReal (k hj c n hn)
    constructor
    · refine ((m.tidy hj c).dime_le (L.family_le_level p₁)).trans ?_
      rw [← e]
      exact (m.tidy_family (hj.stretch ..) (qq.add (Band.lip_const ..))).dime_le
        (L.level_le_family q₂)
    · refine ((m.tidy (hj.stretch ..) _).dime_le (L.family_le_level q₁)).trans ?_
      rw [e]
      exact (m.tidy_family hj (pp.add (Band.lip_const ..))).dime_le (L.level_le_family p₂)
  · intro J h l r s gl gr
    have hj := hi.mono h
    have pp : J.Lip p := ⟨_, hp.mono h⟩
    have qq := hq.mono (Band.stretch_mono h _ _)
    have s' : (J.stretch n hn).Split (l.stretch n hn) (r.stretch n hn) := s.scale _ _
    rw [m.dime_family_split hj pp s, m.dime_family_split (hj.stretch ..) qq s',
      m.dime_family_split hj (pp.add (Band.lip_const ..)) s,
      m.dime_family_split (hj.stretch ..) (qq.add (Band.lip_const ..)) s']
    exact ⟨add_le_add gl.1 gr.1, add_le_add gl.2 gr.2⟩

theorem dime_family (k : L.Calibrated E) (m : L.Measured E) (hc : L.Closed)
    (hi : I.Pos) (hn : 0 < n)
    (hp : I.Lip p) (hq : (I.stretch n hn).Lip q)
    (eq : ∀ r ∈ I.range, q (n*r) = n • p r) :
    E.dime (L.family (I.stretch n hn) q) = E.dime (L.family I p) := by
  obtain ⟨d,hd⟩ := hp
  have h : 0 ≤ d+d := add_nonneg hd.nonneg hd.nonneg
  exact le_antisymm
    (m.le_dime_family hc hi ⟨_,hd⟩ h fun _ hε => (sandwich k m hi hn hd hq eq hε).2)
    (m.le_dime_family hc (hi.stretch ..) hq (nsmul_nonneg h n)
      fun _ hε => (sandwich k m hi hn hd hq eq hε).1)

theorem size_family (k : L.Calibrated E) (m : L.Measured E) (hc : L.Closed)
    (hi : I.Pos) (hn : 0 < n)
    (hp : I.Lip p) (hq : (I.stretch n hn).Lip q)
    (eq : ∀ r ∈ I.range, q (n*r) = n • p r) :
    E.size (L.family (I.stretch n hn) q) = E.size (L.family I p) := by
  rw [(m.tidy_family hi hp).size_ofReal, (m.tidy_family (hi.stretch ..) hq).size_ofReal,
      k.dime_family m hc hi hn hp hq eq]

end

variable [Lattice U] [IsOrderedAddMonoid U] [PosSMulMono ℝ U]
variable {L : Layer A U}

theorem size_ribbon (k : L.Calibrated E) (m : L.Measured E) (hc : L.Closed)
    (hi : I.Pos) (hn : 0 < n) (s d : U) :
    E.size (L.ribbon (I.stretch n hn) s (n • d)) = E.size (L.ribbon I s d) :=
  k.size_family m hc hi hn (I.lip_affine ..) (Band.lip_affine ..) (fun _ _ => by
    rw [smul_add, mul_smul, Nat.cast_smul_eq_nsmul])

theorem size_ray (k : L.Calibrated E) (m : L.Measured E) (hc : L.Closed)
    (hi : I.Pos) (hn : 0 < n) (s : U) :
    E.size (L.ray (I.stretch n hn) s) = E.size (L.ray I s) :=
  k.size_family m hc hi hn (I.lip_smul _) (Band.lip_smul ..) (fun _ _ => by
    rw [mul_smul, Nat.cast_smul_eq_nsmul])

end Layer.Calibrated
end OAI.NumberTheory.Langlands.BlochKato.TP
