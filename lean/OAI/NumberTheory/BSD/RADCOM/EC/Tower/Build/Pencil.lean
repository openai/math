module
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Bridge
import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Pencil
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.BridgeAPI
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Basic
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Standard
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.WidthBasic

/-!
# Pencil exactness via finite levels

Existence on Step widths, exactness at the middle, and a dimension
criterion for lifting. For the latter, suffice the expected dimension
relation on all sufficiently divisible levels.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Tower.Construction

open Filter Module

variable {T : Tower} {W V : HMat ℕ} {D : ℕ} {s t a b : T.A}

private lemma rat_twice_sq (q : ℚ) (hq : 0 < q) :
    ∃ (n : ℕ) (d : ℚ), q = 2 * n * d^2 := by
  obtain ⟨u,v,hv,rfl⟩ : ∃ u v : ℕ, 0 < v ∧ q = u / (v : ℚ) :=
    ⟨q.num.toNat, q.den, q.den_pos, by rw [← Int.cast_natCast, Int.toNat_of_nonneg
      (Rat.num_pos.mpr hq).le, Rat.num_div_den]⟩
  refine ⟨2*u*v, (2*v : ℚ)⁻¹, ?_⟩
  push_cast
  field_simp

public lemma exists_pencil [T.BasicLaws] (h : W.Step) : ∃ s t, T.Pencil W s t := by
  obtain ⟨c,row,q,hrow,hq,rfl⟩ := h
  obtain ⟨n,d,rfl⟩ := rat_twice_sq q hq
  let i := c.axis 0
  have hr : row.Ray (color i) := by simpa [i] using hrow
  let P := (QMat.unitRow i).adj * (d • row)
  have hP : P.Allowed := (QMat.Graded.unitRow i).adj.mul (hr.rat_smul d)
  have e : (2 * n * d^2 : ℚ) • row.sq = (n • (2:ℕ) • HMat.diagId {i}).pull P := by
    have hu : QMat.unitRow i * P = d • row := by
      simp [P, ← QMat.mul_assoc]
    rw [← QMat.sq_unitRow, ← Nat.cast_smul_eq_nsmul ℝ n,
      ← Nat.cast_smul_eq_nsmul ℝ 2, smul_smul, HMat.smul_pull, ← QMat.sq_mul, hu,
      ← Rat.cast_smul_eq_qsmul ℝ, ← Rat.cast_smul_eq_qsmul ℝ d, QMat.sq_smul, smul_smul]
    rw [mul_comm (n:ℝ)]
    push_cast; rfl
  rw [e]
  exact ⟨_,_,((T.sx_pencil i).pow n).pull hP⟩

variable [T.CoreBridge]

private lemma ofLevel_mul_sub (hD : 0 < D)
    (hW : (D^2 • W).Standard True color) (hR : (D^2 • (V-W)).Standard True color)
    (hs : s ∈ T.level D W) {x} (hx : x ∈ (T.levelLine D (V-W)).sects) :
    T.ofLevel D V (T.levelSection D W s * x) = s * T.ofLevel D (V-W) x := by
  simpa only [add_sub_cancel, T.ofLevel_levelSection hs] using
    T.ofLevel_mul hD hW hR (T.levelSection_mem D W s) hx

variable [T.Levels] [T.BasicLaws]

private lemma kernel_level (hs : s ∈ T.level D W) (ht : t ∈ T.level D W) (h : T.Bpf s t)
    (ha : a ∈ T.level D V) (hb : b ∈ T.level D V) (he : s*b = t*a) :
    ∃ u ∈ T.level D (V-W), a = s*u ∧ b = t*u := by
  by_cases hz : a = 0 ∧ b = 0
  · exact ⟨0,zero_mem _, by simp [hz.1,hz.2]⟩
  have nz : a ≠ 0 ∨ b ≠ 0 := not_and_or.mp hz
  obtain ⟨hD,hV⟩ := nz.elim (T.level_standard ha) (T.level_standard hb)
  obtain ⟨-,hW⟩ := h.ne.elim (T.level_standard hs) (T.level_standard ht)
  have hR : (D^2 • (V-W)).Standard True color := by rw [smul_sub]; exact hV.sub hW
  have hm (z : T.A) : T.levelSection D V z ∈ (T.levelLine D W + T.levelLine D (V-W)).sects := by
    rw [T.levelLine_sub hV hW, add_sub_cancel]
    exact T.levelSection_mem ..
  obtain ⟨x,hx,ea,eb⟩ := ((T.levelSection_bpf hs ht).mpr h).kernel
    (T.levelSection_mem ..) (T.levelSection_mem ..) (hm a) (hm b)
    (by rw [← T.levelSection_mul ht ha, ← T.levelSection_mul hs hb, he])
  refine ⟨_,T.ofLevel_mem hD hR x,?_,?_⟩
  · rw [← ofLevel_mul_sub hD hW hR hs hx, ← ea, T.ofLevel_levelSection ha]
  · rw [← ofLevel_mul_sub hD hW hR ht hx, ← eb, T.ofLevel_levelSection hb]

public lemma pencil_kernel (h : T.Pencil W s t) (ha : a ∈ T.H V) (hb : b ∈ T.H V)
    (he : s*b = t*a) : ∃ u ∈ T.H (V-W), a = s*u ∧ b = t*u := by
  obtain ⟨D,⟨⟨hs,ht⟩,ha'⟩,hb'⟩ := ((((T.eventually_level h.left).and
    (T.eventually_level h.right)).and (T.eventually_level ha)).and (T.eventually_level hb)).exists
  obtain ⟨x,hx,e⟩ := kernel_level hs ht h.bpf ha' hb' he
  exact ⟨x,T.level_le D _ hx,e⟩

omit [T.BasicLaws] in
private lemma finite_levelLine (hD : 0 < D) (hW : (D^2 • W).Standard True color) :
    Module.Finite KB (T.levelLine D W).sects := by
  have := T.finite_level D W
  exact Module.Finite.equiv (T.levelEquiv hD hW)

private lemma lift_level (hs : s ∈ T.level D W) (ht : t ∈ T.level D W) (h : T.Bpf s t)
    (ha : a ∈ T.level D V)
    (hfin : finrank KB (T.level D V) + finrank KB (T.level D (V-W-W)) =
      2 * finrank KB (T.level D (V-W))) :
    ∃ u ∈ T.level D (V-W), ∃ v ∈ T.level D (V-W), a = s*u + t*v := by
  obtain rfl | ha0 := eq_or_ne a 0
  · exact ⟨0,zero_mem _,0,zero_mem _,by simp⟩
  obtain ⟨hD,hV⟩ := T.level_standard ha ha0
  obtain ⟨-,hW⟩ := h.ne.elim (T.level_standard hs) (T.level_standard ht)
  have hR : (D^2 • (V-W)).Standard True color := by rw [smul_sub]; exact hV.sub hW
  have hS : (D^2 • (V-W-W)).Standard True color := by rw [smul_sub]; exact hR.sub hW
  have eR := T.levelLine_sub hV hW
  have eS := T.levelLine_sub hR hW
  rw [eR] at eS
  have := finite_levelLine (T := T) hD hV
  have := eR ▸ finite_levelLine (T := T) hD hR
  have := eS ▸ finite_levelLine (T := T) hD hS
  rw [(T.levelEquiv hD hV).finrank_eq, (T.levelEquiv hD hS).finrank_eq,
    (T.levelEquiv hD hR).finrank_eq, eS, eR, two_mul] at hfin
  obtain ⟨x,hx,y,hy,ea⟩ := ((T.levelSection_bpf hs ht).mpr h).split_dim
    (T.levelSection_mem ..) (T.levelSection_mem ..) hfin (T.levelSection_mem D V a)
  rw [← eR] at hx hy
  refine ⟨_,T.ofLevel_mem hD hR x,_,T.ofLevel_mem hD hR y,?_⟩
  rw [← ofLevel_mul_sub hD hW hR hs hx, ← ofLevel_mul_sub hD hW hR ht hy,
    ← map_add, ← ea, T.ofLevel_levelSection ha]

public lemma pencil_lift_dim (h : T.Pencil W s t) (ha : a ∈ T.H V)
    (hfin : ∀ᶠ D in divFilter,
      finrank KB (T.level D V) + finrank KB (T.level D (V-W-W)) =
      2 * finrank KB (T.level D (V-W))) :
    ∃ u ∈ T.H (V-W), ∃ v ∈ T.H (V-W), a = s*u + t*v := by
  obtain ⟨D,⟨⟨hs,ht⟩,ha'⟩,hfin'⟩ := ((((T.eventually_level h.left).and
    (T.eventually_level h.right)).and (T.eventually_level ha)).and hfin).exists
  obtain ⟨x,hx,y,hy,e⟩ := lift_level hs ht h.bpf ha' hfin'
  exact ⟨x,T.level_le D _ hx,y,T.level_le D _ hy,e⟩

end OAI.NumberTheory.BSD.RADCOM.Tower.Construction
