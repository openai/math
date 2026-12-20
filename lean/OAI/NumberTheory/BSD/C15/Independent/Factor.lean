module
public import OAI.NumberTheory.BSD.C07.OK.Defs
public import OAI.NumberTheory.BSD.AG.Unary.MarkDefined
import OAI.NumberTheory.BSD.AG.Metric.Unary
import OAI.NumberTheory.BSD.AG.Widths.Row
import OAI.NumberTheory.BSD.AG.Widths.Scale
import OAI.NumberTheory.BSD.AG.FMat.Vec
import OAI.NumberTheory.BSD.C15.Independent.FactorS

noncomputable section
set_option autoImplicit false

-- Avoid expensive failed scalar restriction searches on MarkVal.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem

namespace OAI.NumberTheory.BSD.C15.Independent

open Filter FMat Horiz Lit RankCircuits RankCircuits.EC

@[expose] public section

/-- Scalar cost allowance for factoring in literal scalar width s. -/
def charge (E : Geo) (s : ℚ) : Budget ⊤ :=
  (25 * (s : ℝ)) • logSlack E

theorem charge_good {E : Geo} {p : Nat.Primes} (hp : E.Good p)
    {w : World} (hw : w.base = some p) (s : ℚ) : charge E s w = 0 := by
  simp [charge, logSlack_good hp hw]

/-- The width of a factored marker section, for literal width d. -/
def wide (d : Width) : Width := (5/2:ℚ) • d

abbrev LSeq := ℕ+ → MarkVal

/-- One factored marker section: a plucks to u·R + v·T,
where R,T are cost-bounded literals. -/
structure Realizes (E : Geo) (d : Width) (u v : LSeq) (b : Budget ⊤)
    (a : MarkVal) (R T : LSeq) : Prop where
  mark : a ∈ marks E (wide d)
  okR : OK E (wide d - d) R b
  okT : OK E (wide d - d) T b
  eq : pluck a =ᶠ[dlarge] u * R + v * T

def Factor (E : Geo) (d : Width) (u v : LSeq) (b : Budget ⊤) : Prop :=
  ∃ a₀ a₁ R₀ T₀ R₁ T₁, NoBase a₀ a₁ ∧
    Realizes E d u v b a₀ R₀ T₀ ∧ Realizes E d u v b a₁ R₁ T₁

end

variable {E : Geo} {i : Axis}

open AG ShaFiniteness

private theorem pick {P : ℕ+ → MarkVal → MarkVal → Prop}
    (h : ∀ᶠ D in dlarge, ∃ R T, P D R T) :
    ∃ R T : LSeq, ∀ᶠ D in dlarge, P D (R D) (T D) := by
  choose! R T ht using (fun D (h : ∃ R T, P D R T) => h)
  exact ⟨R,T,h.mono ht⟩

private theorem assemble {a : MarkVal} {d : Width} {u v : LSeq} {b : Budget ⊤}
    (ha : a ∈ marks E (wide d)) (hok : OK E (wide d) (pluck a) 0)
    (h : ∀ F : Amb, ∀ᶠ D in dlarge,
      DefinedOrd E (K D • wide d) F (pluck a D) →
      ∃ R T, DefinedOrd E (K D • (wide d - d)) F R ∧
        DefinedOrd E (K D • (wide d - d)) F T ∧
        pluck a D = u D * R + v D * T ∧
        ∀ w, max (supOrd E (K D • (wide d - d)) w R)
                 (supOrd E (K D • (wide d - d)) w T) ≤
          supOrd E (K D • wide d) w (pluck a D) * Real.exp (K D * b w)) :
    ∃ R T, Realizes E d u v b a R T := by
  obtain ⟨F,hF,hf⟩ := hok.over_nf
  obtain ⟨R,T,h⟩ := pick (hf.mp (h F))
  have hm : Allow (fun D w =>
      supOrd E (K D • wide d) w (pluck a D) * Real.exp (K D * b w)) b := by
    have h' : Allow _ (0 + (b : World → ℝ)) :=
      hok.bound.mul (Allow.of_exact (Eventually.of_forall fun _ _ => le_rfl))
        (Eventually.of_forall fun _ _ => (Real.exp_pos _).le)
    rwa [zero_add] at h'
  exact ⟨R,T,ha,
    ⟨⟨F,hF,h.mono fun _ hh => hh.1⟩,
      hm.of_le (h.mono fun _ hh w => (le_max_left ..).trans (hh.2.2.2 w))⟩,
    ⟨⟨F,hF,h.mono fun _ hh => hh.2.1⟩,
      hm.of_le (h.mono fun _ hh w => (le_max_right ..).trans (hh.2.2.2 w))⟩,
    h.mono fun _ hh => hh.2.2.1⟩

private theorem clearing {t s : ℚ} {m : ℕ}
    (ht : 0 < t) (hs : 0 < s) (he : (m:ℚ)*t = s) (W : Width) :
    ∀ᶠ D in dlarge, ∃ n r : ℕ,
      n = m * powerNat t D + r ∧ m * powerNat t D < r ∧
      K D • wide (s • W) = n • W ∧
      K D • (wide (s • W) - s • W) = r • W ∧
      (K D : ℝ) * (25 * s) = ↑(10*n) := by
  filter_upwards [eventually_powerNat_cast (half_pos hs).le,
    eventually_powerNat_cast ht.le] with D hq htD
  let q := powerNat (s/2:ℚ) D
  change (q:ℚ) = _ at hq
  have qp : 0 < (q:ℚ) := by
    rw [hq]
    exact mul_pos (half_pos hs) (Nat.cast_pos.mpr (K_pos D))
  have qp' := Nat.cast_pos.mp qp
  have em : m * powerNat t D = 2*q := by
    apply Nat.cast_injective (R := ℚ)
    rw [Nat.cast_mul, htD, ← mul_assoc, he, Nat.cast_mul, hq]
    push_cast
    ring
  refine ⟨5*q,3*q,by omega,by omega,?_,?_,?_⟩
  · simp only [wide, ← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_mul, hq]
    push_cast
    module
  · simp only [wide, ← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_mul, hq]
    push_cast
    module
  · have e := congrArg (fun a : ℚ => (a:ℝ)) hq
    push_cast at e ⊢
    rw [e]
    ring

private theorem wide_sq (hd : i.div = true) (s : ℚ) : GoodWidth (wide (s • i.sq)) := by
  have h := GoodWidthIn.sq (Finset.mem_singleton_self i) hd
  have hd' : AllDiv {i} := by intro j hj; rw [Finset.mem_singleton.mp hj]; exact hd
  exact ((h.qsmul hd' s).qsmul hd' _).1

section

variable [MarkAPI] [ToSAPI] [ToSSupAPI] [ToSDefinedAPI]

/-- Transfer the unary estimate in FactorS. -/
private theorem factorOrd {n s r m : ℕ} {v f : MarkVal} {F : Amb}
    (hi : i.color = .E) (hn : n = s+r) (hs : s < r)
    (hv : (s = 2*m ∧ v = markX E i) ∨ (s = 3*m ∧ v = markY E i))
    (hf : DefinedOrd E (n • i.sq) F f) :
    ∃ R T,
      DefinedOrd E (r • i.sq) F R ∧ DefinedOrd E (r • i.sq) F T ∧
      f = markZ E i ^ s * R + v ^ m * T ∧
      ∀ w, max (supOrd E (r • i.sq) w R) (supOrd E (r • i.sq) w T) ≤
        E.slack w ^ (10*n) * supOrd E (n • i.sq) w f := by
  subst n
  let C := i.color.geo E
  obtain ⟨V,hm,hv⟩ : ∃ V, MatchS E i s (v ^ m) V ∧
      ((s = 2*m ∧ V = xS C ^ m) ∨ (s = 3*m ∧ V = yS C ^ m)) := by
    rcases hv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨_, mul_comm m 2 ▸ (match_markX E i).pow m, .inl ⟨rfl,rfl⟩⟩
    · exact ⟨_, mul_comm m 3 ▸ (match_markY E i).pow m, .inr ⟨rfl,rfl⟩⟩
  obtain ⟨R,hr,T,ht,hrc,htc,eq,bnd⟩ :=
    factorS C F rfl hs hv (toS_mem ..) hf.toS_cov
  have pr := match_ofS hr (fun g h => hrc g (fun z hz => h z (hf.le_alg hz)))
  have pt := match_ofS ht (fun g h => htc g (fun z hz => h z (hf.le_alg hz)))
  refine ⟨_,_,(pr.defined_iff hf.le_alg).mpr hrc,
    (pt.defined_iff hf.le_alg).mpr htc,
    ((match_toS hf.mem).unique
      (((match_markZ_pow E i s).mul pr).add (hm.mul pt))).mpr eq,
    fun w => ?_⟩
  rw [pr.sup, pt.sup, ← supS_toS]
  have bnd' := bnd w _ (feeS_le_supS w (toS_mem ..))
  rw [show E.slack = C.slack from congrArg _ (show E = C by unfold C; rw [hi]; rfl)]
  exact max_le (supS_le fun P => (bnd' P).1) (supS_le fun P => (bnd' P).2)

variable [OKAPI] {t s : ℚ} {m : ℕ} {v : MarkVal}

/-- Any marker section on a single axis, of the right width, admits the
factorization. -/
public theorem factor_marker (hi : i.color = .E) (hd : i.div = true)
    (ht : 0 < t) (hs : 0 < s) (he : (m:ℚ)*t = s)
    (hv : (m = 2 ∧ v = markX E i) ∨ (m = 3 ∧ v = markY E i))
    {a : MarkVal} (ha : a ∈ marks E (wide (s • i.sq))) :
    ∃ R T, Realizes E (s • i.sq)
      (power (markZ E i ^ m) t) (power v t) (charge E s) a R T := by
  refine assemble ha (ok_pluck (wide_sq hd s).toRawWidth ha) (fun F => ?_)
  filter_upwards [clearing ht hs he i.sq]
  rintro D ⟨n,r,hn,hr,hwn,hwr,hcost⟩
  rw [hwn,hwr]
  intro hf
  have hv' : (m * powerNat t D = 2 * powerNat t D ∧ v = markX E i) ∨
      (m * powerNat t D = 3 * powerNat t D ∧ v = markY E i) := by
    rcases hv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
  obtain ⟨R,T,hR,hT,eq,hb⟩ := factorOrd hi hn hr hv' hf
  rw [pow_mul] at eq
  refine ⟨R,T,hR,hT,eq,fun w => (hb w).trans_eq ?_⟩
  rw [charge, Budget.smul_apply, ← mul_assoc, hcost,
    Real.exp_nat_mul, exp_logSlack, mul_comm]

public theorem factor_axis (hi : i.color = .E) (hd : i.div = true)
    (ht : 0 < t) (he : (m:ℚ)*t = s)
    (hv : (m = 2 ∧ v = markX E i) ∨ (m = 3 ∧ v = markY E i)) :
    Factor E (s • i.sq) (power (markZ E i ^ m) t) (power v t) (charge E s) := by
  have hs : 0 < s := by
    rw [← he]
    exact mul_pos (by exact_mod_cast show 0 < m by rcases hv with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide) ht
  have hp : 0 < 5/2*s := mul_pos (by norm_num) hs
  obtain ⟨a,ha,b,hb,hn⟩ := exists_row_pencil E (i.goodRow hd) hp
  rw [mul_smul] at ha hb
  obtain ⟨_,_,ha⟩ := factor_marker hi hd ht hs he hv ha
  obtain ⟨_,_,hb⟩ := factor_marker hi hd ht hs he hv hb
  exact ⟨_,_,_,_,_,_,hn,ha,hb⟩

end

private theorem pull_power (A : Width) (s : MarkVal) (t : ℝ) :
    (fun D => pullM A (power s t D)) = power (pullM A s) t :=
  funext fun _ => map_pow _ _ _

variable [MarkAPI] [OKAPI]

section

variable {A d : Width} {u v : LSeq} {b : Budget ⊤}
  (hd : GoodWidth (wide d))
  (ha : GoodSubst A) (ha' : AGSubst false false A)
include hd ha ha'

private theorem Realizes.pull {a R T} (h : Realizes E d u v b a R T) :
    Realizes E (pullW A d) (fun D => pullM A (u D)) (fun D => pullM A (v D))
      b (pullM A a) (fun D => pullM A (R D)) (fun D => pullM A (T D)) := by
  have ew : wide (pullW A d) = pullW A (wide d) := (pullW_smul ..).symm
  constructor
  · rw [ew]
    exact pullM_mem_marks ha hd h.mark
  · rw [ew, ← pullW_sub]
    exact h.okR.pull ha'
  · rw [ew, ← pullW_sub]
    exact h.okT.pull ha'
  · filter_upwards [h.eq] with D e
    rw [pluck_pullM ha.toRatBlock, e, Pi.add_apply, Pi.mul_apply, Pi.mul_apply,
      map_add, map_mul, map_mul]
    rfl

private theorem Factor.pull (h : Factor E d u v b) :
    Factor E (pullW A d) (fun D => pullM A (u D)) (fun D => pullM A (v D)) b := by
  obtain ⟨_,_,_,_,_,_,hn,h,h'⟩ := h
  exact ⟨_,_,_,_,_,_,hn.pullM A,h.pull hd ha ha',h'.pull hd ha ha'⟩

end

/-- Factorization on an integral marker row (X version needed). -/
public theorem factor_row [ToSAPI] [ToSSupAPI] [ToSDefinedAPI] (E : Geo)
    {x : MarkRow} (hx : GoodRow .E x) (hx' : AGRow false .E x)
    {t s : ℚ} (ht : 0 < t) (he : 2*t = s) :
    Factor E (s • outer x)
      (power (rowZ E .E x ^ 2) t) (power (rowX E .E x) t) (charge E s) := by
  let i : Axis := ⟨.E,true,0⟩
  have ha : GoodSubst (rowAt i x) := hx.rowAt rfl
  have h :=
    (factor_axis (E := E) (i := i) (m := 2) (s := s)
      rfl rfl ht (by norm_num; exact he) (.inl ⟨rfl,rfl⟩)).pull
      (wide_sq rfl _) ha (hx'.rowAt rfl rfl)
  rw [pullW_smul, pullW_sq, pull_power, pull_power, map_pow,
    pullM_markZ E ha.toRatBlock, pullM_markX E ha.toRatBlock, rf_rowAt] at h
  exact h

end OAI.NumberTheory.BSD.C15.Independent
