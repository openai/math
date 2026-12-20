module

public import OAI.NumberTheory.BSD.RADCOM.C07.C.Support.Component

/-!
# Unanimous displacement

Test relation forces a unique displacement in phase space across the
whole collection of systems and all durations. Short bands force
its time component. It is continuous as the evaluation varies
(because a positive-rank rectangle stays positive).
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.PhaseRF.Support

open Set Topology
open scoped Quaternion

private abbrev Space := Z ⊤

theorem trace_aux (p : Nat.Primes) (z : Space) (t : ℤ)
    (ht : z.t = logPrime p) (h : z.s - (t : ℍ) + p.val * z.s⁻¹ = 0) :
    2 * Real.sqrt p.val * (z.g : ℍ).re = t := by
  have hp : (p.val : ℝ) ≠ 0 := by exact_mod_cast p.property.ne_zero
  have eq : (p.val : ℍ) * z.s⁻¹ = star z.s := by
    rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℝ, Quaternion.inv_def, Z.normSq_s,
        Z.R, ht, exp_logPrime, smul_smul, mul_inv_cancel₀ hp, one_smul]
  rw [eq] at h
  have hh := congrArg (fun q : ℍ ↦ q.re) h
  rw [Quaternion.re_add, Quaternion.re_sub, Quaternion.re_intCast, Quaternion.re_star,
    Quaternion.re_zero, Z.s, ht, Quaternion.re_smul, smul_eq_mul,
    Real.exp_half, exp_logPrime] at hh
  linarith

variable [EvalTheory] {W : Coh} [W.Here] {P : GoodSet}
  {tr : Nat.Primes → ℤ} {c : ℕ → PhaseRF W P ⊤ → Prop}
  {p : Nat.Primes}

def Seen (c : ℕ → PhaseRF W P ⊤ → Prop) (ω : (W.place p).Ev) (i : ℕ) (z : Space) : Prop :=
  ∃ F d B w a b, c i F ∧ 0 < d ∧ F.Witness ω d B w a b ∧ a⁻¹ * b = z

section Extraction

variable [LocalTheory] (t : Tested tr c) (hp : p ∈ P) {ω : (W.place p).Ev}
  {i j : ℕ} {z z' : Space}
include t hp

theorem relation (ij : i ≠ j) (h : Seen c ω i z) (h' : Seen c ω j z') :
    z.s - (tr p : ℍ) + p.val * z'.s⁻¹ = 0 := by
  obtain ⟨F,d,_,_,_,_,f,hd,hf,rfl⟩ := h
  obtain ⟨H,e,_,_,_,_,g,he,hg,rfl⟩ := h'
  rw [Z.s_mul, Z.s_mul, Z.s_inv, Z.s_inv, mul_inv_rev, inv_inv]
  have hd' : 0 < max d e := lt_max_of_lt_left hd
  exact t.test ij f g hp hd' ω
    (longer (t.valid f) hp hd.le (le_max_left ..) hf)
    (longer (t.valid g) hp he.le (le_max_right ..) hg)

variable (ω) in
theorem rich_seen (i j : ℕ) :
    ∃ k z, k ≠ i ∧ k ≠ j ∧ Seen c ω k z := by
  obtain ⟨k,F,ki,kj,f⟩ := t.rich i j
  let B : Box := ⟨default,1,zero_le_one⟩
  obtain ⟨a,-,b,-,h⟩ := witness_strip (t.valid f) hp one_pos ω B 0 one_pos
  exact ⟨k,_,ki,kj,F,_,_,_,_,_,f,one_pos,h,rfl⟩

theorem unique (h : Seen c ω i z) (h' : Seen c ω j z') : z = z' := by
  obtain ⟨k,_,ki,kj,g⟩ := rich_seen t hp ω i j
  apply Z.injective_s
  exact sub_left_inj.mp (add_right_cancel
    ((relation t hp ki.symm h g).trans (relation t hp kj.symm h' g).symm))

theorem time (h : Seen c ω i z) : z.t = logPrime p := by
  by_contra ne
  have pos := abs_pos.mpr (sub_ne_zero.mpr ne)
  let e := min |z.t - logPrime p| 0.54
  have bound : e ≤ |z.t - logPrime p| := min_le_left ..
  let B : Box := ⟨.ofEll 0 e (lt_min pos (by norm_num)) (min_le_right ..),1,zero_le_one⟩
  obtain ⟨k,F,-,-,f⟩ := t.rich i i
  obtain ⟨a,ha,b,hb,w⟩ := witness_strip (t.valid f) hp one_pos ω B 0 one_pos
  have h' : Seen c ω k (a⁻¹ * b) := ⟨F,_,_,_,_,_,f,one_pos,w,rfl⟩
  change 0 < a.t ∧ a.t < 0 + e at ha
  change 0 + logPrime p < b.t ∧ b.t < 0 + e + logPrime p at hb
  apply bound.not_gt
  rw [unique t hp h h', Z.t_mul, Z.t_inv, abs_lt]
  constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2]

theorem trace (h : Seen c ω i z) :
    2 * Real.sqrt p.val * (z.g : ℍ).re = tr p := by
  obtain ⟨k,_,ki,-,g⟩ := rich_seen t hp ω i i
  rw [unique t hp g h] at g
  exact trace_aux _ _ _ (time t hp h) (relation t hp ki.symm h g)

variable (ω) in
theorem exists_seen : ∃ z i, Seen c ω i z := by
  obtain ⟨i,z,-,-,h⟩ := rich_seen t hp ω 0 0
  exact ⟨z,i,h⟩

-- Disambiguate p via hp.
def displacement (t : Tested tr c) (hp : p ∈ P) (ω : (W.place p).Ev) : Space :=
  (exists_seen t hp ω).choose

variable (ω) in
theorem seen : ∃ i, Seen c ω i (displacement t hp ω) :=
  (exists_seen t hp ω).choose_spec

theorem canonical (h : Seen c ω i z) : z = displacement t hp ω := by
  obtain ⟨_,g⟩ := seen t hp ω
  exact unique t hp h g

theorem continuous_disp : Continuous (displacement t hp) := by
  refine continuous_def.mpr (fun S hS ↦ isOpen_iff_mem_nhds.mpr (fun ω hω ↦ ?_))
  obtain ⟨i,F,d,B,w,a,b,f,hd,h,eq⟩ := seen t hp ω
  have open_rel : IsOpen {x : Space × Space | x.1⁻¹ * x.2 ∈ S} :=
    hS.preimage (continuous_fst.inv.mul continuous_snd)
  have hab : a⁻¹ * b ∈ S := eq.symm ▸ (show displacement t hp ω ∈ S from hω)
  obtain ⟨m,n,hm,hn,ha,hb,sub⟩ := isOpen_prod_iff.mp open_rel a b hab
  filter_upwards [(isOpen_lt continuous_const (continuous_rank F p d B w m n)).mem_nhds
    (h hm hn ha hb)] with ω' hω'
  obtain ⟨x,hx,y,hy,hxy⟩ := witness_of_pos (t.valid f) hp hd ω' B w
    hm.measurableSet hn.measurableSet hω'
  have h' : Seen c ω' i (x⁻¹ * y) := ⟨F,d,B,w,x,y,f,hd,hxy,rfl⟩
  change displacement t hp ω' ∈ S
  rw [← canonical t hp h']
  exact sub (a := (x,y)) ⟨hx,hy⟩

end Extraction

/-- Rotation carries all witnesses. -/
public structure Carries {G : QGroup} (F : PhaseRF W P G) (R : Rotation (W.evalBase P) G) :
    Prop where
  move {p : Nat.Primes} (hp : p ∈ P) {d} (hd : 0 < d) {ω : (W.place p).Ev}
      {B w a b} (h : F.Witness ω d B w a b) :
    a⁻¹ * b = R.α ⟨⟨p,hp⟩,ω⟩

public theorem select [LocalTheory] (t : Tested tr c) :
    ∃ R : Rotation (W.evalBase P) ⊤, R.Trace tr ∧ ∀ {i F}, c i F → Carries F R := by
  let R : Rotation (W.evalBase P) ⊤ := {
    h := fun p ω ↦ (displacement t (p := p.val) p.property ω).g
    measurable := fun p ↦
      (Z.continuous_g.comp (continuous_disp t (p := p.val) p.property)).measurable }
  refine ⟨R, ?_, ?_⟩
  · intro p ω
    obtain ⟨_,h⟩ := seen t (p := p.val) p.property ω
    exact trace t p.property h
  · intro i F f
    constructor
    intro p hp d hd ω B w a b h
    have hs : Seen c ω i (a⁻¹ * b) := ⟨F,d,B,w,a,b,f,hd,h,rfl⟩
    apply Z.ext
    · exact time t hp hs
    · rw [canonical t hp hs]; rfl

end OAI.NumberTheory.BSD.RADCOM.PhaseRF.Support
