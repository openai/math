module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Input
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Marking
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.OneMotive.MarkAway
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sem
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp.Away

/-!
# Horizontal lifting problem; away primitives
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Filter _root_.Matrix Matrix

namespace BSD.P4.Fax
open Common P2 SharedCat

/-- Data for the lifting problem. -/
structure Msg where
  A : Primary
  p : Nat.Primes
  input : FormIn A p
  safe : input.Safe

abbrev FormIn.msg {A p} (x : FormIn A p) (h : x.Safe) : Msg :=
  ⟨A,p,x,h⟩

namespace Msg

variable (m : Msg)

structure ToUnit where
  proj : m.A ⟶ Primary.unit
  unit : m.input.Unitary proj

abbrev ToUnit.projection {m : Msg} (a : m.ToUnit) := a.proj.hom
abbrev ToUnit.πMatrix {m : Msg} (a : m.ToUnit) := a.projection.matrix

abbrev word {I : Type} (i : I) (c : ℝ) : Wrd I :=
  WW.atom (.plus m.A) (i,c)

abbrev key {I : Type} (i : I) (s : Cut ℝ) :=
  WKey.pin i (.finite m.p) s

abbrev shape := m.A.obj.ι

abbrev v (ℓ : Nat.Primes) : m.shape → ℚ_[ℓ] :=
  m.input.v ℓ

end Msg

/-- Clearing denominators. Eventually means "for all multiples of some
positive integer", including zero. The filter API is convenient to find
a common denominator over a finite family of requirements. -/
def clears : Filter ℕ where
  sets := {s | ∃ n : ℕ, 0 < n ∧ ∀ d : ℕ, n ∣ d → d ∈ s}
  univ_sets := ⟨1,one_pos,fun _ _ => trivial⟩
  sets_of_superset := by
    rintro s t ⟨n,h,k⟩ e
    exact ⟨n,h,fun _ a => e (k _ a)⟩
  inter_sets := by
    rintro s t ⟨n,h,k⟩ ⟨m,h',k'⟩
    exact ⟨n*m, Nat.mul_pos h h', fun _ a =>
      ⟨k _ ((dvd_mul_right ..).trans a),k' _ ((dvd_mul_left ..).trans a)⟩⟩

lemma clears_iff {P : ℕ → Prop} :
    (∀ᶠ d in clears, P d) ↔ ∃ n, 0 < n ∧ ∀ d, n ∣ d → P d := Iff.rfl

lemma clears_pos {P : ℕ → Prop} (h : ∀ᶠ d in clears, P d) :
    ∃ d, 0 < d ∧ P d := by
  obtain ⟨n,hn,h⟩ := clears_iff.mp h
  exact ⟨n,hn,h _ dvd_rfl⟩

private lemma clears_int {ℓ : Nat.Primes} (x : ℚ_[ℓ]) :
    ∀ᶠ (d : ℕ) in clears, ∃ y : ℤ_[ℓ], (y : ℚ_[ℓ]) = d * x := by
  obtain ⟨a,h⟩ : ∃ a : ℕ, ‖((ℓ.val : ℚ_[ℓ]) ^ a) * x‖ < 1 := by
    simp only [norm_mul, norm_pow]
    exact ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) Padic.norm_p_lt_one
      |>.mul_const ‖x‖).eventually (gt_mem_nhds (by simp : 0 * ‖x‖ < 1))).exists
  refine clears_iff.mpr ⟨ℓ.val ^ a,pow_pos ℓ.2.pos _,?_⟩
  rintro _ ⟨d,rfl⟩
  let y : ℤ_[ℓ] := ⟨_,h.le⟩
  refine ⟨d * y, ?_⟩
  simp [y]; ring

namespace Msg

variable (m : Msg)

/-- Away local denominators are paid off by d. -/
def Paid (d : ℕ) : Prop :=
  ∀ ℓ : Nat.Primes, ℓ ≠ m.p → ∀ i : m.shape,
    ∃ y : ℤ_[ℓ], (y : ℚ_[ℓ]) = d * m.v ℓ i

def vi (ℓ : Nat.Primes) (d : ℕ) (i : m.shape) : ℤ_[ℓ] :=
  Classical.epsilon fun y : ℤ_[ℓ] => (y : ℚ_[ℓ]) = d * m.v ℓ i

lemma clears_paid : ∀ᶠ d in clears, m.Paid d := by
  let Good (ℓ : Nat.Primes) := ∀ i, ∃ z : ℤ_[ℓ], (z : ℚ_[ℓ]) = m.v ℓ i
  have fin : {ℓ | ¬ Good ℓ}.Finite := m.input.integ
  filter_upwards [(eventually_all_finite fin).mpr
    (fun ℓ _ => eventually_all.mpr fun i => clears_int (m.v ℓ i))] with d h ℓ _ i
  by_cases g : Good ℓ
  · obtain ⟨z,hz⟩ := g i
    use d * z
    rw [PadicInt.coe_mul,PadicInt.coe_natCast,hz]
  · exact h _ g i

variable {m} {ℓ : Nat.Primes} {d : ℕ}

lemma Paid.coe_vi (h : m.Paid d) (e : ℓ ≠ m.p) (i : m.shape) :
    (m.vi ℓ d i : ℚ_[ℓ]) = d * m.v ℓ i :=
  Classical.epsilon_spec (h ℓ e i)

lemma Paid.mul (h : m.Paid d) (k : ℕ) : m.Paid (k*d) := by
  intro ℓ e i
  use k * m.vi ℓ d i
  rw [PadicInt.coe_mul, PadicInt.coe_natCast, h.coe_vi e, ← mul_assoc, Nat.cast_mul]

lemma Paid.vi_mul (h : m.Paid d) (e : ℓ ≠ m.p) (k : ℕ) :
    m.vi ℓ (k*d) = k • m.vi ℓ d := by
  funext i
  apply PadicInt.ext
  simp [nsmul_eq_mul,h.coe_vi e,(h.mul k).coe_vi e,mul_assoc]

lemma Paid.vi_fixed (h : m.Paid d) (e : ℓ ≠ m.p) {g : GQ}
    (hg : g ∈ (Place.finite m.p).decomp) :
    m.A.obj.act ℓ g *ᵥ m.vi ℓ d = m.vi ℓ d := by
  obtain ⟨k,rfl⟩ := hg
  let f := algebraMap ℤ_[ℓ] ℚ_[ℓ]
  have v : f ∘ m.vi ℓ d = (d : ℚ_[ℓ]) • m.v ℓ := funext (h.coe_vi e)
  suffices f ∘ (m.A.obj.act ℓ ((ratPlace m.p).loc k) *ᵥ m.vi ℓ d) = f ∘ m.vi ℓ d from
    funext fun i => PadicInt.ext (congrFun this i)

  refine Eq.trans (funext fun i => f.map_mulVec ..) ?_
  rw [v, mulVec_smul]
  exact congrArg ((d : ℚ_[ℓ]) • ·) (m.input.fixed ℓ e k)

variable (m)
def column (ℓ : Nat.Primes) (d : ℕ) (g : GQ) : Matrix m.shape Shape.one ℤ_[ℓ] :=
  of fun i _ => (m.A.obj.act ℓ g *ᵥ m.vi ℓ d) i

lemma column_trans (g u : GQ) :
    m.A.obj.act ℓ (u/g) * m.column ℓ d g = m.column ℓ d u := by
  ext i j
  change (m.A.obj.act ℓ (u/g) *ᵥ m.A.obj.act ℓ g *ᵥ m.vi ℓ d) i = _
  rw [mulVec_mulVec, ← map_mul,div_mul_cancel]
  rfl

lemma column_cont (ℓ d) : Continuous (m.column ℓ d) := by
  unfold column
  have := m.A.obj.continuous_act ℓ
  fun_prop

variable {m}

lemma Paid.column_map (h : m.Paid d) (e : ℓ ≠ m.p)
    {B : Coeff} (u : m.A.obj ⟶ B) {w : B.ι → ℤ_[ℓ]}
    (k : ∀ i, (w i : ℚ_[ℓ]) = d * (u.matrix.castInt _ *ᵥ m.v ℓ) i) (g : GQ) (i) :
    (u.matrix.castInt ℤ_[ℓ] * m.column ℓ d g) i () = (B.act ℓ g *ᵥ w) i := by
  have vw : u.matrix.castInt _ *ᵥ m.vi ℓ d = w := by
    funext j
    apply PadicInt.ext
    rw [k]
    let f := algebraMap ℤ_[ℓ] ℚ_[ℓ]
    have v : f ∘ m.vi ℓ d = (d : ℚ_[ℓ]) • m.v ℓ := funext (h.coe_vi e)
    have M : (u.matrix.castInt _).map f = u.matrix.castInt _ :=
      Matrix.ext fun _ _ => map_intCast f _
    change f _ = _
    rw [f.map_mulVec,M,v,mulVec_smul]; rfl
  change (u.matrix.castInt _ *ᵥ m.A.obj.act ℓ g *ᵥ m.vi ℓ d) i = _
  rw [mulVec_mulVec, ← u.act, ← mulVec_mulVec, vw]

lemma Paid.column_proj (h : m.Paid d) (a : m.ToUnit) (e : ℓ ≠ m.p) (g : GQ) :
    (a.πMatrix.castInt ℤ_[ℓ] * m.column ℓ d g) () () = d := by
  refine (h.column_map e a.projection (w := fun _ => d) ?_ g ()).trans ?_
  · rintro ⟨⟩; rw [a.unit.proj ℓ e, mul_one, PadicInt.coe_natCast]
  · exact congrFun (Matrix.one_mulVec _) ()

lemma Paid.column_decomp (h : m.Paid d) (e : ℓ ≠ m.p) {k : GQ}
    (hk : k ∈ (Place.finite m.p).decomp) (g : GQ) :
    m.column ℓ d (g*k) = m.column ℓ d g := by
  unfold column
  rw [map_mul, ← mulVec_mulVec, h.vi_fixed e hk]

lemma Paid.column_mul (h : m.Paid d) (e : ℓ ≠ m.p) (k : ℕ) (g : GQ) :
    m.column ℓ (k*d) g = k • m.column ℓ d g := by
  unfold column
  rw [h.vi_mul e k, mulVec_smul]; rfl

variable {I : Type}

/-- The syntax for the horizontal period column on the pin away from p,
with the common clearing multiplier d. -/
def atom (m : Msg) (i : I) (s : Cut ℝ) (c : ℝ) (d : ℕ) :
    WAtom 1 (m.word i c) where
  key := m.key i s
  fee := []
  mat ℓ := m.column ℓ d

lemma Paid.wf (h : m.Paid d) (e : ℓ ≠ m.p) (i : I) (s : Cut ℝ) (c : ℝ) :
    (m.atom i s c d).WFAt ℓ where
  wf := ⟨trivial,fun _ f => nomatch f⟩
  key := (WKey.wfAt_pin ..).mpr (by simpa using e.symm)
  cont _ := m.column_cont ..
  decomp := by
    rintro j v t eq g k hk
    cases eq
    exact h.column_decomp e hk g

abbrev op (m : Msg) (i : I) (s : Cut ℝ) (c : ℝ) (d : ℕ) :=
  WOp.atom (m.atom i s c d)

variable (m) (i : I) (s : Cut ℝ) (c : ℝ) (d : ℕ)

lemma op_single : (m.op i s c d).Single (m.key i s) :=
  (WOp.single_atom ..).mpr (.inr (.inl rfl))

lemma op_mat (ℓ) (g : I → GQ) :
    (m.op i s c d).mat ℓ g = m.column ℓ d (g i) := rfl

lemma op_reaxis {J} (f : I → J) :
    (m.op i s c d).reaxis f = m.op (f i) s c d := rfl

lemma op_fee : (m.op i s c d).fee = [] := rfl
lemma op_cost : (m.op i s c d).cost = 0 := rfl

lemma op_keys : (m.op i s c d).keys = [m.key i s] := rfl
lemma op_cuts : (m.op i s c d).cuts = (m.key i s).cuts := rfl
lemma op_scuts (ℓ) :
    (m.op i s c d).scuts ℓ = (m.key i s).scuts ℓ := rfl

end Msg

namespace Msg
variable (m : Msg) (s : Cut ℝ) (c : ℝ) (d : ℕ)

theorem op_avail {I : Type} {ℓ : Nat.Primes} (j : I) (h : m.Paid d) (e : ℓ ≠ m.p) :
    (m.op j s c d).AvailAt ℓ :=
  WOp.pin_availAt (h.wf e j s c) rfl (show 0 ≤ 0 from le_rfl) (by simp) (by simp [word])

theorem op_ready {I : Type} [Finite I] [LinearOrder I] {R : Realization} [R.World]
    {ℓ : Nat.Primes} (S : Sense R ℓ I) (j : I) (h : m.Paid d) (e : ℓ ≠ m.p) :
    (m.op j s c d).Ready S := by
  exact (m.op_avail s c d j h e).ready S

end Msg

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
