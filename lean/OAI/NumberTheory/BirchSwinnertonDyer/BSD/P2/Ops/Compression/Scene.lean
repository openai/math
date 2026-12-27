module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Compression.Node
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Compression.Scale
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.TSec.Pitch

/-!
# A binomial expansion of sections

We bound actual heights and widths for the binomial tree. We also
set up the pricing used for compression — no need to include the
actual-height slack (one per level) in the formal height charge.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Compression

open Real

variable {K : Type} [Fintype K] {pens : K → Pencil} {s : Scale}

def intSec (pens : K → Pencil) {g : ℕ} (hg : 0 < g) : TSec pens :=
  TSec.scalar pens (isIntegral_natCast (R := ℤ) (B:=Qbar) g) (by exact_mod_cast hg.ne')

@[simp] lemma intSec_s {g : ℕ} (hg : 0 < g) : (intSec pens hg).s = g := by simp [intSec]
@[simp] lemma intSec_width {g : ℕ} (hg : 0 < g) : (intSec pens hg).width = 0 := by simp [intSec]
lemma intSec_height {g : ℕ} (hg : 0 < g) : (intSec pens hg).height ≤ log g :=
  TSec.height_nat hg (intSec_s _)

section
/-- Joint height and width statement about a section,
possibly zero. -/
def Safe (x : Sec pens) (h : ℝ) (w : K → ℕ) : Prop :=
  (x = 0 ∧ 0 ≤ h) ∨ ∃ σ : TSec pens, x = σ.s ∧ σ.height ≤ h ∧ w = σ.width

variable {x y z : Sec pens} {h h' : ℝ} {w w' : K → ℕ}

namespace Safe

lemma ts (σ : TSec pens) (hh : σ.height ≤ h) : Safe σ.s h σ.width :=
  .inr ⟨σ,rfl,hh,rfl⟩

lemma nonneg (hx : Safe x h w) : 0 ≤ h := by
  rcases hx with ⟨_,hn⟩ | ⟨σ,_,hh,_⟩
  · exact hn
  exact (TSec.height_nonneg σ).trans hh

lemma mono (hx : Safe x h w) (hh : h ≤ h') : Safe x h' w := by
  rcases hx with ⟨rfl,hn⟩ | ⟨σ,rfl,hσ,rfl⟩
  · exact .inl ⟨rfl,hn.trans hh⟩
  exact ts σ (hσ.trans hh)

lemma mul (hx : Safe x h w) (hy : Safe y h' w') : Safe (x*y) (h+h') (w+w') := by
  have hn := add_nonneg hx.nonneg hy.nonneg
  rcases hx with ⟨rfl,_⟩ | ⟨σ,rfl,hσ,rfl⟩
  · exact .inl ⟨zero_mul _,hn⟩
  rcases hy with ⟨rfl,_⟩ | ⟨τ,rfl,hτ,rfl⟩
  · exact .inl ⟨mul_zero _,hn⟩
  exact .inr ⟨σ*τ,rfl,(TSec.height_mul _ _).trans (add_le_add hσ hτ),TSec.width_mul.symm⟩

lemma nat {g : ℕ} (hg : 0 < g) : Safe (g : Sec pens) (log g) 0 := by
  simpa using ts (intSec pens hg) (intSec_height hg)

lemma one : Safe (1 : Sec pens) 0 0 := by simpa using (nat (pens:=pens) Nat.zero_lt_one)

lemma pow (hx : Safe x h w) (q : ℕ) : Safe (x^q) (q*h) (q • w) := by
  induction q with
  | zero => simpa using (one (pens:=pens))
  | succ _ ih => simpa [pow_succ,add_mul,add_smul] using ih.mul hx

lemma witness (hx : Safe x h w) (hne : x ≠ 0) :
    ∃ σ : TSec pens, x = σ.s ∧ σ.height ≤ h ∧ w = σ.width :=
  hx.resolve_left (fun e => hne e.1)

lemma add (hx : Safe x h w) (hy : Safe y h w) : Safe (x+y) (h+1) w := by
  by_cases z : x+y = 0
  · exact .inl ⟨z,add_nonneg hx.nonneg zero_le_one⟩
  have hx' := hx.mono (le_add_of_nonneg_right zero_le_one)
  rcases hx with ⟨rfl,_⟩ | ⟨σ,rfl,hσ,rfl⟩
  · rw [zero_add]; exact hy.mono (le_add_of_nonneg_right zero_le_one)
  rcases hy with ⟨rfl,_⟩ | ⟨τ,rfl,hτ,hw⟩
  · rw [add_zero]; exact hx'
  let ν : TSec pens := ⟨_,_,σ.pure.add (TSec.width_eq_iff.mp hw ▸ τ.pure),
    σ.entire.add τ.entire,z⟩
  exact ts ν ((TSec.height_add (show ν.s = σ.s + τ.s from rfl)).trans
    ((lse_le _ _).trans (add_le_add (max_le hσ hτ) log_two_small.le)))


end Safe
end

def mass (j : ℕ) : ℕ := 2 ^ j
lemma mass_pos (j) : 0 < mass j := by unfold mass; positivity
lemma mass_succ (j) : mass (j+1) = 2 * mass j := pow_succ' _ _

structure Slot (s : Scale) (J : Node s.n) (j : ℕ) : Prop where
  level : j ≤ s.d+1
  bound : J.dia < mass j

variable {j : ℕ} {J : Node s.n}

lemma Slot.mass_bound (h : Slot s J j) : mass j ≤ 2 * s.n := s.mass_le h.level
lemma Slot.level' (h : Slot s J j) : j ≤ s.t := h.level.trans (by have := s.depth; omega)

lemma Slot.down (h : Slot s J (j+1)) (b : Bool) : Slot s (J.kid b) j :=
  ⟨j.le_succ.trans h.level, by
    have ht := h.bound
    rw [mass_succ] at ht
    have := J.shorter b; omega⟩

lemma Slot.leaf (h : Slot s J 0) : J.dia = 0 := Nat.lt_one_iff.mp h.bound

lemma Scale.large_mass : mass (s.d+1) = 2 * s.n := by rw [mass_succ,mass,s.pow]
lemma Scale.slot (s : Scale) (J : Node s.n) : Slot s J (s.d+1) :=
  ⟨le_rfl,J.dia_le.trans_lt (by rw [Scale.large_mass]; have := s.npos; omega)⟩

def Scale.margin (s : Scale) (j : ℕ) : ℝ := mass j * (s.t:ℝ)^3
def Scale.wall (s : Scale) : ℝ := 2 * s.n * (s.t:ℝ)^3
lemma Slot.margin_le (h : Slot s J j) : s.margin j ≤ s.wall := by
  unfold Scale.margin Scale.wall
  gcongr
  exact_mod_cast h.mass_bound

lemma Slot.low_bound (h : Slot s J j) {X Y : ℝ}
    (hx : X ≤ (s.t:ℝ)^2) (hy : Y ≤ (s.t:ℝ)^2) :
    J.reserve X Y + j ≤ s.margin j := by
  calc
    _ ≤ J.dia * ((s.t:ℝ) + (s.t:ℝ)^2) + mass j := by
      refine add_le_add ((J.reserve_mono hx hy).trans ((J.reserve_near _).trans ?_))
        (Nat.cast_le.mpr Nat.lt_two_pow_self.le)
      gcongr
      exact s.logn
    _ ≤ _ := by
      unfold Scale.margin
      have hc : (s.t:ℝ) + (s.t:ℝ)^2 + 1 ≤ (s.t:ℝ)^3 := by
        nlinarith [s.big',mul_nonneg (show 0 ≤ (s.t:ℝ)-64 by linarith [s.big'])
          (sq_nonneg (s.t:ℝ))]
      exact (add_le_add (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr h.bound.le) (by positivity)) le_rfl).trans (by
          simpa [mul_add] using mul_le_mul_of_nonneg_left hc
            (show 0 ≤ ((mass j):ℝ) by positivity))

lemma Slot.pay_bound (h : Slot s J j) (b : Bool) : log (J.pay b) ≤ s.margin j := by
  have hp := J.pay_reserve b 0 0
  rw [show (cond b 0 0 : ℝ) = 0 by cases b <;> rfl,mul_zero,add_zero] at hp
  have hz : 0 ≤ (s.t:ℝ)^2 := sq_nonneg _
  linarith [(J.kid b).reserve_nonneg (le_refl 0) (le_refl 0),h.low_bound hz hz]

/-- An addition scene, with rated heights A and B, work F (per amount).
Sections fit the small bounds. -/
structure Scene (s : Scale) (pens : K → Pencil) where
  x : TSec pens
  u : TSec pens
  v : TSec pens
  eqn : x.s = u.s + v.s
  A : ℝ
  B : ℝ
  u_le : u.height ≤ A
  v_le : v.height ≤ B
  F : ℝ
  nonneg : 0 ≤ F
  short : F ≤ 2 * (s.t:ℝ)^4
  u_small : u.height ≤ (s.t:ℝ)^2
  v_small : v.height ≤ (s.t:ℝ)^2
  width (i : K) : x.width i ≤ s.t^2

namespace Scene

variable (d : Scene s pens)

def w := d.x.width
lemma uw : d.u.width = d.w := TSec.width_eq_iff.mpr (TSec.weight_eq_add d.eqn).1.symm
lemma vw : d.v.width = d.w := TSec.width_eq_iff.mpr (TSec.weight_eq_add d.eqn).2.symm

lemma A0 : 0 ≤ d.A := d.u.height_nonneg.trans d.u_le
lemma B0 : 0 ≤ d.B := d.v.height_nonneg.trans d.v_le

def z (b : Bool) := cond b d.u d.v
lemma zw (b) : (d.z b).width = d.w := by cases b; exact d.vw; exact d.uw

def tree (J : Node s.n) := J.val d.u.s d.v.s
def branch (J : Node s.n) (b) := J.branch b d.u.s d.v.s

lemma split (h : 0 < J.dia) : d.tree J = d.branch J false + d.branch J true :=
  J.val_split _ _ h

lemma factor (J : Node s.n) (b : Bool) :
    d.branch J b = J.pay b * d.tree (J.kid b) * (d.z b).s ^ J.emit b := by cases b <;> rfl

lemma root : d.tree (Node.top s.n) = d.x.s ^ s.n := by
  rw [d.eqn]
  exact Node.val_top ..

def W (J : Node s.n) := J.dia • d.w
def low (J : Node s.n) (j : ℕ) := J.reserve d.u.height d.v.height + j
def H (J : Node s.n) := J.reserve d.A d.B

lemma width_edge (J : Node s.n) (b) :
    d.W (J.kid b) + J.emit b • d.w = d.W J := by rw [W, ← add_smul, J.add_emit]; rfl

lemma width_small (h : Slot s J j) (i : K) : (d.W J i : ℝ) ≤ s.margin j := by
  simp [W, Scale.margin]
  refine mul_le_mul (Nat.cast_le.mpr h.bound.le) ?_ (by positivity) (by positivity)
  exact le_trans (by exact_mod_cast d.width i) (pow_le_pow_right₀ s.t1 (by decide))

lemma low_small (h : Slot s J j) : d.low J j ≤ s.margin j :=
  h.low_bound d.u_small d.v_small

lemma H0 : 0 ≤ d.H J := J.reserve_nonneg d.A0 d.B0

lemma low_nonneg (J : Node s.n) (j) : 0 ≤ d.low J j :=
  add_nonneg (J.reserve_nonneg d.u.height_nonneg d.v.height_nonneg) (Nat.cast_nonneg _)

lemma low_le (h : Slot s J j) : d.low J j ≤ d.H J + s.t :=
  add_le_add (J.reserve_mono d.u_le d.v_le) (Nat.cast_le.mpr h.level')

lemma branch_safe_of (b : Bool)
    (hk : Safe (d.tree (J.kid b)) (d.low (J.kid b) j) (d.W (J.kid b))) :
    Safe (d.branch J b) (d.low J (j+1) - 1) (d.W J) := by
  have h := ((Safe.nat (J.pay_pos b)).mul hk).mul
    ((Safe.ts (d.z b) le_rfl).pow (J.emit b))
  rw [← d.factor,d.zw, zero_add,d.width_edge,
    show (d.z b).height = cond b d.u.height d.v.height by cases b <;> rfl] at h
  exact h.mono (by unfold low; push_cast; linarith [J.pay_reserve b d.u.height d.v.height])

lemma leaf_safe (hleaf : J.dia = 0) :
    Safe (d.tree J) (d.low J j) (d.W J) := by
  rw [tree,J.val_leaf _ _ hleaf,W,hleaf,zero_smul]
  exact Safe.one.mono (d.low_nonneg J j)

lemma safe (h : Slot s J j) : Safe (d.tree J) (d.low J j) (d.W J) := by
  induction j generalizing J with
  | zero => exact d.leaf_safe h.leaf
  | succ j ih =>
    rcases Nat.eq_zero_or_pos J.dia with e|e
    · exact d.leaf_safe e
    have hb (b) := d.branch_safe_of b (ih (h.down b))
    rw [d.split e]
    simpa using (hb false).add (hb true)

lemma branch_safe (h : Slot s J j) (hJ : 0 < J.dia) (b) :
    Safe (d.branch J b) (s.margin j) (d.W J) := by
  cases j
  · exact (hJ.ne' h.leaf).elim
  exact (d.branch_safe_of b (d.safe (h.down b))).mono
    ((sub_le_self _ zero_le_one).trans (d.low_small h))

/-- Work charge per unit of amount (as for F). -/
def work (J : Node s.n) (j : ℕ) := J.dia*d.F + (8*(j:ℝ)+3)*s.n

lemma work_base : 3 * (s.n:ℝ) ≤ d.work J j := by
  unfold work
  nlinarith [d.nonneg]

lemma work_nonneg (J : Node s.n) (j) : 0 ≤ d.work J j :=
  le_trans (by positivity) d.work_base

lemma work_edge (J : Node s.n) (j : ℕ) (b) :
    3*s.n + d.work (J.kid b) j + J.emit b*d.F = d.work J (j+1) - 5*s.n := by
  unfold work; rw [← J.add_emit b]; push_cast; ring

lemma work_small (h : Slot s J j) : d.work J j ≤ s.n * (s.t:ℝ)^5 := by
  calc
    _ ≤ s.n * (2 * (s.t:ℝ)^4) + (8*(s.t:ℝ)+3)*s.n := by
      refine add_le_add (mul_le_mul (Nat.cast_le.mpr J.dia_le)
        d.short d.nonneg s.n0.le) ?_
      gcongr
      exact h.level'
    _ ≤ _ := by
      rw [mul_comm _ (s.n:ℝ), ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ s.n0.le
      nlinarith [one_le_pow₀ s.t1 (n:=4), pow_le_pow_right₀ s.t1 (show 1 ≤ 4 by decide),
        mul_le_mul_of_nonneg_left s.big' (show 0 ≤ (s.t:ℝ)^4 by positivity)]

end Scene
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Compression
