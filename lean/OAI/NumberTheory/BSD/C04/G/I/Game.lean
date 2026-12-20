module
public import OAI.NumberTheory.BSD.C04.G.I.Family
public import OAI.NumberTheory.BSD.C04.G.B.Cube
public import OAI.NumberTheory.BSD.C04.Canon.Pair
public import OAI.NumberTheory.BSD.C04.ProbeLaw

/-!
# Data of one round with arithmetics and probes

Fixed curve, fixed GRW, field and round parameters, ambient pair and
probe laws for a single component, including the large torsion set.
This is the data for which we make scale choices and, using them,
define the high levels and their joins.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C04.G

open C02 ShaFiniteness RankCircuits RankCircuits.EC HeckeWeil.AR

structure Game (E : Geo) (b : GRW) (C : ℝ) where
  r : Round b
  K : NF
  Fx : NF
  Fx_le : Fx ≤ K
  d_eq : r.d = Fx.deg
  mu_eq : r.mu = mu b.D
  nu_eq : r.nu = nu b.D
  R_le : K.R ≤ r.N
  tor_ok : grid r.tor ≤ Defined E K.field
  fallback : Pt
  fallback_ok : fallback ∈ Defined E K.field
  fallback_pos : 0 < height E fallback
  fallback_not_grid : fallback ∉ grid r.tor
  unram_aux (p : Nat.Primes) (hp : 2 < p.val) :
    ∃ F : NF, F ≤ K ∧ Unram F.field p
  A : CA K
  B : CA K
  lift : Pair A B
  probes : Probes b A.L
  C_nonneg : 0 ≤ C
  law : ProbeLaw E C b A probes

namespace Round

variable {b : GRW} (r : Round b) (j : r.J)

def smallBox (lo : ℝ) : Box where
  band := ⟨lo, lo + r.ell j, by money, by money⟩
  h := r.ell j
  pos := r.ell_pos j

def smallSlope (i : Fin b.g) : ℝ := (r.ap j i)⁻¹

attribute [scoped money_unfold] smallSlope

lemma smallSlope_pos (i : Fin b.g) : 0 < r.smallSlope j i := by money

lemma apWidth_smallSlope (i : Fin b.g) : apWidth b.R (r.smallSlope j i) = r.ap j i := by
  rw [apWidth, ite_eq_right (r.smallSlope_pos j i).ne', smallSlope, inv_inv, min_eq_right]
  money

@[simp] lemma smallBox_h (lo) : (r.smallBox j lo).h = r.ell j := rfl

@[simp] lemma smallBox_lo (lo) : (r.smallBox j lo).band.lo = lo := rfl

@[simp] lemma smallBox_hi (lo) : (r.smallBox j lo).band.hi = lo + r.ell j := rfl

@[simp] lemma smallBox_ell (lo) : (r.smallBox j lo).band.ell = r.ell j := by simp [Band.ell]

lemma smallBox_m (lo) : (r.smallBox j lo).m = (r.ell j)^2 := by simp [Box.m, sq]

lemma smallBox_m_le (lo) : (r.smallBox j lo).m ≤ b.W := by
  rw [smallBox_m]
  money

lemma smallBox_shift (lo t) : (r.smallBox j lo).shift t = r.smallBox j (lo+t) := by
  ext <;> simp [add_right_comm]

end Round

namespace Game
open scoped Round

variable {E : Geo} {b : GRW} {C : ℝ}
variable (g : Game E b C)

def tint : Tint := ⟨g.Fx, 1⟩
def sel : Selector := .tint g.tint

lemma sel_ok : g.sel.Ok g.K := g.Fx_le
lemma sel_deg : g.sel.deg = g.r.d := g.d_eq.symm

lemma fallback_ne {P : Pt} (hP : P ∈ g.r.torList) : g.fallback ≠ P := by
  rintro rfl
  exact g.fallback_not_grid (g.r.mem_torList.mp hP)

/-- An eligible tuple of points. -/
def PointsOK (P : Fin b.g → Pt) : Prop := ∀ i, P i ∈ Defined E g.K.field

def Valid (l : Family b) : Prop := ∀ i P, P ∈ l.p i → P ∈ Defined E g.K.field

structure Good (i : ℕ) (l : Family b) : Prop where
  valid : g.Valid l
  card : l.groups.card = g.r.countTail i

lemma initial_good {xs : Finset ℝ} (hx : xs.card = g.r.count 0) :
    g.Good 0 (g.r.initialFamily xs) where
  valid _ _ h := g.tor_ok (g.r.mem_torList.mp h)
  card := g.r.initialFamily_card_groups hx

variable {g} in
lemma Valid.trial {l : Family b} (hl : g.Valid l) {t} (ht : t ∈ l.trials g.r) :
    g.PointsOK t.P := fun i => hl i _ ((Family.mem_trials.mp ht).2 i)

variable {g} in
lemma Good.card_trials {i : ℕ} {l : Family b} (hl : g.Good i l) :
    (l.trials g.r).card = g.r.countTail i * (g.r.n * g.r.gridN) := by
  rw [l.card_trials, hl.card]

variable {g} in
lemma Good.trials_nonempty {i : ℕ} {l : Family b} (hl : g.Good i l) :
    (l.trials g.r).Nonempty := by
  rw [← Finset.card_pos, hl.card_trials]
  money

variable (j : g.r.J)

def H (f : F g.A.L) : F g.B.L := dil (g.r.lam j)⁻¹ (g.lift.G f)

lemma cut_H (f : F g.A.L) (t : ℝ) :
    cut (g.H j f) t = cut (g.lift.G f) (g.r.lam j * t) := by
  rw [H, cut_dil (by money), div_inv_eq_mul, mul_comm]

def small (lo : ℝ) (P : Fin b.g → Pt) : F g.A.L :=
  g.probes.shape (g.r.smallBox j lo) g.sel P (g.r.smallSlope j)

def old (t : g.r.Trial) : F g.A.L := g.small j (t.lo j) t.P

def high (t : g.r.Trial) (z : ℝ) : g.B.L :=
  cut (g.lift.G (g.old j t)) (g.r.sigma j * g.r.thresh z)

lemma high_eq (t : g.r.Trial) (z : ℝ) :
    g.high j t z = cut (g.H j (g.old j t))
      (g.r.sigma j * g.r.thresh z / g.r.lam j) := by
  rw [high, cut_H, mul_div_cancel₀ _ (g.r.lam_pos j).ne']

def join (l : Family b) (z : ℝ) : g.B.L := (l.trials g.r).sup fun t => g.high j t z

lemma high_le_join {l : Family b} {t} (ht : t ∈ l.trials g.r) (z) :
    g.high j t z ≤ g.join j l z :=
  Finset.le_sup (f := fun t => g.high j t z) ht

lemma high_anti (t : g.r.Trial) : Antitone (g.high j t) := by
  intro x y h
  apply antitone_cut
  money

lemma join_anti (l : Family b) : Antitone (g.join j l) :=
  fun _ _ h => Finset.sup_mono_fun fun t _ => g.high_anti j t h

end Game
end OAI.NumberTheory.BSD.C04.G
