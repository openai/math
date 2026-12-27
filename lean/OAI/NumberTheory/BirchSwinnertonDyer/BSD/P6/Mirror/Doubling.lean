module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.ClockCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Formal.Exp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.DWt.Decaying


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Mirror

open CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P3.Vol Depth Filter Topology
variable {C : Type*} [Category* C] [Preadditive C]

section
variable [CostCat C] {X Y Z : PropCat C}

/-- Propagation with tame cost in log(1+j). -/
def Calm (f : ℕ → (X ⟶ Y)) : Prop :=
  ∃ l, PWt (fun j : ℕ => ell j) l (fun _ => 0) (fun j => (f j).mat)

lemma Calm.const (f : X ⟶ Y) : Calm (fun _ => f) :=
  let ⟨_,h⟩ := f.pbound
  ⟨_, h.const _⟩

lemma Calm.neg {f : ℕ → (X ⟶ Y)} (h : Calm f) : Calm (fun j => -f j) :=
  let ⟨_,h⟩ := h
  ⟨_, h.neg⟩

lemma Calm.comp {f : ℕ → (X ⟶ Y)} {g : ℕ → (Y ⟶ Z)} (h : Calm f) (k : Calm g) :
    Calm (fun j => f j ≫ g j) :=
  let ⟨_,h⟩ := h
  let ⟨_,k⟩ := k
  ⟨_, (h.comp k).of_le (fun _ => (add_zero _).le)⟩

variable [Linear ℝ C] [CostLinear ℝ C]

lemma Calm.smul {f : ℕ → (X ⟶ Y)} (h : Calm f) (a : ℝ) : Calm (fun j => a • f j) :=
  let ⟨_,h⟩ := h
  ⟨_, h.smul_const _⟩

lemma Calm.exp {f : ℕ → End X} (h : Calm f) (n : ℕ) :
    Calm (fun j => Formal.Exp (f j) n) := by
  have hpow (m : ℕ) : Calm (fun j => (f j ^ m).asHom) := by
    induction m with
    | zero => simp only [pow_zero]; exact Calm.const (𝟙 X)
    | succ m ih =>
      simp_rw [pow_succ]
      exact h.comp ih
  exact (hpow n).smul _

lemma Calm.tendsto {f : ℕ → (X ⟶ Y)} (h : Calm f) :
    Tendsto (fun j => (Bit.mesh j • f j).mat) atTop (𝓝 0) := by
  obtain ⟨l,h⟩ := h
  have hw (j : ℕ) : ‖Bit.mesh j‖ ≤ Real.exp (-(Real.log 2 * j)) := by
    rw [← Bit.mesh_exp, Real.norm_eq_abs, abs_of_pos (Bit.mesh_pos j)]
  exact ((h.smul hw).of_le (fun _ => (add_zero _).le)).tendsto_zero
    (Real.log_pos (by norm_num))

lemma Calm.unique {f g : ℕ → (X ⟶ Y)} (h : Calm f) (k : Calm g)
    (he : ∀ j, (2:ℝ) • (f j - g j) = f (j+1) - g (j+1)) (j : ℕ) :
    f j = g j := by
  let d j := f j - g j
  have eq (i : ℕ) : Bit.mesh i • d i = d 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [← show (2:ℝ) • d i = d (i+1) from he i, smul_smul, Bit.mesh_succ,
        div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), ih]
  have h0 : d 0 = 0 := by
    refine MatSystem.hom_ext (tendsto_nhds_unique (show Tendsto _ (atTop : Filter ℕ) _ from tendsto_const_nhds) ?_)
    have t := h.tendsto.sub k.tendsto
    rw [sub_zero] at t
    refine t.congr fun i => ?_
    change (Bit.mesh i • f i - Bit.mesh i • g i).mat = (d 0).mat
    rw [← smul_sub, eq]
  exact sub_eq_zero.mp ((smul_eq_zero.mp ((eq j).trans h0)).resolve_left (Bit.mesh_pos j).ne')

end

section
variable {X : C} {f f' g g' : Series X X} {n : ℕ}

private lemma coeff_left (h : ∀ m < n, f m = 0) (k : g 0 = 𝟙 X) :
    (f ≫ g) n = f n := by
  rw [Formal.comp_apply, Finset.sum_eq_single_of_mem (n,0) (by simp)]
  · exact (congrArg (f n ≫ ·) k).trans (Category.comp_id _)
  rintro ⟨i,j⟩ e ne
  have : i < n := by
    simp only [Finset.mem_antidiagonal, ne_eq, Prod.mk.injEq] at e ne
    omega
  rw [show (i,j).1 = i from rfl, h i this, Limits.zero_comp]

private lemma coeff_right (h : f 0 = 𝟙 X) (k : ∀ m < n, g m = 0) :
    (f ≫ g) n = g n := by
  rw [Formal.comp_apply, Finset.sum_eq_single_of_mem (0,n) (by simp)]
  · exact (congrArg (· ≫ g n) h).trans (Category.id_comp _)
  rintro ⟨i,j⟩ e ne
  have : j < n := by
    simp only [Finset.mem_antidiagonal, ne_eq, Prod.mk.injEq] at e ne
    omega
  rw [show (i,j).2 = j from rfl, k j this, Limits.comp_zero]

private lemma diff_coeff (hf : ∀ m < n, f m = f' m) (hg : ∀ m < n, g m = g' m)
    (hf' : f' 0 = 𝟙 X) (hg' : g 0 = 𝟙 X) :
    f n - f' n + (g n - g' n) = (f ≫ g) n - (f' ≫ g') n := by
  have h := coeff_left (f := f-f') (fun m hm => sub_eq_zero.mpr (hf m hm)) hg'
  have k := coeff_right (g := g-g') hf' (fun m hm => sub_eq_zero.mpr (hg m hm))
  change (f-f') n + (g-g') n = _
  rw [← h, ← k, Preadditive.sub_comp, Preadditive.comp_sub,
    Formal.sub_apply, Formal.sub_apply, sub_add_sub_cancel]

private lemma linear_coeff (hf : f 0 = 𝟙 X) (hg : g 0 = 𝟙 X) :
    (f ≫ g) 1 = f 1 + g 1 := by
  let I := 𝟙 (Formal.of X)
  have h : ∀ m < 1, f m = I m := by simpa [I, Formal.id_apply] using hf
  have k : ∀ m < 1, g m = I m := by simpa [I, Formal.id_apply] using hg
  simpa [I, Formal.id_apply] using (diff_coeff h k rfl hg).symm

private lemma exp_linear [Linear ℝ C] (s : End X) :
    Formal.Exp s 1 = (-s).asHom := by
  rw [Formal.Exp_apply]
  change _ = (-s : End X)
  simp

end

variable [CostCat C] [Linear ℝ C] [CostLinear ℝ C] {X : PropCat C}

structure Doubles (Q : ℕ → Series X X) (x : Clock X) : Prop where
  width : x.face.width = 1
  hd : ∀ j, Q j 0 = 𝟙 X
  calm : ∀ n, Calm (fun j => Q j n)
  step : ∀ j, Q j ≫ Q j = Q (j+1) ≫ Formal.Exp (x.bits.bit j)

def gradient (Q : ℕ → Series X X) (j : ℕ) : End X := - Q j 1

namespace Doubles

variable {x : Clock X} {Q : ℕ → Series X X} (h : Doubles Q x)
include h

lemma tame : Calm (fun j => (gradient Q j).asHom) :=
  (h.calm 1).neg

lemma rec_step (j : ℕ) :
    gradient Q j + gradient Q j = x.bits.bit j + gradient Q (j+1) := by
  have e := congrFun (h.step j) 1
  rw [linear_coeff (h.hd _) (h.hd _), linear_coeff (h.hd _) (Formal.Exp_apply_zero _),
    exp_linear] at e
  change -Q j 1 + -Q j 1 = _ + -Q (j+1) 1
  rw [← neg_add, e, neg_add, add_comm]
  exact congrArg (· + _) (neg_neg _)

lemma pref (n : ℕ) :
    x.face.lo • 1 + gradient Q 0 =
      x.pref n + Bit.mesh n • gradient Q n := by
  simp only [Clock.pref, h.width, one_smul, add_assoc, add_right_inj]
  induction n with
  | zero => simp
  | succ n ih =>
    refine ih.trans ?_
    rw [Bit.pref_succ, Bit.term, add_assoc, ← smul_add, ← h.rec_step,
      ← two_smul ℝ, smul_smul, Bit.mesh_succ,
      div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]

lemma timer : x.face.lo • 1 + gradient Q 0 = x.time := by
  have t := (x.tendsto_pref_left (𝟙 X)).add h.tame.tendsto
  simp only [Category.id_comp, add_zero] at t
  refine MatSystem.hom_ext (tendsto_nhds_unique tendsto_const_nhds (t.congr fun n => ?_))
  exact congrArg (fun f : End X => f.asHom.mat) (h.pref n).symm

lemma commute (i j : ℕ) : Commute (x.bits.bit i) (gradient Q j) := by
  induction j with
  | zero =>
    have k := x.commute_time (x.bits.commute i)
    have e : gradient Q 0 = x.time - x.face.lo • 1 :=
      eq_sub_of_add_eq' h.timer
    rw [e]
    exact k.sub_right ((Commute.one_right _).smul_right _)
  | succ j ih =>
    have e : gradient Q (j+1) = gradient Q j + gradient Q j - x.bits.bit j :=
      eq_sub_of_add_eq' (h.rec_step j).symm
    rw [e]
    exact (ih.add_right ih).sub_right (x.bits.commute _ _)

lemma model : Doubles (fun j => Formal.Exp (gradient Q j)) x where
  width := h.width
  hd j := Formal.Exp_apply_zero _
  calm := h.tame.exp
  step j := by
    change Formal.Exp (gradient Q j) * Formal.Exp (gradient Q j) =
      Formal.Exp (x.bits.bit j) * Formal.Exp (gradient Q (j+1))
    rw [← Formal.Exp_add (Commute.refl _), h.rec_step, Formal.Exp_add (h.commute _ _)]

lemma unique {Q' : ℕ → Series X X} (h' : Doubles Q' x) : Q = Q' := by
  suffices ∀ n j, Q j n = Q' j n from funext fun j => Formal.ext fun n => this n j
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    refine (h.calm n).unique (h'.calm n) (fun j => ?_)
    have a (j : ℕ) := fun m (lt : m < n) => ih m lt j
    rw [two_smul, diff_coeff (a j) (a j) (h'.hd _) (h.hd _), h.step, h'.step,
      ← diff_coeff (a (j+1)) (fun _ _ => rfl) (h'.hd _) (Formal.Exp_apply_zero _),
      sub_self, add_zero]

lemma exp : Q 0 ≫ Formal.time X x.face.lo = Formal.Exp x.time := by
  rw [← h.timer, Formal.Exp_add ((Commute.one_left _).smul_left _),
    Formal.Exp_smul_one]
  exact congrArg (· ≫ Formal.time X x.face.lo) (congrFun (h.unique h.model) 0)

end Doubles
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Mirror
