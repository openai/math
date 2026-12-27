module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Kernel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Cost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Gate

/-! Basic operations on tensor functionals: pullback and scaling,
multiplicativity rules, restriction. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
open BSD.H

variable {P Q K L M : Type}

open Filter Topology

variable [Field K]

namespace LogVal

variable (v : LogVal K)

def pull [Field L] (f : L →+* K) : LogVal L where
  toFun x := v (f x)
  map_zero := by simp
  map_one := by simp
  map_mul := by simp
  map_add_le_max x y := by simp only [map_add]; exact v.map_add_le_max _ _

@[simp] theorem pull_apply [Field L] (f : L →+* K) (x) :
    v.pull f x = v (f x) := rfl

def scale (r : ℝ) (hr : 0 < r) : LogVal K where
  toFun x := wbScale r (v x)
  map_zero := by simp
  map_one := by simp
  map_mul := by simp [wbScale_add]
  map_add_le_max x y := by
    rw [← (wbScale_mono hr.le).map_max]
    exact wbScale_mono hr.le (v.map_add_le_max x y)

@[simp] theorem scale_apply (r : ℝ) (hr : 0 < r) (x) :
    v.scale r hr x = wbScale r (v x) := rfl

theorem ratio_le {x y : K} (h : v x ≤ v y) : v (y⁻¹*x) ≤ 0 :=
  calc
    _ = v y⁻¹ + v x := v.map_mul ..
    _ ≤ v y⁻¹ + v y := by gcongr
    _ ≤ 0 := by
      by_cases hy : y = 0
      · simp [hy]
      · rw [← v.map_mul, inv_mul_cancel₀ hy, v.map_one]

def gate : Gate K where
  has x := v x ≤ 0
  zero_mem := by simp
  one_mem := by simp
  mul_mem hx hy := by rw [map_mul]; exact add_nonpos hx hy
  ratio_mem _ _ := (le_total ..).imp v.ratio_le v.ratio_le

@[simp] theorem mem_gate (x : K) : x ∈ v.gate ↔ v x ≤ 0 := Iff.rfl

theorem trivial_le (x : K) : trivial K x ≤ 0 := by
  by_cases h : x = 0
  · simp [h]
  · exact (trivial_of_ne h).le

@[simp] theorem scale_trivial (r : ℝ) (hr : 0 < r) :
    (trivial K).scale r hr = trivial K :=
  ext fun x => by
    by_cases h : x = 0
    · simp [h]
    · simp [trivial_of_ne h]

end LogVal

namespace Ten

section

variable [Field L] (f : K →+* L)

@[simp] theorem mapCoeff_nz (t : Ten P K) : (t.mapCoeff f).NZ ↔ t.NZ := by
  rw [nz_iff,nz_iff]
  exact exists_congr fun i => show f (t.val i) ≠ 0 ↔ _ by simp

@[simp] theorem mapCoeff_mul (t u : Ten P K) :
    (t*u).mapCoeff f = t.mapCoeff f * u.mapCoeff f :=
  congrArg (t*u).tensor (funext fun _ => f.map_mul ..)

@[simp] theorem mapCoeff_wire (p q : P) (I : Type) [Finite I] :
    (wire K p q I).mapCoeff f = wire L p q I := by
  classical
  apply congrArg (wire K p q I).tensor (show
    (fun i => f ((wire K p q I).val i)) = (wire L p q I).val from _)
  funext
  rw [wire_val,wire_val]
  split <;> simp

end

end Ten

namespace TF

variable (F : TF P K)

def pull (f : Q → P) : TF Q K where
  toFun t := F (t.push f)
  logVal := F.logVal
  ne_bot_iff _ := F.ne_bot_iff _
  scalar := by simp
  mul := by simp
  act_le k h u := F.act_le (k.push f) h u
  add_bound s := by
    classical
    obtain ⟨C,h⟩ := F.add_bound (s.image f)
    refine ⟨C,fun b hb => h (b.push f) ?_⟩
    exact Format.On.map hb fun _ hx => Finset.mem_image_of_mem f hx

@[simp] theorem pull_apply (f : Q → P) (t) : F.pull f t = F (t.push f) := rfl
@[simp] theorem pull_real (f : Q → P) (t) : (F.pull f).real t = F.real (t.push f) := rfl
@[simp] theorem pull_logVal (f : Q → P) : (F.pull f).logVal = F.logVal := rfl

@[simp] theorem pull_dist (f : Q → P) (x y) :
    (F.pull f).dist x y = F.dist (f x) (f y) := by simp [dist]

@[simp] theorem pull_id : F.pull id = F := by ext; simp

@[simp] theorem pull_pull {R : Type} (f : Q → P) (g : R → Q) :
    (F.pull f).pull g = F.pull (fun x => f (g x)) := by ext; simp

@[fun_prop] theorem continuous_pull (f : Q → P) :
    Continuous (fun F : TF P K => F.pull f) :=
  continuous_iff.mpr fun _ => continuous_apply _

section
variable [Field L]

def pullCoeff (f : L →+* K) : TF P L where
  toFun t := F (t.mapCoeff f)
  logVal := F.logVal.pull f
  ne_bot_iff t := (F.ne_bot_iff _).trans (t.mapCoeff_nz f)
  scalar x := F.scalar (f x)
  mul := by simp
  act_le {b c} k h u := by
    rw [show ((c.tensor (k.act u)).mapCoeff f) =
      c.tensor ((k.map f).act (fun i => f (u i))) from
        congrArg _ (funext fun j => (k.map_act f u j).symm)]
    exact F.act_le _ h _
  add_bound s := by
    obtain ⟨C,h⟩ := F.add_bound s
    refine ⟨C,fun b hb u v => ?_⟩
    rw [show (b.tensor (u+v)).mapCoeff f =
      b.tensor ((fun i => f (u i)) + fun i => f (v i)) from
        congrArg _ (funext fun i => f.map_add (u i) (v i))]
    exact h b hb _ _

@[simp] theorem pullCoeff_apply (f : L →+* K) (t) :
    F.pullCoeff f t = F (t.mapCoeff f) := rfl

@[simp] theorem pullCoeff_real (f : L →+* K) (t) :
    (F.pullCoeff f).real t = F.real (t.mapCoeff f) := rfl

@[simp] theorem pullCoeff_logVal (f : L →+* K) :
    (F.pullCoeff f).logVal = F.logVal.pull f := rfl

@[simp] theorem pullCoeff_dist (f : L →+* K) (x y) :
    (F.pullCoeff f).dist x y = F.dist x y := by simp [dist]

@[fun_prop] theorem continuous_pullCoeff (f : L →+* K) :
    Continuous (fun F : TF P K => F.pullCoeff f) :=
  continuous_iff.mpr fun _ => continuous_apply _
end

/-- Positive change of units. -/
def scale (r : ℝ) (hr : 0 < r) : TF P K where
  toFun t := wbScale r (F t)
  logVal := F.logVal.scale r hr
  ne_bot_iff t := by rw [Ne, wbScale_eq_bot]; exact F.ne_bot_iff _
  scalar x := congrArg _ (F.scalar x)
  mul := by simp [wbScale_add]
  act_le k h u := wbScale_mono hr.le <| F.act_le k (fun i j =>
    (wbScale_le hr ..).mp (by rw [wbScale_zero]; exact h i j)) u
  add_bound s := by
    obtain ⟨C,h⟩ := F.add_bound s
    refine ⟨r*C,fun b hb u v => ?_⟩
    rw [← (wbScale_mono hr.le).map_max,← wbScale_coe,← wbScale_add]
    exact wbScale_mono hr.le (h _ hb u v)

section
variable (r : ℝ) (hr : 0 < r)

@[simp] theorem scale_apply (t) : F.scale r hr t = wbScale r (F t) := rfl

@[simp] theorem scale_logVal : (F.scale r hr).logVal = F.logVal.scale r hr := rfl

@[simp] theorem scale_real (t) : (F.scale r hr).real t = r * F.real t := by
  unfold real
  rw [scale_apply]
  cases F t <;> simp [-WithBot.coe_mul]

@[simp] theorem scale_dist (x y) : (F.scale r hr).dist x y = r * F.dist x y := by
  simp [dist,mul_div_assoc]

@[simp] theorem scale_width (s) : (F.scale r hr).width s = r * F.width s := by
  simp [width,mul_div_assoc]

@[fun_prop] theorem continuous_scale : Continuous (fun F : TF P K => F.scale r hr) :=
  continuous_iff.mpr fun _ => (continuous_wbScale hr).comp (continuous_apply _)
end

@[simp] theorem scale_one : F.scale 1 zero_lt_one = F := by ext; simp

theorem scale_scale {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    (F.scale s hs).scale r hr = F.scale (r*s) (mul_pos hr hs) := by
  ext; simp [wbScale_mul]

@[simp] theorem pull_triv (f : Q → P) : (F.pull f).Triv ↔ F.Triv := .rfl

theorem Triv.scale {F : TF P K} (h : F.Triv) (r) (hr : 0 < r) :
    (F.scale r hr).Triv := by unfold Triv at *; simp [h]

theorem Triv.monotone {F : TF P K} (h : F.Triv) : Monotone F := by
  rintro t u ⟨k,hk⟩
  change F (t.toBox.tensor t.val) ≤ _
  rw [← hk]
  exact F.act_le k (fun _ _ => by rw [h]; exact LogVal.trivial_le _) _

theorem apply_mk_congr {b : Box P} {u v : b.I → K} (h : u = v) :
    F (b.tensor u) = F (b.tensor v) := by rw [h]

@[simp] theorem apply_zero : F 0 = ⊥ := F.eq_bot_iff _ |>.mpr Ten.not_zero_nz

@[simp] theorem apply_one : F 1 = 0 := (F.scalar 1).trans F.logVal.map_one

theorem real_one : F.real 1 = 0 := by simp [real, ← WithBot.coe_zero]

theorem real_mul {t u : Ten P K} (ht : t.NZ) (hu : u.NZ) :
    F.real (t*u) = F.real t + F.real u := by
  apply WithBot.coe_eq_coe.mp
  rw [F.coe_real (ht.mul hu), WithBot.coe_add, F.coe_real ht, F.coe_real hu, F.mul]

section
variable {a b c : Box P}

theorem emb_ker_mem (e : Box.Emb b c) (i j) :
    F.logVal ((e.ker K).val i j) ≤ 0 := by
  classical
  rw [Box.Emb.ker_val]
  split <;> simp

theorem apply_extend (e : Box.Emb b c) (u : b.I → K) :
    F (c.tensor (e.extend u)) = F (b.tensor u) := by
  apply le_antisymm
  · rw [← e.ker_act]
    exact F.act_le _ (F.emb_ker_mem e) _
  · have := F.act_le (e.ker K).transpose (fun i j => F.emb_ker_mem e j i) (e.extend u)
    rwa [show (e.ker K).transpose.act (e.extend u) = u by funext; simp] at this

theorem read_le (v : c.I → K) (f : b.I → c.I) (hf : b.fmt.Morph c.fmt f) :
    F (b.tensor fun i => v (f i)) ≤ F (c.tensor v) := by
  classical
  rw [show (fun i => v (f i)) = (Ker.delta K f hf).transpose.act v by funext; simp]
  exact F.act_le _ (fun i j => by rw [Ker.transpose_val, Ker.delta_val]; split <;> simp) _

theorem entry_le (t : Ten P K) (i : t.I) : F.logVal (t.val i) ≤ F t := by
  rw [← F.scalar]
  exact F.read_le (b := Box.unit P) t.val (fun _ => i) (fun _ _ _ _ => t.fmt.refl ..)

end

theorem Triv.nonneg {F : TF P K} (h : F.Triv) {t : Ten P K} (ht : t.NZ) : 0 ≤ F t := by
  obtain ⟨i,hi⟩ := t.nz_iff.mp ht
  have := F.entry_le t i
  rwa [h,LogVal.trivial_of_ne hi] at this

theorem iso_le {t u : Ten P K} (e : Ten.Iso t u) : F t ≤ F u := by
  change F (t.toBox.tensor t.val) ≤ _
  rw [← e.act]
  exact F.act_le _ (fun i j => F.emb_ker_mem e.toEmb j i) _

theorem iso {t u : Ten P K} (e : Ten.Iso t u) : F t = F u :=
  le_antisymm (F.iso_le e) (F.iso_le e.symm)

@[simp] theorem apply_smul (x : K) (t : Ten P K) :
    F (x • t) = F.logVal x + F t :=
  (F.iso (Ten.Iso.scalarMul x t).symm).trans (by simp)

theorem pi [Finite L] (t : L → Ten P K) : F (Ten.pi t) = ∑ᶠ l, F (t l) := by
  revert t
  suffices ∀ (_ : Finite L) (t : L → Ten P K), F (Ten.pi t) = ∑ᶠ l, F (t l) from this _
  induction L using Finite.induction_empty_option with
  | @of_equiv A B e ih =>
    intro h t
    have : Finite A := Finite.of_equiv B e.symm
    rw [F.iso (Ten.Iso.piReindex t e), ih]
    exact finsum_comp_equiv e (f := fun l => F (t l))
  | h_empty =>
    intro _ t
    rw [F.iso (Ten.Iso.piEmpty t)]
    simp [finsum_eq_sum_of_fintype]
  | h_option ih =>
    intro _ t
    rw [F.iso (Ten.Iso.piOption t),F.mul,ih]
    simp only [finsum_eq_sum_of_fintype, Fintype.sum_option]

theorem real_pi [Finite L] (t : L → Ten P K) (ht : ∀ l, (t l).NZ) :
    F.real (Ten.pi t) = ∑ᶠ l, F.real (t l) := by
  let := Fintype.ofFinite L
  apply WithBot.coe_eq_coe.mp
  simp only [finsum_eq_sum_of_fintype,WithBot.coe_sum,F.coe_real ((Ten.pi_nz t).mpr ht),
    F.pi, fun l => F.coe_real (ht l)]

theorem pow (t : Ten P K) (n : ℕ) : F (t^n) = n • F t :=
  (F.pi (fun _ : Fin n => t)).trans (by simp [finsum_eq_sum_of_fintype])

theorem real_pow (t : Ten P K) (n : ℕ) : F.real (t^n) = n * F.real t := by
  by_cases ht : t.NZ
  · exact (F.real_pi (fun _ : Fin n => t) (fun _ => ht)).trans
      (by simp [finsum_eq_sum_of_fintype])
  by_cases hn : n = 0
  · simp [hn, real, F.pow, ← WithBot.coe_zero]
  · rw [F.real_eq_zero ht,F.real_eq_zero (t := t^n) (by simp [ht,hn]),mul_zero]

end TF
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
