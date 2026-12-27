module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Add

/-! Score expression DSL (min-add, or dually max-add). -/
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

inductive Term (ι : Type*) where
  | atom (i : ι)
  | const (c : ℝ)
  | shift (e : Term ι) (c : ℝ)
  | scale (e : Term ι) (c : ℝ)
  | inf (e e' : Term ι)
  | add (e e' : Term ι)

namespace Term

variable {ι κ τ : Type*}

@[simp]
def bind : Term ι → (ι → Term κ) → Term κ
  | atom i, v => v i
  | const c, _ => const c
  | shift e c, v => shift (bind e v) c
  | scale e c, v => scale (bind e v) c
  | inf e f, v => inf (bind e v) (bind f v)
  | add e f, v => add (bind e v) (bind f v)

def rename (e : Term ι) (v : ι → κ) := e.bind (atom ∘ v)

@[simp]
def dual : Term ι → Term ι
  | atom i => atom i
  | const c => const (-c)
  | shift e c => shift e.dual (-c)
  | scale e c => scale e.dual c
  | inf e f => inf e.dual f.dual
  | add e f => add e.dual f.dual

@[simp] theorem dual_dual (e : Term ι) : e.dual.dual = e := by
  induction e <;> simp [*]


@[simp] theorem bind_atom (e : Term ι) : e.bind atom = e := by
  induction e <;> simp [*]

theorem bind_bind (e : Term ι) (v : ι → Term κ) (w : κ → Term τ) :
    (e.bind v).bind w = e.bind (fun i => (v i).bind w) := by
  induction e <;> simp [*]

open Classical in
def vars : Term ι → Finset ι
  | atom i => {i}
  | const _ => ∅
  | shift e _ => e.vars
  | scale e _ => e.vars
  | inf e f => e.vars ∪ f.vars
  | add e f => e.vars ∪ f.vars

variable (i : ι) (c : ℝ) (e f : Term ι)

@[simp] theorem vars_atom : (atom i).vars = {i} := rfl
@[simp] theorem vars_const : (const c : Term ι).vars = ∅ := rfl
@[simp] theorem vars_shift : (e.shift c).vars = e.vars := rfl
@[simp] theorem vars_scale : (e.scale c).vars = e.vars := rfl

@[simp] theorem mem_vars_inf : i ∈ (e.inf f).vars ↔ i ∈ e.vars ∨ i ∈ f.vars := by
  simp [vars]

@[simp] theorem mem_vars_add : i ∈ (e.add f).vars ↔ i ∈ e.vars ∨ i ∈ f.vars := by
  simp [vars]

theorem vars_inf [DecidableEq ι] : (e.inf f).vars = e.vars ∪ f.vars := by ext; simp

theorem vars_add [DecidableEq ι] : (e.add f).vars = e.vars ∪ f.vars := by ext; simp

@[simp] theorem vars_dual : e.dual.vars = e.vars := by
  classical
  induction e <;> simp [*, vars_inf, vars_add]


theorem vars_bind [DecidableEq κ] (v : ι → Term κ) :
    (e.bind v).vars = e.vars.biUnion (fun j => (v j).vars) := by
  classical
  induction e <;> simp [*, vars_inf, vars_add, Finset.union_biUnion]

theorem mem_vars_bind (v : ι → Term κ) (j) :
    j ∈ (e.bind v).vars ↔ ∃ i ∈ e.vars, j ∈ (v i).vars := by
  classical
  simp [vars_bind]

theorem mem_vars_rename (v : ι → κ) (j) :
    j ∈ (e.rename v).vars ↔ ∃ i ∈ e.vars, v i = j := by
  simp [rename, mem_vars_bind, eq_comm]

open Score

variable {L : Type*} [CompleteLattice L] [HasGap L]

@[simp]
def eval : Term ι → (ι → Score L) → Score L
  | atom i, v => v i
  | const c, _ => Score.const c
  | shift e c, v => (eval e v).shift c
  | scale e c, v => (eval e v).scale c
  | inf e f, v => eval e v ⊓ eval f v
  | add e f, v => eval e v + eval f v

/-- Variant in which the binary extremum operation denotes max instead of min. -/
@[simp]
def evalSup : Term ι → (ι → Score L) → Score L
  | atom i, v => v i
  | const c, _ => Score.const c
  | shift e c, v => (evalSup e v).shift c
  | scale e c, v => (evalSup e v).scale c
  | inf e f, v => evalSup e v ⊔ evalSup f v
  | add e f, v => evalSup e v + evalSup f v

variable (v : ι → Score L)

theorem op_eval : (e.eval v).op = e.dual.evalSup (fun i => (v i).op) := by
  induction e <;> simp [*]


theorem op_evalSup : (e.evalSup v).op = e.dual.eval (fun i => (v i).op) := by
  induction e <;> simp [*]

@[simp] theorem eval_bind (s : ι → Term κ) (w : κ → Score L) :
    (e.bind s).eval w = e.eval (fun i => (s i).eval w) := by
  induction e <;> simp [*]

@[simp] theorem eval_rename (s : ι → κ) (w : κ → Score L) :
    (e.rename s).eval w = e.eval (fun i => w (s i)) := by
  simp [rename]

theorem eval_monoOn {v w : ι → Score L} (h : ∀ i ∈ e.vars, v i ≤ w i) :
    e.eval v ≤ e.eval w := by
  induction e with
  | atom i => exact h i (by simp)
  | const => exact le_rfl
  | shift _ _ ih => exact shift_mono (ih h) le_rfl
  | scale _ _ ih => exact scale_mono _ (ih h)
  | inf _ _ ih ik =>
    exact inf_le_inf (ih fun i hi => h i (by simp [hi])) (ik fun i hi => h i (by simp [hi]))
  | add _ _ ih ik =>
    exact add_mono (ih fun i hi => h i (by simp [hi])) (ik fun i hi => h i (by simp [hi]))

@[gcongr] theorem eval_mono : Monotone (e.eval (L := L)) :=
  fun _ _ h => e.eval_monoOn fun i _ => h i

theorem eval_congr {v w : ι → Score L} (h : ∀ i ∈ e.vars, v i = w i) :
    e.eval v = e.eval w :=
  le_antisymm (e.eval_monoOn fun i hi => (h i hi).le) (e.eval_monoOn fun i hi => (h i hi).ge)

theorem bounded_eval_of {v : ι → Score L} (h : ∀ i ∈ e.vars, (v i).Bounded) :
    (e.eval v).Bounded := by
  induction e with
  | atom i => exact h i (by simp)
  | const => exact .const _
  | shift _ _ ih => exact (ih h).shift _
  | scale _ _ ih => exact (ih h).scale _
  | inf _ _ ih ik =>
    exact .inf (ih fun i hi => h i (by simp [hi])) (ik fun i hi => h i (by simp [hi]))
  | add _ _ ih ik =>
    exact .add (ih fun i hi => h i (by simp [hi])) (ik fun i hi => h i (by simp [hi]))

theorem bounded_eval {v : ι → Score L} (h : ∀ i, (v i).Bounded) :
    (e.eval v).Bounded := e.bounded_eval_of fun i _ => h i

@[simp] theorem evalSup_bind (s : ι → Term κ) (w : κ → Score L) :
    (e.bind s).evalSup w = e.evalSup (fun i => (s i).evalSup w) := by
  induction e <;> simp [*]

@[simp] theorem evalSup_rename (s : ι → κ) (w : κ → Score L) :
    (e.rename s).evalSup w = e.evalSup (fun i => w (s i)) := by
  simp [rename]

theorem evalSup_monoOn {v w : ι → Score L} (h : ∀ i ∈ e.vars, v i ≤ w i) :
    e.evalSup v ≤ e.evalSup w := by
  induction e with
  | atom i => exact h i (by simp)
  | const => exact le_rfl
  | shift _ _ ih => exact shift_mono (ih h) le_rfl
  | scale _ _ ih => exact scale_mono _ (ih h)
  | inf _ _ ih ik =>
    exact sup_le_sup (ih fun i hi => h i (by simp [hi])) (ik fun i hi => h i (by simp [hi]))
  | add _ _ ih ik =>
    exact add_mono (ih fun i hi => h i (by simp [hi])) (ik fun i hi => h i (by simp [hi]))

@[gcongr] theorem evalSup_mono : Monotone (e.evalSup (L := L)) :=
  fun _ _ h => e.evalSup_monoOn fun i _ => h i

theorem evalSup_congr {v w : ι → Score L} (h : ∀ i ∈ e.vars, v i = w i) :
    e.evalSup v = e.evalSup w :=
  le_antisymm (e.evalSup_monoOn fun i hi => (h i hi).le) (e.evalSup_monoOn fun i hi => (h i hi).ge)

theorem bounded_evalSup_of {v : ι → Score L} (h : ∀ i ∈ e.vars, (v i).Bounded) :
    (e.evalSup v).Bounded := by
  induction e with
  | atom i => exact h i (by simp)
  | const => exact .const _
  | shift _ _ ih => exact (ih h).shift _
  | scale _ _ ih => exact (ih h).scale _
  | inf _ _ ih ik =>
    exact .sup (ih fun i hi => h i (by simp [hi])) (ik fun i hi => h i (by simp [hi]))
  | add _ _ ih ik =>
    exact .add (ih fun i hi => h i (by simp [hi])) (ik fun i hi => h i (by simp [hi]))

theorem bounded_evalSup {v : ι → Score L} (h : ∀ i, (v i).Bounded) :
    (e.evalSup v).Bounded := e.bounded_evalSup_of fun i _ => h i


variable {K : Type*} [CompleteLattice K] [HasGap K]
variable (φ : L → K) (h : IsMap φ)

theorem map_eval_ge (hi : ∀ x y, φ (x ⊓ y) = φ x ⊓ φ y) :
    e.eval (fun i => (v i).map φ h) ≤ (e.eval v).map φ h := by
  induction e with
  | atom => exact le_rfl
  | const => simp
  | shift _ _ ih => simp only [eval,map_shift]; gcongr
  | scale _ _ ih => simp only [eval,map_scale]; gcongr
  | inf _ _ ih ik => simp only [eval,map_inf_of _ _ _ _ hi]; gcongr
  | add _ _ ih ik => exact (add_mono ih ik).trans (map_add_ge _ _ _ _ hi)

theorem map_eval_le (hs : ∀ x y, φ (x ⊔ y) = φ x ⊔ φ y) :
    (e.eval v).map φ h ≤ e.eval (fun i => (v i).map φ h) := by
  induction e with
  | atom => exact le_rfl
  | const => simp
  | shift _ _ ih => simp only [eval,map_shift]; gcongr
  | scale _ _ ih => simp only [eval,map_scale]; gcongr
  | inf _ _ ih ik =>
    exact le_inf ((map_mono φ h inf_le_left).trans ih) ((map_mono φ h inf_le_right).trans ik)
  | add _ _ ih ik => exact (map_add_le _ _ _ _ hs).trans (add_mono ih ik)


theorem map_evalSup_ge (hi : ∀ x y, φ (x ⊓ y) = φ x ⊓ φ y) :
    e.evalSup (fun i => (v i).map φ h) ≤ (e.evalSup v).map φ h := by
  induction e with
  | atom => exact le_rfl
  | const => simp
  | shift _ _ ih => simp only [evalSup,map_shift]; gcongr
  | scale _ _ ih => simp only [evalSup,map_scale]; gcongr
  | inf _ _ ih ik =>
    exact sup_le (ih.trans (map_mono φ h le_sup_left)) (ik.trans (map_mono φ h le_sup_right))
  | add _ _ ih ik => exact (add_mono ih ik).trans (map_add_ge _ _ _ _ hi)

theorem map_evalSup_le (hs : ∀ x y, φ (x ⊔ y) = φ x ⊔ φ y) :
    (e.evalSup v).map φ h ≤ e.evalSup (fun i => (v i).map φ h) := by
  induction e with
  | atom => exact le_rfl
  | const => simp
  | shift _ _ ih => simp only [evalSup,map_shift]; gcongr
  | scale _ _ ih => simp only [evalSup,map_scale]; gcongr
  | inf _ _ ih ik => simp only [evalSup,map_sup_of _ _ _ _ hs]; gcongr
  | add _ _ ih ik => exact (map_add_le _ _ _ _ hs).trans (add_mono ih ik)

theorem map_eval (hi : ∀ x y, φ (x ⊓ y) = φ x ⊓ φ y) (hs : ∀ x y, φ (x ⊔ y) = φ x ⊔ φ y) :
    (e.eval v).map φ h = e.eval (fun i => (v i).map φ h) :=
  le_antisymm (e.map_eval_le v φ h hs) (e.map_eval_ge v φ h hi)

theorem map_evalSup (hi : ∀ x y, φ (x ⊓ y) = φ x ⊓ φ y) (hs : ∀ x y, φ (x ⊔ y) = φ x ⊔ φ y) :
    (e.evalSup v).map φ h = e.evalSup (fun i => (v i).map φ h) :=
  le_antisymm (e.map_evalSup_le v φ h hs) (e.map_evalSup_ge v φ h hi)

end Term
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
