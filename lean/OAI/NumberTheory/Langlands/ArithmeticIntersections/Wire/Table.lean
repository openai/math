module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Wire.Switch
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Wire.Fare.Convex

/-!
# Two switches with linked control; convexity as destinations move
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open OAI.NumberTheory.Langlands.Tensor
open scoped Classical

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Wire

namespace Table

variable {X Y α : Type}

abbrev Cell (α : Type) := Bool × α × α

def split : Cell α ↪ (Bool × α) × (Bool × α) :=
  ⟨fun i => ((i.1,i.2.1),(i.1,i.2.2)), by
    rintro ⟨_,_,_⟩ ⟨_,_,_⟩; simp; tauto⟩

variable (α)

def table (h : X) (d e : Bool → X) : Tape X (Cell α) :=
  ((Tape.switch α h d).prod (Tape.switch α h e)).pull split

lemma table_eq (h : X) (d e : Bool → X) (x i j) :
    (table α h d e).fmt.eqAt x i j ↔
    (x=h → i.2=j.2) ∧
    (∀ b, x=d b → i.1=j.1 ∧ (i.1=b → i.2.1=j.2.1)) ∧
    (∀ b, x=e b → i.1=j.1 ∧ (i.1=b → i.2.2=j.2.2)) := by
  simp only [table,Tape.pull_fmt,Tape.prod_fmt,Format.pull_eqAt,Format.prod_eqAt,
    Tape.switch_eqAt, split, Function.Embedding.coeFn_mk]
  rw [Prod.ext_iff (x := i.2), imp_and]
  tauto

@[simp]
lemma table_score (h : X) (d e : Bool → X) (i) :
    (table α h d e).score i = 0 := zero_add 0

lemma map_table (h : X) (d e : Bool → X) (f : X → Y) :
    (table α h d e).map f = table α (f h) (f ∘ d) (f ∘ e) := by
  unfold table
  rw [← Tape.map_switch, ← Tape.map_switch, ← Tape.map_prod]
  exact Tape.ext (fun _ _ _ => Iff.rfl) (fun _ => rfl)

lemma same (h : X) (d : Bool → X) :
    table α h d d = Tape.switch (α × α) h d := by
  refine Tape.ext (fun x i j => ?_) (fun _ => by simp)
  rw [table_eq,Tape.switch_eqAt]
  constructor
  · rintro ⟨a,b,c⟩
    exact ⟨a,fun y e => ⟨(b y e).1, fun s => Prod.ext ((b y e).2 s) ((c y e).2 s)⟩⟩
  · rintro ⟨a,b⟩
    exact ⟨a,fun y e => ⟨(b y e).1, fun s => congrArg _ ((b y e).2 s)⟩,
      fun y e => ⟨(b y e).1, fun s => congrArg _ ((b y e).2 s)⟩⟩

def rev (b : Bool) : ℂ := dest (!b)
def mid (_ : Bool) : ℂ := Complex.I / 2

variable {K : Type} [Field K] [Finite α] [Nonempty α] (p : Fare K)

lemma interpolate (h : ℂ) :
    2 * p.cost (table α h dest mid) ≤
      p.cost (.switch (α × α) h dest) + p.cost (table α h dest rev) := by
  let T := table α (Sum.inl h) (Sum.inl ∘ dest) Sum.inr
  let f (d : Bool → ℂ) := Sum.elim id d
  have M d : T.map (f d) = table α h dest d := map_table ..

  have a : (0:ℝ) ≤ 1/2 := by norm_num
  have z i : f mid i = (1/2:ℝ) • f dest i + (1/2:ℝ) • f rev i := by
    rcases i with _|(_|_) <;> simp [f,mid,dest,rev] <;> ring
  have ht := p.cost_convex T _ _ _ a a (by norm_num) z
  rw [M,M,M,same] at ht
  linarith

lemma unhook (h : ℂ) :
    p.cost (.switch α h dest) + dist h (Complex.I / 2) * logN α ≤
      p.cost (table α h dest mid) := by
  rw [logN, ← p.cost_thread, ← p.cost_prod]
  refine p.cost_face _ _ (Equiv.prodAssoc ..) (fun _ => 0)
    (.const _) (fun _ => le_rfl) (fun i =>
      iff_of_true rfl ((Equiv.prodAssoc ..).surjective i)) ?_ (by simp [Tape.thread])
  rintro x ⟨⟨b,i⟩,j⟩ ⟨⟨c,k⟩,l⟩
  rw [table_eq,Tape.prod_fmt,Format.prod_eqAt,Tape.switch_eqAt,Tape.thread,Tape.line_eqAt]
  change ((x=h → (i,j)=(k,l)) ∧ _ ∧ _) → _
  rintro ⟨a,d,e⟩
  exact ⟨⟨fun he => congrArg Prod.fst (a he), d⟩,
    fun g => g.elim (fun he => show j = l from congrArg Prod.snd (a he))
      (fun he => (e b he).2 rfl)⟩

end Table
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Wire
