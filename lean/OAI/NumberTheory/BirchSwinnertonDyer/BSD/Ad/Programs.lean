module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Env


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open H.Row Mat

variable {A B C D : Slot} {m : Env}

/-- Probe consisting of a column layer and arbitrary noise matrix. -/
structure PProbe (m : Env) where
  col : Slot
  lay : m.Layer col
  out : Slot
  noise : Op col out

/-- Unrestricted raw program. Later `PP` predicates the presented ones. -/
def Program (m : Env) (A : Slot) := (p : PProbe m) → AddSubgroup (Op A p.out)

instance : CompleteLattice (Program m A) := by unfold Program; infer_instance

namespace Program

variable (x y : Program m A) (c : PProbe m) (u : Mat A c.out ℂ)

theorem le_iff : x ≤ y ↔ ∀ c, x c ≤ y c := Iff.rfl

@[ext] theorem ext (h : ∀ c u, u ∈ x c ↔ u ∈ y c) : x = y :=
  funext fun c => SetLike.ext (h c)

@[simp] theorem mem_inf : u ∈ (x ⊓ y) c ↔ u ∈ x c ∧ u ∈ y c := Iff.rfl

theorem mem_sup : u ∈ (x ⊔ y) c ↔ ∃ v ∈ x c, ∃ w ∈ y c, v + w = u :=
  AddSubgroup.mem_sup


def leftMul (a : Mat B A ℂ) : Mat A D ℂ →+ Mat B D ℂ :=
  ⟨⟨(a ◆ ·), mm_zero a D⟩, mm_add a⟩

def push (a : Mat B A ℂ) (x : Program m A) : Program m B :=
  fun c => (x c).map (leftMul a)

def pull (a : Mat B A ℂ) (z : Program m B) : Program m A :=
  fun c => (z c).comap (leftMul a)

variable (a b : Mat B A ℂ) (z w : Program m B)

theorem mem_push (v) : v ∈ push a x c ↔ ∃ t ∈ x c, a ◆ t = v := Iff.rfl
@[simp] theorem mem_pull : u ∈ pull a z c ↔ a ◆ u ∈ z c := Iff.rfl

variable {x y c u} in
theorem push_mem (hu : u ∈ x c) : a ◆ u ∈ push a x c := ⟨u, hu, rfl⟩

theorem push_le : push a x ≤ z ↔ x ≤ pull a z := by
  constructor
  · exact fun h c u hu => h c (push_mem a hu)
  · rintro h c u ⟨t, ht, rfl⟩
    exact h c ht

theorem gc : GaloisConnection (push (m:=m) a) (pull a) :=
  fun _ _ => push_le ..

theorem push_mono : Monotone (push (m:=m) a) := (gc a).monotone_l
theorem pull_mono : Monotone (pull (m:=m) a) := (gc a).monotone_u

@[simp] theorem push_sup : push a (x ⊔ y) = push a x ⊔ push a y := (gc a).l_sup
@[simp] theorem pull_inf : pull a (z ⊓ w) = pull a z ⊓ pull a w := (gc a).u_inf


@[simp] theorem pull_one : pull 1 x = x := by ext; simp

@[simp] theorem pull_pull (b : Mat C B ℂ) (z : Program m C) :
    pull a (pull b z) = pull (b ◆ a) z := by ext; simp

@[simp] theorem push_one : push 1 x = x :=
  eq_of_forall_ge_iff fun _ => by rw [push_le, pull_one]

@[simp] theorem push_push (b : Mat C B ℂ) :
    push b (push a x) = push (b ◆ a) x :=
  eq_of_forall_ge_iff fun _ => by rw [push_le, push_le, pull_pull, push_le]

@[simp] theorem push_bot : push (m:=m) a ⊥ = ⊥ := (gc a).l_bot

@[simp] theorem pull_neg : pull (-a) z = pull a z := by ext; simp

@[simp] theorem push_neg : push (-a) x = push a x :=
  eq_of_forall_ge_iff fun _ => by rw [push_le, pull_neg, push_le]

@[simp] theorem push_zero : push (0 : Mat B A ℂ) x = ⊥ := by
  rw [eq_bot_iff, push_le]
  intro c u hu
  rw [mem_pull, zero_mm]
  exact AddSubgroup.zero_mem _

theorem push_add : push (a + b) x ≤ push a x ⊔ push b x := by
  rw [push_le]
  intro c u hu
  rw [mem_pull, mem_sup, add_mm]
  exact ⟨_, push_mem a hu, _, push_mem b hu, rfl⟩

/-- Direct sum. -/
def sum (x : Program m A) (z : Program m B) : Program m (A + B) :=
  push (inl A B ℂ) x ⊔ push (inr A B ℂ) z


@[simp] theorem mem_sum (v) : v ∈ sum x z c ↔
    fst A B ℂ ◆ v ∈ x c ∧ snd A B ℂ ◆ v ∈ z c := by
  rw [sum, mem_sup]
  simp only [mem_push]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨w, hw, rfl⟩, rfl⟩
    simp [hu, hw]
  · exact fun h => ⟨_, ⟨_, h.1, rfl⟩, _, ⟨_, h.2, rfl⟩, by
      rw [← mm_assoc, ← mm_assoc, ← add_mm, sum_proj, one_mm]⟩

theorem sum_eq : sum x z =
    pull (fst A B ℂ) x ⊓ pull (snd A B ℂ) z := by ext; simp

@[simp] theorem fst_sum : push (fst A B ℂ) (sum x z) = x := by
  simp [sum]

@[simp] theorem snd_sum : push (snd A B ℂ) (sum x z) = z := by
  simp [sum]

@[simp] theorem inl_sum : pull (inl A B ℂ) (sum x z) = x := by ext; simp
@[simp] theorem inr_sum : pull (inr A B ℂ) (sum x z) = z := by ext; simp

theorem le_sum (w : Program m (A + B)) :
    w ≤ sum x z ↔ push (fst A B ℂ) w ≤ x ∧ push (snd A B ℂ) w ≤ z := by
  rw [sum_eq, le_inf_iff, push_le, push_le]

theorem sum_le (w : Program m (A + B)) :
    sum x z ≤ w ↔ x ≤ pull (inl A B ℂ) w ∧ z ≤ pull (inr A B ℂ) w := by
  rw [sum, sup_le_iff, push_le, push_le]


@[simp] theorem push_bidi (a : Mat C A ℂ) (b : Mat D B ℂ) :
    push (bidi a b) (sum x z) = sum (push a x) (push b z) := by
  simp [sum]

@[simp] theorem pull_bidi (a : Mat A C ℂ) (b : Mat B D ℂ) :
    pull (bidi a b) (sum x z) = sum (pull a x) (pull b z) := by
  simp [sum_eq]

@[simp] theorem push_cols (a : Mat C A ℂ) (b : Mat C B ℂ) :
    push (cols a b) (sum x z) = push a x ⊔ push b z := by simp [sum]

@[simp] theorem pull_rows (a : Mat A C ℂ) (b : Mat B C ℂ) :
    pull (rows a b) (sum x z) = pull a x ⊓ pull b z := by simp [sum_eq]

theorem sum_sup :
    sum (x ⊔ y) (z ⊔ w) = sum x z ⊔ sum y w := by
  simp only [sum, push_sup]; ac_rfl

theorem sum_inf :
    sum (x ⊓ y) (z ⊓ w) = sum x z ⊓ sum y w := by
  simp only [sum_eq, pull_inf]; ac_rfl

theorem push_pull_le : push a (pull a z) ≤ z := (gc a).l_u_le _
theorem le_pull_push : x ≤ pull a (push a x) := (gc a).le_u_l _

theorem push_pull {b : Mat A B ℂ} (h : a ◆ b = 1) :
    push a (pull a z) = z := by
  apply le_antisymm (push_pull_le _ _)
  intro c u hu
  have e : a ◆ b ◆ u = u := by rw [← mm_assoc, h, one_mm]
  exact (mem_push ..).mpr ⟨_, (mem_pull ..).mpr (by rwa [e]), e⟩


theorem pull_push {b : Mat A B ℂ} (h : b ◆ a = 1) :
    pull a (push a x) = x := by
  refine le_antisymm ?_ (le_pull_push _ _)
  have := push_mono b (push_pull_le a (push a x))
  simpa [h] using this

theorem cross_inl (x : Program m (A + C)) :
    push a (pull (inl A C ℂ) x) = pull (inl B C ℂ) (push (bidi a 1) x) := by
  ext c u
  rw [mem_push, mem_pull, mem_push]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨_, (mem_pull ..).mp ht, by simp⟩
  · rintro ⟨t, ht, e⟩
    have hs := congrArg (snd B C ℂ ◆ ·) e
    have hf := congrArg (fst B C ℂ ◆ ·) e
    simp at hs hf
    refine ⟨_, ?_, hf⟩
    rw [mem_pull, show inl A C ℂ ◆ fst A C ℂ ◆ t = t by apply ext_rows <;> simp [hs]]
    exact ht

theorem cross_fst (w : Program m (B + C)) :
    pull a (push (fst B C ℂ) w) = push (fst A C ℂ) (pull (bidi a 1) w) := by
  ext c u
  rw [mem_pull, mem_push, mem_push]
  constructor
  · rintro ⟨t, ht, e⟩
    refine ⟨rows u (snd B C ℂ ◆ t), ?_, by simp⟩
    rw [mem_pull, bidi_rows, one_mm, ← e, ← rows_mm, rows_fst_snd, one_mm]
    exact ht
  · rintro ⟨t, ht, rfl⟩
    exact ⟨_, (mem_pull ..).mp ht, by simp⟩



/-- `fx + y`. -/
def extend (x : Program m A) (f : Op B A) (y : Program m B) : Program m B :=
  push f x ⊔ y

/-- `x ∩ f⁻¹ y`. -/
def cut (x : Program m A) (f : Op B A) (y : Program m B) : Program m A :=
  x ⊓ pull f y

def shift (s : ℝ) (x : Program m A) := push (m.lift A s).mat x

end Program

/-- Semantics of a generator. -/
def Env.gen (m : Env) (G : m.Gen A) : Program m A := fun p =>
  { carrier := {v | ∃ f, m.Link G.lay p.lay f ∧ G.row ◆ f ◆ p.noise = v}
    zero_mem' := ⟨0, .zero, by simp⟩
    add_mem' := by
      rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
      exact ⟨_, hf.add hg, by simp⟩
    neg_mem' := by
      rintro _ ⟨f, hf, rfl⟩
      exact ⟨_, hf.neg, by simp⟩ }

instance : Zero (Program m A) := ⟨m.gen (m.base A)⟩

namespace Program

open scoped Classical

/-- Atom means representable by a generator (no restriction). -/
def Atom (x : Program m A) : Prop := ∃ G, x = m.gen G

def PP (a : Gauge) (x : Program m A) : Prop :=
  ∃ (E : Slot) (G : m.Gen (A + E)), m.Fits a (A + E) ∧ x = pull (inl A E ℂ) (m.gen G)

/-- Log volume at gauge a. Used only on PP; independent of presentation. -/
def v (a : Gauge) (x : Program m A) : m.Z :=
  if h : x.PP a then
    let G := h.choose_spec.choose
    m.value a G - m.value a (G.push surj_snd)
  else 0

/-- Directed gap, same gauge. -/
def fee (a : Gauge) (x y : Program m A) := (x ⊔ y).v a - y.v a

/-- Tensor product: on presented programs simply restrict the product of the
presenting generators. Defined as a supremum for convenience. -/
def ten (x : Program m A) (y : Program m B) : Program m (A * B) :=
  sSup {z | ∃ (C D : Slot) (i : Op C A) (j : Op D B) (G : m.Gen C) (H : m.Gen D),
    i.Inj ∧ j.Inj ∧ x = pull i (m.gen G) ∧ y = pull j (m.gen H) ∧
    z = pull (i ⍟ j) (m.gen (G.ten H))}

/-- Small presentation: subquotient of portal. -/
def Small (a : Gauge) (x : Program m A) : Prop :=
  ∃ (C D : Slot) (i : Op C A) (q : Op C D) (G : m.Gen D),
    i.Inj ∧ q.Surj ∧ m.Fits a D ∧ m.Portal G ∧ x = pull i (push q (m.gen G))

/-- In closure of small for gap distance. -/
def Thin (a : Gauge) (x : Program m A) : Prop :=
  x.PP a ∧ ∀ ε : ℝ, 0 < ε → ∃ y : Program m A, y.Small a ∧
    x.fee a y + y.fee a x ≤ m.cash ε

/-- Thin after appending a spectator portal. -/
def Tagged (a : Gauge) (x : Program m A) : Prop :=
  x.PP a ∧ ∃ (C : Slot) (_ : Live C) (G : m.Gen C), m.Portal G ∧
    (x.ten (m.gen G)).Thin (a * C.own)

/-- Restriction of a tagged atom. This is where the cloud tensor
calculus is exact; contains all small, also GHZ templates. -/
def Nice (a : Gauge) (x : Program m A) : Prop :=
  ∃ (E : Slot) (G : m.Gen (A + E)), (m.gen G).Tagged a ∧
    x = pull (inl A E ℂ) (m.gen G)

end Program
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
