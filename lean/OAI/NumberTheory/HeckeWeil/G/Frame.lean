module
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.Tactic.Choose

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

/-- Frame of registers, with gate semantics on labels. -/
structure Frame where
  Reg : Type 1
  box : Reg → Reg → Reg
  unit : Reg
  Gate : Reg → Reg → Type 1
  Ω : Type 1
  [axes : Nonempty Ω]
  L : Reg → Ω → Type 1
  [ne (A ω) : Nonempty (L A ω)]
  [sub (ω) : Subsingleton (L unit ω)]
  pack : ∀ {A B ω}, L A ω × L B ω ≃ L (box A B) ω
  eval : ∀ {A B}, Gate A B → ∀ ω, L A ω ≃ L B ω
  faithful {A B} {g h : Gate A B} (eq : ∀ ω x, eval g ω x = eval h ω x) : g = h
  id : (A : Reg) → Gate A A
  inv : ∀ {A B}, Gate A B → Gate B A
  seq : ∀ {A B C}, Gate A B → Gate B C → Gate A C
  par : ∀ {A B C D}, Gate A B → Gate C D → Gate (box A C) (box B D)
  swap : (A B : Reg) → Gate (box A B) (box B A)
  assoc : (A B C : Reg) → Gate (box (box A B) C) (box A (box B C))
  unitor : (A : Reg) → Gate (box A unit) A
  eval_id (A ω x) : eval (id A) ω x = x
  eval_inv {A B} (g : Gate A B) (ω) : eval (inv g) ω = (eval g ω).symm
  eval_seq {A B C} (g : Gate A B) (h : Gate B C) (ω x) :
    eval (seq g h) ω x = eval h ω (eval g ω x)
  eval_par {A B C D} (g : Gate A B) (h : Gate C D) (ω a c) :
    eval (par g h) ω (pack (a, c)) = pack (eval g ω a, eval h ω c)
  eval_swap (A B ω a b) : eval (swap A B) ω (pack (a, b)) = pack (b, a)
  eval_assoc (A B C ω a b c) :
    eval (assoc A B C) ω (pack (pack (a, b), c)) = pack (a, pack (b, c))
  eval_unitor (A ω a u) : eval (unitor A) ω (pack (a, u)) = a

attribute [instance] Frame.axes Frame.ne Frame.sub

instance : CoeSort Frame (Type 1) := ⟨Frame.Reg⟩

scoped infixr:67 " ▣ " => Frame.box _
scoped infix:30 " ⟶ᵍ " => Frame.Gate _
scoped infixr:56 " ≫ᵍ " => Frame.seq _
scoped infixr:67 " ⊠ᵍ " => Frame.par _
scoped postfix:max "⁻¹ᵍ" => Frame.inv _

attribute [simp] Frame.eval_id Frame.eval_seq Frame.eval_par
  Frame.eval_swap Frame.eval_assoc Frame.eval_unitor

namespace Frame

variable {F : Frame} {A B C D E G : F}

theorem forall_pack {ω : F.Ω} (p : F.L (A ▣ B) ω → Prop) :
    (∀ x, p x) ↔ ∀ a b, p (F.pack (a, b)) := by
  refine ⟨fun h a b => h _, fun h x => ?_⟩
  obtain ⟨⟨a, b⟩, rfl⟩ := F.pack.surjective x
  exact h a b

@[simp] theorem id_seq (g : A ⟶ᵍ B) : F.id A ≫ᵍ g = g :=
  F.faithful (by simp)

@[simp] theorem seq_id (g : A ⟶ᵍ B) : g ≫ᵍ F.id B = g :=
  F.faithful (by simp)

theorem seq_seq (g : A ⟶ᵍ B) (h : B ⟶ᵍ C) (i : C ⟶ᵍ D) :
    (g ≫ᵍ h) ≫ᵍ i = g ≫ᵍ h ≫ᵍ i :=
  F.faithful (by simp)

@[simp] theorem seq_inv (g : A ⟶ᵍ B) : g ≫ᵍ g⁻¹ᵍ = F.id A :=
  F.faithful (by simp [eval_inv])

@[simp] theorem inv_seq_self (g : A ⟶ᵍ B) : g⁻¹ᵍ ≫ᵍ g = F.id B :=
  F.faithful (by simp [eval_inv])

theorem eq_inv_of_seq (g : A ⟶ᵍ B) (h : B ⟶ᵍ A) (e : g ≫ᵍ h = F.id A) :
    h = g⁻¹ᵍ := by
  rw [← seq_id g⁻¹ᵍ, ← e, ← seq_seq, inv_seq_self, id_seq]

@[simp] theorem inv_inv (g : A ⟶ᵍ B) : g⁻¹ᵍ⁻¹ᵍ = g :=
  (eq_inv_of_seq _ _ (inv_seq_self g)).symm

@[simp] theorem inv_id (A : F) : (F.id A)⁻¹ᵍ = F.id A :=
  (eq_inv_of_seq _ _ (id_seq _)).symm

@[simp] theorem inv_seq (g : A ⟶ᵍ B) (h : B ⟶ᵍ C) :
    (g ≫ᵍ h)⁻¹ᵍ = h⁻¹ᵍ ≫ᵍ g⁻¹ᵍ :=
  (eq_inv_of_seq _ _ (F.faithful (by simp [eval_inv]))).symm

@[simp] theorem par_id (A B : F) : F.id A ⊠ᵍ F.id B = F.id (A ▣ B) :=
  F.faithful (by simp [forall_pack])

theorem par_seq (g : A ⟶ᵍ B) (g' : B ⟶ᵍ C) (h : D ⟶ᵍ E) (h' : E ⟶ᵍ G) :
    (g ≫ᵍ g') ⊠ᵍ (h ≫ᵍ h') = g ⊠ᵍ h ≫ᵍ g' ⊠ᵍ h' :=
  F.faithful (by simp [forall_pack])

@[simp] theorem inv_par (g : A ⟶ᵍ B) (h : C ⟶ᵍ D) :
    (g ⊠ᵍ h)⁻¹ᵍ = g⁻¹ᵍ ⊠ᵍ h⁻¹ᵍ :=
  (eq_inv_of_seq _ _ (by rw [← par_seq, seq_inv, seq_inv, par_id])).symm

@[simp] theorem inv_swap (A B : F) : (F.swap A B)⁻¹ᵍ = F.swap B A :=
  (eq_inv_of_seq _ _ (F.faithful (by simp [forall_pack]))).symm

@[simp] theorem eval_after_inv (g : A ⟶ᵍ B) (ω b) :
    F.eval g ω (F.eval g⁻¹ᵍ ω b) = b := by simp [eval_inv]

@[simp] theorem eval_inv_after (g : A ⟶ᵍ B) (ω a) :
    F.eval g⁻¹ᵍ ω (F.eval g ω a) = a := by simp [eval_inv]

theorem eval_inv_of (g : A ⟶ᵍ B) {ω} {a b} (e : F.eval g ω a = b) :
    F.eval g⁻¹ᵍ ω b = a := by rw [← e, eval_inv_after]

@[simp] theorem eval_inv_assoc (A B C : F) (ω a b c) :
    F.eval (F.assoc A B C)⁻¹ᵍ ω (F.pack (a, F.pack (b, c))) =
      F.pack (F.pack (a, b), c) := eval_inv_of _ (F.eval_assoc ..)

/-- The unique unit label. -/
def dot (F : Frame) (ω : F.Ω) : F.L F.unit ω := Classical.choice inferInstance

theorem forall_dot {ω : F.Ω} (p : F.L F.unit ω → Prop) :
    (∀ x, p x) ↔ p (F.dot ω) :=
  ⟨fun h => h _, fun h x => Subsingleton.elim (F.dot ω) x ▸ h⟩

@[simp] theorem eval_inv_unitor (A : F) (ω a) :
    F.eval (F.unitor A)⁻¹ᵍ ω a = F.pack (a, F.dot ω) :=
  eval_inv_of _ (F.eval_unitor ..)

/-- Shuffle the middle two registers. -/
def shuffle (F : Frame) (A B C D : F) :
    (A ▣ B) ▣ C ▣ D ⟶ᵍ (A ▣ C) ▣ B ▣ D :=
  F.assoc A B _ ≫ᵍ
  F.id A ⊠ᵍ ((F.assoc B C D)⁻¹ᵍ ≫ᵍ F.swap B C ⊠ᵍ F.id D ≫ᵍ F.assoc C B D) ≫ᵍ
  (F.assoc A C _)⁻¹ᵍ

@[simp] theorem eval_shuffle (A B C D : F) (ω a b c d) :
    F.eval (F.shuffle A B C D) ω (F.pack (F.pack (a, b), F.pack (c, d))) =
      F.pack (F.pack (a, c), F.pack (b, d)) := by simp [shuffle]

@[simp] theorem inv_shuffle (A B C D : F) :
    (F.shuffle A B C D)⁻¹ᵍ = F.shuffle A C B D :=
  (eq_inv_of_seq _ _ (F.faithful (by simp [forall_pack]))).symm

end Frame

/-- A change of frame (strong symmetric monoidal functor).
Depending on context this may model e.g. a physical replication map,
or just a restriction to some registers or gates. -/
structure Recode (F G : Frame) where
  obj : F → G
  map : ∀ {A B}, (A ⟶ᵍ B) → (obj A ⟶ᵍ obj B)
  zip (A B) : obj A ▣ obj B ⟶ᵍ obj (A ▣ B)
  start : G.unit ⟶ᵍ obj F.unit
  map_id (A) : map (F.id A) = G.id (obj A)
  map_seq {A B C} (g : A ⟶ᵍ B) (h : B ⟶ᵍ C) : map (g ≫ᵍ h) = map g ≫ᵍ map h
  zip_par {A B C D} (g : A ⟶ᵍ B) (h : C ⟶ᵍ D) :
    zip A C ≫ᵍ map (g ⊠ᵍ h) = map g ⊠ᵍ map h ≫ᵍ zip B D
  zip_swap (A B) :
    zip A B ≫ᵍ map (F.swap A B) = G.swap _ _ ≫ᵍ zip B A
  zip_assoc (A B C) :
    zip A B ⊠ᵍ G.id _ ≫ᵍ zip _ C ≫ᵍ map (F.assoc A B C) =
      G.assoc _ _ _ ≫ᵍ G.id _ ⊠ᵍ zip B C ≫ᵍ zip A _
  zip_unitor (A) :
    G.id _ ⊠ᵍ start ≫ᵍ zip A _ ≫ᵍ map (F.unitor A) = G.unitor (obj A)

namespace Recode

variable {F G : Frame}
instance : CoeFun (Recode F G) (fun _ => F → G) := ⟨obj⟩

abbrev refl (F : Frame) : Recode F F where
  obj A := A
  map g := g
  zip A B := F.id _
  start := F.id _
  map_id _ := rfl
  map_seq _ _ := rfl
  zip_par _ _ := by simp
  zip_swap _ _ := by simp
  zip_assoc _ _ _ := by simp
  zip_unitor _ := by simp

end OAI.NumberTheory.HeckeWeil.G.Recode
