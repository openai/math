module
public import OAI.NumberTheory.BSD.Cat.Compose
public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage

/-!
# Homogeneous operators

Heterogeneous, with varying degree. Run at any source/target grades;
outside the degree constraint one gets zero. Thus operator identities can be
rewritten even in contexts calling `run`, without dependent arguments.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD

open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj

variable {C : Stage} {I : Type*} [AddCommGroup I]

/-- A homogeneous operator between graded objects. -/
@[ext] structure GOp (X Y : I → C.Obj) where
  deg : I
  run (i j : I) : X i ⟶ₒ Y j
  off {i j} : i + deg ≠ j → run i j = 0

namespace GOp

variable {W X Y Z : I → C.Obj} {i j k : I}

theorem ext_on {f g : GOp X Y} (hd : f.deg = g.deg)
    (hr : ∀ i j, i + f.deg = j → f.run i j = g.run i j) : f = g := by
  refine GOp.ext hd ?_
  funext i j
  by_cases h : i + f.deg = j
  · exact hr i j h
  · rw [f.off h, g.off (hd ▸ h)]

open Classical in
/-- Constructor using data only for valid indices. -/
def create (d : I) (r : ∀ i j, i + d = j → (X i ⟶ₒ Y j)) : GOp X Y where
  deg := d
  run i j := if h : i + d = j then r i j h else 0
  off h := dite_eq_right h

@[simp] theorem deg_create (d : I) (r : ∀ i j, i + d = j → (X i ⟶ₒ Y j)) :
    (create d r).deg = d := rfl

theorem run_create (d : I) (r : ∀ i j, i + d = j → (X i ⟶ₒ Y j)) (h : i+d=j) :
    (create d r).run i j = r i j h := by simp only [create, dite_eq_left h]

/-- Degree zero operator. -/
def lift (r : ∀ i, X i ⟶ₒ Y i) : GOp X Y := create 0 fun i j h =>
  (show i = j by simpa using h) ▸ r i

@[simp] theorem deg_lift (r : ∀ i, X i ⟶ₒ Y i) : (lift r).deg = 0 := rfl

@[simp] theorem run_lift (r : ∀ i, X i ⟶ₒ Y i) (i) : (lift r).run i i = r i := by
  rw [lift, run_create _ _ (add_zero i)]

theorem lift_eq (f : GOp X Y) (hf : f.deg = 0) :
    lift (fun i => f.run i i) = f := by
  refine ext_on hf.symm ?_
  intro i j e
  rw [deg_lift, add_zero] at e
  subst j
  exact run_lift ..

instance : One (GOp X X) := ⟨lift fun _ => Obj.id _⟩

@[simp] theorem deg_one : (1 : GOp X X).deg = 0 := rfl
@[simp] theorem run_one (i) : (1 : GOp X X).run i i = (X i).id := run_lift ..

/-- Composition. -/
def comp (g : GOp Y Z) (f : GOp X Y) : GOp X Z where
  deg := f.deg + g.deg
  run i k := g.run (i + f.deg) k ∘ₒ f.run i (i + f.deg)
  off h := by
    rw [g.off]
    · rfl
    · rwa [add_assoc]

scoped infixr:70 " ∘g " => BSD.GOp.comp

@[simp] theorem deg_comp (g : GOp Y Z) (f : GOp X Y) :
    (g ∘g f).deg = f.deg + g.deg := rfl

theorem run_comp_right (g : GOp Y Z) (f : GOp X Y) (h : i + f.deg = j) (k) :
    (g ∘g f).run i k = g.run j k ∘ₒ f.run i j := by subst j; rfl

theorem run_comp_left (g : GOp Y Z) (f : GOp X Y) (i) (h : j + g.deg = k) :
    (g ∘g f).run i k = g.run j k ∘ₒ f.run i j := by
  by_cases e : i + f.deg = j
  · exact run_comp_right g f e k
  rw [off, f.off e]
  · ext; simp
  · rw [deg_comp, ← h, ← add_assoc]
    exact fun h => e (add_right_cancel h)

theorem assoc (h : GOp Y Z) (g : GOp X Y) (f : GOp W X) :
    (h ∘g g) ∘g f = h ∘g g ∘g f := by
  refine ext_on (by simp [add_assoc]) ?_
  intro i j e
  rw [run_comp_right _ f rfl, run_comp_right _ g rfl,
    run_comp_right _ _ (show i + (g ∘g f).deg = i + f.deg + g.deg from (add_assoc ..).symm),
    run_comp_right _ f rfl, Hom.assoc]

@[simp] theorem run_comp_lift (g : GOp Y Z) (f : ∀ i, X i ⟶ₒ Y i) (i j) :
    (g ∘g lift f).run i j = g.run i j ∘ₒ f i := by
  rw [run_comp_right _ _ (show i + (lift f).deg = i from add_zero i), run_lift]

@[simp] theorem run_lift_comp (g : ∀ i, Y i ⟶ₒ Z i) (f : GOp X Y) (i j) :
    (lift g ∘g f).run i j = g j ∘ₒ f.run i j := by
  rw [run_comp_left _ _ _ (show j + (lift g).deg = j from add_zero j), run_lift]

@[simp] theorem comp_one (f : GOp X Y) : f ∘g 1 = f := by
  change f ∘g lift _ = f
  ext <;> simp

@[simp] theorem one_comp (f : GOp X Y) : 1 ∘g f = f := by
  change lift _ ∘g f = f
  ext <;> simp

instance : Mul (GOp X X) := ⟨comp⟩

instance : Monoid (GOp X X) where
  mul_assoc := assoc
  mul_one := comp_one
  one_mul := one_comp

theorem mul_eq_comp (g f : GOp X X) : g * f = g ∘g f := rfl

@[simp] theorem deg_mul (g f : GOp X X) : (g*f).deg = f.deg + g.deg := rfl

theorem run_mul_right (g f : GOp X X) (h : i + f.deg = j) (k) :
    (g*f).run i k = g.run j k ∘ₒ f.run i j := run_comp_right g f h k

theorem run_mul_left (g f : GOp X X) (i) (h : j + g.deg = k) :
    (g*f).run i k = g.run j k ∘ₒ f.run i j := run_comp_left g f i h

@[simp] theorem deg_pow (f : GOp X X) (n : ℕ) : (f^n).deg = n • f.deg := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', deg_mul, ih, succ_nsmul]

/-- Kernel at every source grade. -/
def ker (f : GOp X Y) (i : I) : (X i).Cut := (f.run i (i + f.deg)).ker

/-- Range at every target grade. -/
def range (f : GOp X Y) (j : I) : (Y j).Cut := (f.run (j - f.deg) j).range

theorem ker_eq (f : GOp X Y) (h : i + f.deg = j) : f.ker i = (f.run i j).ker := by
  subst j; rfl

theorem range_eq (f : GOp X Y) (h : i + f.deg = j) : f.range j = (f.run i j).range := by
  rw [range, ← h, add_sub_cancel_right]

theorem range_comp (g : GOp Y Z) (f : GOp X Y) (h : j + g.deg = k) :
    (g ∘g f).range k = (g.run j k).map (f.range j) := by
  rw [range_eq _ (show j - f.deg + (g ∘g f).deg = k by
    rw [deg_comp, ← add_assoc, sub_add_cancel, h]), run_comp_left _ _ _ h]
  exact Hom.comp_map _ _ _

theorem ker_comp (g : GOp Y Z) (f : GOp X Y) (h : i + f.deg = j) :
    (g ∘g f).ker i = (f.run i j).comap (g.ker j) := by
  rw [ker_eq _ (show i + (g ∘g f).deg = j + g.deg by
    rw [deg_comp, ← add_assoc, h]), run_comp_right _ _ h]
  exact Hom.comp_comap _ _ _

theorem range_comp_le (g : GOp Y Z) (f : GOp X Y) (k) :
    (g ∘g f).range k ≤ g.range k := by
  rw [range_comp _ _ (sub_add_cancel k g.deg)]
  exact Hom.map_mono _ le_top

theorem ker_le_comp (g : GOp Y Z) (f : GOp X Y) (i) :
    f.ker i ≤ (g ∘g f).ker i := by
  rw [ker_comp _ _ rfl]
  exact Hom.comap_mono _ bot_le

theorem run_range_le (f : GOp X Y) (i j) : (f.run i j).range ≤ f.range j := by
  by_cases h : i + f.deg = j
  · rw [range_eq _ h]
  rw [f.off h]
  refine Hom.map_le.mpr fun x _ => ?_
  simp

theorem ker_le_run (f : GOp X Y) (i j) : f.ker i ≤ (f.run i j).ker := by
  by_cases h : i + f.deg = j
  · rw [ker_eq _ h]
  rw [f.off h]
  intro x _
  rfl

def Mono (f : GOp X Y) : Prop := ∀ ⦃i j⦄, i + f.deg = j → Function.Injective (f.run i j)
def Epi (f : GOp X Y) : Prop := ∀ ⦃i j⦄, i + f.deg = j → Function.Surjective (f.run i j)

theorem Mono.comp {g : GOp Y Z} {f : GOp X Y} (hg : g.Mono) (hf : f.Mono) : (g ∘g f).Mono := by
  intro i k e
  rw [deg_comp, ← add_assoc] at e
  rw [run_comp_right _ _ rfl]
  exact (hg e).comp (hf rfl)

theorem Epi.comp {g : GOp Y Z} {f : GOp X Y} (hg : g.Epi) (hf : f.Epi) : (g ∘g f).Epi := by
  intro i k e
  rw [deg_comp, ← add_assoc] at e
  rw [run_comp_right _ _ rfl]
  exact (hg e).comp (hf rfl)

theorem mono_iff {f : GOp X Y} : f.Mono ↔ ∀ i, f.ker i = ⊥ := by
  constructor
  · exact fun h i => Hom.ker_eq_bot.mpr (h rfl)
  · intro h i j e
    exact Hom.ker_eq_bot.mp ((f.ker_eq e).symm.trans (h i))

theorem epi_iff {f : GOp X Y} : f.Epi ↔ ∀ j, f.range j = ⊤ := by
  constructor
  · exact fun h j => Hom.range_eq_top.mpr (h (sub_add_cancel j _))
  · intro h i j e
    exact Hom.range_eq_top.mp ((f.range_eq e).symm.trans (h j))

theorem Mono.cancel {g : GOp Y Z} (hg : g.Mono) {f f' : GOp X Y}
    (h : g ∘g f = g ∘g f') : f = f' := by
  refine GOp.ext (add_right_cancel (congrArg deg h)) ?_
  funext i j
  ext x
  apply hg (show j + g.deg = _ from rfl)
  rw [← Hom.comp_apply, ← Hom.comp_apply, ← run_comp_left g f i rfl,
    ← run_comp_left g f' i rfl, h]

theorem Epi.cancel {f : GOp X Y} (hf : f.Epi) {g g' : GOp Y Z}
    (h : g ∘g f = g' ∘g f) : g = g' := by
  refine GOp.ext (add_left_cancel (congrArg deg h)) ?_
  funext j k
  ext y
  obtain ⟨x, rfl⟩ := hf (sub_add_cancel j _) y
  rw [← Hom.comp_apply, ← Hom.comp_apply, ← run_comp_right g f (sub_add_cancel ..),
    ← run_comp_right g' f (sub_add_cancel ..), h]

def Iso (f : GOp X Y) : Prop := f.Mono ∧ f.Epi

theorem Iso.bijective {f : GOp X Y} (hf : f.Iso) (h : i + f.deg = j) :
    Function.Bijective (f.run i j) := ⟨hf.1 h, hf.2 h⟩

theorem iso_one : (1 : GOp X X).Iso := by
  constructor
  · intro i j e; rw [deg_one, add_zero] at e; subst j
    rw [run_one]; exact Function.injective_id
  · intro i j e; rw [deg_one, add_zero] at e; subst j
    rw [run_one]; exact Function.surjective_id

theorem Iso.comp {g : GOp Y Z} {f : GOp X Y} (hg : g.Iso) (hf : f.Iso) : (g ∘g f).Iso :=
  ⟨hg.1.comp hf.1, hg.2.comp hf.2⟩

def Iso.atGrade {f : GOp X Y} (hf : f.Iso) (h : i + f.deg = j) : X i ≅ₒ Y j :=
  ⟨_, hf.bijective h⟩

def Iso.inv {f : GOp X Y} (hf : f.Iso) : GOp Y X :=
  create (-f.deg) fun j i h => (hf.atGrade (show i + f.deg = j by rw [← h, neg_add_cancel_right])).symm.hom

@[simp] theorem Iso.deg_inv {f : GOp X Y} (hf : f.Iso) : hf.inv.deg = -f.deg := rfl

theorem Iso.run_inv {f : GOp X Y} (hf : f.Iso) (h : i + f.deg = j) :
    hf.inv.run j i = (hf.atGrade h).symm.hom :=
  run_create _ _ (by rw [← h, add_neg_cancel_right])

@[simp] theorem Iso.inv_comp {f : GOp X Y} (hf : f.Iso) : hf.inv ∘g f = 1 := by
  refine ext_on (by simp) ?_
  intro i j h; simp only [deg_comp, deg_inv, add_neg_cancel, add_zero] at h; subst j
  rw [run_comp_right _ _ rfl, hf.run_inv rfl, run_one]
  exact Hom.ext fun x => (hf.atGrade rfl).symm_apply_apply x

@[simp] theorem Iso.comp_inv {f : GOp X Y} (hf : f.Iso) : f ∘g hf.inv = 1 := by
  apply hf.2.cancel
  rw [assoc, inv_comp, comp_one, one_comp]

theorem mono_of_comp {g : GOp Y Z} {f : GOp X Y} (h : (g ∘g f).Mono) : f.Mono :=
  mono_iff.mpr fun i => le_bot_iff.mp ((ker_le_comp g f i).trans_eq (mono_iff.mp h i))

theorem epi_of_comp {g : GOp Y Z} {f : GOp X Y} (h : (g ∘g f).Epi) : g.Epi :=
  epi_iff.mpr fun k => top_le_iff.mp ((epi_iff.mp h k).symm.trans_le (range_comp_le g f k))

theorem iso_of_inverse (f : GOp X Y) (g : GOp Y X) (h : g ∘g f = 1) (h' : f ∘g g = 1) :
    f.Iso := ⟨mono_of_comp (h.symm ▸ iso_one.1), epi_of_comp (h'.symm ▸ iso_one.2)⟩

theorem Iso.inv_iso {f : GOp X Y} (hf : f.Iso) : hf.inv.Iso :=
  iso_of_inverse _ _ hf.comp_inv hf.inv_comp

theorem isUnit_iff (f : GOp X X) : IsUnit f ↔ f.Iso := by
  constructor
  · rintro ⟨u, rfl⟩
    exact iso_of_inverse _ _ u.inv_val u.val_inv
  · exact fun h => ⟨⟨f, h.inv, h.comp_inv, h.inv_comp⟩, rfl⟩

theorem range_sq {a : GOp W X} {b : GOp W Y} {c : GOp X Z} {d : GOp Y Z}
    (e : c ∘g a = d ∘g b) (i j) :
    (c.run i j).map (a.range i) ≤ d.range j := by
  by_cases h : i + c.deg = j
  · rw [← range_comp _ _ h, e]; exact range_comp_le ..
  · rw [c.off h]
    exact Hom.map_le.mpr fun _ _ => Cut.zero_mem _

theorem ker_sq {a : GOp W X} {b : GOp W Y} {c : GOp X Z} {d : GOp Y Z}
    (e : c ∘g a = d ∘g b) (i j) :
    (a.run i j).map (b.ker i) ≤ c.ker j := by
  by_cases h : i + a.deg = j
  · rw [Hom.gc, ← ker_comp _ _ h, e]; exact ker_le_comp ..
  · rw [a.off h]
    exact Hom.map_le.mpr fun _ _ => Cut.zero_mem _

/-! ## Koszul tests -/

/-- Jointly epic at target index `i`. -/
def Cover (a : GOp X Z) (b : GOp Y Z) (i : I) : Prop :=
  a.range i ⊔ b.range i = ⊤

/-- Jointly monic at all indices. -/
def Joint (a : GOp W X) (b : GOp W Y) : Prop :=
  ∀ i, a.ker i ⊓ b.ker i = ⊥

/-- Left exact Koszul sequence of two homogeneous endomorphisms.
Formulated as joint injectivity plus solvability of a square completion problem. -/
structure Lex (a b : GOp X X) : Prop where
  commute : Commute a b
  joint : Joint a b
  lift {i j k l} (ha : i + a.deg = j) (hb : i + b.deg = k)
      (hl : j + b.deg = l)
      {x : X j} {y : X k}
      (e : b.run j l x = a.run k l y) :
    ∃ z, a.run i j z = x ∧ b.run i k z = y

theorem Cover.symm {a : GOp X Z} {b : GOp Y Z} (h : a.Cover b i) : b.Cover a i :=
  (sup_comm ..).trans h

theorem Joint.symm {a : GOp W X} {b : GOp W Y} (h : a.Joint b) : b.Joint a :=
  fun i => (inf_comm ..).trans (h i)

theorem Lex.symm {a b : GOp X X} (h : a.Lex b) : b.Lex a where
  commute := h.commute.symm
  joint := h.joint.symm
  lift hb ha hl _ _ e := by
    obtain ⟨z, ha', hb'⟩ := h.lift ha hb
      (by rw [← hl, ← ha, ← hb, add_right_comm]) e.symm
    exact ⟨z, hb', ha'⟩

/-- The map out of `n+1` copies via the `n+1` monomials
`a^(n-r) b^r`, normally used when both degrees are equal to some
`d` and `j = i + n • d`. -/

def monomials (a b : GOp X X) (n : ℕ) (i j : I) :
    C.pi (fun _ : Fin (n+1) => X i) ⟶ₒ X j :=
  ∑ r : Fin (n+1), (a^(n-r.val) * b^r.val).run i j ∘ₒ eval _ r

theorem monomials_apply (a b : GOp X X) (n : ℕ) (i j : I)
    (x : C.pi (fun _ : Fin (n+1) => X i)) :
    a.monomials b n i j x =
      ∑ r : Fin (n+1), (a^(n-r.val) * b^r.val).run i j (x r) := by
  rw [monomials, Hom.sum_apply]
  rfl

end GOp
end OAI.NumberTheory.BSD
