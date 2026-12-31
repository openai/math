module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Path
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Op.MatrixOp

/-!
# Paths on fabric slots
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX
open Studio DC

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable {a b c d e : D}


namespace Path

variable {X Y Z : Node R D}

/-- Test on exact price. -/
theorem le_test (p q : Path X Y) (h : p.fee ≤ q.fee)
    (k : ∀ a, p.map (add_le_add_right h a) = q.map le_rfl) : p ≤ q := by
  refine ⟨h, ?_⟩
  intro a b _ hq
  rw [← q.post le_rfl hq, ← k, post]

theorem ext_test {p q : Path X Y} (h : p.fee = q.fee)
    (k : ∀ a, p.map (add_le_add_right h.le a) = q.map le_rfl) : p = q :=
  eq_of_same_fee (le_test p q h.le k) h

/-- Test on exact price. Prefer this version for expressions containing fees. -/
theorem ext_at {p q : Path X Y} (h : p.fee = q.fee)
    (k : ∀ a b (e : a+q.fee=b), p.map ((add_le_add_right h.le a).trans e.le) = q.map e.le) :
    p = q :=
  ext_test h (fun a => k a _ rfl)

/-- Exact-price input for a path. -/
structure Plan (X Y : Node R D) (r : D) where
  map {a b : D} (e : a+r=b) : X.obj a →ₗ[R] Y.obj b
  nat {a b a' b' : D} (e : a+r=b) (e' : a'+r=b') (h : a ≤ a') (k : b ≤ b') :
    (map e').comp (X.up h) = (Y.up k).comp (map e)

variable {r : D}

/-- Commutation at the exact shifts suffices for a path. -/
def Plan.path (P : Plan X Y r) : Path X Y where
  fee := r
  map k := (Y.up k).comp (P.map rfl)
  pre h k := by
    rw [LinearMap.comp_assoc, P.nat rfl rfl h (add_le_add_left h _),
      ← LinearMap.comp_assoc, Y.trans]
  post h k := by rw [← LinearMap.comp_assoc, Y.trans]

@[simp] theorem Plan.fee (P : Plan X Y r) : P.path.fee = r := rfl

theorem Plan.map_exact (P : Plan X Y r) (e : a+r=b) :
    P.path.map e.le = P.map e := by
  subst b
  change (Y.up le_rfl).comp _ = _
  rw [Y.refl, LinearMap.id_comp]

def flat (f : ∀ a, X.obj a →ₗ[R] Y.obj a)
    (h : ∀ a b (le : a ≤ b), (f b).comp (X.up le) = (Y.up le).comp (f a)) :
    Path X Y where
  fee := 0
  map k := (Y.up ((add_zero _).symm.le.trans k)).comp (f _)
  pre _ _ := by rw [LinearMap.comp_assoc, h, ← LinearMap.comp_assoc, Y.trans]
  post _ _ := by rw [← LinearMap.comp_assoc, Y.trans]

theorem flat_map_exact (f : ∀ a, X.obj a →ₗ[R] Y.obj a) (h) (a) :
    (flat f h).map (add_zero a).le = f a := by
  change (Y.up le_rfl).comp _ = _
  rw [Y.refl, LinearMap.id_comp]

end Path

/-- Viewing all twists of a slot together. -/
abbrev stage (F : Fabric R D) (K : Set D) (i : ℤ) : Node R D where
  obj d := (F.slot K d).H i
  up h := (F.up K h).H i
  refl d := by
    rw [show F.up K (le_refl d) = (F.slot K d).id from Hom.ext_apply (F.up_self _ _),
      id_H]
  trans h k := by
    rw [← Hom.comp_H, show (F.up K k).comp (F.up K h) = _ from Hom.ext_apply (F.up_up K h k)]

namespace Path

variable {F G H : Fabric R D} {K L M : Set D} {r s t : D}

def op (f : F.Op G K r) (i : ℤ) : Path (stage F K i) (stage G K i) where
  fee := r
  map h := (f.map h).H i
  pre h k := by
    change ((f.map k).H i).comp ((F.up K h).H i) = _
    rw [← Hom.comp_H, f.pre]
  post h k := by
    change ((G.up K k).H i).comp ((f.map h).H i) = _
    rw [← Hom.comp_H, f.post]

@[simp] theorem op_fee (f : F.Op G K r) (i : ℤ) : (op f i).fee = r := rfl

theorem op_map (f : F.Op G K r) (i : ℤ) (h : a+r ≤ b) :
    (op f i).map h = (f.map h).H i := rfl

theorem op_id (F : Fabric R D) (K) (i) : op (Fabric.Op.id F K) i = unit _ := rfl

theorem op_pay (f : F.Op G K r) (i : ℤ) (p : r ≤ s) :
    op (f.pay p) i = (op f i).pay p := rfl

theorem op_comp (g : G.Op H K s) (f : F.Op G K r) (i : ℤ) :
    op (g.comp f) i = op f i ≫ₛ op g i := by
  refine ext rfl fun _ _ _ _ => ?_
  erw [op_map, seq_map, op_map, op_map, Fabric.Op.comp_map', Hom.comp_H]
  rfl

private theorem congr_H  {X Y : DC R} {f g : X ⟶d Y} {i : ℤ}
    (h : f = g) : f.H i = g.H i := by rw [h]

def cut (F : Fabric R D) (h : K ⊆ L) (i : ℤ) : Path (stage F K i) (stage F L i) :=
  flat (fun _ => (F.res h _).H i) (by
    intro a b le
    change ((F.res h b).H i).comp ((F.up K le).H i) =
      ((F.up L le).H i).comp ((F.res h a).H i)
    rw [← Hom.comp_H, ← Hom.comp_H]
    apply congr_H; exact Hom.ext_apply (F.res_up h le))

@[simp] theorem cut_fee (F : Fabric R D) (h : K ⊆ L) (i) : (cut F h i).fee = 0 := rfl

theorem cut_map (F : Fabric R D) (h : K ⊆ L) (i) (a : D) :
    (cut F h i).map (add_zero a).le = (F.res h a).H i :=
  flat_map_exact ..

theorem cut_self (F : Fabric R D) (K : Set D) (i) : cut F (Set.Subset.refl K) i = unit _ := by
  refine ext_at rfl ?_
  intro a b e
  have eq : a = b := (add_zero _).symm.trans e
  cases eq
  rw [cut_map]
  rfl


variable {X Y Z : Node R D} {p : Path X Y} {q : Path Y Z}

structure Runs (p : Path X Y) (a b : D) (f : X.obj a →ₗ[R] Y.obj b) : Prop where
  le : a+p.fee ≤ b
  eqn : p.map le = f

theorem runs (p : Path X Y) (le : a+p.fee ≤ b) :
    Runs p a b (p.map le) :=
  ⟨le, rfl⟩

theorem Runs.seq {f g} (h : Runs p a b f) (k : Runs q b c g) :
    Runs (p ≫ₛ q) a c (g.comp f) where
  le := (add_assoc ..).symm.le.trans ((add_le_add_left h.le _).trans k.le)
  eqn := (map_comp p q h.le k.le).symm.trans (congrArg₂ LinearMap.comp k.eqn h.eqn)

theorem Runs.congr {f g} (h : Runs p a b f) (e : f = g) : Runs p a b g := e ▸ h

theorem Runs.matchAt {p' : Path X Y} {f g} (h : Runs p a b f) (k : Runs p' a b g)
    (e : f = g) :
    p.map h.le = p'.map k.le :=
  h.eqn.trans (e.trans k.eqn.symm)

theorem op_runs (f : F.Op G K r) (i) (le : a+r ≤ b) :
    Runs (op f i) a b ((f.map le).H i) :=
  (op f i).runs le

theorem cut_runs (F : Fabric R D) (h : K ⊆ L) (i) (a : D) :
    Runs (cut F h i) a a ((F.res h a).H i) :=
  ⟨(add_zero _).le, cut_map ..⟩

private theorem pair_H {X Y Z : DC R} {f : X ⟶d Y} {g : Y ⟶d Z} {t : X ⟶d Z}
    {i : ℤ} (e : g.comp f = t) :
    (g.H i).comp (f.H i) = t.H i :=
  (Hom.comp_H g f i).symm.trans (congr_H e)


def Tie (p q : Path X Y) (a b : D) : Prop := ∃ f, Runs p a b f ∧ Runs q a b f

theorem Runs.tie {q : Path X Y} {f g} (h : Runs p a b f) (k : Runs q a b g) (e : f = g) :
    Tie p q a b := ⟨g, h.congr e, k⟩

theorem le_of_tie {q : Path X Y} {r : D} (price : q.fee = r)
    (h : p.fee ≤ r) (k : ∀ a b, a+r=b → Tie p q a b) : p ≤ q := by
  subst r
  refine le_test _ _ h fun a => ?_
  obtain ⟨f, hf, hg⟩ := k a _ rfl
  exact hf.eqn.trans hg.eqn.symm

theorem eq_of_tie {q : Path X Y} (r : D) (hp : p.fee = r) (hq : q.fee = r)
    (k : ∀ a b, a+r=b → Tie p q a b) : p = q :=
  eq_of_same_fee (le_of_tie hq hp.le k) (hp.trans hq.symm)

theorem cut_trans (F : Fabric R D) (h : K ⊆ L) (k : L ⊆ M) (i) :
    cut F h i ≫ₛ cut F k i = cut F (h.trans k) i := by
  refine eq_of_tie 0 (add_zero _) rfl ?_
  intro a b e
  have eq : a = b := (add_zero _).symm.trans e
  cases eq
  refine ((cut_runs F h i a).seq (cut_runs F k i a)).tie (cut_runs F (h.trans k) i a) ?_
  apply pair_H
  exact Hom.ext_apply ((F.to_res h a).map_trans (F.to_res k a))

private theorem pair_H_square {X Y Y' Z : DC R}
    {f : X ⟶d Y} {g : Y ⟶d Z} {f' : X ⟶d Y'} {g' : Y' ⟶d Z}
    {i : ℤ} (e : g.comp f = g'.comp f') :
    (g.H i).comp (f.H i) = (g'.H i).comp (f'.H i) :=
  (pair_H e).trans (Hom.comp_H ..)

theorem cut_op (f : F.Op G K r) (h : K ⊆ L) (i) :
    cut F h i ≫ₛ op (f.cut h) i = op f i ≫ₛ cut G h i := by
  refine eq_of_tie r (zero_add _) (add_zero _) fun a b e => ?_
  refine ((cut_runs _ _ _ _).seq (op_runs _ _ e.le)).tie
    ((op_runs _ _ e.le).seq (cut_runs _ _ _ _)) ?_
  exact pair_H_square (f.cut_res h e.le)

/-!
Prefer opaque `Runs` and `Lands` at higher levels. In deep compositions,
definitional-equality tests at head `p.map hp` seem brittle with respect
to slight syntactic differences in proof arguments.
-/

theorem Runs.cheaper {p' : Path X Y} {f} (h : Runs p a b f) (le : p' ≤ p) :
    Runs p' a b f :=
  ⟨(add_le_add_right le.cost _).trans h.le, (eq_of_le le h.le).trans h.eqn⟩

def Lands (p : Path X Y) {a b} (x : X.obj a) (y : Y.obj b) : Prop :=
  ∃ f, Runs p a b f ∧ f x = y

theorem land (p : Path X Y) (le : a+p.fee ≤ b) (x : X.obj a) :
    ∃ y : Y.obj b, Lands p x y :=
  ⟨_, _, p.runs le, rfl⟩

theorem Runs.lands {f} (h : Runs p a b f) (x : X.obj a) :
    Lands p x (f x) :=
  ⟨_, h, rfl⟩

theorem Runs.uniq {f g} (h : Runs p a b f) (k : Runs p a b g) :
    f = g :=
  h.eqn.symm.trans k.eqn

variable {x : X.obj a} {y : Y.obj b} {z : Z.obj c}

theorem Lands.uniq {y' : Y.obj b} (h : Lands p x y) (k : Lands p x y') : y = y' := by
  obtain ⟨_, h, rfl⟩ := h
  obtain ⟨_, k, rfl⟩ := k
  rw [h.uniq k]

theorem Lands.seq (h : Lands p x y) (k : Lands q y z) :
    Lands (p ≫ₛ q) x z := by
  obtain ⟨_, h, rfl⟩ := h
  obtain ⟨_, k, rfl⟩ := k
  exact (h.seq k).lands x

theorem Lands.cheaper {p' : Path X Y} (h : Lands p x y) (le : p' ≤ p) :
    Lands p' x y := by
  obtain ⟨_, h, rfl⟩ := h
  exact (h.cheaper le).lands x

theorem Lands.inc (h : Lands p x y) (le : b ≤ c) : Lands p x (Y.up le y) := by
  have k : Runs (unit Y) b c (Y.up le) :=
    ⟨(add_zero _).le.trans le, rfl⟩
  simpa only [seq_unit] using h.seq (k.lands y)

theorem Lands.split (h : Lands (p ≫ₛ q) x z)
    (i : a+p.fee ≤ b) (j : b+q.fee ≤ c) :
    ∃ y : Y.obj b, Lands p x y ∧ Lands q y z := by
  obtain ⟨y, k⟩ := land p i x
  obtain ⟨z', l⟩ := land q j y
  exact ⟨y, k, (k.seq l).uniq h ▸ l⟩

end Path
end OAI.NumberTheory.Langlands.BlochKato.TP.CX
