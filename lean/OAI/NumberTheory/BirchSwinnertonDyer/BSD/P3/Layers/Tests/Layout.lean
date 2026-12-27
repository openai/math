module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Tests.Cells
public import Mathlib.Data.Nat.Log
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Basic.Finite.Sum
import Mathlib.Data.DFinsupp.Small
import Mathlib.GroupTheory.Coset.Card


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Layers.Tests
open BSDSpec.Laurent.Layers.Unwire
open HomologicalComplex Function

universe u v
variable {J : Type u} [Category.{0} J] {R : Type} [CommRing R]

/-! Generator numbers. -/

variable {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

def Generates (U : Submodule R M) (ι : Type*) : Prop :=
  ∃ g : ι → M, (∀ i, g i ∈ U) ∧
    ∀ V : Submodule R M, (∀ i, g i ∈ V) → U ≤ V

def Width (R : Type) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M] (ι : Type*) : Prop :=
  ∀ U : Submodule R M, Generates U ι

lemma Width.transfer {ι : Type*} (h : Width R M ι) (f : M →ₗ[R] N)
    (U : Submodule R N) (hu : U ≤ LinearMap.range f) :
    Generates U ι := by
  obtain ⟨g,hg,hg'⟩ := h (U.comap f)
  refine ⟨fun i => f (g i), fun i => hg i, ?_⟩
  intro V hV x hx
  obtain ⟨y,rfl⟩ := hu hx
  exact hg' (V.comap f) hV (x := y) hx

lemma grow [Finite M] {V U : Submodule R M} (h : V < U) :
    Nat.card V * 2 ≤ Nat.card U := by
  have hv : V.toAddSubgroup < U.toAddSubgroup := ⟨h.le, h.not_ge⟩
  obtain ⟨n,hn : Nat.card U = Nat.card V * _⟩ := AddSubgroup.card_dvd_of_le hv.le
  rw [hn]
  apply Nat.mul_le_mul_left
  by_contra! hn'
  have : Nat.card U ≤ Nat.card V := by rw [hn]; exact mul_le_of_le_one_right (Nat.zero_le _) (by omega)
  exact hv.ne (AddSubgroup.eq_of_le_of_card_ge hv.le this)

lemma reach [Finite M] (U : Submodule R M) (n : ℕ)
    (V : Submodule R M) (hv : V ≤ U) (bound : Nat.card U < Nat.card V * 2^(n+1)) :
    ∃ g : Fin n → M, (∀ i, g i ∈ U) ∧
      ∀ W : Submodule R M, V ≤ W → (∀ i, g i ∈ W) → U ≤ W := by
  induction n generalizing V with
  | zero =>
    have : V = U := by
      by_contra h
      exact bound.not_ge (by simpa using grow (hv.lt_of_ne h))
    subst V
    exact ⟨fun _ => 0, fun _ => zero_mem _, fun _ h _ => h⟩
  | succ n ih =>
    rcases hv.eq_or_lt with rfl|hlt
    · exact ⟨fun _ => 0, fun _ => zero_mem _, fun _ h _ => h⟩
    obtain ⟨x,hx,hn⟩ := SetLike.exists_of_lt hlt
    let T := V ⊔ Submodule.span R {x}
    have : V < T := by
      refine lt_of_le_not_ge le_sup_left (fun h => hn ?_)
      have : Submodule.span R {x} ≤ V := le_sup_right.trans h
      exact (Submodule.span_singleton_le_iff_mem _ _).mp this
    obtain ⟨g,hg,hg'⟩ := ih T (sup_le hv ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)) (by
      rw [pow_succ', ← mul_assoc] at bound
      exact bound.trans_le (Nat.mul_le_mul_right _ (grow this)))
    exact ⟨Fin.cons x g, Fin.cases hx hg,
      fun W h k => hg' W (sup_le h ((Submodule.span_singleton_le_iff_mem _ _).mpr (k 0)))
        (fun i => k i.succ)⟩

abbrev Indices (n : ℕ) := ULift.{u} (Fin n)

abbrev LogSlots (n : ℕ) := Indices.{u} (Nat.log 2 n)

lemma log_bound [Finite M] : Width R M (LogSlots.{u} (Nat.card M)) := by
  intro U
  obtain ⟨g,hg,hg'⟩ := reach U (Nat.log 2 (Nat.card M)) ⊥ bot_le (by
    exact (Nat.card_le_card_of_injective _ Subtype.val_injective).trans_lt
      ((Nat.lt_pow_succ_log_self (by decide) _).trans_le (Nat.le_mul_of_pos_left _ Nat.card_pos)))
  exact ⟨fun i => g i.down, fun i => hg _, fun V h => hg' V bot_le (fun i => h ⟨i⟩)⟩

open Classical in
/-- Budget for generating submodules of a free module on α. -/
def Budget (R : Type) [CommRing R] (α : Type u) : Type u :=
  if Finite (α →₀ R) then LogSlots (Nat.card (α →₀ R))
  else if Width R (α →₀ R) α then α else α →₀ R

lemma budget_width (α : Type u) : Width R (α →₀ R) (Budget R α) := by
  classical
  unfold Budget
  split_ifs
  · exact log_bound
  · assumption
  · intro U
    exact ⟨fun x => if x ∈ U then x else 0, fun x => by dsimp; split_ifs <;> simp_all,
      fun V h x hx => by simpa only [_root_.ite_eq_left hx] using h x⟩

instance {α : Type u} [Small.{0} α] : Small.{0} (Budget R α) := by
  unfold Budget; split_ifs <;> infer_instance

lemma free_finite {α : Type*} [Finite α] [Finite R] : Finite (α →₀ R) :=
  Finite.of_injective _ DFunLike.coe_injective

instance {α : Type u} [Finite α] [Finite R] : Finite (Budget R α) := by
  rw [Budget, _root_.ite_eq_left free_finite]
  infer_instance

/-! Occurrence sizes. -/

variable {L : ℤ → J → Type u} {i : ℤ} {a b : J}

def Occ.equiv : Occ L i a ≃ Σ b : J, L i b × (b ⟶ a) where
  toFun p := ⟨p.a, p.key, p.e⟩
  invFun x := ⟨x.1, x.2.1, x.2.2⟩

lemma occ_small (past : Finite {b : J // Nonempty (b ⟶ a)})
    (h : ∀ b, Small.{0} (L i b)) : Small.{0} (Occ L i a) := by
  let f (p : Occ L i a) :
      Σ b : {b : J // Nonempty (b ⟶ a)}, L i b × (b.val ⟶ a) :=
    ⟨⟨p.a, ⟨p.e⟩⟩, p.key, p.e⟩
  apply small_of_injective.{0} (f := f)
  rintro ⟨_,_,_⟩ ⟨_,_,_⟩ e
  cases e
  rfl

lemma occ_finite [Finite J] [∀ a b : J, Finite (a ⟶ b)]
    (h : ∀ b, Finite (L i b)) : Finite (Occ L i a) := by
  exact Finite.of_equiv _ Occ.equiv.symm

/-! Slot layout. -/

structure Schedule (J : Type u) [Category.{0} J] (R : Type) where
  active : ℕ → ℤ → Prop
  hits : ℤ → J → ℕ
  past : ∀ a : J, Finite {b : J // Nonempty (b ⟶ a)}

namespace Schedule

variable (S : Schedule J R)
open Classical

def Hit (k : ℕ) (i : ℤ) (a : J) : Type u :=
  if S.active k i then Indices (S.hits i a) else PEmpty

omit [CommRing R] in
instance (k : ℕ) : Finite (S.Hit k i a) := by unfold Hit; split_ifs <;> infer_instance

def Kill (k : ℕ) (i : ℤ) (a : J) : Type u :=
  if S.active k i then
    Budget R (Occ (fun j b => Σ t : Fin k, S.Hit t j b ⊕ Kill t j b) (i+1) a)
  else PEmpty
termination_by k

abbrev Key (k : ℕ) (i : ℤ) (a : J) : Type u := S.Hit k i a ⊕ S.Kill k i a

abbrev Earlier (k : ℕ) (i : ℤ) (a : J) : Type u := Σ t : Fin k, S.Key t i a

lemma kill_eq (k : ℕ) (i : ℤ) (a : J) :
    S.Kill k i a = if S.active k i then Budget R (Occ (S.Earlier k) (i+1) a) else PEmpty := by
  rw [Kill]

instance small_kill (k : ℕ) : Small.{0} (S.Kill k i a) := by
  induction k using Nat.strong_induction_on generalizing i a with
  | _ k ih =>
    have h : ∀ (t : Fin k) j b, Small.{0} (S.Kill t j b) := fun t _ _ => ih t t.isLt
    have : Small.{0} (Occ (S.Earlier k) (i+1) a) := occ_small (S.past a) (by
      intro b; unfold Earlier Key; infer_instance)
    rw [kill_eq]
    split_ifs <;> infer_instance

instance finite_kill [Finite J] [∀ b c : J, Finite (b ⟶ c)] [Finite R] (k : ℕ) :
    Finite (S.Kill k i a) := by
  induction k using Nat.strong_induction_on generalizing i a with
  | _ k ih =>
    have h : ∀ (t : Fin k) j b, Finite (S.Kill t j b) := fun t _ _ => ih t t.isLt
    have : Finite (Occ (S.Earlier k) (i+1) a) :=
      occ_finite (by intro b; unfold Earlier Key; infer_instance)
    rw [kill_eq]
    split_ifs <;> infer_instance

abbrev keys (i : ℤ) (a : J) := Σ k, S.Key k i a
abbrev Slots := Slot S.keys
abbrev rank (s : S.Slots) : ℕ := s.key.1

instance : Small.{0} (Occ S.keys i a) :=
  occ_small (S.past a) fun b => by unfold keys Key; infer_instance

lemma active_slot (s : S.Slots) : S.active (S.rank s) s.i := by
  by_contra hn
  have : IsEmpty (S.Key (S.rank s) s.i s.a) := by
    rw [Key, Hit, kill_eq, _root_.ite_eq_right hn, _root_.ite_eq_right hn]
    infer_instance
  exact this.false s.key.2

end Schedule

/-! The graded free diagram. -/

namespace Graded

variable (R) (L : ℤ → J → Type u) [∀ i a, Small.{0} (Occ L i a)]

abbrev carrier (i : ℤ) (a : J) := Shrink.{0} (Occ L i a) →₀ R

def basis (i : ℤ) (a : J) : Module.Basis (Occ L i a) R (carrier R L i a) :=
  Module.Basis.reindex ⟨LinearEquiv.refl _ _⟩ (equivShrink _).symm

def arrow (i : ℤ) (e : a ⟶ b) : carrier R L i a →ₗ[R] carrier R L i b :=
  (basis R L i a).constr R (fun p => basis R L i b (p.to e))

lemma arrow_basis (p : Occ L i a) (e : a ⟶ b) :
    arrow R L i e (basis R L i a p) = basis R L i b (p.to e) :=
  Module.Basis.constr_basis _ _ _ _

def model : Chain J R where
  obj a :=
    { X := fun i => ModuleCat.of R (carrier R L i a)
      d := fun _ _ => 0 }
  map e := { f := fun i => ModuleCat.ofHom (arrow R L i e) }
  map_id a := by
    refine hom_ext _ _ fun i => ModuleCat.hom_ext ?_
    change arrow R L i (𝟙 a) = LinearMap.id
    refine (basis R L i a).ext fun p => ?_
    rw [arrow_basis]; simp [Occ.to]
  map_comp {a} _ _ e f := by
    refine hom_ext _ _ fun i => ModuleCat.hom_ext ?_
    change arrow R L i (e ≫ f) = (arrow R L i f).comp (arrow R L i e)
    refine (basis R L i a).ext fun p => ?_
    simp [arrow_basis, Occ.to]

def cells : Cells (model R L) where
  L := L
  basis := basis R L
  arr_basis := arrow_basis R L

end Graded

namespace Schedule

variable (S : Schedule J R) {k : ℕ}

abbrev P : Chain J R := Graded.model R S.keys
abbrev B : Cells S.P := Graded.cells R S.keys

def low (k : ℕ) : Set S.Slots := {s | S.rank s < k}

/-- Kill slots can generate any submodule in earlier stages. -/
lemma capacity (active : S.active k i) (U : Submodule R (T S.P (i+1) a))
    (hu : U ≤ S.B.span (S.low k) (i+1) a) :
    Generates U (S.Kill k i a) := by
  let v (p : Occ (S.Earlier k) (i+1) a) :=
    S.B.basis (i+1) a ⟨p.a, ⟨p.key.1, p.key.2⟩, p.e⟩
  rw [S.kill_eq, _root_.ite_eq_left active]
  refine (budget_width _).transfer (Finsupp.linearCombination R v) U (hu.trans ?_)
  rw [Finsupp.range_linearCombination, Cells.span]
  apply Submodule.span_mono
  rintro _ ⟨p,h,rfl⟩
  exact ⟨⟨p.a, ⟨⟨p.key.1,h⟩, p.key.2⟩, p.e⟩, rfl⟩

end Schedule

/-! Changing the differential on a graded diagram. -/

variable {P X : Chain J R}

abbrev dd (d : C P P 1) (i : ℤ) : T P i a →ₗ[R] T P (i+1) a :=
  d.v i _ rfl

def SquareZero (d : C P P 1) : Prop :=
  ∀ i a (x : T P i a), dd d _ (dd d i x) = 0

abbrev Differential (P : Chain J R) := {d : C P P 1 // SquareZero d}

lemma Cells.square (B : Cells P) (d : C P P 1)
    (h : ∀ s, dd d _ (B.ev s d) = 0) : SquareZero d := by
  intro i a x
  refine B.onSpan x (B.mem_span.mpr (Set.subset_univ _)) ?_ ?_ ?_ ?_
  · intro p _
    rw [B.basis_eq, dd, dd, d.nat, d.nat]
    change arr P _ _ (dd d _ (B.ev p.slot d)) = 0
    rw [h,map_zero]
  · simp
  · intro _ _ h k; rw [map_add, map_add, h,k,add_zero]
  · intro _ _ h; rw [map_smul,map_smul,h,smul_zero]

namespace Differential

variable (d : Differential P)

def bd (i j : ℤ) (a : J) : T P i a →ₗ[R] T P j a :=
  if h : i+1=j then d.1.v i j h else 0

lemma sq (x : T P i a) : dd d.1 _ (dd d.1 i x) = 0 := d.property i a x

def obj : Chain J R where
  obj a :=
    { X := (P.obj a).X
      d := fun i j => ModuleCat.ofHom (d.bd i j a)
      shape := by intro i j h; change i+1 ≠ j at h; rw [bd, _root_.dite_eq_right h]; rfl
      d_comp_d' := by
        intro i j k h k'
        change i+1=j at h
        change j+1=k at k'
        rw [bd, bd, _root_.dite_eq_left h, _root_.dite_eq_left k']
        subst j k; ext x; exact d.sq x }
  map e :=
    { f := (P.map e).f
      comm' := by
        intro i j h
        change i+1=j at h
        ext x
        change d.bd i j _ (arr P i e x) = arr P j e (d.bd i j _ x)
        rw [bd,bd,_root_.dite_eq_left h,_root_.dite_eq_left h,C.nat] }
  map_id _ := by ext i x; exact arr_id _
  map_comp e f := by ext i x; exact arr_comp e f _

lemma δ_eq (x : T P i a) : δ d.obj i (i+1) x = dd d.1 i x := by
  change d.bd _ _ _ x = _
  rw [bd,_root_.dite_eq_left rfl]

def cells (B : Cells P) : Cells d.obj :=
  ⟨B.L, B.basis, B.arr_basis⟩

end Differential

/-! Degree zero maps. -/

abbrev val (f : C P X 0) (i : ℤ) : T P i a →ₗ[R] T X i a :=
  f.v i i (add_zero i)

namespace Cells

variable (B : Cells P)

def pad {j : ℤ} (h : i = j) : T X i a → T X j a := by subst j; exact id

lemma val_pad {j : ℤ} (h : i = j) (f : C P X 0) (x : T P i a) (y : T X i a) :
    val f i x = y ↔ f.v i j ((add_zero i).trans h) x = pad h y := by subst j; rfl

def assign0 (y : ∀ s : B.Slots, T X s.i s.a) : C P X 0 :=
  B.assign fun s => pad (add_zero s.i).symm (y s)

lemma val_assign0 (y : ∀ s : B.Slots, T X s.i s.a) (s : B.Slots) :
    val (B.assign0 y) _ (B.gen s) = y s := by
  rw [val_pad (add_zero _).symm]
  exact B.ev_assign (n:=0) (fun s => pad (add_zero s.i).symm (y s)) s

lemma exists_map (f : C P X 0)
    (hf : ∀ s : B.Slots,
      δ X _ (s.i+1) (val f _ (B.gen s)) = val f _ (δ P _ _ (B.gen s))) :
    ∃ g : P ⟶ X, ∀ i a (x : T P i a), ap g i x = val f i x := by
  have hd : C.d 1 f = 0 := by
    refine B.ext fun s => ?_
    rw [map_zero]
    change (C.d 1 f).v _ _ rfl (B.gen s) = 0
    rw [C.d_v' (zero_add 1) (add_zero _) rfl, sign_zero, one_smul]
    exact sub_eq_zero.mpr (hf s)
  obtain ⟨g,rfl⟩ := exists_coc f hd
  exact ⟨g, fun _ _ _ => rfl⟩

end Cells

end BSD.P3.Layers.Tests

end OAI.NumberTheory.BirchSwinnertonDyer
