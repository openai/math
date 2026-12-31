module

public import OAI.NumberTheory.Langlands.BlochKato.TP.RCEnd
public import OAI.NumberTheory.Langlands.BlochKato.TP.Tower.Coker
import OAI.NumberTheory.Langlands.BlochKato.TP.Tower.FlatMore

/-!
# Quotients by two commuting operators
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Tower.Hom

open Function

variable {R : Type} [Ring R] {S T U : Tower R} {p : ℕ}

def stack (f : S ⟶t U) (g : T ⟶t U) : S.prod T ⟶t U :=
  f.comp (S.fst T) + g.comp (S.snd T)

lemma stack_range (f : S ⟶t U) (g : T ⟶t U) (n) :
    LinearMap.range ((f.stack g).f n) = LinearMap.range (f.f n) ⊔ LinearMap.range (g.f n) :=
  LinearMap.range_coprod _ _

lemma stack_range_L (f : S ⟶t U) (g : T ⟶t U) (p) :
    LinearMap.range ((f.stack g).L p) = LinearMap.range (f.L p) ⊔ LinearMap.range (g.L p) := by
  have e : (f.stack g).L p =
      ((f.L p).coprod (g.L p)).comp (prodL _ _ _).toLinearMap := by
    ext
    simp [stack, prodL_apply]
  rw [e, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _), LinearMap.range_coprod]

lemma coker_ext (f : S ⟶t T) {h k : f.coker ⟶t U}
    (e : ∀ n x, h.f n (f.quot.f n x) = k.f n (f.quot.f n x)) : h = k :=
  ext' fun n x => by obtain ⟨y,rfl⟩ := f.quot_surjective n x; exact e n y

variable (f g : T ⟶t T)

def induced (c : Commute f g) : f.coker ⟶t f.coker :=
  f.desc (f.quot.comp g) <| by
    intro n x
    have e : f.f n (g.f n x) = g.f n (f.f n x) :=
      congrArg (fun h => h.f n x) c.eq
    rw [comp_f, LinearMap.comp_apply, ← e, quot_f]

@[simp] lemma induced_quot (c n x) :
    (f.induced g c).f n (f.quot.f n x) = f.quot.f n (g.f n x) := rfl

lemma induced_inj (c) (n)
    (reg : ∀ x, g.f n x ∈ LinearMap.range (f.f n) → x ∈ LinearMap.range (f.f n)) :
    Injective ((f.induced g c).f n) := by
  rw [injective_iff_map_eq_zero]
  intro x
  obtain ⟨x,rfl⟩ := f.quot_surjective n x
  rw [induced_quot, f.quot_exact n _, f.quot_exact n _]
  exact reg x

abbrev double := (f.stack g).coker

def pairQuot : T ⟶t f.double g :=
  (f.stack g).quot

lemma pairQuot_surjective (n) : Surjective ((f.pairQuot g).f n) :=
  (f.stack g).quot_surjective n

lemma pairQuot_zero (n x) : (f.pairQuot g).f n x = 0 ↔
    x ∈ LinearMap.range (f.f n) ⊔ LinearMap.range (g.f n) := by
  rw [← stack_range]
  exact (f.stack g).quot_exact n x

@[simp] lemma pairQuot_left (n x) : (f.pairQuot g).f n (f.f n x) = 0 :=
  (pairQuot_zero ..).mpr (Submodule.mem_sup_left ⟨_,rfl⟩)

@[simp] lemma pairQuot_right (n x) : (f.pairQuot g).f n (g.f n x) = 0 :=
  (pairQuot_zero ..).mpr (Submodule.mem_sup_right ⟨_,rfl⟩)

def pairDesc (h : T ⟶t U) (l : ∀ n x, h.f n (f.f n x) = 0)
    (r : ∀ n x, h.f n (g.f n x) = 0) : f.double g ⟶t U :=
  (f.stack g).desc h <| by
    intro n x
    change h.f n (f.f n x.1 + g.f n x.2) = 0
    rw [map_add, l, r, add_zero]

@[simp] lemma pairDesc_pairQuot (h : T ⟶t U) (l r n x) :
    (f.pairDesc g h l r).f n ((f.pairQuot g).f n x) = h.f n x := rfl

def project₁ : f.coker ⟶t f.double g :=
  f.desc _ (f.pairQuot_left g)

@[simp] lemma project₁_quot (n x) :
    (f.project₁ g).f n (f.quot.f n x) = (f.pairQuot g).f n x := rfl

lemma project₁_exact (c : Commute f g) (n) :
    Exact ((f.induced g c).f n) ((f.project₁ g).f n) := by
  intro x
  constructor
  · obtain ⟨x,rfl⟩ := f.quot_surjective n x
    rw [project₁_quot, pairQuot_zero, Submodule.mem_sup]
    rintro ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,rfl⟩
    rw [map_add, quot_f, zero_add]
    exact ⟨f.quot.f n b,rfl⟩
  · rintro ⟨y,rfl⟩
    obtain ⟨y,rfl⟩ := f.quot_surjective n y
    rw [induced_quot, project₁_quot, pairQuot_right]

lemma project₁_surjective (n) : Surjective ((f.project₁ g).f n) := by
  intro x
  obtain ⟨x,rfl⟩ := f.pairQuot_surjective g n x
  exact ⟨_,project₁_quot ..⟩

lemma double_flat (c : Commute f g) (h : T.Flat p)
    (mono : ∀ n, Injective (f.f n))
    (reg : ∀ n x, g.f n x ∈ LinearMap.range (f.f n) → x ∈ LinearMap.range (f.f n)) :
    (f.double g).Flat p := by
  have k := f.coker_flat h h mono
  exact flat_right (f.induced g c) (f.project₁ g)
    (fun n => ⟨induced_inj _ _ _ _ (reg n), f.project₁_exact g c n, f.project₁_surjective g n⟩) k k

variable {A : Type*} [Semiring A]

def cokerAct' (j : S ⟶t T) (act : A →+* (T ⟶t T))
    (stable : ∀ a n x, j.quot.f n ((act a).f n (j.f n x)) = 0) (a : A) :
    j.coker ⟶t j.coker :=
  j.desc (j.quot.comp (act a)) (stable a)

private lemma cokerAct'_quot (j : S ⟶t T) (act : A →+* (T ⟶t T)) (stable a n x) :
    (cokerAct' j act stable a).f n (j.quot.f n x) = j.quot.f n ((act a).f n x) := rfl

def quotientAct (j : S ⟶t T) (act : A →+* (T ⟶t T))
    (stable : ∀ a n x, j.quot.f n ((act a).f n (j.f n x)) = 0) :
    A →+* (j.coker ⟶t j.coker) where
  toFun := cokerAct' j act stable
  map_one' := j.coker_ext fun n x => by rw [cokerAct'_quot, map_one]; rfl
  map_zero' := j.coker_ext fun n x => by rw [cokerAct'_quot]; simp
  map_mul' _ _ := j.coker_ext fun n x => by simp [cokerAct'_quot]
  map_add' _ _ := j.coker_ext fun n x => by simp [cokerAct'_quot]

variable (act : A →+* (T ⟶t T))

lemma commute_f (c : Commute f g) (n x) :
    f.f n (g.f n x) = g.f n (f.f n x) :=
  congrArg (fun h => h.f n x) c.eq

def cokerAct (hf : ∀ a, Commute (act a) f) :
    A →+* (f.coker ⟶t f.coker) :=
  quotientAct f act fun a n x => by rw [commute_f _ _ (hf a), quot_f]

def doubleAct (hf : ∀ a, Commute (act a) f) (hg : ∀ a, Commute (act a) g) :
    A →+* (f.double g ⟶t f.double g) :=
  quotientAct (f.stack g) act fun a n x => by
    change (f.pairQuot g).f n ((act a).f n (f.f n x.1 + g.f n x.2)) = 0
    rw [map_add, map_add, commute_f _ _ (hf a), commute_f _ _ (hg a),
      pairQuot_left, pairQuot_right, add_zero]

@[simp] lemma cokerAct_quot (hf a n x) :
    (f.cokerAct act hf a).f n (f.quot.f n x) = f.quot.f n ((act a).f n x) := rfl

@[simp] lemma doubleAct_pairQuot (hf hg a n x) :
    (f.doubleAct g act hf hg a).f n ((f.pairQuot g).f n x) =
      (f.pairQuot g).f n ((act a).f n x) := rfl

/-- Tail trick for regularity of a pair. Injective shift `j` landing in image of `f`.
Second operator `g` regular on shifted cokernel forces regularity modulo `f`. -/
lemma regular_of_tail {X Y : Type*}
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    (j : X →ₗ[R] Y) (f g : Module.End R X) (f' g' : Module.End R Y)
    (jf : ∀ x, j (f x) = f' (j x)) (jg : ∀ x, j (g x) = g' (j x))
    (fg : ∀ y, f' (g' y) = g' (f' y)) (fj : ∀ x, j x ∈ LinearMap.range f')
    (hf : Injective f') (hj : Injective j)
    (reg : ∀ y, g' y ∈ LinearMap.range j → y ∈ LinearMap.range j)
    (x) : g x ∈ LinearMap.range f → x ∈ LinearMap.range f := by
  rintro ⟨z,e⟩
  obtain ⟨y,d⟩ := fj x
  have h : j z = g' y := hf (by rw [← jf, e, jg, fg, d])
  obtain ⟨w,k⟩ := reg y ⟨_,h⟩
  exact ⟨w,hj (by rw [jf,k,d])⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Tower.Hom
