module

public import OAI.NumberTheory.Langlands.Additive

/-!
# Flags of additive labels

A short exact sequence with a section as an allowed map (not
necessarily additive). For fixed section this gives coordinates
`σ(q) + i(a)`, as used in quotient heating. On addition, a carry
appears in the kernel coordinate. We do not require the section
to map zero to zero.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ALab

open Lab

variable {K : LabelKit}

/-- Short exact sequence of labels with chosen set section. -/
structure Flag (A L Q : ALab K) where
  i : A.Hom L
  p : L.Hom Q
  σ : Map Q.lab L.lab
  injective : Function.Injective i
  exact' : ∀ x, p x = 0 ↔ ∃ a, i a = x
  sec : ∀ q, p (σ q) = q

namespace Flag

variable {A L Q : ALab K}
variable (f : Flag A L Q)

@[simp]
lemma p_i (a : A) : f.p (f.i a) = 0 := (f.exact' _).2 ⟨_, rfl⟩

attribute [simp] sec

lemma surjective : Function.Surjective f.p := fun q => ⟨_, f.sec q⟩

lemma coord_bijective :
    Function.Bijective (fun x : Q × A => f.σ x.1 + f.i x.2) := by
  constructor
  · rintro ⟨q, a⟩ ⟨q', a'⟩ e
    have eq : q = q' := by simpa using congrArg f.p e
    subst q'
    exact Prod.ext rfl (f.injective (add_left_cancel e))
  · intro x
    have h : f.p (-f.σ (f.p x) + x) = 0 := by simp
    obtain ⟨a, ha⟩ := (f.exact' _).1 h
    exact ⟨(f.p x, a), by simp [ha]⟩

/-- Split a value as the pair of its quotient and kernel coordinates. -/
noncomputable def coord : Gate L.lab (Q.lab.prod A.lab) :=
  .symm ⟨Equiv.ofBijective _ f.coord_bijective,
    (f.σ.isMap.comp (.fst Q.lab A.lab)).add L (f.i.isMap.comp (.snd Q.lab A.lab))⟩

lemma coord_symm_apply (x : Q × A) :
    f.coord.symm x = f.σ x.1 + f.i x.2 := rfl

@[simp] lemma coord_σ_add_i (q : Q) (a : A) :
    f.coord (f.σ q + f.i a) = (q, a) := f.coord.apply_symm_apply (q, a)

@[simp] lemma coord_σ (q : Q) : f.coord (f.σ q) = (q, 0) := by
  simpa using f.coord_σ_add_i q 0

@[simp] lemma coord_fst (x : L) : (f.coord x).1 = f.p x := by
  obtain ⟨⟨q, a⟩, rfl⟩ := f.coord.symm.surjective x
  rw [Gate.apply_symm_apply, coord_symm_apply]
  simp

lemma decomp (x : L) : f.σ (f.p x) + f.i (f.coord x).2 = x := by
  simpa only [coord_symm_apply, coord_fst] using f.coord.symm_apply_apply x

lemma coord_add_i (x : L) (a : A) :
    f.coord (x + f.i a) = (f.p x, (f.coord x).2 + a) := by
  apply f.coord.symm.injective
  rw [Gate.symm_apply_apply, coord_symm_apply]
  simp only [map_add]
  rw [← add_assoc, f.decomp]

/-- The carry from adding the chosen lifts. -/
noncomputable def carry : Map (Q.lab.prod Q.lab) A.lab :=
  ⟨fun x => (f.coord (f.σ x.1 + f.σ x.2)).2,
    (f.coord.isMap.comp ((f.σ.isMap.comp (.fst Q.lab Q.lab)).add L
      (f.σ.isMap.comp (.snd Q.lab Q.lab)))).snd_comp⟩

lemma σ_add_carry (q r : Q) :
    f.σ (q + r) + f.i (f.carry (q, r)) = f.σ q + f.σ r := by
  simpa only [map_add, sec] using! f.decomp (f.σ q + f.σ r)

lemma coord_add (q r : Q) (a b : A) :
    f.coord (f.coord.symm (q, a) + f.coord.symm (r, b)) =
      (q + r, a + b + f.carry (q, r)) := by
  apply f.coord.symm.injective
  rw [Gate.symm_apply_apply]
  simp only [coord_symm_apply]
  rw [add_add_add_comm, add_comm (a + b), map_add, map_add,
    ← add_assoc (f.σ _ : L), f.σ_add_carry]

/-- Change the section without changing the sequence. -/
def withSection (σ : Map Q.lab L.lab) (sec : ∀ q, f.p (σ q) = q) : Flag A L Q :=
  { f with σ := σ, sec := sec }

/-- Change between two flags giving the same exact sequence. -/
noncomputable def offset (g : Flag A L Q) : Map Q.lab A.lab :=
  (Map.snd Q.lab A.lab).comp (f.coord.toMap.comp g.σ)

lemma coord_change (g : Flag A L Q) (hi : f.i = g.i) (hp : f.p = g.p)
    (q : Q) (a : A) :
    f.coord (g.coord.symm (q, a)) = (q, f.offset g q + a) := by
  simp only [coord_symm_apply]
  rw [← hi, f.coord_add_i, hp, g.sec]
  rfl

/-- Cartesian split flag. -/
def split (Q A : ALab K) : Flag A (Q.prod A) Q where
  i := Hom.pair 0 (Hom.id _)
  p := Hom.fst _ _
  σ := Map.pair (Map.id _) (Map.const Q.lab A.lab 0)
  injective := fun _ _ h => congrArg Prod.snd h
  exact' := by
    intro x
    constructor
    · intro h
      exact ⟨x.2, Prod.ext h.symm rfl⟩
    · rintro ⟨_, rfl⟩
      rfl
  sec _ := rfl

@[simp]
lemma split_coord (Q A : ALab K) :
    (split Q A).coord = Gate.refl _ := by
  ext1 x
  apply (split Q A).coord.symm.injective
  rw [Gate.symm_apply_apply, Gate.refl_apply, coord_symm_apply]
  exact Prod.ext (add_zero x.1).symm (zero_add x.2).symm

variable {A' L' Q' : ALab K}

/-- Product of short exact sequences. -/
def prod (g : Flag A' L' Q') : Flag (A.prod A') (L.prod L') (Q.prod Q') where
  i := f.i.prod g.i
  p := f.p.prod g.p
  σ := f.σ.prod g.σ
  sec x := Prod.ext (f.sec _) (g.sec _)
  injective := fun _ _ h => Prod.ext (f.injective (congrArg Prod.fst h))
    (g.injective (congrArg Prod.snd h))
  exact' := by
    intro x
    constructor
    · intro h
      obtain ⟨a, ha⟩ := (f.exact' x.1).1 (congrArg Prod.fst h)
      obtain ⟨b, hb⟩ := (g.exact' x.2).1 (congrArg Prod.snd h)
      exact ⟨(a, b), Prod.ext ha hb⟩
    · rintro ⟨a, rfl⟩
      exact Prod.ext (f.p_i a.1) (g.p_i a.2)

lemma prod_coord_symm_apply (g : Flag A' L' Q') (q : Q × Q') (a : A × A') :
    (f.prod g).coord.symm (q, a) =
      (f.coord.symm (q.1, a.1), g.coord.symm (q.2, a.2)) := rfl

lemma prod_coord_apply (g : Flag A' L' Q') (x : L × L') :
    (f.prod g).coord x =
      (((f.coord x.1).1, (g.coord x.2).1), ((f.coord x.1).2, (g.coord x.2).2)) := by
  apply (f.prod g).coord.symm.injective
  rw [Gate.symm_apply_apply, prod_coord_symm_apply]
  exact Prod.ext (f.coord.symm_apply_apply x.1).symm (g.coord.symm_apply_apply x.2).symm

/-- Flag with whole label as kernel and trivial quotient. -/
def full (L : ALab K) : Flag L L K.aunit where
  i := Hom.id _
  p := 0
  σ := Map.const _ L.lab 0
  injective := fun _ _ h => h
  exact' x := ⟨fun _ => ⟨x, rfl⟩, fun _ => rfl⟩
  sec _ := rfl

@[simp]
lemma full_coord (L : ALab K) :
    (full L).coord = (Gate.unitProd L.lab).symm := by
  ext1 x
  apply (full L).coord.symm.injective
  rw [Gate.symm_apply_apply, coord_symm_apply]
  exact (zero_add x).symm

/-- Flag with trivial kernel and whole label as quotient. -/
def bot (L : ALab K) : Flag K.aunit L L where
  i := 0
  p := Hom.id _
  σ := Map.id _
  injective := fun _ _ _ => rfl
  exact' x := ⟨fun h => ⟨(), h.symm⟩, by rintro ⟨_, rfl⟩; rfl⟩
  sec _ := rfl

@[simp]
lemma bot_coord (L : ALab K) :
    (bot L).coord = (Gate.prodUnit L.lab).symm := by
  ext1 x
  apply (bot L).coord.symm.injective
  rw [Gate.symm_apply_apply, coord_symm_apply]
  exact (add_zero x).symm

end Flag

end OAI.NumberTheory.Langlands.ALab
