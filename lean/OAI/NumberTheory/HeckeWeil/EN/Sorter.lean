module
public import OAI.NumberTheory.HeckeWeil.EN.EmClosure
public import OAI.NumberTheory.HeckeWeil.EN.Defect

/-!
# Sorting and its universal properties

We test proposed lattice operations by incoming or outgoing emissions.
This yields characterizations also testing along non-identity maps, useful
for projection formulas. Emission preorder on members is antisymmetric
by signed swap.
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent.ENProof

open AR

variable {s : Scale} {G : Geo s} {A B C : Reg s}

lemma antisymm {x y : G A} (h : Emit x (Value.id _) y) (k : Emit y (Value.id _) x) :
    x = y := by
  have e : (((Gate.swap A A).trans ((negGate A).prod (Gate.refl A)))).act
      (x ⊗ₑ y) = x ⊗ₑ y := by
    apply (h.trip ≫ₑ .swap ≫ₑ k.trip.symm ≫ₑ .swap ≫ₑ h.trip).close
    · norm_num
    · apply Gate.ext
      intro i p
      ext <;> simp [-Equiv.addRight_add]
  rw [Gate.act_trans, Gate.act_swap, Gate.act_prod, Gate.act_refl, tensor_inj] at e
  exact e.2

/-- Additivity. -/
def Linear (f : Value A B) := ∀ i x y, f i (x + y) = f i x + f i y

lemma linear_id (A : Reg s) : Linear (Value.id A) := by intro; intros; rfl

lemma Linear.zero {f : Value A B} (h : Linear f) (i) : f i 0 = 0 := by
  simpa using (h i 0 0).symm

lemma Linear.neg {f : Value A B} (h : Linear f) (i) (x) : f i (-x) = -f i x := by
  exact eq_neg_of_add_eq_zero_left (by rw [← h, neg_add_cancel, h.zero])

lemma Linear.comp {f : Value A B} {g : Value B C} (k : Linear g) (h : Linear f) :
    Linear (g ∘ₑ f) := by intro; intros; simp [h _, k _]

section
variable {x : G A} {y : G B} (hx : Member x) (hy : Member y)
include hx hy

lemma tensor_out {f : Value (A ×ₑ B) C} (hf : Linear f) (z : G C) :
    Emit (x ⊗ₑ y) f z ↔
      Emit x (f ∘ₑ Value.inl _ _) z ∧ Emit y (f ∘ₑ Value.inr _ _) z := by
  constructor
  · intro h
    exact ⟨((member_self hx).inl _).comp h hf, ((member_self hy).inr _).comp h hf⟩
  · rintro ⟨h, k⟩
    have e : (f ∘ₑ Value.inl A B).row (f ∘ₑ Value.inr A B) = f := by
      funext i w; simp [← hf i]
    exact e ▸ h.row k

lemma tensor_in (z : G C) (f : Value C (A ×ₑ B)) :
    Emit z f (x ⊗ₑ y) ↔
      Emit z (Value.fst _ _ ∘ₑ f) x ∧ Emit z (Value.snd _ _ ∘ₑ f) y :=
  ⟨fun h => ⟨h.comp ((member_self hx).fst _) (by intros; rfl),
    h.comp ((member_self hy).snd _) (by intros; rfl)⟩,
   fun h => h.1.pair h.2⟩

end

lemma port_out [ProjLaw G] {x : G (A ×ₑ B)} (hx : Member x)
    {f : Value A C} (hf : Linear f) (z : G C) :
    Emit (grade x).1 f z ↔ Emit x (f ∘ₑ Value.fst _ _) z :=
  ⟨fun h => (emit_quotient hx).comp h hf, grade1 _⟩

lemma ker_in [ProjLaw G] {x : G (A ×ₑ B)} (hx : Member x)
    (z : G C) (f : Value C B) :
    Emit z f (grade x).2 ↔ Emit z (Value.inr _ _ ∘ₑ f) x :=
  ⟨fun h => h.comp (emit_kernel hx) (by simp), target2 _⟩

lemma delta_eq : (delta A).gate = Gate.difference (.id A) := rfl

lemma linear_delta : Linear (delta A).gate.val := fun _ _ _ => map_add (delta A _) _ _

/-- Metric sorter. Produces (meet, join) on emitters. -/
def sorter (x y : G A) : G A × G A :=
  grade ((delta A).gate.act (x ⊗ₑ y))

lemma sorter_dist (x y z w : G A) :
    dist (sorter x y).1 (sorter z w).1 ^ 2 + dist (sorter x y).2 (sorter z w).2 ^ 2 ≤
      dist x z ^ 2 + dist y w ^ 2 :=
  (grade_dist ..).trans (by rw [Gate.dist_act, dist_sq_tensor])

lemma sorter_len (x y : G A) :
    len (sorter x y).1 + len (sorter x y).2 = len x + len y := by
  rw [sorter, grade_len, Gate.len_act, len_tensor]

lemma delta_inv_inr (f : Value B A) :
    (delta A).gate.symm.val ∘ₑ Value.inr _ _ ∘ₑ f = f.pair f := by
  funext
  simp [delta_eq]

variable [ProjLaw G]

lemma disp_join (z : G B) (f : Value B A) (x y : G A) :
    disp z f (sorter x y).2 ≤ disp z f x + disp z f y := by
  apply (disp_target2 ..).trans
  rw [disp_iso_rev, delta_inv_inr]
  exact disp_pair ..

variable {x y : G A} (hx : Member x) (hy : Member y)
include hx hy

lemma member_meet : Member (sorter x y).1 :=
  member_grade1 (member_iso (member_tensor hx hy) _)

lemma member_join : Member (sorter x y).2 :=
  member_grade2 (member_iso (member_tensor hx hy) _)

/-- Test join by incoming emission (source needn't be emitter).
Applies the universal property of the kernel grade (`ker_in`). -/
lemma join_in (z : G B) (f : Value B A) :
    Emit z f (sorter x y).2 ↔ Emit z f x ∧ Emit z f y := by
  rw [sorter, ker_in (member_iso (member_tensor hx hy) _), emit_iso_rev, delta_inv_inr,
    tensor_in hx hy]
  rfl

/-- Dual: test meet by outgoing emission (target needn't be emitter,
but value has to be additive here). -/
lemma meet_out {f : Value A B} (hf : Linear f) (z : G B) :
    Emit (sorter x y).1 f z ↔ Emit x f z ∧ Emit y f z := by
  let g := (f ∘ₑ Value.fst A A) ∘ₑ (delta A).gate.val
  have gl : g ∘ₑ Value.inl _ _ = -f := by funext; simp [g, delta_eq, hf.neg]
  have gr : g ∘ₑ Value.inr _ _ = f := by funext; simp [g, delta_eq, -Equiv.addRight_zero]
  have hg : Linear g := (hf.comp (by intro; intros; rfl)).comp linear_delta
  rw [sorter, port_out (member_iso (member_tensor hx hy) _) hf, emit_act_iff,
    tensor_out hx hy hg, gl, gr, ← disp_eq_zero, disp_neg, disp_eq_zero]

end OAI.NumberTheory.HeckeWeil.Ent.ENProof
