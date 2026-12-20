module
public import OAI.NumberTheory.HeckeWeil.EN.GradeTest

/-!
# Closure of bounded emitters

Preservation by geometric operations. Apply row and column tests
to self-emission; this gives the fundamental arrows: grade 2 emits
into the original and grade 1 receives (`emit_kernel`, `emit_quotient`).
Thus grades self-emit by one-part tests.
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent.ENProof

open AR

variable {s : Scale} {G : Geo s} {A B C : Reg s}

open OAI.NumberTheory.Transcendence.Schanuel.CAT
open scoped unitInterval

lemma disp_iso_rev (p : RIso B C) (x : G A) (f : Value A C) (y : G B) :
    disp x f (p.gate.act y) = disp x (p.gate.symm.val ∘ₑ f) y := by
  rw [← disp_iso p]
  congr 1
  funext
  exact (Equiv.apply_symm_apply (p.gate _) _).symm

lemma emit_iso_rev (p : RIso B C) (x : G A) (f : Value A C) (y : G B) :
    Emit x f (p.gate.act y) ↔ Emit x (p.gate.symm.val ∘ₑ f) y := by
  rw [← disp_eq_zero, disp_iso_rev, disp_eq_zero]

lemma emit_iso_id (p : RIso A B) (x y : G A) :
    Emit (p.gate.act x) (Value.id _) (p.gate.act y) ↔ Emit x (Value.id _) y := by
  rw [emit_act_iff, emit_iso_rev]
  rw [show p.gate.symm.val ∘ₑ Value.id _ ∘ₑ p.gate.val = Value.id A by
    funext; exact Equiv.symm_apply_apply (p.gate _) _]

lemma emitter_iso {x : G A} (hx : IsEmitter x) (p : RIso A B) :
    IsEmitter (p.gate.act x) := by
  obtain ⟨hx, a, b, hl, hu⟩ := hx
  exact ⟨(emit_iso_id ..).mpr hx, a, b, by
    simpa [Lower] using (emit_iso_id p ..).mpr hl.arrow, by
    simpa [Upper] using (emit_iso_id p ..).mpr hu.arrow⟩

/-- Emitter, before packaging in `Em`. -/
abbrev Member (x : G A) : Prop := x ∈ closure {z | IsEmitter z}

lemma member_anchor (t : ℝ) : Member (anch G A t) :=
  subset_closure ⟨emit_anchor _ le_rfl, t, t, lower_anchor le_rfl, upper_anchor le_rfl⟩

lemma member_zero : Member (0 : G A) := by rw [← anchor_zero]; exact member_anchor 0

variable {x : G A}

lemma extend_one {P : G A → Prop} (hx : Member x) (closed : IsClosed {x | P x})
    (h : ∀ x, IsEmitter x → P x) : P x :=
  closure_minimal (fun x => h x) closed hx

lemma map_member (hx : Member x) (f : G A → G B) (hf : Continuous f)
    (h : ∀ x, IsEmitter x → IsEmitter (f x)) : Member (f x) :=
  extend_one (P := fun x => Member (f x)) hx (isClosed_closure.preimage hf)
    (fun y hy => subset_closure (h y hy))

lemma map_member₂ (hx : Member x) {y : G B} (hy : Member y)
    (f : G A → G B → G C) (hf : Continuous (Function.uncurry f))
    (h : ∀ x y, IsEmitter x → IsEmitter y → IsEmitter (f x y)) :
    Member (f x y) := by
  have hxy : (x, y) ∈ closure ({x | IsEmitter x} ×ˢ {y | IsEmitter y}) := by
    rw [closure_prod_eq]
    exact ⟨hx, hy⟩
  change (x, y) ∈ Function.uncurry f ⁻¹' closure {z | IsEmitter z}
  refine closure_minimal ?_ (isClosed_closure.preimage hf) hxy
  intro p hp
  exact subset_closure (h p.1 p.2 hp.1 hp.2)

lemma member_self (hx : Member x) : Emit x (Value.id _) x :=
  extend_one (P := fun x => Emit x (Value.id _) x) hx
    ((isClosed_emit _).preimage (f := fun x => (x, x)) (by fun_prop))
    (fun x hx => hx.1)

lemma member_shift (hx : Member x) (t : ℝ) : Member (shift x t) := by
  apply map_member hx (fun x => shift x t) (by fun_prop)
  rintro x ⟨e, a, b, l, u⟩
  exact ⟨e.shift t, _, _, l.shift t, u.shift t⟩

lemma member_dil [Conical G] (hx : Member x) (t : ℝ) : Member (dil t x) := by
  rcases le_total t 0 with ht | ht
  · rw [dil_nonpos ht]; exact member_zero
  apply map_member hx (dil t) (by fun_prop)
  rintro x ⟨e, a, b, l, u⟩
  exact ⟨e.dil t, _, _, l.dil ht, u.dil ht⟩

lemma member_chord (hx : Member x) {y : G A} (hy : Member y) (t : I) :
    Member (chord x y t) := by
  apply map_member₂ hx hy (fun x y => chord x y t) (by unfold Function.uncurry; fun_prop)
  rintro x y ⟨e, a, b, l, u⟩ ⟨e', c, d, m, v⟩
  exact ⟨e.chord e' _, _, _, l.interpolate m _, u.interpolate v _⟩

lemma member_tensor (hx : Member x) {y : G B} (hy : Member y) :
    Member (x ⊗ₑ y) := by
  apply map_member₂ hx hy tensor continuous_tensor
  rintro x y ⟨e, a, b, l, u⟩ ⟨e', c, d, m, v⟩
  exact ⟨e.prod e', _, _, (l.mono (min_le_left ..)).tensor (m.mono (min_le_right ..)),
    (u.mono (le_max_left ..)).tensor (v.mono (le_max_right ..))⟩

lemma member_iso (hx : Member x) (p : RIso A B) : Member (p.gate.act x) :=
  map_member hx _ p.gate.continuous_act (fun _ h => emitter_iso h p)

variable [ProjLaw G] {z : G (A ×ₑ B)}

lemma emit_quotient (hz : Member z) :
    Emit z (Value.fst A B) (grade z).1 := by
  refine extend_one (P := fun z => Emit z (Value.fst A B) (grade z).1) hz
    ((isClosed_emit _).preimage (continuous_id.prodMk continuous_grade.fst)) ?_
  rintro z ⟨e, a, b, l, u⟩
  exact (disp_nonpos ..).mp
    ((disp_col_grade' (Value.id _) (lower_linear l _ (by intros; rfl)) u).trans e.disp.le)

lemma emit_kernel (hz : Member z) :
    Emit (grade z).2 (Value.inr A B) z := by
  refine extend_one (P := fun z => Emit (grade z).2 (Value.inr A B) z) hz
    ((isClosed_emit _).preimage (continuous_grade.snd.prodMk continuous_id)) ?_
  rintro z ⟨e, a, b, l, u⟩
  have h := disp_row_grade' (Value.inl A B) (Value.inr A B) (lower_linear l _ (by simp)) u
  rw [show (Value.inl A B).row (Value.inr A B) = Value.id _ by funext; simp] at h
  exact (disp_nonpos ..).mp (h.trans e.disp.le)

lemma member_grade1 (hz : Member z) : Member (grade z).1 := by
  apply map_member hz (fun z => (grade z).1) continuous_grade.fst
  intro z hz
  obtain ⟨a, b, l, u⟩ := hz.2
  exact ⟨grade1 _ (emit_quotient (subset_closure hz)), a, b, lower_grade1 l, upper_grade1 u⟩

lemma member_grade2 (hz : Member z) : Member (grade z).2 := by
  apply map_member hz (fun z => (grade z).2) continuous_grade.snd
  intro z hz
  obtain ⟨a, b, l, u⟩ := hz.2
  exact ⟨target2 _ (emit_kernel (subset_closure hz)), a, b, lower_grade2 l, upper_grade2 u⟩

end OAI.NumberTheory.HeckeWeil.Ent.ENProof
