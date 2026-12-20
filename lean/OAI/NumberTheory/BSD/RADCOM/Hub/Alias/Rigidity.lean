module
public import OAI.NumberTheory.BSD.RADCOM.Hub.Alias.Supported

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map.Alias

open Ob Arr Filter

-- Keep uniform hypotheses.
set_option linter.unusedSectionVars false

variable {C D : Sheet} [C.Ab] [C.Tensor] [C.Tag] [D.Ab] [D.Tensor] [D.Tag]
  [C.StrictZero] [D.StrictZero] [C.Biexact]
variable {I : Type 1} (l : Filter I) (F : I → C.Map D) (H : C.Map D)
  [∀ i, (F i).Total] [∀ i, (F i).PP] [∀ i, (F i).Sym]
  [H.Total] [H.PP] [H.Sym] [H.Strict]

variable [∀ i, (F i).Strict] {A : Type 1}

/-- Eventual comparisons on anchors, including cut preservation. -/
structure Test (X : A → C.Ob) (e : I → A → D.Arr) : Prop where
  isIso (a) : ∀ᶠ i in l, (e i a :ₒ (F i).ob (X a) ⟶ H.ob (X a)) ∧ (e i a).Iso
  cut {a U} : U ≤ (X a).full → ∀ᶠ i in l, (e i a).map ((F i).cut U) = H.cut U
  one : ∃ a, X a = 1 ∧ ∀ᶠ i in l, e i a = 1
  plus (a b) : ∃ c, X c = X a ⊞ X b ∧ ∀ᶠ i in l, e i c = e i a ⊞ e i b
  mul (a b) : ∃ c, X c = X a * X b ∧ ∀ᶠ i in l, e i c = e i a * e i b
  spans (Y) : ∃ a K j p, (j :ₒ K ⟶ X a) ∧ j.Mono ∧ (p :ₒ K ⟶ Y) ∧ p.Epi

namespace Test
variable {l F H} {X : A → C.Ob} {e : I → A → D.Arr} (t : Test l F H X e)

include t

theorem anchor (a : A) :
    ∃ x : Links F, (∀ i, (x i).src = X a) ∧ ∀ᶠ i in l, (x i).iso = e i a := by
  apply exists_family (F := F) (P := fun i z => z.iso = e i a)
  filter_upwards [t.isIso a] with i h
  exact ⟨⟨_, _, by wt, _, h.1, h.2⟩, rfl, rfl⟩

def basis : Basis l F H where
  Base Y y := (∀ i, (y i).src = Y) ∧ ∃ a, X a = Y ∧ ∀ᶠ i in l, (y i).iso = e i a
  pass := by
    rintro _ y ⟨s, a, rfl, h⟩
    refine ⟨⟨s, ?_⟩, ?_⟩
    · filter_upwards [h, t.isIso a] with i p q
      rw [← Link.tgt_iso, p, q.1.tgt]
    · intro U u
      filter_upwards [h, t.cut u] with i p q
      have := s i; rwₒ [Link.cut_eq, p, q]
  one := by
    obtain ⟨a, u, v⟩ := t.one
    refine ⟨fun i => by wt, a, u, ?_⟩
    filter_upwards [v] with i p
    rw [p, Link.iso_one, unit_eq_one]
  plus := by
    rintro _ _ x y ⟨s, a, rfl, h⟩ ⟨u, b, rfl, k⟩
    obtain ⟨c, v, w⟩ := t.plus a b
    refine ⟨?_, c, v, ?_⟩
    · intro i; rw [Link.src_plus, s, u]
    filter_upwards [h, k, w] with i p q r
    rwₒ [Link.iso_plus, addator_eq_id, comp_id, p, q, r]
  mul := by
    rintro _ _ x y ⟨s, a, rfl, h⟩ ⟨u, b, rfl, k⟩
    obtain ⟨c, v, w⟩ := t.mul a b
    refine ⟨?_, c, v, ?_⟩
    · intro i; rw [Link.src_mul, s, u]
    filter_upwards [h, k, w] with i p q r
    rwₒ [Link.iso_mul, split_id, comp_id, p, q, r]
  spans Y := by
    obtain ⟨a, _, _, _, h⟩ := t.spans Y
    obtain ⟨_, s, k⟩ := t.anchor a
    exact ⟨_, _, _, _, _, ⟨s, a, rfl, k⟩, h⟩

theorem rigidity [C.FreeShape] :
    ∃ (G : I → C.Map D) (_ : ∀ i, (G i).Total) (_ : ∀ i, (G i).PP)
        (_ : ∀ i, (G i).Sym) (_ : ∀ i, (G i).Strict) (α : ∀ i, (F i).Trans (G i)),
      (∀ i, (α i).IsIso) ∧ (∀ i, (α i).Monoidal) ∧
      (∀ f, ∀ᶠ i in l, (G i).arr f = H.arr f) ∧
      ∀ a, ∀ᶠ i in l, (α i).app (X a) = e i a := by
  obtain ⟨s, k, p⟩ := t.basis.exists_section
  refine ⟨fun i => (s i).replace, fun _ => inferInstance, fun _ => inferInstance,
    fun _ => inferInstance, fun i => (s i).strict (k i), fun i => (s i).compare,
    fun i => (s i).isIso_compare, fun i => (s i).monoidal_compare, ?_, ?_⟩
  · intro f
    have o : f :ₒ f.src ⟶ f.tgt := by wt
    filter_upwards [(p _).arr (p _) o] with i h
    rwₒ [Section.replace_arr _ o, h]
  · intro a
    obtain ⟨x, u, v⟩ := t.anchor a
    have q : t.basis.Supported (X a) x := t.basis.supported ⟨u, a, rfl, v⟩
    filter_upwards [(p _).unique q, v] with i h g
    rwₒ [Section.compare_app, h, g]

omit t in
theorem rigidity_pure [C.FreeShape] (i : I) (t : Test (pure i) F H X e) :
    ∃ α : (F i).Trans H, α.IsIso ∧ α.Monoidal ∧ ∀ a, α.app (X a) = e i a := by
  obtain ⟨G, _, _, _, _, α, r, m, p, q⟩ := t.rigidity
  have g : G i = H := ext_total p
  obtain ⟨β, b⟩ : ∃ β : (G i).Trans H, β.IsId := by
    rw [g]; exact ⟨_, Trans.isId_refl _⟩
  refine ⟨_, b.isIso.comp (r i), b.monoidal_strict.comp (m i), fun a => ?_⟩
  rwₒ [Trans.comp_app, b.app, id_comp]
  exact q a

end Test

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map.Alias
