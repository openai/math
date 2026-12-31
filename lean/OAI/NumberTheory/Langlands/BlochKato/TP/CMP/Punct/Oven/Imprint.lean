module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Oven.Row
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Constant

/-!
# Representing boxes via constant transfers
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
namespace Oven

open Studio Function

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] (F : Oven K)
  {A B : Finset ℕ} {i j : ℕ} {c d e : Paint K} {a b : ℝ}

open scoped Classical
open Return

/-- Send the transfer of a module through the pot via a realization. -/
@[no_expose] def imprint {Z : Type} [AddCommGroup Z] [Module F.E.R Z]
    (f : Z →ₗ[F.E.R] F.F.A) (h : shadow F.T f.range ≤ F.steps.dom) :
    Obj F.T Z →ₗ[F.target.R] F.Y :=
  F.steps.pot.send.comp ((map F.T f).codRestrict _
    (fun z => h (by rw [shadow_range]; exact ⟨z,rfl⟩)))

section
variable {Z : Type} [AddCommGroup Z] [Module F.E.R Z] {W : Type} [AddCommGroup W] [Module F.E.R W]
    (f : Z →ₗ[F.E.R] F.F.A) (h : shadow F.T f.range ≤ F.steps.dom)

theorem imprint_range : (F.imprint f h).range = F.steps.pass (shadow F.T f.range) := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    refine ⟨_, ?_, rfl⟩
    change map F.T f x ∈ shadow F.T f.range
    rw [shadow_range]
    exact ⟨x,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    change x.val ∈ shadow F.T f.range at hx
    rw [shadow_range] at hx
    obtain ⟨z,e⟩ := hx
    exact ⟨z,congrArg F.steps.pot.send (Subtype.ext e)⟩

theorem imprint_pass {p : Submodule F.target.R F.raw} {x}
    (hp : map F.T f x ∈ p) : F.imprint f h x ∈ F.steps.pass p :=
  ⟨_,hp,rfl⟩

theorem imprint_zero (x) : F.imprint f h x = 0 ↔ map F.T f x ∈ F.steps.core :=
  F.steps.pot.zero _

theorem imprint_more (g : W →ₗ[F.E.R] F.F.A) (k : shadow F.T g.range ≤ F.steps.dom)
    (e : Z →ₗ[F.E.R] W) (hg : ∀ x, f x = g (e x)) (x) :
    F.imprint f h x = F.imprint g k (map F.T e x) :=
  congrArg F.steps.pot.send (Subtype.ext
    (show map F.T f x = _ by rw [show f = g.comp e from LinearMap.ext hg, map_comp]; rfl))

end

variable {F}

/-- Fixed-box cover. -/
def plate (h : F.Good A (fun _ => d)) :=
  F.imprint (F.V A d).subtype (by rw [Submodule.range_subtype]; exact h.dom)

theorem plate_range (h : F.Good A (fun _ => d)) :
    (plate h).range = F.box A (fun _ => d) := by
  rw [plate,imprint_range,Submodule.range_subtype]; rfl

theorem plate_zero (h : F.Good A (fun _ => d)) (x) :
    plate h x = 0 ↔ map F.T (F.V A d).subtype x ∈ F.fog A (fun _ => d) := by
  rw [plate,imprint_zero]
  have l := F.steps.reflects h.pad
  exact ⟨fun g => l.back ⟨show _ ∈ shadow F.T (F.V A d) by
    rw [shadow_inc]; exact ⟨x,rfl⟩,g⟩, fun g => l.inker g⟩

theorem plate_more (h : F.Good A (fun _ => d)) (k : F.Good B (fun _ => e))
    (p : F.V A d ≤ F.V B e) (x) :
    plate h x = plate k (map F.T (Submodule.inclusion p) x) := by
  rw [plate,plate]
  exact F.imprint_more _ _ _ _ (Submodule.inclusion p) (fun _ => (Submodule.coe_inclusion p _).symm) x

/-- Every pass from a submodule is represented by a plate with transferred support there. -/
theorem plate_cover (h : F.Good A (fun _ => d)) {q} (s : q ≤ F.sheet A (fun _ => d))
    {y} (hy : y ∈ F.steps.pass q) :
    ∃ x, map F.T (F.V A d).subtype x ∈ q ∧ plate h x = y := by
  rcases hy with ⟨z,hz,rfl⟩
  have eq : z.val ∈ shadow F.T (F.V A d) := s hz
  rw [shadow_inc] at eq
  obtain ⟨x,e⟩ := eq
  exact ⟨x,by rw [e]; exact hz, congrArg F.steps.pot.send (Subtype.ext e)⟩

variable (F)

abbrev homebase := F.F.W 0

theorem W_here (hd : 0 ≤ d) : F.homebase ≤ F.V A d :=
  (F.V_empty 0).ge.trans (F.V_mono (Finset.empty_subset _) hd)

/-- Nominal module at the empty page. -/
def title :=
  F.imprint F.homebase.subtype (by
    rw [Submodule.range_subtype,homebase,← F.V_empty]
    exact F.row_empty.zero.dom)

theorem title_range : F.title.range = F.box ∅ 0 := by
  rw [title,imprint_range,Submodule.range_subtype, homebase,← F.V_empty]
  rfl

theorem title_more (h : F.Good A (fun _ => d)) (hd : 0 ≤ d) (x) :
    F.title x = plate h (map F.T (Submodule.inclusion (F.W_here hd)) x) :=
  F.imprint_more _ _ _ _ _ (fun _ => rfl) _

theorem title_injective : Injective F.title := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  rw [title,imprint_zero] at hx
  let f := map F.T F.homebase.subtype
  have hf : f x ∈ F.sheet ∅ 0 := by
    change _ ∈ shadow F.T (F.V ∅ 0)
    rw [F.V_empty, shadow_inc]
    exact ⟨_,rfl⟩
  have g : f x ∈ shadow F.T (F.pocket ∅ 0 ∅ 0) :=
    F.fog_le 0 ((F.steps.reflects F.row_empty.zero.pad).back ⟨hf,hx⟩)
  rw [F.pocket_empty, shadow_bot, Submodule.mem_bot] at g
  have ker : shadow F.T F.homebase.subtype.ker = f.ker :=
    F.T.submodule_ker _
  rw [Submodule.ker_subtype,shadow_bot] at ker
  exact (LinearMap.ker_eq_bot'.mp ker.symm) x g

end Oven
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
