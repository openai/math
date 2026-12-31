module

public import OAI.NumberTheory.Langlands.LatticeModifications.Narrow
import OAI.NumberTheory.Langlands.DG.DMap.DMapExact
import OAI.NumberTheory.Langlands.AbelSbBasic

/-! Descending quotient arrows through a shining light. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open _root_.CategoryTheory DG
open LatticeModifications Filter Probe

open scoped Ac

variable {M : Metal} {X Y : M.C.Obj}

/-- Arrow in the coefficient heart, epic there (formulated by a kernel triangle). -/
structure Pours (M : Metal) {X Y : M.C.Obj} (f : X ⟶ Y) : Prop where
  src : M.ok X
  tgt : M.ok Y
  ker : ∃ Z, ∃ i : Z ⟶ X, M.ok Z ∧ M.C.triCat.tri i f

variable {f : X ⟶ Y}

theorem Pours.fiber (p : Pours M f) {Z} {i : Z ⟶ X} (t : M.C.triCat.tri i f) : M.ok Z := by
  obtain ⟨_,_,g,s⟩ := p.ker
  obtain ⟨e,_⟩ := t.fiber_iso s
  exact ⟨M.price.high_iso g.1 e.symm, M.price.low_iso g.2 e.symm⟩

theorem Pours.cancel (p : Pours M f) {Z} (z : M.ok Z)
    {u v : Y ⟶ Z} (eq : f ≫ u = f ≫ v) : u = v := by
  obtain ⟨K,i,k,t⟩ := p.ker
  let a : M.heart := ⟨_,k⟩
  let b : M.heart := ⟨_,p.src⟩
  let c : M.heart := ⟨_,p.tgt⟩
  let d : M.heart := ⟨_,z⟩
  have h : ShortExactA (.heart i : Mor a b) (.heart f : Mor b c) := Cuts.shortExact_iff.mpr t
  have e : (.heart u : Mor c d) = .heart v := h.epic.cancel.mp (Mor.unheart_inj eq)
  exact congrArg Mor.unheart e

section
variable {ι σ : Type} [Fintype σ] {d : σ → ℕ}
  {L : Lab ι} {s : Lab.Stencil σ ι}
  {C : DGCat.{0}} [Stable C] {p : (ι → ℂ) → Price C.triCat}
  {j : Light C M d} {r : ℝ} [PricingAPI] [PrismLaw]
  {A B D : C.Obj}
  (sh : Light.Shines j L s p r) (m : M.Good) (c : s.Covers L)

include sh m c

/-- Extending an arrow across a sensor is a local question at sufficiently high tests.
To check existence we use the triangle fiber; the epic hypothesis ensures that this
fiber too is eventually positive, allowing application of detection. -/
theorem desc {q : A ⟶ B} {g : A ⟶ D}
    (h : ∀ᶠ t in atTop, Pours M ((j.eval t).map q) ∧ M.ok ((j.eval t).obj D) ∧
      ∃ u, (j.eval t).map q ≫ u = (j.eval t).map g) :
    ∃! v, q ≫ v = g := by
  have b : j.Lit B := h.mono fun _ hx => hx.1.tgt
  have d' : j.Lit D := h.mono fun _ hx => hx.2.1
  have e (t) : Exact (j.eval t) := by intro _ _ _ _ _ s; exact eval_exact _ _ _ _ (j.exact s)
  obtain ⟨K,i,s⟩ := C.triCat.fiber q
  have k : j.Lit K := h.mono fun t hx => hx.1.fiber (e t s)
  have ig : i ≫ g = 0 := by
    refine sh.detect m c k d' (h.mono ?_)
    rintro t ⟨_,_,u,hu⟩
    erw [Functor.map_comp,← hu,← Category.assoc,(e t s).comp,Limits.zero_comp,(e t).map_zero]
  obtain ⟨v,hv⟩ := s.desc ig
  refine ⟨v,hv,fun w hw => sh.detect m c b d' (h.mono fun t hx => hx.1.cancel hx.2.1 ?_)⟩
  erw [← Functor.map_comp,← Functor.map_comp,hv,hw]

end

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
