module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly.Basic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Cell.CellFacets

/-!
# Ray support certificate for raw increments
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Parapet

open Assembly Model Filter MeasureTheory

variable {p : ℕ} [Fact p.Prime] {N L : Type}

variable {d : Data p N L} {M : Model d}
variable {w v : d.W} {a : Apt N} {C D : Cell Plane} {t s b : ℝ}
variable {x x' : M.A w s} {y y' : M.A w t}
variable {q : Plane}

/-- A finite half-space presentation in price notation. -/
structure Frame (C : Cell Plane) where
  walls : Finset Price
  normal : ∀ f ∈ walls, f.1 ≠ 0
  region_eq : (C : Set Plane) = region walls
  gap : C.IsCentral ∨ ∃ f ∈ walls, 0 < f.2

theorem frame_exists (C : Cell Plane) : Nonempty (Frame C) := by
  classical
  obtain ⟨s,hc,hs,h⟩ := C.exists_facets
  let k (f : Price) : Price := (f.1,-f.2)
  refine ⟨s.image k, Finset.forall_mem_image.mpr hs,?_,?_⟩
  · ext q
    rw [region,Set.mem_ofPred_eq,Finset.forall_mem_image]
    simp [hc,eval,k,← sub_eq_add_neg]
  · by_cases c : C.IsCentral
    · exact .inl c
    obtain ⟨f,hf,hf'⟩ := h c
    exact .inr ⟨_,Finset.mem_image_of_mem k hf,neg_pos.mpr hf'⟩

def Braced (w : d.W) (a : Apt N) (C : Cell Plane) (X : d.Z) : Prop :=
  ¬C.IsCentral ∧ ∃ F : Frame C, ∀ f ∈ F.walls, d.Ray w a X f

variable {X : d.Z}

lemma brace [Law d] [Good M] (hx : d.Compact w X)
    (hc : ¬C.IsCentral) (ho : (M.cuts w s a).On C (M.val w s X)) :
    Braced w a C X := by
  obtain ⟨F⟩ := frame_exists C
  exact ⟨hc,F,(Good.on_val hx s a C F.walls F.normal F.region_eq F.gap).mp ho⟩

lemma Braced.strict (h : Braced w a C X) (b : ℝ) :
    ∃ g, d.Secured w a X g ∧ b < g.2 := by
  obtain ⟨hc,F,h⟩ := h
  obtain ⟨f,hf,hp⟩ := F.gap.resolve_left hc
  obtain ⟨k,hk⟩ := h f hf
  obtain ⟨t,ht,ht'⟩ := exists_gt (max 0 ((b-k.2)/f.2)) |>.imp fun _ => max_lt_iff.mp
  exact ⟨_,hk t ht.le,show b < k.2 + t*f.2 by linarith [(div_lt_iff₀ hp).mp ht']⟩

lemma Braced.increment [CoreLaw d] (h : Braced w a C X) (hx : d.Live w s X)
    {f g : Price} (hg : d.Secured w a X g) {r : ℝ}
    (hr : ∫⁻ q in C, ENNReal.ofReal (eval f q - eval g q) ∂(Λ Plane) < ENNReal.ofReal r) :
    ∃ v, d.Cost w v r ∧ d.Secured v a X f := by
  obtain ⟨k,hk,hk'⟩ := h.strict f.2
  obtain ⟨_,F,h⟩ := h
  exact CoreLaw.increment hx F.normal h f hg ⟨k,hk,hk'.le⟩ (F.region_eq ▸ hr)

end Parapet

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
