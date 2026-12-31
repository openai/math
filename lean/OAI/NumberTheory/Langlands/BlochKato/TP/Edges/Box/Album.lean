module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Edges.Box.Draw
import OAI.NumberTheory.Langlands.ED.DomainBasic
import OAI.NumberTheory.Langlands.BlochKato.TP.Edges.Box.Budget

/-!
# Drawing an extended diagram
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Edges.Box
open ED ED.Torsion

open Point.ac
open scoped Ac

variable {E : Point} {R Γ : Type} [CommRing R] [Algebra K0 R] [Module E.R R]
  [AddCommGroup Γ] [Module ℝ Γ] [Division] [TorsionData]
variable {b : Box E R Γ} {S : Slot E R Γ} {C : I → Γ}

structure Album (b : Box E R Γ) (C : I → Γ) where
  page : Diagram I (E.ac K0 R)
  put (U : Wid) : b.W (b.budget C U) →ₗ[E.R] El (page U)
  p : Polar

namespace Album

structure Proper (a : b.Album C) (S) : Prop where
  wide : b.Wide S C
  pencil : IsPencil (stage E R) (completed (b.band S C)) a.page
  laws : (draw a.page a.p).Laws (b.good S C)
  onto {U} (g : U ∈ b.band S C) : Function.Surjective (a.put U)
  ker {U} (g : U ∈ b.band S C) (x : b.W (b.budget C U)) :
    a.put U x = 0 ↔ (x : R) ∈ S.Z (b.budget C U)
  scale {U} (g : U ∈ b.band S C) (c : K0) (x : b.W (b.budget C U)) :
    ∃ y : b.W (b.budget C U), (y : R) = c • (x : R) ∧
      a.put U y = scalar c _ (a.put U x)
  natural {U V} (gu : U ∈ b.band S C) (gv : V ∈ b.band S C)
    (f : Division.Arrow U V) (x : b.W (b.budget C U)) (y : b.W (b.budget C V))
    (e : b.sound f * x = (y : R)) : a.page.map f (a.put U x) = a.put V y

def plot (a : b.Album C) : b.Plot where
  toCanvas := draw a.page a.p
  stamp U A := by
    classical
    exact if h : A = b.budget C U then h.symm ▸ a.put U else 0

set_option backward.isDefEq.respectTransparency.types false in
theorem stamp (a : b.Album C) (U) :
    a.plot.stamp U (b.budget C U) = a.put U := by simp [plot]

omit [Division] [TorsionData] in
theorem here_budget {d U A} (g : b.At S C d U A) : A = b.budget C U := by
  rw [budget, g.diag, degree_diag]; exact g.shift

theorem Proper.plot [TorsionLaws] {a : b.Album C} (p : a.Proper S) :
    Box.Proper S C a.plot where
  toLaws := p.laws
  wide := p.wide
  onto {d U A} h := by rw [here_budget h, stamp]; exact p.onto h.band_mem
  ker {d U A} h x := by
    obtain rfl := here_budget h
    rw [stamp]; exact p.ker h.band_mem x
  action {d U A} hu {e V B} hv {f} hf u v he := by
    obtain rfl := here_budget hu
    obtain rfl := here_budget hv
    rw [stamp, stamp]
    apply p.natural hu.band_mem hv.band_mem (send U V f)
    have ed : degree U = d := by rw [hu.diag, degree_diag]
    have ee : degree V = e := by rw [hv.diag, degree_diag]
    rw [sound, ed, ee, eval_send hf]
    exact he

variable [Lattice Γ] [IsOrderedAddMonoid Γ] [PosSMulMono ℝ Γ]
  [TorsionLaws] [Division.Laws] [PencilExtension.{0}]

theorem create (h : b.Valid) (t : b.Track S) (g : b.Wide S C) :
    ∃ a : b.Album C, a.Proper S := by
  obtain ⟨s⟩ := h.split t C
  obtain ⟨A,pencil,i,j,m,-,inv⟩ :=
    PencilExtension.lift (effective E R) (s.pencil h t g)
  have up : Upper (completed (b.band S C)) :=
    Upper.of_down (h.domain g).nonempty (fun _ hu => h.beneath (band_at hu).good)
  obtain ⟨p,l⟩ := draw_laws pencil up (subset_completed (here g).band_mem)
  rw [show (fun x => x ∈ completed (b.band S C)) = b.good S C from
    funext fun _ => propext h.completion] at l
  refine ⟨⟨A, fun U => (linear (i U)).comp (s.frame U).put, p⟩,
    g,pencil,l,?_,?_,?_,?_⟩
  · intro U gu x
    obtain ⟨y,ey⟩ := (s.frame U).onto (j U x)
    refine ⟨y, ?_⟩
    change i U ((s.frame U).put y) = x
    rw [ey, ← Mor.seq_apply, (inv U gu).2]
    rfl
  · intro U gu x
    rw [← (s.frame U).ker x]
    change i U ((s.frame U).put x) = 0 ↔ _
    constructor
    · intro e
      change aid (s.diagram U) ((s.frame U).put x) = 0
      rw [← (inv U gu).1, Mor.seq_apply, e]
      simp
    · intro e; rw [e]; simp
  · intro U gu c x
    obtain ⟨y,ey,cy⟩ := (s.frame U).scale c x
    refine ⟨y, ey, ?_⟩
    change i U ((s.frame U).put y) = _
    rw [cy, ← Mor.seq_apply, scalar_natural]
    rfl
  · intro U V gu gv f x y e
    change A.map f (i U ((s.frame U).put x)) = _
    rw [← Mor.seq_apply, ← m gu gv, Mor.seq_apply]
    exact congrArg (fun z => i V z) (s.models gu gv f x y e)

theorem total (h : b.Valid) (S : Slot E R Γ) (C : I → Γ) :
    ∃ a : b.Album C, b.Track S → b.Wide S C → a.Proper S := by
  by_cases hz : b.Track S ∧ b.Wide S C
  · obtain ⟨a,p⟩ := create h hz.1 hz.2
    exact ⟨a, fun _ _ => p⟩
  · exact ⟨
      { page := ⟨fun _ => 0, fun _ => 0⟩
        put := fun _ => 0
        p := ⟨fun _ _ => 0, fun _ _ => rfl, fun _ _ _ => (zero_add _).symm⟩ },
      fun t g => (hz ⟨t,g⟩).elim⟩

end Album
end OAI.NumberTheory.Langlands.BlochKato.TP.Edges.Box
