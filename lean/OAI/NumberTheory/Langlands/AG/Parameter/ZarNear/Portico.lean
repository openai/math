module

public import OAI.NumberTheory.Langlands.AG.VDivBasic
public import OAI.NumberTheory.Langlands.Fpqc
public import OAI.NumberTheory.Langlands.AG.Limits

/-!
# A Zariski covering condition near the special locus

This weak hypothesis lets us form a roof over the special locus from a
"roof near the special locus". In addition it lets us pull vertical
divisors (proved separately).
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.AG.Parameter

open Space _root_.CategoryTheory

variable {k : Type} [CommRing k] {X Y U : Space k} {G : GD X}

/-- Locally surjective near all zeroes of the parameter. -/
def ZarNear (t : Parameter G) (src : U ⟶ X) : Prop :=
  ∀ ⦃A⦄ (x : X A) (p : PrimeSpectrum A), t.val x ∈ p.asIdeal →
    Near p fun f => ∃ u, src.app u = X.map f x

namespace ZarNear
variable {t : Parameter G} {src : U ⟶ X} (h : t.ZarNear src)

lemma id (t : Parameter G) : t.ZarNear (𝟙 X) :=
  fun _ _ _ _ => .of_forall fun _ => ⟨_, rfl⟩

include h

lemma local_lift {A : CommAlgCat.{0} k} [IsLocalRing A] {x : X A} (hx : ¬ IsUnit (t.val x)) :
    ∃ u, src.app u = x := by
  obtain ⟨s,hs,v⟩ := h x (IsLocalRing.closedPoint _) hx
  simpa using v (𝟙 A) (IsLocalRing.notMem_maximalIdeal.mp hs)

lemma base {H : GD Y} (s : Parameter H) (f : Y ⟶ X)
    (hf : ∀ {A} (y : Y A), t.val (f.app y) = s.val y) : s.ZarNear (pb.fst f src) := by
  intro A y p hp
  refine (h (f.app y) p (by rwa [hf])).mono ?_
  rintro B g ⟨u,hu⟩
  exact ⟨⟨(_,u), (f.naturality g y).trans hu.symm⟩, rfl⟩

lemma special (f : Y ⟶ X) (hf : ∀ {A} (y : Y A), t.val (f.app y) = 0) :
    ZarSurj (pb.fst f src) := by
  intro A y p
  refine (h (f.app y) p (by rw [hf]; exact p.asIdeal.zero_mem)).mono ?_
  rintro B g ⟨u,hu⟩
  exact ⟨⟨(_,u), (f.naturality g y).trans hu.symm⟩, rfl⟩

end ZarNear
end OAI.NumberTheory.Langlands.AG.Parameter
