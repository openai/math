module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Edges.Box.Album
import OAI.NumberTheory.Langlands.ED.PencilBasic
import OAI.NumberTheory.Langlands.ED.DomainBasic
import OAI.NumberTheory.Langlands.BlochKato.TP.Edges.Box.Budget
import OAI.NumberTheory.Langlands.ConcreteBasic

/-!
# Maps of extended diagrams
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Edges.Box
open ED ED.Torsion

open scoped Ac

private theorem mono (E : Point) (R : Type) : ClosedArrow (stage E R) Mor.Monic := by
  constructor
  · intro X Y X' Y' u v i j p q h _ e _ hv x y r
    have z : i x = i y := hv (by rw [← Mor.seq_apply, ← Mor.seq_apply, e]; simp [r])
    simpa only [← Mor.seq_apply,h,Mor.aid_apply] using congrArg (fun w => p w) z
  · intro X Y Z X' Y' Z' a b c i j p q l r e f ha hc y v h
    change ShortExactA _ _ at l r
    have w : b (y-v) = 0 := by simp [h]
    have z : p (y-v) = 0 := hc.eq_zero.mp (by rw [← Mor.seq_apply, f]; simp [h])
    obtain ⟨x,hx⟩ := l.exact.exists_of_eq_zero z
    have : x = 0 := ha.eq_zero.mp (r.monic.eq_zero.mp
      (by rw [← Mor.seq_apply, ← e]; simp [hx, w]))
    exact sub_eq_zero.mp (by rw [← hx, this]; simp)

private theorem epi (E : Point) (R : Type) : ClosedArrow (stage E R) Mor.Epic := by
  constructor
  · intro X Y X' Y' u v i j p q _ h _ e hv y
    obtain ⟨x,hx⟩ := hv (j y)
    exact ⟨p x, by rw [← Mor.seq_apply, e, Mor.seq_apply, hx, ← Mor.seq_apply,h]
                   rfl⟩
  · intro X Y Z X' Y' Z' a b c i j p q l r e f ha hc y
    change ShortExactA _ _ at l r
    obtain ⟨z,hz⟩ := hc (q y)
    obtain ⟨v,rfl⟩ := l.epic z
    rw [← Mor.seq_apply, f, Mor.seq_apply] at hz
    obtain ⟨u,hu⟩ := r.exact.exists_of_eq_zero (show q (y - b v) = 0 by simp [hz])
    obtain ⟨x,rfl⟩ := ha u
    rw [← Mor.seq_apply, ← e, Mor.seq_apply] at hu
    exact ⟨i x + v, by simp [hu]⟩

namespace Album

open Point.ac
open scoped Ac

variable {E : Point} {R Γ : Type} [CommRing R] [Algebra K0 R] [Module E.R R]
  [AddCommGroup Γ] [Module ℝ Γ] [Division] [TorsionData]
variable {b : Box E R Γ} {S : Slot E R Γ} {C : I → Γ}
variable {T : Slot E R Γ} {B : I → Γ} {a : b.Album C} {d : b.Album B}

private def toFrame (p : a.Proper S) {U} (g : U ∈ b.band S C) :
    b.Frame S (b.budget C U) :=
  ⟨a.page U, a.put U, p.onto g, p.ker g, p.scale g⟩

private def Resembles {U} (i : Mor (a.page U) (d.page U)) : Prop :=
  ∀ (x : b.W (b.budget C U)) (y : b.W (b.budget B U)), (x:R) = y →
    i (a.put U x) = d.put U y

private theorem one (p : a.Proper S) (q : d.Proper T)
    {U} (g : U ∈ b.band S C) (h : U ∈ b.band T B)
    (w : b.W (b.budget C U) ≤ b.W (b.budget B U))
    (z : S.Z (b.budget C U) ≤ T.Z (b.budget B U)) :
    ∃ i : Mor (a.page U) (d.page U), Resembles i := by
  obtain ⟨i,e⟩ := (toFrame p g).models (toFrame q h) 1 (fun _ _ => by simp)
    (fun _ m => by rw [one_mul]; exact w m)
    (fun _ m => by rw [one_mul]; exact z m)
  exact ⟨i, fun x y h => e x y ((one_mul _).trans h)⟩

private theorem same_epic {d : b.Album C} (q : d.Proper T)
    {U} (h : U ∈ b.band T C)
    (i : Mor (a.page U) (d.page U)) (e : Resembles i) : i.Epic := by
  intro y
  obtain ⟨x,rfl⟩ := q.onto h y
  exact ⟨_,e x x rfl⟩

variable [Lattice Γ] [IsOrderedAddMonoid Γ]

omit [IsOrderedAddMonoid Γ] in
private theorem same_monic (p : a.Proper T) (q : d.Proper T) (t : b.Track T) (h : b.Valid)
    {U} (g : U ∈ b.band T C) (g' : U ∈ b.band T B)
    (m : b.budget C U ≤ b.budget B U)
    (i : Mor (a.page U) (d.page U)) (e : Resembles i) : i.Monic := by
  intro x y r
  obtain ⟨u,hu⟩ := p.onto g (x-y)
  let v : b.W (b.budget B U) := ⟨u,h.mono m u.property⟩
  have z : (v : R) ∈ T.Z (b.budget B U) := (q.ker g' v).mp (by
    rw [← e u v rfl, hu]; simp [r])
  apply sub_eq_zero.mp
  rw [← hu, p.ker g, t.pull m]
  exact ⟨u.property,z⟩

variable [PosSMulMono ℝ Γ] [TorsionLaws] [Division.Laws] [PencilExtension.{0}]

theorem bridge (p : a.Proper S) (q : d.Proper T) (t : b.Track T) (h : b.Valid)
    (r : b.Wide T C)
    (f : b.band T C ⊆ b.band S C)
    (m : C ≤ B) (z : ∀ X, S.Z X ≤ T.Z X) :
    ∃ i : Bridge a.plot d.plot, Coherent T C B i ∧
      (S = T → ∀ U, b.good T C U → Function.Injective (i U)) ∧
      (C = B → ∀ U, b.good T C U → Function.Surjective (i U)) := by
  have w (U) : b.budget C U ≤ b.budget B U := add_le_add_left m _
  have k : b.band T C ⊆ b.band T B := fun U g =>
    ⟨(band_at g).diag, rfl, h.wide (band_at g).wide (w _)⟩
  have l (U) : b.W (b.budget C U) ≤ b.W (b.budget B U) := h.mono (w U)
  let push (U) := Submodule.inclusion (l U)
  have point (U) : ∃ i : Mor (a.page U) (d.page U), U ∈ b.band T C → Resembles i := by
    by_cases g : U ∈ b.band T C
    · obtain ⟨i,e⟩ := one p q (f g) (k g) (l _) ((z _).trans (t.mono (w U)))
      exact ⟨i,fun _ => e⟩
    · exact ⟨0,fun u => (g u).elim⟩
  choose i e using point
  have nat : a.page.Natural d.page (b.band T C) i := by
    intro U V gu gv F
    apply Mor.ext
    intro u
    obtain ⟨x,rfl⟩ := p.onto (f gu) u
    let y : b.W (b.budget C V) := ⟨_, h.carries gu gv F x x.property⟩
    rw [Mor.seq_apply, Mor.seq_apply, p.natural (f gu) (f gv) F x y rfl,
      e _ gv y (push V y) rfl, e _ gu x (push U x) rfl,
      q.natural (k gu) (k gv) F (push U x) (push V y) rfl]
  have dom := h.domain r
  have pp := p.pencil.mono dom.completed (completed_mono f)
  have qq := q.pencil.mono dom.completed (completed_mono k)
  obtain ⟨j,nj,eq⟩ := PencilExtension.full (effective ..) dom pp qq nat
  refine ⟨fun U => linear (j U), ⟨?_, ?_⟩, ?_, ?_⟩
  · intro U V gu gv F _ x
    exact congrArg (fun k : Mor (a.page U) (d.page V) => k x)
      (nj (h.completion.mpr gu) (h.completion.mpr gv) (send U V F))
  · intro w' U A g D e' x y l
    obtain rfl := here_budget g
    have : D = b.budget B U := by rw [e', budget, g.diag, degree_diag]
    clear e'
    subst D
    rw [stamp, stamp, eq U g.band_mem]
    exact e U g.band_mem x y l
  · rintro rfl U gu
    exact PencilExtension.arrow (effective ..) dom pp qq nj _ (mono ..)
      (fun V g => by rw [eq V g]; exact same_monic p q t h g (k g) (w V) _ (e V g))
      U (h.completion.mpr gu)
  · rintro rfl U gu
    exact PencilExtension.arrow (effective ..) dom pp qq nj _ (epi ..)
      (fun V g => by rw [eq V g]; exact same_epic q g _ (e V g)) U (h.completion.mpr gu)

theorem atlas (h : b.Valid) : Nonempty b.Atlas := by
  choose a p using total h
  refine ⟨fun S C => (a S C).plot, ?_, ?_, ?_⟩
  · exact fun t _ g => (p _ _ t g).plot
  · intro S t C B g m
    obtain ⟨i,e,j,-⟩ := bridge (p _ _ t g) (p _ _ t (h.wide g m)) t h g
      (fun _ v => v) m (fun _ => le_rfl)
    exact ⟨i,e,j rfl⟩
  · intro S t C g
    have f : b.band S C ⊆ b.band rect C := fun _ v =>
      ⟨(band_at v).diag, rfl, t.wider (band_at v).wide⟩
    obtain ⟨i,e,-,j⟩ := bridge (p _ _ (.inl rfl) (t.wider g)) (p _ _ t g) t h g
      f le_rfl (fun _ => bot_le)
    exact ⟨i,e,j rfl⟩

end Album

theorem palette [Division] [TorsionData] [TorsionLaws] [Division.Laws]
    [PencilExtension.{0}] : PaletteAPI where
  atlas _ h := Album.atlas h

end OAI.NumberTheory.Langlands.BlochKato.TP.Edges.Box
