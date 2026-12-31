module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Edges.Box.Frame
public import OAI.NumberTheory.Langlands.BlochKato.TP.Edges.Box.Domain
import OAI.NumberTheory.Langlands.ED.Torsion.TorsionBasic
import OAI.NumberTheory.Langlands.ED.DomainBasic

/-!
# Split diagram
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Edges.Box
open ED ED.Torsion

open scoped Ac

def stage (E : Point) (R : Type) : Target (E.ac K0 R) :=
  ⟨Point.ac.scalar, ShortExactA⟩

theorem effective (E : Point) (R : Type) : (stage E R).Effective where
  scalar_add := Point.ac.scalar_add
  scalar_mul := Point.ac.scalar_mul
  scalar_one := Point.ac.scalar_one
  natural a _ _ f := Point.ac.scalar_natural a f
  realization := ⟨{
    cat := E.ac K0 R
    j := AF.id _
    bijective := fun _ _ => Function.bijective_id
    short_iff := fun _ _ => Iff.rfl
    retract := fun _ _ _ => ⟨_,⟨IsoA.refl _⟩⟩
    ext_or_ker := .inl (fun _ _ _ => ⟨_,⟨IsoA.refl _⟩⟩)
  }⟩

variable {E : Point} {R Γ : Type} [CommRing R] [Algebra K0 R] [Module E.R R]
  [AddCommGroup Γ] [Module ℝ Γ] [Division] [TorsionData]
variable {b : Box E R Γ} {S : Slot E R Γ} {C : I → Γ}

def sound (b : Box E R Γ) {U V : Wid} (f : Division.Arrow U V) : R :=
  b.wall.actor (degree V - degree U) (arEval f)

structure Split (b : Box E R Γ) (S : Slot E R Γ) (C : I → Γ) where
  frame (U : Wid) : b.Frame S (b.budget C U)
  map {U V} : Division.Arrow U V → Mor (frame U).X (frame V).X
  models {U V} (hu : U ∈ b.band S C) (hv : V ∈ b.band S C)
    (f : Division.Arrow U V) :
    (frame U).Models (frame V) (b.sound f) (map f)

@[instance_reducible]
def Split.diagram (a : b.Split S C) : Diagram I (E.ac K0 R) :=
  ⟨fun U => (a.frame U).X, a.map⟩

variable [Lattice Γ] [TorsionLaws] [Division.Laws] {U V : Wid}

omit [Lattice Γ] [Division.Laws] in
theorem eval_diag (hu : U ∈ b.band S C) (hv : V ∈ b.band S C)
    (f : Division.Arrow U V) :
    arEval f ∈ gamma (Width.diag (degree V - degree U)) := by
  apply test_diag
  rw [← (band_at hu).diag, ← (band_at hv).diag]
  exact arEval_mem f

namespace Valid
variable (h : b.Valid)
include h

theorem carries (hu : U ∈ b.band S C) (hv : V ∈ b.band S C) (f : Division.Arrow U V) :
    ∀ x ∈ b.W (b.budget C U), b.sound f * x ∈ b.W (b.budget C V) :=
  fun _ => h.supports.switch (band_at hu) (band_at hv) (arEval_mem f)

theorem actor_equiv {d} {f} (hf : f ∈ gamma (Width.diag d)) :
    E.Equivar (b.wall.actor d f * ·) := by
  refine diag_ind hf ?_ ?_
  · intro x hx y hy z hz
    rw [actor_sep]
    simp only [mul_assoc]
    exact (h.equiv 0 _ _ hx).comp ((h.equiv 1 _ _ hy).comp (h.equiv 2 _ _ hz))
  · intro u v ih jh
    rw [map_add]
    simp only [add_mul]
    exact Point.equivar_add.comp (ih.prodMk jh)

theorem split (t : b.Track S) (C) : Nonempty (b.Split S C) := by
  let a (U) := (t.frame h (b.budget C U)).some
  have lift (U V) (f : Division.Arrow U V) :
      ∃ g, U ∈ b.band S C → V ∈ b.band S C → (a U).Models (a V) (b.sound f) g := by
    by_cases hu : U ∈ b.band S C
    · by_cases hv : V ∈ b.band S C
      · obtain ⟨g,hg⟩ := (a U).models (a V) (b.sound f) (h.actor_equiv (eval_diag hu hv f))
          (h.carries hu hv f)
          (fun _ => (t.supports h).switch (band_at hu) (band_at hv) (arEval_mem f))
        exact ⟨g,fun _ _ => hg⟩
      exact ⟨0,fun _ e => (hv e).elim⟩
    exact ⟨0,fun e => (hu e).elim⟩
  choose g hg using lift
  exact ⟨⟨a,g _ _,fun hu hv f => hg _ _ f hu hv⟩⟩

omit [TorsionLaws] [Division.Laws] in
private theorem solo (i : I) (f : P → K0) :
    b.wall.actor (Pi.single i 2) (fun p => f (p i)) = (b.mark i).eval 2 f := by
  fin_cases i
  · simpa [sep_def,h.regY.one,h.regZ.one] using!
      actor_sep b.wall (Pi.single 0 2) f 1 1
  · simpa [sep_def,h.regX.one,h.regZ.one] using!
      actor_sep b.wall (Pi.single 1 2) 1 f 1
  · simpa [sep_def,h.regX.one,h.regY.one] using!
      actor_sep b.wall (Pi.single 2 2) 1 1 f

end Valid

omit [Lattice Γ] [TorsionLaws] [Division.Laws] [Division] [TorsionData] in
theorem axis_degree (hu : U ∈ b.band S C) (i) :
    degree (U + ED.axis i) = degree U + Pi.single i 2 := by
  conv => lhs; rw [(band_at hu).diag, axis_eq_diag, ← Width.diag_add]
  rw [degree_diag]

omit [Lattice Γ] [TorsionLaws] [Division.Laws] [Division] [TorsionData] in
theorem axis_budget (hu : U ∈ b.band S C) (i) :
    b.budget C (U + ED.axis i) = b.budget C U + b.cost i 2 := by
  unfold budget
  rw [axis_degree hu,b.toll_add,b.toll_single]
  push_cast
  rw [add_assoc]

namespace Valid
variable (h : b.Valid)
include h

omit [Division.Laws] in
private theorem s (hu : U ∈ b.band S C) (i) :
    b.sound (Division.s U i) = b.ink i false := by
  rw [sound,axis_degree hu,add_sub_cancel_left,ink, ← h.solo]
  exact congrArg _ (funext (TorsionLaws.eval_s _ _))

omit [Division.Laws] in
private theorem t (hu : U ∈ b.band S C) (i) :
    b.sound (Division.t U i) = b.ink i true := by
  rw [sound,axis_degree hu,add_sub_cancel_left,ink, ← h.solo]
  exact congrArg _ (funext (TorsionLaws.eval_t _ _))

theorem sound_seq {G} (hu : U ∈ b.band S C) (hv : V ∈ b.band S C)
    (hg : G ∈ b.band S C) (f : Division.Arrow U V) (g : Division.Arrow V G) :
    b.sound (Division.comp f g) = b.sound g * b.sound f := by
  unfold sound
  rw [TorsionLaws.eval_comp, mul_comm, ← actor_mul _ h.regX h.regY h.regZ
    (eval_diag hv hg g) (eval_diag hu hv f), sub_add_sub_cancel]

end Valid

namespace Split
variable (a : b.Split S C) (h : b.Valid)

include h

theorem pencil [IsOrderedAddMonoid Γ] [PosSMulMono ℝ Γ]
    (t : b.Track S) (g : b.Wide S C) :
    IsPencil (stage E R) (b.band S C) a.diagram where
  domain := h.domain g
  id U hu := by
    change a.map _ = _
    apply Mor.ext
    intro z
    obtain ⟨x,rfl⟩ := (a.frame U).onto z
    apply a.models hu hu _ x x
    rw [sound,sub_self,TorsionLaws.eval_id,h.actor_one,one_mul]
  comp := by
    intro U V G hu hv hg f g
    change a.map _ = a.map f ≫ₐ a.map g
    apply Mor.ext
    intro v
    obtain ⟨x,rfl⟩ := (a.frame U).onto v
    let y := Subtype.mk _ (h.carries hu hv f _ x.property)
    let z := Subtype.mk _ (h.carries hv hg g _ y.property)
    rw [Mor.seq_apply, a.models hu hv f x y rfl, a.models hv hg g y z rfl]
    apply a.models hu hg
    rw [h.sound_seq hu hv hg,mul_assoc]
  add := by
    intro U V hu hv f g
    change a.map _ = a.map f + a.map g
    apply Mor.ext
    intro v
    obtain ⟨x,rfl⟩ := (a.frame U).onto v
    let y := Subtype.mk _ (h.carries hu hv f _ x.property)
    let z := Subtype.mk _ (h.carries hu hv g _ x.property)
    rw [Mor.add_apply,a.models hu hv f x y rfl,a.models hu hv g x z rfl, ← map_add]
    apply a.models hu hv
    rw [sound,map_add,map_add,add_mul]
    rfl
  scalar U hu c := by
    change a.map _ = Point.ac.scalar c _
    apply Mor.ext
    intro v
    obtain ⟨x,rfl⟩ := (a.frame U).onto v
    obtain ⟨y,e,q⟩ := (a.frame U).scale c x
    rw [← q]
    apply a.models hu hu
    rw [sound,map_smul,map_smul,sub_self,TorsionLaws.eval_id,h.actor_one,smul_mul_assoc,
      one_mul,e]
  pencil U hu i := by
    have hv := (h.domain g).axis hu i
    have hg := (h.domain g).axis hv i
    exact Frame.short (a.frame U) (a.frame _) (a.frame _) t h i
      (axis_budget hu i) (axis_budget hv i)
      (band_at hu).wide (band_at hv).wide (band_at hg).wide
      ((h.s hu i) ▸ a.models hu hv (Division.s U i))
      ((h.t hu i) ▸ a.models hu hv (Division.t U i))
      ((h.s hv i) ▸ a.models hv hg (Division.s _ i))
      ((h.t hv i) ▸ a.models hv hg (Division.t _ i))

end Split
end OAI.NumberTheory.Langlands.BlochKato.TP.Edges.Box
