module

public import OAI.NumberTheory.Langlands.LatticeModifications.TempoBand

public import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Punctual
public import OAI.NumberTheory.Langlands.LatticeModifications.Travel.Assembly

/-!
# Literal samples

Splitting the years into disjoint pieces; merging their records.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands

variable {I K : Type} {J : K → Type} {U : UFrame I} {W : UFrame K} {V : ∀ k, UFrame (J k)}

abbrev UFrame.Reindex.piece (π : (W.bind V).Reindex U) (k) (j : J k) : I := π ⟨k,j⟩

namespace LatticeModifications.Theme

open Supply Travel Filter

variable {S : Theme I} {P : Type*} {P' : K → Type*}

def gather (π : (W.bind V).Reindex U) (x : ∀ k, (S.pull (π.piece k)).Records) :
    S.Records :=
  Classical.epsilon (fun m : S.Records => ∀ k, m.pull (π.piece k) = x k)

/-- Assembly by gathering components literally. -/
abbrev assembly (π : (W.bind V).Reindex U) (β : TempoBand U)
    (γ : ∀ k, TempoBand (V k)) (a : S.Farm U P)
    (c : ∀ k, (S.pull (π.piece k)).Farm (V k) (P' k))
    (w : P → (∀ k, P' k) → Prop) :
    Assembly (a.zone β) W (fun k => ((c k).zone (γ k))) where
  π := π
  merge := gather π
  weld := w

variable {π : (W.bind V).Reindex U}

lemma gather_piece (h : Function.Bijective π)
    (x : ∀ k, (S.pull (π.piece k)).Records) :
    ∀ k, (gather π x).pull (π.piece k) = x k := by
  refine Classical.epsilon_spec (p := fun m : S.Records => ∀ k, m.pull (π.piece k) = x k) ?_
  let e := Equiv.ofBijective _ h
  obtain ⟨m,hm⟩ := (e.symm.piCongrLeft' (fun i => (S i).Record)).surjective (fun p => x p.1 p.2)
  refine ⟨m,?_⟩
  intro k
  funext j
  exact congrFun hm ⟨k,j⟩

lemma gather_iff (h : Function.Bijective π) (x : ∀ k, (S.pull (π.piece k)).Records)
    (m : S.Records) :
    m = gather π x ↔ ∀ k, m.pull (π.piece k) = x k := by
  refine ⟨by rintro rfl; exact gather_piece h x, fun s => ?_⟩
  funext i
  obtain ⟨⟨k,j⟩,rfl⟩ := h.2 i
  exact congrFun ((s k).trans (gather_piece h x k).symm) j

variable {β : TempoBand U} {γ : ∀ k, TempoBand (V k)}
variable [Canvas P] [Preorder P] [∀ k, Canvas (P' k)] [∀ k, Preorder (P' k)]
  {a : S.Farm U P} {c : ∀ k, (S.pull (π.piece k)).Farm (V k) (P' k)}
  {w : P → (∀ k, P' k) → Prop}

lemma assembly_fit (bij : Function.Bijective π) (l : (a.zone β).Valid)
    (r : ∀ᶠ k in W.f, ((c k).zone (γ k)).Valid)
    (ok : ∀ {p p'}, (assembly π β γ a c w).Match p p' →
      ∀ᶠ k in W.f, ∀ {d m}, ((c k).zone (γ k)).Station d (p' k) m →
        ((a.patch p).pull (π.piece k)).OK d m) :
    (assembly π β γ a c w).Fit where
  left := l
  right := r
  lift h := by
    refine ⟨h.layout, (Patch.ok_sample π h.sync).mpr ?_⟩
    filter_upwards [h.right,ok h.pal] with k hk o
    rw [(gather_iff bij _ _).mp h.merge k]
    exact o hk
  agree h s := by
    apply (agree_sample π h).mpr
    filter_upwards [s] with k hk
    rw [gather_piece bij,gather_piece bij]
    exact hk

end LatticeModifications.Theme
end OAI.NumberTheory.Langlands
