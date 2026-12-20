module
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Variation.Net
import OAI.NumberTheory.BSD.RADCOM.Pencil.Anchor
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Extend

/-!
# Anchor tests for validity of a variation network

Check epics coinitially; check identities and kernel inclusion at one width.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.RankVar

open Sheet
variable {T : Tower} {C : Sheet} [C.Linear KB]
  {ℓ : C.LocLen} {S : Finset ℕ} {D : Set (HMat ℕ)}

namespace Good

variable {F G H : Pen T C} {a b : HMat ℕ → C.Arr} {d : HMat ℕ}

theorem domain' (hf : Good ℓ S D F) : Pen.Domain S D := by
  rw [← hf.supp, ← hf.dom]
  exact hf.fine.domain

theorem nonempty' (hf : Good ℓ S D F) : D.Nonempty := by rw [← hf.dom]; exact hf.fine.nonempty

variable [T.Laws]

theorem all_epi [Pen.Steps] (hg : Good ℓ S D G) (ha : F.HomOn G a D)
    (he : ∀ d ∈ D, ∃ u ∈ D, u ≤ d ∧ (a u).Epi) : ∀ d ∈ D, (a d).Epi :=
  ha.all_epi hg.ex hg.dom.ge he

variable [Pen.Laws]

theorem anchor (hf : Good ℓ S D F) (hg : Good ℓ S D G)
    (ha : F.HomOn G a D) (hb : F.HomOn G b D)
    (hd : d ∈ D) (he : a d = b d) : Set.EqOn a b D :=
  ha.anchor_of_directed hb hf.ex hg.lex (Set.subset_inter hf.dom.ge hg.dom.ge)
    (fun _ hu _ hv => hf.domain'.exists_upper hu hv) hd he

theorem anchor_ker (hf : Good ℓ S D F) (hg : Good ℓ S D G) (hh : Good ℓ S D H)
    (ha : F.HomOn G a D) (hb : F.HomOn H b D)
    (he : ∀ u ∈ D, (a u).Epi)
    (hd : d ∈ D) (hle : (a d).ker ≤ (b d).ker) :
    ∀ u ∈ D, (a u).ker ≤ (b u).ker := by
  rw [← hf.dom] at ha hb he hd ⊢
  exact (ha.flatCut_ker_of_epi he hf.ex hg.lex (hf.dom.trans hg.dom.symm).le).le_all
    (hb.lexCut_ker hh.toSeparated (hf.dom.trans hh.dom.symm).le) hf.domain hd hle

end Good

namespace Net

variable {I : Type*} {E : Type*} (N : Net T C I E)

/-- Structural part of validity. -/
structure Frame (ℓ : C.LocLen) : Prop where
  color {i} : i ∈ N.S → color i = .E
  src : Good ℓ N.S N.D N.src
  tgt : Good ℓ N.S N.D N.tgt
  node (e) : Good ℓ N.S N.D (N.node e)
  aux : Good ℓ N.S N.D N.aux
  f (i) : N.src.HomOn N.tgt (N.f i) N.D
  q (e) : N.src.HomOn (N.node e) (N.q e) N.D
  r : N.aux.HomOn N.src N.r N.D
  sep (i) : N.aux.HomOn N.src (N.sep i) N.D

/-- Epic part, check coinitially. -/
structure Epis (d : HMat ℕ) : Prop where
  q (e) : (N.q e d).Epi
  r : (N.r d).Epi

/-- Anchor part. -/
structure Anchor (σ : I → Finset E) (d : HMat ℕ) : Prop where
  on_diag (i) : N.f i d ⊚ N.sep i d = N.f i d ⊚ N.r d
  off_diag {i j} : i ≠ j →
    N.f i d ⊚ N.sep j d = (N.aux.obj d).zero (N.tgt.obj d)
  factor {i e} : e ∈ σ i → (N.q e d).ker ≤ (N.f i d).ker

variable {N}

theorem Frame.valid [Pen.Laws] [T.Laws]
    (h : N.Frame ℓ) (he : ∀ d ∈ N.D, ∃ u ∈ N.D, u ≤ d ∧ N.Epis u)
    {σ d} (hd : d ∈ N.D) (ha : N.Anchor σ d) :
    N.Valid ℓ σ := by
  have eq (e) := (h.node e).all_epi (h.q e) fun _ hd' =>
    (he _ hd').imp fun _ ⟨hu,hle,he⟩ => ⟨hu,hle,he.q e⟩
  exact {
    h with
    epi_q := fun hd' e => eq e _ hd'
    epi_r := fun hd' => h.src.all_epi h.r
      (fun _ ht => (he _ ht).imp fun _ ⟨hu,hle,he⟩ => ⟨hu,hle,he.r⟩) _ hd'
    on_diag := fun ht i => h.aux.anchor h.tgt
      ((h.f i).comp (h.sep i)) ((h.f i).comp h.r) hd (ha.on_diag i) ht
    off_diag := fun {_} ht {_ _} hij => h.aux.anchor h.tgt
      ((h.f _).comp (h.sep _)) (.zero ..) hd (ha.off_diag hij) ht
    factor := fun {_ _} he _ ht => h.src.anchor_ker (h.node _) h.tgt (h.q _) (h.f _)
      (eq _) hd (ha.factor he) _ ht
  }

end Net
end OAI.NumberTheory.BSD.RADCOM.RankVar
