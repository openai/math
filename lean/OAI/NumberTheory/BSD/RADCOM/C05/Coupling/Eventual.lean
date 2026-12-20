module
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Padded
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Eventual

/-! Pointwise eventual laws for padded systems. -/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Filter

variable {ι : Type*} {C : ι → Sheet} [∀ i, (C i).Tensor]

namespace TensorWalls

variable (F : Filter ι) (W : ∀ i, TensorWalls (C i)) (pool : Set ℕ)
  (D E : Finset ℕ → WallDom) (Y : ∀ i, TensorWalls (C i))

structure ERightAction : Prop where
  on {s t : Finset ℕ} {A B} :
    ↑s ⊆ pool → ↑t ⊆ pool → Disjoint s t → (D s).Valid A → (E t).Valid B → ∀ᶠ i in F,
    (W i).mul s t A B :ₒ (W i).X s A * (Y i).X t B ⟶ (W i).X (s ∪ t) (A + B)
  iso {s t : Finset ℕ} {A B} :
    ↑s ⊆ pool → ↑t ⊆ pool → Disjoint s t → (D s).Valid A → (E t).Valid B → ∀ᶠ i in F,
    ((W i).mul s t A B).Iso
  mul_unit {s : Finset ℕ} {A} :
    ↑s ⊆ pool → (D s).Valid A → ∀ᶠ i in F, (W i).mul s ∅ A 0 = ((W i).X s A).id
  assoc {s t u : Finset ℕ} {A B H} :
    ↑s ⊆ pool → ↑t ⊆ pool → ↑u ⊆ pool → Disjoint s t → Disjoint s u → Disjoint t u →
    (D s).Valid A → (E t).Valid B → (E u).Valid H → ∀ᶠ i in F,
    (W i).mul (s ∪ t) u (A + B) H ⊚ (W i).mul s t A B * ((Y i).X u H).id =
      (W i).mul s (t ∪ u) A (B + H) ⊚ ((W i).X s A).id * (Y i).mul t u B H
  d_left {s t : Finset ℕ} {A B} {p : Wall ℤ} :
    ↑s ⊆ pool → ↑t ⊆ pool → Disjoint s t → (D s).Valid A → (E t).Valid B →
    (D s).Step p → ∀ᶠ i in F,
    (W i).mul s t (A + p.wt) B ⊚ (W i).d s p A * ((Y i).X t B).id =
      (W i).d (s ∪ t) p (A + B) ⊚ (W i).mul s t A B
  d_right {s t : Finset ℕ} {A B} {p : Wall ℤ} :
    ↑s ⊆ pool → ↑t ⊆ pool → Disjoint s t → (D s).Valid A → (E t).Valid B →
    (E t).Step p → ∀ᶠ i in F,
    (W i).mul s t A (B + p.wt) ⊚ ((W i).X s A).id * (Y i).d t p B =
      (W i).d (s ∪ t) p (A + B) ⊚ (W i).mul s t A B

/-- Additional clauses of coherence. -/
structure ESym : Prop where
  unit : ∀ᶠ i in F, (W i).X ∅ 0 = 1
  comm {s t : Finset ℕ} {A B} :
    ↑s ⊆ pool → ↑t ⊆ pool → Disjoint s t → (D s).Valid A → (D t).Valid B → ∀ᶠ i in F,
    (W i).mul t s B A ⊚ ((W i).X s A).swap ((W i).X t B) = (W i).mul s t A B

variable {F W pool D E Y}

theorem ERightAction.of_eventually (h : ∀ᶠ i in F, RightAction (W i) pool D E (Y i)) :
    ERightAction F W pool D E Y where
  on hs ht st a b := h.mono fun _ g => g.on hs ht st a b
  iso hs ht st a b := h.mono fun _ g => g.iso hs ht st a b
  mul_unit hs a := h.mono fun _ g => g.mul_unit hs a
  assoc hs ht hu st su tu a b c := h.mono fun _ g => g.assoc hs ht hu st su tu a b c
  d_left hs ht st a b p := h.mono fun _ g => g.d_left hs ht st a b p
  d_right hs ht st a b p := h.mono fun _ g => g.d_right hs ht st a b p

theorem ESym.of_eventually (h : ∀ᶠ i in F, (W i).Coherent pool D) :
    ESym F W pool D where
  unit := h.mono fun _ g => g.unit
  comm hs ht st a b := h.mono fun _ g => g.comm hs ht st a b

end TensorWalls

namespace C05.Padded

variable {T : Tower}
variable (F : Filter ι) (W : ∀ i, Padded T (C i)) (pool : Set ℕ)
  (D E : Finset ℕ → WallDom) (P : Finset ℕ → HMat ℕ → Prop)
  (Y : ∀ i, TensorWalls (C i))

def EMarkCompat : Prop :=
  ∀ ⦃s t : Finset ℕ⦄ ⦃A B H u⦄,
    ↑s ⊆ pool → ↑t ⊆ pool → Disjoint s t → (D s).Valid A → (E t).Valid B →
    P s H → u ∈ T.H H → ∀ᶠ i in F,
    (W i).mul s t (A + H) B ⊚ (W i).mark s H A u * ((Y i).X t B).id =
      (W i).mark (s ∪ t) H (A + B) u ⊚ (W i).mul s t A B

variable [∀ i, (C i).Linear KB]

/-- Eventual wall laws, action, compatibility and marker linearity.
Pair with `EMarkAdd` or `EMarkLaws`. -/
structure ECore : Prop where
  action : TensorWalls.ERightAction F (fun i => (W i).toTensorWalls) pool D E Y
  compat : EMarkCompat F W pool D E P Y
  laws {s : Finset ℕ} : ↑s ⊆ pool →
    WallRep.ELaws F (fun i => (W i).wall s) (D s)
  linear {s : Finset ℕ} : ↑s ⊆ pool →
    WallRep.EMarkLinear F (fun i => (W i).wall s) (D s) (fun i => (W i).mark s)

/-- Full eventual laws. -/
structure ELaws : Prop extends ECore F W pool D E P Y where
  markLaws {s : Finset ℕ} : ↑s ⊆ pool →
    WallRep.EMarkLaws F (fun i => (W i).wall s) (D s) (P s) (fun i => (W i).mark s)

/-- For tensor walls with marker: eventual laws, covers, and coherence. -/
structure EStandard : Prop extends ELaws F W pool D D P (fun i => (W i).toTensorWalls) where
  cover {s : Finset ℕ} : ↑s ⊆ pool →
    WallRep.ECover F (fun i => (W i).wall s) (D s)
  markCover {s : Finset ℕ} : ↑s ⊆ pool →
    WallRep.EMarkCover F (fun i => (W i).wall s) (D s) (P s) (fun i => (W i).mark s)
  sym : TensorWalls.ESym F (fun i => (W i).toTensorWalls) pool D

variable {F W pool D E P Y}

omit [∀ i, (C i).Linear KB] in
theorem EMarkCompat.of_eventually (h : ∀ᶠ i in F, MarkCompat (W i) pool D E P (Y i)) :
    EMarkCompat F W pool D E P Y :=
  fun _ _ _ _ _ _ hs ht st a b c x => h.mono fun _ g => g hs ht st a b c x

theorem ELaws.of_eventually (h : ∀ᶠ i in F, (W i).Laws pool D E P (Y i)) :
    ELaws F W pool D E P Y where
  action := .of_eventually (h.mono fun _ => Laws.action)
  compat := .of_eventually (h.mono fun _ => Laws.compat)
  laws hs := .of_eventually (h.mono fun _ g => g.laws hs)
  linear hs := .of_eventually (h.mono fun _ g => g.linear hs)
  markLaws hs := .of_eventually (h.mono fun _ g => g.markLaws hs)

end C05.Padded
end OAI.NumberTheory.BSD.RADCOM
