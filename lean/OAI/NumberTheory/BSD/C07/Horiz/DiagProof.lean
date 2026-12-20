module

public import OAI.NumberTheory.BSD.C07.Horiz.Diag
import OAI.NumberTheory.BSD.Cat.NaryBasic

/-!
# Splitting into finitely many blocks

Induct on the list of blocks. For naturality, paste squares of
multiplication (binary splitting law and IH), then square for
reassociation. No dependence on n-ary coherence properties.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Horiz

open RankCircuits.EC ShaFiniteness ShaFiniteness.Stage AC Function Lit

variable {A : AC} [A.Tensor] (C : A.Coord ⊤) (E : Geo)
  {J : Scope} {U V : Width}
  {n : ℕ} {ι : Type}

/-! ## Blocks -/

namespace Parts

private theorem reindex [Fintype ι] {s : ι → Scope} {x}
    (h : Parts s J x U) {κ : Type} [Fintype κ] (e : κ ≃ ι) :
    Parts (s ∘ e) J (x ∘ e) U :=
  ⟨h.parts.reindex e, h.unif, fun i => h.each (e i), (e.sum_comp x).trans h.sum⟩

private theorem trivialize [Fintype ι] [IsEmpty ι] {s : ι → Scope} {x}
    (h : Parts s J x U) : J = ∅ ∧ U = 0 :=
  ⟨h.parts.eq (.of_empty _), by rw [← h.sum]; simp⟩

variable {s : Fin (n+1) → Scope} {x : Fin (n+1) → Width}

private noncomputable abbrev tailSet (s : Fin (n+1) → Scope) :=
  Finset.univ.biUnion fun (i : Fin n) => s i.succ

private theorem parts_head (h : Parts s J x U) : FParts₂ (s 0) (tailSet s) J := by
  constructor
  · apply Finset.disjoint_left.mpr
    intro a h₀ ha
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp ha
    exact i.succ_ne_zero (h.parts.unique hi h₀)
  · ext a
    rw [Finset.mem_union, h.parts.mem a, Fin.exists_fin_succ]
    simp only [tailSet, Finset.mem_biUnion, Finset.mem_univ, true_and]

private theorem tail (h : Parts s J x U) :
    Parts (fun i : Fin n => s i.succ) (tailSet s) (fun i => x i.succ) (∑ i : Fin n, x i.succ) where
  parts := .of_pairwise fun _ _ hij => h.parts.disj ((Fin.succ_injective n).ne hij)
  unif := h.unif.mono h.parts_head.right
  each i := h.each i.succ
  sum := rfl

private theorem head (h : Parts s J x U) :
    Parts₂ (s 0) (tailSet s) J (x 0) (∑ i : Fin n, x i.succ) U :=
  ⟨h.parts_head, h.unif, h.each _, h.tail.valid.good, (Fin.sum_univ_succ x).symm.trans h.sum⟩

end Parts

/-! ## Invertibility -/

private abbrev Bij {A : AC} {B D : A.Bundle} (f : B ⟶ᵦ D) := Bijective f.obj

namespace Bij

open Bundle
variable {B B' D D' X : A.Bundle}

omit [A.Tensor] in
private theorem ofIso (e : B ≅ᵦ D) : Bij e.hom := e.obj.bijective

omit [A.Tensor] in
private theorem id (B : A.Bundle) : Bij B.id := bijective_id

omit [A.Tensor] in
private theorem comp {g : D ⟶ᵦ X} {f : B ⟶ᵦ D} (hg : Bij g) (hf : Bij f) :
    Bij (g ∘ᵦ f) := by
  change Bijective (g.obj ∘ f.obj)
  exact Bijective.comp hg hf

private theorem tens {f : B ⟶ᵦ D} {g : B' ⟶ᵦ D'} (hf : Bij f) (hg : Bij g) :
    Bij (f ⊗ₕᵦ g) :=
  ofIso ((f.toIso hf).tens (g.toIso hg))

private theorem tensor [Finite ι] {b d : ι → A.Bundle}
    {f : ∀ i, b i ⟶ᵦ d i} (hf : ∀ i, Bij (f i)) :
    Bij (Hom.tensor f) :=
  ofIso (Iso.tensor fun i => (f i).toIso (hf i))

end Bij

variable [PlainAPI]

private theorem splitFin_bij {s : Fin n → Scope} {x}
    (h : Parts s J x U) : Bij (splitFin C E s J x U) := by
  induction n generalizing J U with
  | zero =>
    obtain ⟨rfl, rfl⟩ := h.trivialize
    rw [splitFin]
    exact .comp (.ofIso _) (bijective_reverse (plainLaws C E).empty_bijective)
  | succ n ih =>
    rw [splitFin]
    exact .comp (.ofIso _) (.comp (.tens (.id _) (ih h.tail))
      ((plainLaws C E).split₂_bijective h.head))

private theorem split_bij [Fintype ι] {s : ι → Scope} {x}
    (h : Parts s J x U) : Bij (split C E s J x U) := by
  rw [split_def]
  exact .comp (.ofIso _) (splitFin_bij C E (h.reindex _))

private theorem diag_bij [UnaryAPI] [Finite ι] {z : ι → Axis} {x}
    (h : Diag z J x U) : Bij (diag C E z J x U) := by
  let := Fintype.ofFinite ι
  rw [diag_def]
  exact .comp (.tensor fun i => unary_bijective C E (h.unary i)) (split_bij C E h.parts)

/-! ## Naturality -/

variable [OKAPI]
open ShaFiniteness.Stage.Obj

private theorem splitFin_sq {s : Fin n → Scope} {x y}
    (h : Parts s J x U) (k : Parts s J y V)
    {f : Fin n → ℕ+ → MarkVal} {d : Fin n → Budget ⊤}
    (hf : ∀ i, OK E (y i - x i) (f i) (d i)) :
    Sq (splitFin C E s J x U).fiber (splitFin C E s J y V).fiber
      (mul C E J U V (∏ i, f i))
      (Hom.tensor fun i => mul C E (s i) (x i) (y i) (f i)) := by
  induction n generalizing J U V with
  | zero =>
    obtain ⟨rfl, rfl⟩ := h.trivialize
    obtain ⟨_, rfl⟩ := k.trivialize
    rw [show ∏ i, f i = 1 by simp, (plainLaws C E).mul_one h.valid,
      splitFin, splitFin, Bundle.Hom.comp_fiber, Bundle.Hom.comp_fiber]
    exact (Sq.hid (reverse (empty C E ∅ 0)).fiber).vert (tensorEmpty_sq _).vinv
  | succ n ih =>
    have hok : OK E ((∑ i : Fin n, y i.succ) - ∑ i : Fin n, x i.succ)
        (∏ i : Fin n, f i.succ) (∑ i : Fin n, d i.succ) := by
      rw [← Finset.sum_sub_distrib]
      exact OK.prod fun i _ => hf i.succ
    rw [Fin.prod_univ_succ, splitFin, splitFin]
    exact (Sq.mk ((plainLaws C E).split₂_mul h.head k.head (hf 0) hok)).vert
      (((Sq.vid _).tens (ih h.tail k.tail (fun i => hf i.succ))).vert
        (tensorFinSucc_sq (fun i => mul C E (s i) (x i) (y i) (f i))).vinv)

private theorem split_sq [Fintype ι] {s : ι → Scope} {x y}
    (h : Parts s J x U) (k : Parts s J y V)
    {f : ι → ℕ+ → MarkVal} {d : ι → Budget ⊤}
    (hf : ∀ i, OK E (y i - x i) (f i) (d i)) :
    Sq (split C E s J x U).fiber (split C E s J y V).fiber
      (mul C E J U V (∏ i, f i))
      (Hom.tensor fun i => mul C E (s i) (x i) (y i) (f i)) := by
  let e := Cat.enumFin ι
  rw [← e.prod_comp f, split_def, split_def]
  exact (splitFin_sq C E (h.reindex e) (k.reindex e)
    (fun i => hf (e i))).vert (tensorEquiv_sq e (fun i => mul C E (s i) (x i) (y i) (f i)))

private theorem diag_sq [UnaryAPI] [Fintype ι] {z : ι → Axis} {x y}
    (h : Diag z J x U) (k : Diag z J y V)
    {f : ι → ℕ+ → MarkVal} {d : ι → Budget ⊤}
    (hf : ∀ i, OK E ((y i - x i) • (z i).sq) (f i) (d i)) :
    Sq (diag C E z J x U).fiber (diag C E z J y V).fiber
      (mul C E J U V (∏ i, f i))
      (Hom.tensor fun i => Zmul C E (z i) (x i) (y i) (f i)) := by
  have hok (i) : OK E (y i • (z i).sq - x i • (z i).sq) (f i) (d i) := by
    rw [← sub_smul]
    exact hf i
  rw [diag_def, diag_def]
  exact (split_sq C E h.parts k.parts hok).vert
    (Sq.tensor fun i => .mk (unary_mul C (h.unary i) (k.unary i) (hf i)))

public theorem diagAPI [UnaryAPI] : DiagAPI where
  split_bijective C E := fun h => split_bij C E h
  split_mul C := fun h k => fun hf => (split_sq C _ h k hf).w
  diag_bijective C E := fun h => diag_bij C E h
  diag_mul C := fun h k => fun hf => (diag_sq C _ h k hf).w

end OAI.NumberTheory.BSD.Horiz
