module
public import OAI.NumberTheory.HeckeWeil.T.Core.Shared

/-!
# Shared tags and disjoint sums

Connect disjoint sums to tagged lists; relabel within tags independently
if tags visible at all occupied sites.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open scoped Classical

variable {E K X : Type} [NormedAddCommGroup E] [Field K]
variable {C : Tariff K} {p : Book E K}
variable [Finite X]

variable {I J : Type} [Fintype I] [Fintype J]

/-- Price of list tagged by all sites in `s`. -/
def Book.tag (p : Book E K) (s : Finset E) (V : View E X) (T : I → X → K) :=
  p.vval ((ghzView s I).prod V) (Function.uncurry T)

/-- Sitewise disjoint supports (sparse version of `IsBlock`). -/
def DisjointFamily (s : Finset E) (V : View E X) (T : I → X → K) : Prop :=
  ∀ a ∈ s, ∀ i j x y, V.rel a x y → T i x ≠ 0 → T j y ≠ 0 → i = j

variable {s : Finset E} {V : View E X} {T : I → X → K}

namespace Rules

variable (h : Rules C p)
include h

lemma vval_disjoint (hd : DisjointFamily s V T) :
    p.vval V (∑ i, T i) = p.tag s V T := by
  symm
  rw [Book.tag, h.vval_push (W := V) (f := Prod.snd)]
  · congr 1
    ext x; simp [View.push_snd]
  · exact fun _ hx _ hy a => ⟨fun r => r.2, fun r => ⟨fun ha => hd a ha _ _ _ _ r hx hy, r⟩⟩

lemma vval_tag_le (s : Finset E) (V : View E X) (T : I → X → K) :
    p.vval V (∑ i, T i) ≤ p.tag s V T + ↑(s.card * C.c * Real.log (Nat.card I)) := by
  have b := h.drop_copies s (Prod.fst : I × X → I) (V.comap Prod.snd) (Function.uncurry T)
  rw [bot_sup_eq, h.vval_comap] at b
  rw [show ∑ i, T i = View.push Prod.snd (Function.uncurry T) by ext; simp [View.push_snd]]
  exact b

lemma tag_embed (hs : s.Nonempty) (V : View E X) (T : I → X → K)
    (f : J → I) (hf : Function.Injective f) :
    p.tag s V (T ∘ f) ≤ p.tag s V T := by
  obtain ⟨a, ha⟩ := hs
  have h1 : ((ghzView s I).prod V).Has a Prod.fst :=
    fun _ _ r => r.1 ha
  unfold Book.tag
  apply le_trans _ (h.vproject (box_has h1 (Set.range f)) _)
  apply le_of_eq
  apply h.vval_embed (fun i => (f i.1, i.2))
  · rintro ⟨i, x⟩ ⟨j, y⟩ e; simp_all only [Prod.mk.injEq, hf.eq_iff]
  · simp [ghzView, hf.eq_iff]
  · rintro ⟨i, x⟩; rw [Set.indicator_of_mem (by simp)]; rfl
  · rintro ⟨i, x⟩ ne
    have hi : (i, x) ∈ Prod.fst ⁻¹' Set.range f :=
      by_contra fun hn => ne (Set.indicator_of_notMem hn _)
    obtain ⟨j, hj⟩ := hi
    exact ⟨(j, x), Prod.ext hj rfl⟩

lemma tag_constant (s : Finset E) (V : View E X) (U : X → K) :
    p.tag s V (fun _ : I => U) = p.vval V U + p.ghz s I := by
  rw [Book.tag, add_comm, Book.ghz, ← h.vval_tmul]
  congr 1
  ext; simp [Function.uncurry]

lemma tag_iso (hv : V.supp ⊆ s) {U : I → X → K} (f : I → X ≃ X)
    (hr : ∀ i a x y, V.rel a x y ↔ V.rel a (f i x) (f i y))
    (hm : ∀ i x, T i x = U i (f i x)) :
    p.tag s V T = p.tag s V U := by
  let e : I × X ≃ I × X :=
    { toFun := fun (i, x) => (i, f i x)
      invFun := fun (i, x) => (i, (f i).symm x)
      left_inv := by rintro ⟨i, x⟩; simp
      right_inv := by rintro ⟨i, x⟩; simp }
  refine h.vval_iso e ?_ (fun _ => hm ..)
  rintro a ⟨i, x⟩ ⟨j, y⟩
  refine and_congr_right fun hij => ?_
  by_cases ha : a ∈ V.supp
  · have ej : i = j := hij (hv ha)
    subst j; exact hr ..
  · exact iff_of_true (V.rel_of_notMem ha ..) (V.rel_of_notMem ha ..)

end Rules

omit [Finite X] [NormedAddCommGroup E] [Fintype I] [Fintype J] in
lemma DisjointFamily.restrict (hd : DisjointFamily s V T)
    {f : J → I} (hf : Function.Injective f) :
    DisjointFamily s V (T ∘ f) :=
  fun a ha _ _ _ _ r hx hy => hf (hd a ha _ _ _ _ r hx hy)

end OAI.NumberTheory.HeckeWeil.T
