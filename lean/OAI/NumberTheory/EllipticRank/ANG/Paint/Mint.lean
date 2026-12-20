module

public import OAI.NumberTheory.EllipticRank.ANG.Paint.Coin
public import OAI.NumberTheory.EllipticRank.ANG.Shaded
public import OAI.NumberTheory.EllipticRank.ANG.Inherit
public import OAI.NumberTheory.EllipticRank.ANG.May

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open Wind
variable {ι : Type} [Fintype ι] {E : Studio ι}
variable {A B D : Type}

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open LEX.Env Filter

variable {k : Sector ι} {f : Face ι} {m : ℕ} [NeZero m]

variable [Spectrum.WAPI] {τ : E.lex.Trace} {X : Exact E.Ω}

open Spectrum

variable [Finite A] [IsGalois ℚ E.K]
variable {I : Type} [Finite I] {T : SKU E.K A} {r s fee : ℝ}

/-- Cash a family of shaded outputs; the joint ideal entropy is realized
less summed fog fees. -/
lemma mint_shaded' {r s : I → ℝ} (est : Estate E.kit) (g : τ.Good X)
    {f : E.Ω → I → A → ZMod m} {k : I → Sector ι}
    (l : τ.Live X f)
    (a : ∀ i, Shaded τ X (k i) T (r i) (s i) fee (fun u => f u i)) :
    ∃ (α : Type) (d : Station E.C α) (z : α → I → A → ℤ),
      E.lex.ht d ≤ (∑ root ∈ τ.roots, root.ht) ∧
      τ.H X f - Nat.card I * fee ≤ E.lex.rate d ∧
      Function.Injective z ∧
      ∀ i, Hue E.a d (k i) (fun u => z u i) ∧
        Lit E.a (k i) T (r i) (E.kit.box d) (fun u => z u i) ∧
        Fits T (s i) (fun u => z u i) := by
  choose x fog h using a
  let v := fun u i => fog i u
  let y := fun u i => x i u
  have t : τ.Live X v := .pi fun i => (h i).ghost
  have jy : τ.Live X (wrap y) := (Trace.Live.pi (f := y) fun i => (h i).live).wrap
  have w : ∀ᶠ c in E.lex.charts, ∀ i,
      Wash E.a (k i) T (r i) c.gallery (x i ∘ c.emb) (fog i ∘ c.emb) :=
    eventually_all.mpr fun i => (h i).wash
  obtain ⟨c,w,d,bd,e,color,tint⟩ := (w.and (pay_tint est g jy t (wrap_onto y))).exists
  refine ⟨_,d,Subtype.val,bd,(sub_le_sub ?_ ?_).trans e,Subtype.val_injective,
    fun i => ⟨Typed.tint (f := wrap y) (h i).typed color, tint_lit tint _ (· i) (w i),?_⟩⟩
  · rw [← add_zero (τ.H X (fun u => (wrap y u,v u)))]
    apply g.H_compare l (jy.pair t)
    apply may
    intro R
    rw [LEX.Env.tap,LEX.Env.tap, Realm.has_add, Realm.has_tap, Realm.has_tap]
    intro j
    apply Realm.Holds.pi
    intro i
    have p := (h i).diff_holds (j.2.map (fun q => q.2 i))
    have n : R.Holds (castLetter m (x i)) (vert 1) :=
      j.2.map fun q => castLetter _ (fun b => b.val i) q.1
    simpa only [sub_add_cancel] using p.add n
  · let := Fintype.ofFinite I
    refine (g.H_pi (fun i => (h i).ghost)).trans
      ((Finset.sum_le_sum (fun i _ => (h i).price)).trans ?_)
    simp [Nat.card_eq_fintype_card]
  · rintro ⟨_,u,rfl⟩; exact (h i).fits u

lemma mint_shaded (est : Estate E.kit) (g : τ.Good X)
    {f : E.Ω → I → A → ZMod m} {k : I → Sector ι}
    (l : τ.Live X f)
    (a : ∀ i, Shaded τ X (k i) T r s fee (fun u => f u i)) :
    ∃ (α : Type) (d : Station E.C α) (z : α → I → A → ℤ),
      E.lex.ht d ≤ (∑ root ∈ τ.roots, root.ht) ∧
      τ.H X f - Nat.card I * fee ≤ E.lex.rate d ∧
      Function.Injective z ∧
      ∀ i, Hue E.a d (k i) (fun u => z u i) ∧
        Lit E.a (k i) T r (E.kit.box d) (fun u => z u i) ∧
        Fits T s (fun u => z u i) :=
  mint_shaded' est g l a

end OAI.NumberTheory.EllipticRank.ANG
