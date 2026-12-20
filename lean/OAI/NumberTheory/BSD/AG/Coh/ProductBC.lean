module
public import OAI.NumberTheory.BSD.AG.Space.Over
public import OAI.NumberTheory.BSD.AG.Space.Open
public import OAI.NumberTheory.BSD.AG.Nary.Product
import OAI.NumberTheory.BSD.AG.Space.OpenMap

/-!
# Products, opens, and base change

Tools for Künneth and cohomology base change.
-/

public section
namespace OAI.NumberTheory.BSD.AG

variable {A B : Type} [CommRing A] [CommRing B] {σ : A →+* B}
  {X Y T : Space} [Over A X] [Over A Y] [Over A T] {p : Hom T X} {q : Hom T Y}
  {X' Y' T' : Space} [Over B X'] [Over B Y'] [Over B T'] {p' : Hom T' X'} {q' : Hom T' Y'}
  {f : Hom X' X} {g : Hom Y' Y} {t : Hom T' T}

namespace Hom.CartOver

theorem square_iff (hf : f.CartOver σ) (hp : p.IsOver A) (hp' : p'.IsOver B)
    (e : p.comp t = f.comp p') :
    Cart t p' p f ↔ t.CartOver σ := by
  rw [CartOver, ← hp.comm, ← hp'.comm]
  exact ⟨fun c ↦ (c.flip.paste hf.flip).flip,
    fun c ↦ (c.flip.of_paste hf.flip e.symm).flip⟩

theorem restrict (hf : f.CartOver σ) (U : Open X) : (f.restrict U).CartOver σ :=
  (hf.square_iff (fun _ ↦ rfl) (fun _ ↦ rfl) (f.cart_restrict U).comm.symm).mp
    (f.cart_restrict U).flip

end Hom.CartOver

namespace IsProd

theorem bc_iff (h : IsProd A p q) (hf : f.CartOver σ) (hg : g.CartOver σ)
    (hp' : p'.IsOver B) (hq' : q'.IsOver B)
    (ep : p.comp t = f.comp p') (eq : q.comp t = g.comp q') :
    IsProd B p' q' ↔ t.CartOver σ := by
  rw [← hg.square_iff h.right hq' eq]
  constructor
  · intro h'
    apply Cart.of_paste _ h.cart eq
    rw [ep, hg.comm]
    exact h'.cart.paste hf
  · intro c
    apply Cart.isProd _ hp'
    apply Cart.of_paste _ hf (hp'.comm.trans hq'.comm.symm)
    rw [← ep, ← hg.comm]
    exact c.paste h.cart

theorem bc_exists (h : IsProd A p q) (hf : f.CartOver σ) (hg : g.CartOver σ)
    (ht : t.CartOver σ) :
    ∃ (p' : Hom T' X') (q' : Hom T' Y'), IsProd B p' q' ∧
      p.comp t = f.comp p' ∧ q.comp t = g.comp q' := by
  obtain ⟨p',hp,ep⟩ := hf.exists_overMap_lift (τ := RingHom.id B)
    (h.left.overMap.comp ht.overMap)
  obtain ⟨q',hq,eq⟩ := hg.exists_overMap_lift (τ := RingHom.id B)
    (h.right.overMap.comp ht.overMap)
  exact ⟨_,_,(h.bc_iff hf hg hp hq ep.symm eq.symm).mpr ht,ep.symm,eq.symm⟩

theorem exists_bc (h : IsProd A p q) (hf : f.CartOver σ) (hg : g.CartOver σ)
    (h' : IsProd B p' q') :
    ∃ t, t.CartOver σ ∧ p.comp t = f.comp p' ∧ q.comp t = g.comp q' := by
  obtain ⟨t,ep,eq⟩ := h.cart.exists_lift (f.comp p') (g.comp q')
    ((hf.overMap.comp h'.left.overMap).comm.trans (hg.overMap.comp h'.right.overMap).comm.symm)
  exact ⟨_,(h.bc_iff hf hg h'.left h'.right ep eq).mp h',ep,eq⟩

theorem restrict_right (h : IsProd A p q) (V : Open Y) :
    IsProd A (p.comp (q.pre V).incl) (q.restrict V) :=
  ((q.cart_restrict V).paste h.cart).isProd (h.left.comp fun _ ↦ rfl)

theorem restrict_left (h : IsProd A p q) (U : Open X) :
    IsProd A (p.restrict U) (q.comp (p.pre U).incl) :=
  (h.symm.restrict_right U).symm

theorem restrict_both (h : IsProd A p q) (U : Open X) (V : Open Y) :
    IsProd A
      ((p.restrict U).comp (Open.map (inf_le_left (b := q.pre V))))
      ((q.restrict V).comp (Open.map inf_le_right)) :=
  ((((p.pre U).cart_inf (q.pre V)).flip.paste (q.cart_restrict V).flip).flip.paste
    (h.restrict_left U).cart).isProd ((h.restrict_left U).left.comp fun _ ↦ rfl)

end IsProd
end OAI.NumberTheory.BSD.AG
