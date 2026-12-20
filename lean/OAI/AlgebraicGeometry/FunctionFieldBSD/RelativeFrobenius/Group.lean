module

public import OAI.NumberTheory.Transcendence.Shared.SchemeFrobenius
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Cart

/-!
# Frobenius and Verschiebung for group schemes: definitions

* Frobenius on points is just `AGp.map` along `Scheme.powMapChar`.
* `AGp.versch` in the opposite direction. Defined as a factorization
  of multiplication through Frobenius on points if possible. Natural
  in the ring unconditionally; other properties for smooth groups later.
* `AGp.Cart.fr`, `AGp.Cart.versch`: as morphisms of groups.
-/

@[expose] public section
noncomputable section
open _root_.AlgebraicGeometry CategoryTheory

variable {R R' : Type} [CommRing R] [CommRing R'] {S : Scheme.{0}}
  {s t : S.pt R} {s' t' : S.pt R'}

namespace AlgebraicGeometry.Scheme

lemma pt.natCast_zero (s : S.pt R) (p : ℕ) (h : (p : Γ(S, ⊤)) = 0) :
    (p : R) = 0 := by
  rw [← map_natCast (ΓSpecIso (.of R)).hom.hom, s.hom.natCast_zero p h, map_zero]

variable (p : ℕ) [Fact p.Prime] (n : ℕ) (h : (p : R) = 0) (h' : (p : R') = 0)

lemma powMapChar_comp (φ : R →+* R') :
    (powMapChar _ p h' n).comp φ = φ.comp (powMapChar _ p h n) :=
  RingHom.ext fun a => (map_pow φ a _).symm


lemma pt.map_powMapChar (φ : R →+* R') (s : S.pt R) :
    (s.map φ).map (powMapChar _ p h' n) = (s.map (powMapChar _ p h n)).map φ := by
  rw [map_map, map_map, powMapChar_comp p n h]

end AlgebraicGeometry.Scheme

namespace OAI.NumberTheory.Transcendence.AGp

open _root_.AlgebraicGeometry.Scheme (powMapChar)

variable (G : AGp S) (p : ℕ) [Fact p.Prime]

structure Versch (n : ℕ) where
  app {R : Type} [CommRing R] (h : (p : R) = 0) {s t : S.pt R}
    (e : s.map (powMapChar R p h n) = t) : G.pt t →+ G.pt s
  natural {R R' : Type} [CommRing R] [CommRing R'] (h : (p : R) = 0) (h' : (p : R') = 0)
    {s t : S.pt R} {s' t' : S.pt R'} (e : s.map (powMapChar R p h n) = t)
    (e' : s'.map (powMapChar R' p h' n) = t')
    (φ : R →+* R') (hs : s.map φ = s') (ht : t.map φ = t') (x : G.pt t) :
    app h' e' (G.map φ ht x) = G.map φ hs (app h e x)

instance (n : ℕ) : Nonempty (Versch G p n) :=
  ⟨⟨fun {_} _ _ {_ _} _ => 0, by intros; simp⟩⟩

def Versch.Valid {G : AGp S} {p : ℕ} [Fact p.Prime] {n : ℕ}
    (V : Versch G p n) : Prop :=
  ∀ {R : Type} [CommRing R] h {s t : S.pt R} e (x : G.pt s),
    V.app (t := t) h e (G.map _ e x) = p^n • x


def verschFamily (n : ℕ) : Versch G p n :=
  Classical.epsilon Versch.Valid

/-- Verschiebung on points (for smooth groups). -/
def versch (h : (p : R) = 0) (n : ℕ)
    (e : s.map (powMapChar R p h n) = t) : G.pt t →+ G.pt s :=
  (G.verschFamily p n).app h e

lemma versch_natural (n : ℕ) (h : (p : R) = 0) (h' : (p : R') = 0)
    (e : s.map (powMapChar R p h n) = t) (e' : s'.map (powMapChar R' p h' n) = t')
    (φ : R →+* R') (hs : s.map φ = s') (ht : t.map φ = t') (x : G.pt t) :
    G.versch p h' n e' (G.map φ ht x) = G.map φ hs (G.versch p h n e x) :=
  (G.verschFamily p n).natural h h' e e' φ hs ht x

namespace Cart

variable {G H : AGp S} {p : ℕ} [Fact p.Prime] {h : (p : Γ(S, ⊤)) = 0} {n : ℕ}
  (c : Cart (S.iterateFrobenius p h n) H G)

lemma map_powMapChar_eq (e : (S.iterateFrobenius p h n).pt s = t) :
    s.map (powMapChar _ p (s.natCast_zero p h) n) = t :=
  (S.iterateFrobenius_pt' p h n (s.natCast_zero p h) s).symm.trans e


local notation "F" => S.iterateFrobenius p h n

/-- Relative Frobenius. -/
def fr : G ⟶ H where
  pt s := (c.pt rfl).symm.toAddMonoidHom.comp (G.map _ (map_powMapChar_eq (h := h) (n := n) rfl))
  naturality {R R' _ _ s s'} φ hs x := by
    apply (c.pt rfl).injective
    simp only [AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom, Function.comp_apply]
    have ht : ((F).pt s).map φ = (F).pt s' := by rw [← hs, Scheme.pt.pt_map]
    rw [c.pt_map rfl rfl φ hs ht, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply,
      map_map, map_map]
    exact DFunLike.congr_fun (map_congr (Scheme.powMapChar_comp p n _ _ φ)) x

lemma fr_pt (e : (F).pt s = t) (x : G.pt s) :
    c.pt e (c.fr.pt s x) = G.map _ (map_powMapChar_eq e) x := by
  subst t
  exact (c.pt rfl).apply_symm_apply _


/-- Verschiebung as a group homomorphism (for smooth groups). -/
def versch : H ⟶ G where
  pt s := (G.versch p _ n (map_powMapChar_eq (h := h) (n := n) rfl)).comp (c.pt rfl).toAddMonoidHom
  naturality {R R' _ _ s s'} φ hs x := by
    simp only [AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom, Function.comp_apply]
    have ht : ((F).pt s).map φ = (F).pt s' := by rw [← hs, Scheme.pt.pt_map]
    rw [c.pt_map rfl rfl φ hs ht]
    exact G.versch_natural ..

lemma versch_pt (e : (F).pt s = t) (x : H.pt s) :
    c.versch.pt s x = G.versch p _ n (map_powMapChar_eq e) (c.pt e x) := by
  subst t
  rfl

end Cart

end OAI.NumberTheory.Transcendence.AGp
