module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.RelativeFrobenius.Cart
public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.API
public import OAI.NumberTheory.Transcendence.Geo.Along.Ops
public import OAI.NumberTheory.Transcendence.Deep.Et.Adic
import OAI.NumberTheory.Transcendence.Deep.Et.SchPairDescent

/-!
# q-power endomorphism over a finite field

Its base change composed with Galois action is absolute Frobenius,
which acts trivially on cohomology.
-/

@[expose] public section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly

variable {p n : ℕ} [Fact p.Prime] {k Ω : Type} [Field k] [Finite k] [Field Ω]

structure Size (k : Type) [Field k] (p n : ℕ) : Prop where
  char : (p : k) = 0
  card : Nat.card k = p^n


lemma exists_size (k : Type) [Field k] [Finite k] :
    ∃ p n : ℕ, Fact p.Prime ∧ Size k p n := by
  let := Fintype.ofFinite k
  obtain ⟨m,hp,e⟩ := FiniteField.card k (ringChar k)
  exact ⟨_,m,⟨hp⟩,CharP.cast_eq_zero k _,by rwa [Nat.card_eq_fintype_card]⟩

namespace Size

variable (q : Size k p n)

omit [Fact p.Prime] [Finite k] in
include q in
lemma sp : (p : Γ(Sp k, ⊤)) = 0 := Scheme.natCast_zero_Sp p q.char

lemma base : 𝟙 _ = (Sp k).iterateFrobenius p q.sp n := by
  let := Fintype.ofFinite k
  rw [Scheme.iterateFrobenius_Sp' p q.char, ← Sp.map_id]
  exact congrArg Sp.map <| RingHom.ext fun x => by
    rw [Scheme.powMapChar_apply, ← q.card, Nat.card_eq_fintype_card, FiniteField.pow_card]
    rfl

variable (G : AGp (Sp k))

def cart := (AGp.Cart.id G).cast q.base

def frob : G ⟶ G := (q.cart G).fr

lemma frob_alg : (q.frob G).alg.hom = G.alg.X.iterateFrobenius p (G.alg.π.natCast_zero p q.sp) n := by
  have h := (q.cart G).alg.pb.relFrob_fst
  rw [frob,AGp.Cart.fr_alg,← h]
  simp [cart,AGp.Cart.cast_alg,AGp.Cart.id_alg]


variable {G} {H : AGp (Sp Ω)} {i : k →+* Ω}
  (c : AGp.Cart (Sp.map i) H G) {σ : Ω →+* Ω} (hs : ∀ x, σ x = x^Nat.card k)

include hs

lemma frob_pt (x : G.pt (Sp.pt i)) :
    (q.frob G).pt _ x = G.map σ (fixes_arith i σ hs) x := by
  apply AGp.pt.ext
  rw [← AGp.alg_val, frob_alg, Scheme.iterateFrobenius_pt' _ _ _ _ ((Sp.pt i).natCast_zero p q.sp)]
  exact congrArg _ <| RingHom.ext fun y => by rw [Scheme.powMapChar_apply, hs,q.card]

lemma pull_inv (w : Sp.map σ ≫ Sp.map i = Sp.map i) (ℓ : ℕ) [Fact ℓ.Prime] (j : ℤ) :
    Et.pullQ ℓ j ((c.alg.act _ w).hom ≫ (c.liftMap c (q.frob G)).alg.hom) = LinearMap.id := by
  have z := (Sp.pt i).natCast_zero p q.sp
  have z' := Scheme.natCast_zero_Sp p z
  let F := H.alg.X.iterateFrobenius p (H.alg.π.natCast_zero p z') n
  have e : (c.alg.act _ w).hom ≫ (c.liftMap c (q.frob G)).alg.hom = F := by
    apply c.alg.pb.hom_ext
    · rw [Category.assoc,(c.comm_liftMap c _).alg.eq, ← Category.assoc,c.alg.act_hom,frob_alg]
      exact Scheme.iterateFrobenius_naturality ..
    · rw [Category.assoc,SFT.Hom.over,(c.alg.act _ w).over]
      have e : Sp.map σ = (Sp Ω).iterateFrobenius p z' n := by
        rw [Scheme.iterateFrobenius_Sp' p z n]
        exact congrArg Sp.map (RingHom.ext fun y => by rw [Scheme.powMapChar_apply, hs,q.card])
      rw [e]
      exact Scheme.iterateFrobenius_naturality ..
  have h : Et.pullTower ℓ j F = .id _ := by
    ext m x
    change Et.pullH _ F j x = x
    rw [Et.pullH_iterateFrobenius]
    rfl
  rw [e, Et.pullQ, h]
  simp

end Size

end OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly
