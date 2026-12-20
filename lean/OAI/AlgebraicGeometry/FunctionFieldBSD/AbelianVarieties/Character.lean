module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Cart
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Global
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank

/-!
# Characters and their classification
-/

@[expose] public noncomputable section

open CategoryTheory _root_.AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

variable {S T : Scheme.{0}}

/-- Characters as global functions. -/
structure IsChar (K : AGp S) (c : Γ(K.alg.X, ⊤)) : Prop where
  zero {R : Type} [CommRing R] (s : S.pt R) :
    (0 : K.pt s).val.evalΓ c = 1
  add {R : Type} [CommRing R] {s : S.pt R} (x y : K.pt s) :
    (x + y).val.evalΓ c = x.val.evalΓ c * y.val.evalΓ c

variable {K : AGp S} {c : Γ(K.alg.X, ⊤)} {R : Type} [CommRing R]

lemma IsChar.base (h : IsChar K c) {u : T ⟶ S} {H : AGp T} (a : Cart u H K) :
    IsChar H (a.alg.hom.appTop c) where
  zero s := by
    convert h.zero (u.pt s) using 1
    rw [← map_zero (a.pt rfl)]
    rfl
  add x y := by
    have := h.add (a.pt rfl x) (a.pt rfl y)
    rw [← map_add] at this
    exact this

lemma IsChar.nsmul (h : IsChar K c) {s : S.pt R} (x : K.pt s) (n : ℕ) :
    (n • x).val.evalΓ c = x.val.evalΓ c ^ n := by
  induction n with
  | zero => simp [h.zero]
  | succ n ih => rw [succ_nsmul,h.add,ih,pow_succ]

lemma IsChar.pow (h : IsChar K c) {n : ℕ} (hn : n • 𝟙 K = 0) : c ^ n = 1 := by
  apply Scheme.ext_evalΓ_local
  intro R _ _ x
  let y : K.pt (K.alg.π.pt x) := ⟨x,rfl⟩
  have e : n • y = 0 := congr_pt hn y
  rw [map_pow,map_one]
  exact (h.nsmul y n).symm.trans (by rw [e,h.zero])

/-- Represents characters of K on affine schemes. -/
structure Classifier (K : AGp S) where
  X : Scheme
  π : X ⟶ S
  morph {T : Scheme} [IsAffine T] {u : T ⟶ S} {H : AGp T}
    (a : Cart u H K) (c : Γ(H.alg.X, ⊤)) (h : IsChar H c) : T ⟶ X
  over {T : Scheme} [IsAffine T] {u : T ⟶ S} {H : _} (a : Cart u H K) (c : _) (h : _) :
    morph a c h ≫ π = u
  inj {T : Scheme} [IsAffine T] {u : T ⟶ S} {H : _} (a : Cart u H K) {c : _} {d : _} {h : _} {k : _} :
    morph a c h = morph a d k → c = d
  surj {T : Scheme} [IsAffine T] {u : T ⟶ S} {H : _} (a : Cart u H K) (f : T ⟶ X) :
    f ≫ π = u → ∃ c h, morph a c h = f
  natural {T V : Scheme} [IsAffine T] [IsAffine V]
    {u : T ⟶ S} {v : V ⟶ S} {H : AGp T} {L : AGp V}
    (a : Cart u H K) (b : Cart v L K) (f : V ⟶ T) (e : f ≫ u = v)
    (l : Cart f L H) (w : l.alg.hom ≫ a.alg.hom = b.alg.hom)
    {c : Γ(H.alg.X, ⊤)} {d : Γ(L.alg.X, ⊤)} {h : IsChar H c} {k : IsChar L d}
    (ed : l.alg.hom.appTop c = d) :
    f ≫ morph a c h = morph b d k

end OAI.NumberTheory.Transcendence.AGp
