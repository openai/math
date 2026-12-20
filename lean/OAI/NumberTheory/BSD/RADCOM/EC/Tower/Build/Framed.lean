module
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Group
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Canon
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.RingTheory.LocalRing.Basic

/-!
# Framed points and Compatible points on the division tower

A Framed point assigns a multiplicative basis of every line fiber,
compatible with rigid isomorphisms (see `Line.Rigid`). They are covariant.

A Compatible point assigns such a point for each positive level, compatible
under multiplication maps. Evaluating sections with respect to these bases
yields functions on Compatible points.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Tower.Construction

open CategoryTheory AG AG.Space

variable {K : Type} [Field K] (X : Space K) [X.Group]

structure Framed where
  val : X (.self K)
  basis : Line X → K
  basis_add : ∀ L M, basis (L + M) = basis L * basis M
  basis_rigid {L : Line X} {s : X.Fn} : L.Rigid 0 s → basis L = s val

namespace Framed

variable {X} {Y Z : Space K} [Y.Group] [Z.Group] {f : X ⟶ Y} {g : Y ⟶ Z}

lemma ext {p q : Framed X} (h : p.val = q.val) (h' : ∀ L, p.basis L = q.basis L) :
    p = q := by
  have := funext h'
  cases p; cases q; congr

variable (p : Framed X)

lemma basis_zero : p.basis 0 = 1 := p.basis_rigid .one

lemma basis_ne_zero (L : Line X) : p.basis L ≠ 0 := by
  have h := p.basis_add L (-L)
  rw [add_neg_cancel, basis_zero] at h
  exact left_ne_zero_of_mul (h ▸ one_ne_zero)

def map (hf : f.Additive) : Framed Y where
  val := f p.val
  basis L := p.basis (L.pull f)
  basis_add _ _ := by rw [Line.pull_add, p.basis_add]
  basis_rigid hs := p.basis_rigid (hs.comap f hf.zero_comp)

lemma map_map (hf : f.Additive) (hg : g.Additive) :
    (p.map hf).map hg = p.map (hf.comp hg) := rfl

lemma map_congr {f' : X ⟶ Y} {hf : f.Additive} {hf' : f'.Additive} (e : f = f') :
    p.map hf = p.map hf' := by cases e; rfl

lemma map_id : p.map .id = p := rfl

def eval (L : Line X) : X.Fn →ₗ[K] K where
  toFun s := s p.val / p.basis L
  map_add' _ _ := add_div _ _ _
  map_smul' _ _ := mul_div_assoc _ _ _

lemma eval_apply (L : Line X) (s : X.Fn) : p.eval L s = s p.val / p.basis L := rfl

lemma eval_one : p.eval 0 1 = 1 := by
  rw [eval_apply, basis_zero, div_one]
  rfl

lemma eval_mul (L M : Line X) (s t : X.Fn) :
    p.eval (L + M) (s * t) = p.eval L s * p.eval M t := by
  rw [eval_apply, eval_apply, eval_apply, basis_add, div_mul_div_comm]
  rfl

lemma eval_rigid {L : Line X} {s : X.Fn} (hs : L.Rigid 0 s) :
    p.eval L s = 1 := by
  rw [eval_apply, ← p.basis_rigid hs, div_self (p.basis_ne_zero L)]

lemma eval_map (hf : f.Additive) (L : Line Y) (s : Y.Fn) :
    (p.map hf).eval L s = p.eval (L.pull f) (f.comap s) := rfl

end Framed

structure Compatible where
  get : ∀ D : ℕ, 0 < D → Framed X
  compatible {D n : ℕ} (hD : 0 < D) (hn : 0 < n) :
    get D hD = (get (D*n) (Nat.mul_pos hD hn)).map (.nsmul .id n)

/-- Ambient large function algebra. -/
abbrev Large := Compatible X → K

variable {X} {L M : Line X} {D n : ℕ}

lemma Compatible.ext {p q : Compatible X} (h : ∀ D hD, p.get D hD = q.get D hD) :
    p = q := by
  have : p.get = q.get := funext fun D => funext (h D)
  cases p; cases q; congr

/-- Evaluate at compatible framed points at level D. -/
def emb (D : ℕ) (L : Line X) : X.Fn →ₗ[K] Large X :=
  if h : 0 < D then LinearMap.pi fun p => (p.get D h).eval L else 0

lemma emb_apply (hD : 0 < D) (L : Line X) (s : X.Fn) (p : Compatible X) :
    emb D L s p = (p.get D hD).eval L s := by
  rw [emb, dite_eq_left hD]
  rfl

lemma emb_one (hD : 0 < D) : emb D (0 : Line X) 1 = 1 := by
  funext p
  rw [Pi.one_apply, emb_apply hD, Framed.eval_one]

lemma emb_mul (hD : 0 < D) (L M : Line X) (s t : X.Fn) :
    emb D (L + M) (s * t) = emb D L s * emb D M t := by
  funext p
  rw [Pi.mul_apply, emb_apply hD, emb_apply hD, emb_apply hD, Framed.eval_mul]

lemma emb_rigid (hD : 0 < D) {s : X.Fn} (hs : L.Rigid 0 s) :
    emb D L s = 1 := by
  funext p
  rw [Pi.one_apply, emb_apply hD, Framed.eval_rigid _ hs]

lemma emb_canon (hD : 0 < D) (h : (M - L).Ready 0) (s : X.Fn) :
    emb D M ((M - L).canon 0 * s) = emb D L s := by
  have := emb_mul hD (M - L) L ((M - L).canon 0) s
  rwa [sub_add_cancel, emb_rigid hD h.rigid, one_mul] at this

lemma emb_transition (hD : 0 < D) (hn : 0 < n) (L : Line X) (s : X.Fn) :
    emb (D*n) (L.pull (n • 𝟙 X)) (Hom.comap (n • 𝟙 X) s) = emb D L s := by
  funext p
  rw [emb_apply (Nat.mul_pos hD hn), emb_apply hD, p.compatible hD hn, Framed.eval_map]

end OAI.NumberTheory.BSD.RADCOM.Tower.Construction
