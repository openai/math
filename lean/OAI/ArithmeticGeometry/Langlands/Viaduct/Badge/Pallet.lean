module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Badge.Leg
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Badge.Stamp
public import OAI.NumberTheory.Langlands.WireSys.Over
import OAI.NumberTheory.Langlands.PP.IsoMore
import OAI.NumberTheory.Langlands.RankPP.Transport
import OAI.NumberTheory.Langlands.Port.TensorLaws
import OAI.NumberTheory.Langlands.WireSys.Estimates

/-!
# Cofinal change of systems, transporting readings
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open OAI.NumberTheory.Langlands

/-! ## Moving sleeves and readings into larger systems -/

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Badge

open scoped Ac
open Filter

variable {W : Ac.{0}} [Tensor W]

open Port Grid

variable {D : Ac.{0}} [Tensor D] (F : TFun W D)
variable {X Y Z X' Y' : W} {ι κ : Type} {R : ι → W} {C : κ → W}

lemma apart_map {p : Port X Z} {q : Port Y Z} (h : p.Apart q) :
    (p.map F).Apart (q.map F) := by
  obtain ⟨a, rfl, rfl⟩ := h
  have l : (inl X Y).map F = (inl ..).trans (.ofIso (F.mul X Y)) := by
    rw [inl_ofIso, inl, map_mk]
    congr 1
    apply IsoA.ext
    change _ ≫ₐ F.map (aid _) = _
    rw [F.map_aid, Mor.seq_aid]
  have r : (inr X Y).map F = (inr ..).trans (.ofIso (F.mul X Y)) := by
    rw [inr, map_mk, inr, trans_mk_ofIso]
    congr 1
    exact IsoA.ext (F.braid ..)
  rw [map_trans, map_trans, l, r, trans_assoc, trans_assoc]
  exact ⟨_, rfl, rfl⟩

def Sleeve.slide (u : Sleeve R X) : Sleeve (fun i => F (R i)) (F X) where
  p i := (u.p i).map F
  apart _ _ h := apart_map F (u.apart h)

variable {F} {B : WireSys W} {B' : WireSys D} (i : B.EmbOver F B')

def pair (P : B.pred (X ⊗ₒ Y)) : B'.pred (F X ⊗ₒ F Y) :=
  B'.map (F.mul X Y).inv (i P)

lemma pair_cyl (Y : W) (a : B.pred X) :
    pair i (B.ten.cyl Y a) = B'.ten.cyl (F Y) (i a) := by
  rw [pair, i.app_cyl, B'.map_inv_hom]

lemma pair_rect (a : B.pred X) (b : B.pred Y) :
    pair i (B.ten.rect a b) = B'.ten.rect (i a) (i b) := by
  rw [pair, i.app_rect, B'.map_inv_hom]

variable (P Q : B.pred (X ⊗ₒ Y))

lemma pair_inf :
    pair i (P ⊓ Q) = pair i P ⊓ pair i Q := by
  rw [pair, i.app_inf, B'.map_inv_inf]; rfl

lemma rk_pair : rk (pair i P) = rk P :=
  (B'.rk_map_hom (F.mul X Y).symm _).trans (i.rk_app P)

lemma dist_pair : dist (pair i P) (pair i Q) = dist P Q :=
  (B'.dist_map_hom (F.mul X Y).symm _ _).trans (i.dist_app P Q)

lemma pair_eval (w : Expr ι) (x : ι → B.pred (X ⊗ₒ Y)) :
    pair i (w.eval x) = w.eval (fun j => pair i (x j)) := by
  unfold pair
  induction w <;> simp [*, B'.map_inv_inf, B'.map_sup]

lemma pair_port (p : Port X X') (q : Port Y Y') :
    pair i (B.ten.port (p.tensor q) P) =
      B'.ten.port ((p.map F).tensor (q.map F)) (pair i P) := by
  have a (r : Port (X ⊗ₒ Y) (X' ⊗ₒ Y')) :
      i (B.ten.port r P) = B'.ten.port (r.map F) (i P) := by
    cases r
    rw [map_mk, B.ten.port_mk, B'.ten.port_mk, i.app_map, i.app_cyl, ← B'.map_seq]
    rfl
  apply B'.map_hom_injective (F.mul X' Y')
  rw [pair, B'.map_hom_inv, a]
  conv => rhs; rw [← B'.ten.port_ofIso, ← B'.ten.port_trans, ← map_tensor,
    B'.ten.port_trans, B'.ten.port_ofIso, pair, B'.map_hom_inv]

lemma pair_full (onto : ∀ X, Function.Surjective (i.app (X := X))) :
    Function.Surjective (pair (X := X) (Y := Y) i) := by
  intro p
  obtain ⟨q, e⟩ := onto _ (B'.map (F.mul X Y).hom p)
  exact ⟨q, by rw [pair, e, B'.map_inv_hom]⟩

lemma rk_slide (u : Sleeve R X) (v : Sleeve C Y)
    (M : ∀ a b, B.pred (R a ⊗ₒ C b))
    (w : Expr (ι × κ)) :
    rk (w.eval (grid B' (fun a b => pair i (M a b)) (u.slide F) (v.slide F))) =
    rk (w.eval (grid B M u v)) := by
  rw [← rk_pair i, pair_eval]
  simp only [grid, pair_port, Sleeve.slide]

  rfl

end OAI.ArithmeticGeometry.Langlands.Viaduct.Badge

/-! ## Cofinal change of systems -/

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Badge

open scoped Ac
open Filter

variable {W : Ac.{0}} [Tensor W]

variable {D : Ac.{0}} [Tensor D] {F : TFun W D}
variable {B L : WireSys W} {B' L' : WireSys D}
variable {j : B.Emb L} {j' : B'.Emb L'}
variable {X Y : W}

/-- Change of wires, transporting both systems. After a passive spectator,
every new wire is an old wire. -/
structure Pallet (F : TFun W D) (j : B.Emb L) (j' : B'.Emb L') where
  src : B.EmbOver F B'
  dst : L.EmbOver F L'
  src_on (X : W) : Function.Surjective (src.app (X := X))
  dst_on (X : W) : Function.Surjective (dst.app (X := X))
  meet {X : W} (x : B.pred X) : dst (j x) = j' (src x)
  cofinal (Z : D) : ∃ Z' X, B'.mass Z' = 1 ∧ Nonempty (IsoA (Z ⊗ₒ Z') (F X))

namespace Pallet

variable (s : Pallet F j j')
variable {w : L.pred X} {k : ℝ}

lemma pair_meet (x : B.pred (X ⊗ₒ Y)) :
    pair s.dst (j x) = j' (pair s.src x) := by
  rw [pair, pair, s.meet, j'.app_map]

lemma test (w : L.pred X) (x : B.pred (X ⊗ₒ Y)) :
    rk (j' (pair s.src x) ⊓ L'.ten.cyl (F Y) (s.dst w)) =
    rk (j x ⊓ L.ten.cyl Y w) := by
  rw [← pair_meet, ← pair_cyl, ← pair_inf, rk_pair]

lemma cap : Capped j w k ↔ Capped j' (s.dst w) k := by
  constructor
  · intro h Z
    obtain ⟨Z', Y, m, ⟨e⟩⟩ := s.cofinal Z
    apply Seal.cof m e
    intro x
    obtain ⟨x, rfl⟩ := pair_full s.src s.src_on x
    rw [s.test, rk_pair]
    exact h Y x
  · intro h Y x
    have a := h _ (pair s.src x)
    rwa [s.test, rk_pair] at a

lemma defect_same (w : L.pred X) (k) (x : B.pred (X ⊗ₒ Y)) (d : L.pred Y) :
    defect j' (s.dst w) k (pair s.src x) (s.dst d) = defect j w k x d := by
  rw [defect, rk_pair, s.dst.rk_app, ← pair_meet, ← pair_rect, ← pair_inf, rk_pair]
  rfl

lemma tag (x : B.pred (X ⊗ₒ Y)) (a) :
    Tagged j' a (pair s.src x) ↔ Tagged j a x := by
  constructor
  · rintro ⟨w, k, hk, h, g, d, p⟩
    obtain ⟨w, rfl⟩ := s.dst_on X w
    obtain ⟨d, rfl⟩ := s.dst_on Y d
    rw [s.dst.rk_app] at g
    rw [s.defect_same] at p
    exact ⟨w, k, hk, s.cap.mpr h, g, d, p⟩
  · rintro ⟨w, k, hk, h, g, d, p⟩
    exact ⟨s.dst w, k, hk, s.cap.mp h, by rwa [s.dst.rk_app], s.dst d, by rwa [s.defect_same]⟩

lemma flick_back (x : B.pred (X ⊗ₒ Y)) (h : Flickers j' (pair s.src x)) :
    Flickers j x := by
  intro ε he
  obtain ⟨y, t, d⟩ := h ε he
  obtain ⟨y, rfl⟩ := pair_full s.src s.src_on y
  exact ⟨y, (s.tag y ε).mp t, by rwa [dist_pair] at d⟩

include s

lemma fit (Z : D) (mz : B'.mass Z = 1) :
    ∃ X, B.mass X = 1 ∧ Nonempty (Port Z (F X)) := by
  obtain ⟨Z', X, m, ⟨e⟩⟩ := s.cofinal Z
  exact ⟨X, by rw [s.src.mass_eq, ← B'.mass_iso e, B'.mass_tensor, mz, m, one_mul], ⟨.mk Z' e⟩⟩

lemma packs (h : Packs B.mass) : Packs B'.mass := by
  intro R hr
  choose Z m p using fun i => s.fit (R i) (hr i)
  obtain ⟨X, mx, ⟨u⟩⟩ := h Z m
  exact ⟨_, (s.src.mass_eq X).symm.trans mx, ⟨(u.slide F).pre (fun i => (p i).some)⟩⟩

end Pallet

end OAI.ArithmeticGeometry.Langlands.Viaduct.Badge
