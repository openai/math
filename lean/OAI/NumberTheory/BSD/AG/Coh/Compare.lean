module

public import OAI.NumberTheory.BSD.AG.Coh.Basic
public import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.Algebra.FiveLemma

/-!
# Comparison of Mayer–Vietoris sequences

Generic tool for propagation of cohomological isomorphisms in an
affine-cover induction. The variant with a tensor factor is for flat
base change and Künneth.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG.Sh
open Function TensorProduct

/-! ### Long exact sequences of groups -/

section

variable {A B C D E F : ℕ → Type*}
  [∀ n, AddCommGroup (A n)] [∀ n, AddCommGroup (B n)] [∀ n, AddCommGroup (C n)]
  [∀ n, AddCommGroup (D n)] [∀ n, AddCommGroup (E n)] [∀ n, AddCommGroup (F n)]

structure LES (f : ∀ n, A n →+ B n) (g : ∀ n, B n →+ C n) (d : ∀ n, C n →+ A (n+1)) : Prop where
  injective : Injective (f 0)
  exact₁ (n) : Exact (d n) (f (n+1))
  exact₂ (n) : Exact (f n) (g n)
  exact₃ (n) : Exact (g n) (d n)

theorem LES.bijective_le {f : ∀ n, A n →+ B n} {g : ∀ n, B n →+ C n} {d : ∀ n, C n →+ A (n+1)}
    {i : ∀ n, D n →+ E n} {j : ∀ n, E n →+ F n} {δ : ∀ n, F n →+ D (n+1)}
    (s : LES f g d) (t : LES i j δ)
    (a : ∀ n, A n →+ D n) (b : ∀ n, B n →+ E n) (c : ∀ n, C n →+ F n)
    (hf : ∀ n x, b n (f n x) = i n (a n x))
    (hg : ∀ n x, c n (g n x) = j n (b n x))
    (hd : ∀ n x, a _ (d n x) = δ n (c n x))
    (m : ℕ)
    (hb : ∀ n ≤ m, Bijective (b n)) (hc : ∀ n ≤ m, Bijective (c n)) :
    ∀ n ≤ m, Bijective (a n) := by
  have hi n : (i n).comp (a n) = (b n).comp (f n) := AddMonoidHom.ext fun x ↦ (hf n x).symm
  have hj n : (j n).comp (b n) = (c n).comp (g n) := AddMonoidHom.ext fun x ↦ (hg n x).symm
  have hδ n : (δ n).comp (c n) = (a _).comp (d n) := AddMonoidHom.ext fun x ↦ (hd n x).symm
  rintro (_|n) hn
  · exact AddMonoidHom.bijective_of_bijective_of_injective_of_left_exact _ _ _ _ _ _ _
      (hi 0) (hj 0) (s.exact₂ _) (t.exact₂ _) (hb _ hn) (hc _ hn).1 s.injective t.injective
  · exact AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
      _ _ _ _ _ _ _ _ _ _ _ _ _ (hj n) (hδ n) (hi _) (hj _)
      (s.exact₃ _) (s.exact₁ _) (s.exact₂ _) (t.exact₃ _) (t.exact₁ _) (t.exact₂ _)
      (hb _ (le_of_lt hn)).2 (hc _ (le_of_lt hn)) (hb _ hn) (hc _ hn).1

theorem LES.bijective {f : ∀ n, A n →+ B n} {g : ∀ n, B n →+ C n} {d : ∀ n, C n →+ A (n+1)}
    {i : ∀ n, D n →+ E n} {j : ∀ n, E n →+ F n} {δ : ∀ n, F n →+ D (n+1)}
    (s : LES f g d) (t : LES i j δ)
    (a : ∀ n, A n →+ D n) (b : ∀ n, B n →+ E n) (c : ∀ n, C n →+ F n)
    (hf : ∀ n x, b n (f n x) = i n (a n x))
    (hg : ∀ n x, c n (g n x) = j n (b n x))
    (hd : ∀ n x, a _ (d n x) = δ n (c n x))
    (hb : ∀ n, Bijective (b n)) (hc : ∀ n, Bijective (c n)) :
    ∀ n, Bijective (a n) :=
  fun n ↦ s.bijective_le t a b c hf hg hd n (fun i _ ↦ hb i) (fun i _ ↦ hc i) n le_rfl

variable {R : Type*} [CommRing R]
  [∀ n, Module R (A n)] [∀ n, Module R (B n)] [∀ n, Module R (C n)]

theorem LES.lTensor (f : ∀ n, A n →ₗ[R] B n) (g : ∀ n, B n →ₗ[R] C n)
    (d : ∀ n, C n →ₗ[R] A (n+1))
    (s : LES (fun n ↦ (f n).toAddMonoidHom) (fun n ↦ (g n).toAddMonoidHom)
      (fun n ↦ (d n).toAddMonoidHom))
    (T : Type*) [AddCommGroup T] [Module R T] [Module.Flat R T] :
    LES (fun n ↦ ((f n).lTensor T).toAddMonoidHom)
      (fun n ↦ ((g n).lTensor T).toAddMonoidHom)
      (fun n ↦ ((d n).lTensor T).toAddMonoidHom) where
  injective := Module.Flat.lTensor_preserves_injective_linearMap _ s.injective
  exact₁ n := Module.Flat.lTensor_exact _ (s.exact₁ n)
  exact₂ n := Module.Flat.lTensor_exact _ (s.exact₂ n)
  exact₃ n := Module.Flat.lTensor_exact _ (s.exact₃ n)

end

namespace MV

variable {X Y Z W : Space} {M : Sh X} {N : Sh Y} {P : Sh Z} {Q : Sh W}
  {f : Hom Y X} {h : Hom Z X} {i : Hom W Y} {j : Hom W Z}

def pairH (a : Map f M N) (b : Map h M P) (n : ℕ) : M.H n →+ N.H n × P.H n :=
  (a.H n).toAddMonoidHom.prod (b.H n).toAddMonoidHom

def diffH (c : Map i N Q) (d : Map j P Q) (n : ℕ) : N.H n × P.H n →+ Q.H n :=
  (c.H n).toAddMonoidHom.comp (AddMonoidHom.fst ..) -
    (d.H n).toAddMonoidHom.comp (AddMonoidHom.snd ..)

variable {a : Map f M N} {b : Map h M P} {c : Map i N Q} {d : Map j P Q}
  (s : MV a b c d) {R : Type} [CommRing R]

theorem les : LES (pairH a b) (diffH c d) s.δ :=
  ⟨s.injective, s.exact₁, s.exact₂, s.exact₃⟩

section
variable [Over R X] [Over R Y] [Over R Z] [Over R W]

def pairL (a : Map f M N) (b : Map h M P) (hf : f.IsOver R) (hh : h.IsOver R) (n : ℕ) :
    M.H n →ₗ[R] N.H n × P.H n :=
  (a.HOver hf n).prod (b.HOver hh n)

def diffL (c : Map i N Q) (d : Map j P Q) (hi : i.IsOver R) (hj : j.IsOver R) (n : ℕ) :
    N.H n × P.H n →ₗ[R] Q.H n :=
  (c.HOver hi n).comp (LinearMap.fst ..) - (d.HOver hj n).comp (LinearMap.snd ..)

def δL (s : MV a b c d) (hf : f.IsOver R) (hi : i.IsOver R) (n : ℕ) :
    Q.H n →ₗ[R] M.H (n+1) where
  __ := s.δ n
  map_smul' r x := by
    have he : (f.comp i).reg (algebraMap R (O X) r) = algebraMap R (O W) r :=
      (congrArg i.reg (hf r)).trans (hi r)
    change s.δ n (r • x) = r • s.δ n x
    simpa only [he,h_algebraMap_smul] using s.δ_smul (algebraMap R (O X) r) x
end

variable {X' Y' Z' W' : Space} {M' : Sh X'} {N' : Sh Y'} {P' : Sh Z'} {Q' : Sh W'}
  {f' : Hom Y' X'} {h' : Hom Z' X'} {i' : Hom W' Y'} {j' : Hom W' Z'}
  {a' : Map f' M' N'} {b' : Map h' M' P'} {c' : Map i' N' Q'} {d' : Map j' P' Q'}

variable {r : Hom X' X} {u : Hom Y' Y} {v : Hom Z' Z} {w : Hom W' W}

include s in
theorem bijective (s' : MV a' b' c' d')
    {e : Map r M M'} {g : Map u N N'} {k : Map v P P'} {l : Map w Q Q'}
    (ha : Square a e g a') (hb : Square b e k b')
    (hc : Square c g l c') (hd : Square d k l d')
    (hg : ∀ n, Bijective (g.H n)) (hk : ∀ n, Bijective (k.H n))
    (hl : ∀ n, Bijective (l.H n)) : ∀ n, Bijective (e.H n) := by
  refine s.les.bijective s'.les (fun n ↦ (e.H n).toAddMonoidHom)
    (fun n ↦ (g.H n).toAddMonoidHom.prodMap (k.H n).toAddMonoidHom)
    (fun n ↦ (l.H n).toAddMonoidHom)
    (fun _ x ↦ Prod.ext (ha.H x) (hb.H x)) ?_ (fun _ ↦ s.natural s' ha hb hc hd)
    (fun n ↦ (hg n).prodMap (hk n)) hl
  intro n x
  change l.H n (c.H n x.1 - d.H n x.2) = _
  rw [map_sub, hc.H, hd.H]
  rfl

variable [Over R X] [Over R Y] [Over R Z] [Over R W]
  {T : Type*} [AddCommGroup T] [Module R T]

include s in
/-- Compare Mayer–Vietoris after tensoring by a flat module. The four
comparison maps, evaluated on any pure tensors with the same left
factor, should come from compatible maps of sheaves. -/
theorem bijective_tensor_le [Module.Flat R T] (s' : MV a' b' c' d')
    (hf : f.IsOver R) (hh : h.IsOver R) (hi : i.IsOver R) (hj : j.IsOver R)
    (e : T → Map r M M') (g : T → Map u N N') (k : T → Map v P P') (l : T → Map w Q Q')
    (α : ∀ n, (T ⊗[R] M.H n) →+ M'.H n)
    (β : ∀ n, (T ⊗[R] N.H n) →+ N'.H n)
    (γ : ∀ n, (T ⊗[R] P.H n) →+ P'.H n)
    (η : ∀ n, (T ⊗[R] Q.H n) →+ Q'.H n)
    (ha : ∀ t, Square a (e t) (g t) a') (hb : ∀ t, Square b (e t) (k t) b')
    (hc : ∀ t, Square c (g t) (l t) c') (hd : ∀ t, Square d (k t) (l t) d')
    (he : ∀ n t x, α n (t ⊗ₜ[R] x) = (e t).H n x)
    (hg : ∀ n t x, β n (t ⊗ₜ[R] x) = (g t).H n x)
    (hk : ∀ n t x, γ n (t ⊗ₜ[R] x) = (k t).H n x)
    (hl : ∀ n t x, η n (t ⊗ₜ[R] x) = (l t).H n x)
    (m : ℕ)
    (hβ : ∀ n ≤ m, Bijective (β n)) (hγ : ∀ n ≤ m, Bijective (γ n))
    (hη : ∀ n ≤ m, Bijective (η n)) : ∀ n ≤ m, Bijective (α n) := by
  let p (n) := TensorProduct.prodRight R R T (N.H n) (P.H n)
  let σ (n) := ((β n).prodMap (γ n)).comp ((p n).toLinearMap.toAddMonoidHom)
  have hσ n (hn : n ≤ m) : Bijective (σ n) :=
    ((hβ n hn).prodMap (hγ n hn)).comp (p n).bijective
  have tmul n (t : T) (x : N.H n × P.H n) :
      σ n (t ⊗ₜ[R] x) = ((g t).H n x.1, (k t).H n x.2) := by
    simp [σ, p, hg, hk]
  have sl := LES.lTensor (pairL a b hf hh) (diffL c d hi hj)
    (s.δL hf hi) s.les T
  refine sl.bijective_le s'.les α σ η ?_ ?_ ?_ m hσ hη
  · intro n x
    induction x with
    | add _ _ hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
    | tmul t y =>
      change σ n (((pairL a b hf hh n).lTensor T) (t ⊗ₜ[R] y)) = _
      rw [LinearMap.lTensor_tmul, tmul, he]
      exact Prod.ext ((ha t).H y) ((hb t).H y)
  · intro n x
    induction x with
    | add _ _ hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
    | tmul t y =>
      change η n (((diffL c d hi hj n).lTensor T) (t ⊗ₜ[R] y)) = _
      rw [LinearMap.lTensor_tmul, hl, tmul]
      change (l t).H n (c.H n y.1 - d.H n y.2) = _
      rw [map_sub, (hc t).H, (hd t).H]
      rfl
  · intro n x
    induction x with
    | add _ _ hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
    | tmul t y =>
      change α _ (((s.δL hf hi n).lTensor T) (t ⊗ₜ[R] y)) = _
      rw [LinearMap.lTensor_tmul, he, hl]
      exact s.natural s' (ha t) (hb t) (hc t) (hd t) y

include s in
theorem bijective_tensor [Module.Flat R T] (s' : MV a' b' c' d')
    (hf : f.IsOver R) (hh : h.IsOver R) (hi : i.IsOver R) (hj : j.IsOver R)
    (e : T → Map r M M') (g : T → Map u N N') (k : T → Map v P P') (l : T → Map w Q Q')
    (α : ∀ n, (T ⊗[R] M.H n) →+ M'.H n)
    (β : ∀ n, (T ⊗[R] N.H n) →+ N'.H n)
    (γ : ∀ n, (T ⊗[R] P.H n) →+ P'.H n)
    (η : ∀ n, (T ⊗[R] Q.H n) →+ Q'.H n)
    (ha : ∀ t, Square a (e t) (g t) a') (hb : ∀ t, Square b (e t) (k t) b')
    (hc : ∀ t, Square c (g t) (l t) c') (hd : ∀ t, Square d (k t) (l t) d')
    (he : ∀ n t x, α n (t ⊗ₜ[R] x) = (e t).H n x)
    (hg : ∀ n t x, β n (t ⊗ₜ[R] x) = (g t).H n x)
    (hk : ∀ n t x, γ n (t ⊗ₜ[R] x) = (k t).H n x)
    (hl : ∀ n t x, η n (t ⊗ₜ[R] x) = (l t).H n x)
    (hβ : ∀ n, Bijective (β n)) (hγ : ∀ n, Bijective (γ n))
    (hη : ∀ n, Bijective (η n)) : ∀ n, Bijective (α n) :=
  fun n ↦ s.bijective_tensor_le s' hf hh hi hj e g k l α β γ η ha hb hc hd he hg hk hl
    n (fun i _ ↦ hβ i) (fun i _ ↦ hγ i) (fun i _ ↦ hη i) n le_rfl

end MV
end OAI.NumberTheory.BSD.AG.Sh
