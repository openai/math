module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Bark.Sway
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Trail.TrailRealization
import Mathlib.RingTheory.Unramified.Finite

/-!
# Finite marking torsors ("stock")
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
open Plate Common.TruncPath Filter _root_.Topology Topology

namespace Bark
variable {R : Type} [CommRing R]
open scoped TensorProduct

open Classical in
/-- Dual functions; thus an interpolation formula on every fiber. -/
lemma exists_dual (X : Bark R) {I : Type} [Fintype I] (d : Module.Basis I R X.S) :
    ∃ v : I → X.S, ∀ a (x y : X.Leaf a),
      ∑ i, x.1 (d i) * y.1 (v i) = if x = y then 1 else 0 := by
  obtain ⟨t,h,h1⟩ := (Algebra.FormallyUnramified.iff_exists_tensorProduct
    (R := R) (S := X.S)).mp inferInstance
  obtain ⟨v,rfl⟩ : ∃ v : I → X.S, t = ∑ i, d i ⊗ₜ[R] v i := by
    clear h h1
    induction t with
    | add _ _ i j =>
      obtain ⟨v,rfl⟩ := i
      obtain ⟨w,rfl⟩ := j
      exact ⟨v+w,by simp [TensorProduct.tmul_add, Finset.sum_add_distrib]⟩
    | tmul x y =>
      refine ⟨fun i => d.repr x i • y, ?_⟩
      simp_rw [← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul, d.sum_repr]
  refine ⟨v,fun a x y => ?_⟩
  split
  · subst y
    simpa only [map_sum,Algebra.TensorProduct.lmul'_apply_tmul,map_mul,map_one] using congrArg x.1 h1
  rename_i ne
  obtain ⟨s,hs⟩ : ∃ s, y.1 s ≠ x.1 s :=
    not_forall.mp (fun e => ne (Subtype.ext (RingHom.ext e)).symm)
  let := a.toAlgebra
  let f (u : X.Leaf a) : X.S →ₐ[R] ℂ := { u.1 with commutes' := X.leaf_A u }
  have e := congrArg (Algebra.TensorProduct.lift (f x) (f y) fun _ _ => .all ..) (h s)
  simp only [map_mul,map_sub,map_sum,map_zero,Algebra.TensorProduct.lift_tmul,map_one,
    one_mul,mul_one] at e
  exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr hs)

variable {a : R →+* ℂ}

lemma realize [IsDomain R] (hr : Ardy R) {Z : Type} [Finite Z]
    (π : Track a →* Equiv.Perm Z) (hc : ∀ᶠ p in 𝓝 1, π p = 1) :
    ∃ (X : Bark R) (e : Z ≃ X.Leaf a), ∀ p z, p.act _ X.rep (e z) = e (π p z) := by
  obtain ⟨E, he,f,hf⟩ := Trail.realize hr π hc
  obtain ⟨X,⟨i⟩⟩ := exists_iso he
  refine ⟨X,f.trans (Web.isoApp i a), fun p z => ?_⟩
  simp only [Equiv.trans_apply,hf]
  exact (p.naturality i.hom he X.rep _).symm

lemma full [IsDomain R] (hr : Ardy R) (X Y : Bark R) (f : X.Leaf a → Y.Leaf a)
    (h : ∀ (p : Track a) x, f (p.act _ X.rep x) = p.act _ Y.rep (f x)) :
    ∃ φ, (Y.hom X φ).app a = f := by
  obtain ⟨u,hu⟩ := Trail.full hr X.rep Y.rep f h
  obtain ⟨φ,rfl⟩ := Y.hom_full X hr u
  exact ⟨φ,hu⟩

end Bark

/-- Finite torsor of markings. G acts on markings from the right.
Chosen marking at probe; track action is left multiplication. -/
structure Stock (B : Latch) (t : Tip B.U) where
  G : Type
  [group : Group G]
  [fin : Fintype G]
  ρ : Track (B.probe t) →* G
  surj : Function.Surjective ρ
  X : Bark B.R
  root : G ≃ X.End t
  act (p) (g) : p.act _ X.rep (root g) = root (ρ p * g)

namespace Stock
attribute [instance] group fin
variable {B : Latch} {t : Tip B.U} (S : Stock B t)

lemma exists_of {M : Type} [Monoid M] [Finite M]
    (f : Track (B.probe t) →* M) (hf : ∀ᶠ p in 𝓝 1, f p = 1) :
    ∃ S : Stock B t, ∀ p q, S.ρ p = S.ρ q ↔ f p = f q := by
  let G : Type := f.toHomUnits.range
  let r := f.toHomUnits.rangeRestrict
  have he (p q) : r p = r q ↔ f p = f q :=
    Subtype.ext_iff.trans Units.ext_iff
  let π := MulAction.toPermHom G G
  have hc : ∀ᶠ p in 𝓝 1, π (r p) = 1 := hf.mono fun p hp => by
    rw [(he p 1).mpr (by rw [hp,map_one]),map_one,map_one]
  obtain ⟨X,e,h⟩ := Bark.realize B.minus.ardy (π.comp r) hc
  let : Fintype G := Fintype.ofFinite _
  exact ⟨⟨G,r,MonoidHom.rangeRestrict_surjective _,X,e,h⟩,he⟩

lemma continuous : ∀ᶠ p in 𝓝 1, S.ρ p = 1 := by
  filter_upwards [Trail.eventually_act (1 : Track (B.probe t)) S.X.rep] with p hp
  simpa [hp] using (S.act p 1).symm

def size : ℕ+ := ⟨Fintype.card S.G,Fintype.card_pos⟩

def mon : Loop t.base →* S.G := S.ρ.comp (B.spin t)

lemma size_eq : S.size.val = Nat.card S.G := (Nat.card_eq_fintype_card).symm

lemma pow_size (g : S.G) : g ^ (S.size : ℕ) = 1 := pow_card_eq_one

lemma mon_apply (γ) : S.mon γ = S.ρ (B.spin t γ) := by rfl

lemma fan (g) : S.X.fan t (S.root g) = S.root (S.mon t.turn * g) := S.act _ _

lemma fan_pow_size : S.X.fan t ^ (S.size : ℕ) = 1 := by
  ext x : 1
  obtain ⟨g,rfl⟩ := S.root.surjective x
  have h (n : ℕ) : (S.X.fan t ^ n) (S.root g) = S.root (S.mon t.turn ^ n * g) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih,S.fan,pow_succ',mul_assoc]
  rw [h,S.pow_size,one_mul]; rfl

variable {a : B.R →+* ℂ} (p : Trail (B.probe t) a)

def branch : S.G ≃ S.X.Leaf a := S.root.trans (p.act _ S.X.rep)

lemma branch_act (q : Track (B.probe t)) (g) :
    S.branch q g = S.root (S.ρ q * g) := S.act _ _

lemma ext {x y : S.X.S}
    (h : ∀ {a} (p : Trail (B.probe t) a) g, (S.branch p g).1 x = (S.branch p g).1 y) : x = y := by
  refine sub_eq_zero.mp (S.X.zero_of_all_leaf _ fun u z => ?_)
  obtain ⟨p⟩ := Trail.nonempty B.minus.ardy (B.probe t) (B.minus.atPoint u)
  obtain ⟨g,rfl⟩ := (S.branch p).surjective z
  rw [map_sub,h,sub_self]

/-- Branch-wise assignment realized by algebra map. -/
lemma full (Y : Bark B.R) (f : S.G → Y.End t)
    (h : ∀ q g, f (S.ρ q * g) = q.act _ Y.rep (f g)) :
    ∃ φ : Y.S →ₐ[B.R] S.X.S, ∀ {a} (p : Trail (B.probe t) a) g s,
      (S.branch p g).1 (φ s) = (p.act _ Y.rep (f g)).1 s := by
  obtain ⟨φ,hφ⟩ := Bark.full B.minus.ardy S.X Y (f ∘ S.root.symm) (by
    intro q x
    obtain ⟨g,rfl⟩ := S.root.surjective x
    simp [S.act,h])
  refine ⟨φ,fun {a} p g s => ?_⟩
  have e := p.naturality (Y.hom S.X φ) S.X.rep Y.rep (S.root g)
  rw [hφ,Function.comp_apply,Equiv.symm_apply_apply] at e
  exact congrArg (fun x : Y.Leaf a => x.1 s) e

private lemma exists_deck (k : S.G) :
    ∃ φ : S.X.S →ₐ[B.R] S.X.S, ∀ {a} (p : Trail (B.probe t) a) g s,
      (S.branch p g).1 (φ s) = (S.branch p (g*k)).1 s :=
  S.full S.X (fun g => S.root (g*k)) (by intros; rw [S.act,mul_assoc])

def deck (g : S.G) : S.X.S →ₐ[B.R] S.X.S := (S.exists_deck g).choose

lemma branch_deck (g k) (s) :
    (S.branch p g).1 (S.deck k s) = (S.branch p (g*k)).1 s :=
  (S.exists_deck k).choose_spec p g s

lemma branch_apply (g) : S.branch p g = p.act _ S.X.rep (S.root g) := by rfl

lemma root_deck (g k) (s) : (S.root g).1 (S.deck k s) = (S.root (g*k)).1 s :=
  S.branch_deck (.refl _) g k s

lemma deck_one (s) : S.deck 1 s = s := S.ext (by intros; rw [branch_deck,mul_one])

lemma deck_mul (g k) (s) : S.deck (g*k) s = S.deck g (S.deck k s) :=
  S.ext (by intros; rw [branch_deck,branch_deck,branch_deck,mul_assoc])

lemma deck_D (g) (s) : S.deck g (S.X.D s) = S.X.D (S.deck g s) :=
  (S.X.D_natural ..).symm

abbrev eval (u : Univ t.base) := S.X.rustle (S.root 1) u

lemma branch_eval (u : Univ t.base) : (S.branch (B.minus.trail u.q) 1).1 = S.eval u := by rfl

lemma rustle_deck (g k) (u : Univ t.base) (s) :
    S.X.rustle (S.root g) u (S.deck k s) = S.X.rustle (S.root (g*k)) u s :=
  S.branch_deck (B.minus.trail u.q) g k s

lemma eval_deck (k) (u) (s) : S.eval u (S.deck k s) = S.X.rustle (S.root k) u s := by
  rw [eval,S.rustle_deck,one_mul]

lemma eval_smul (γ : Loop t.base) (u) (s) :
    S.eval (γ • u) s = S.eval u (S.deck (S.mon γ)⁻¹ s) := by
  rw [S.eval_deck,eval,S.X.rustle_smul,S.X.sway_spin]
  congr 2
  rw [Equiv.symm_apply_eq,S.act,mon_apply,mul_inv_cancel]

section Descend
variable (T : Stock B t) (r : S.G →* T.G)
    (hr : ∀ q, r (S.ρ q) = T.ρ q)

include hr in
/-- Invariant function descends to lower level. -/
lemma descend (s : S.X.S) (hs : ∀ k, r k = 1 → S.deck k s = s) :
    ∃ y : T.X.S, ∀ {a} (p : Trail (B.probe t) a) g,
      (S.branch p g).1 s = (T.branch p (r g)).1 y := by
  classical
  obtain ⟨φ,hφ⟩ := S.full T.X (fun g => T.root (r g)) (by intros; rw [T.act,map_mul,hr])
  let d := Module.finBasis B.R T.X.S
  obtain ⟨v,hv⟩ := T.X.exists_dual d
  let tr := S.X.traceFn (Module.finBasis B.R S.X.S)
  let E := Finset.univ.filter fun k => r k = 1
  let m := E.card
  let c := B.minus.C (m: B.K)⁻¹
  refine ⟨c • ∑ i, tr (s * φ (v i)) • d i, fun {a} p g => ?_⟩
  have ep (x y : T.G) : ∑ i, (T.branch p x).1 (d i) * (T.branch p y).1 (v i) =
      if x = y then 1 else 0 := by simp [hv]
  have et x : a (tr x) = ∑ k, (S.branch p (g*k)).1 x :=
    (S.X.trace_eval _ a _).trans (((Equiv.mulLeft g).trans (S.branch p)).sum_comp
      (fun z => z.1 x)).symm
  have ey k x : (S.branch p k).1 (φ x) = (T.branch p (r k)).1 x := hφ _ _ _
  simp_rw [T.X.leaf_smul, map_sum]
  have ep' (x y : T.G) : ∑ i, (T.branch p y).1 (v i) * (T.branch p x).1 (d i) =
      if x = y then 1 else 0 := by rw [← ep]; apply Finset.sum_congr rfl; intros; exact mul_comm ..
  simp_rw [T.X.leaf_smul,et,map_mul,ey,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,ep']
  have ek (k : S.G) :
      (S.branch p (g*k)).1 s * (if r g = r (g*k) then 1 else 0) =
        if r k = 1 then (S.branch p g).1 s else 0 := by
    rw [map_mul r,← S.branch_deck]
    by_cases h : r k = 1
    · rw [hs k h,h,mul_one,_root_.ite_eq_left rfl,_root_.ite_eq_left rfl,mul_one]
    · simp [h]
  have ec : a c = (m:ℂ)⁻¹ := by
    change a.comp B.minus.C _ = _
    rw [map_inv₀,map_natCast]
  have hm : 0 < m := Finset.card_pos.mpr ⟨1,by simp [E]⟩
  simp_rw [ek]
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,ec]
  exact (inv_mul_cancel_left₀ (by exact_mod_cast hm.ne' : (m:ℂ) ≠ 0) _).symm

include hr in
lemma descend_eval (s : S.X.S) (hs : ∀ k, r k = 1 → S.deck k s = s) :
    ∃ y : T.X.S, ∀ u, S.eval u s = T.eval u y := by
  obtain ⟨y,hy⟩ := S.descend T r hr s hs
  refine ⟨y,fun u => ?_⟩
  rw [← S.branch_eval,hy,map_one,T.branch_eval]

end Descend

end Stock
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
