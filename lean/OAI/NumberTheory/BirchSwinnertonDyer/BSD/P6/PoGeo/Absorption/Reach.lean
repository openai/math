module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.RealizeGeometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Eligible
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Structure
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Models
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Zero
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProductTopology
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Generator

/-!
# Padding

Reducing all eligible systems to one cohomology group in one degree,
up to twist & subquotient.

* Consolidation: if given a nonempty family of systems such that the product of
  any two embeds into another member, then anything detected by that family
  embeds into one member.
* Reachability: the goal for a particular degree and twist.
* Starting from geometric inputs — ability to combine by tensor,
  combine by sums in degree ≠ 0, and reach the unit with two specific
  (degree, twist) pairs — we have enough padding to reach anything eligible
  (with arbitrarily large even degree).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Absorption

open Plate CategoryTheory AlgebraicGeometry Function
open scoped Common.Analytic

variable {V : Type} [AddCommGroup V] [Module ℚ V]
variable {W : Type} [AddCommGroup W] [Module ℚ W]
variable {A : Rzn V} {B : Rzn W}

def Embeds (A : Rzn V) (B : Rzn W) : Prop :=
  ∃ f : V →ₗ[ℚ] W, A.Hom B f ∧ Injective f

lemma Embeds.piece (h : Embeds A B) : A.Piece B := by
  obtain ⟨_,hf,hi⟩ := h
  exact hf.piece_inj hi

lemma embeds_right (h : ∀ x : V, x = 0) : Embeds (A.prod B) B :=
  ⟨_, A.hom_snd B, fun _ _ e => Prod.ext ((h _).trans (h _).symm) e⟩

lemma embeds_left (h : ∀ y : W, y = 0) : Embeds (A.prod B) A :=
  ⟨_, A.hom_fst B, fun _ _ e => Prod.ext e ((h _).trans (h _).symm)⟩

abbrev H (X : QP Qbar) (n : ℤ) := X.realizeN (.id _) n

def Capacity (P : QP Qbar → Prop) (n : ℤ) : Prop :=
  ∀ X Y, P X → P Y → ∃ Z, P Z ∧ Embeds ((H X n).prod (H Y n)) (H Z n)

theorem consolidate {P : QP Qbar → Prop} (hp : ∃ X, P X) (n : ℤ)
    (hc : Capacity P n)
    (h : ∀ x : V, x ≠ 0 → ∃ X f, P X ∧ A.Hom (H X n) f ∧ f x ≠ 0) :
    ∃ X, P X ∧ Embeds A (H X n) := by
  -- As in Rzn.Eligible.of_detect, minimize kernel.
  have := A.finite
  let S : Set (Submodule ℚ V) :=
    {p | ∃ X f, P X ∧ A.Hom (H X n) f ∧ LinearMap.ker f = p}
  obtain ⟨T,hT⟩ := hp
  obtain ⟨p,hp⟩ := WellFoundedLT.exists_minimal inferInstance S
    ⟨_,T,0,hT,.zero,rfl⟩
  obtain ⟨X,f,hX,hf,rfl⟩ := hp.1
  refine ⟨X,hX,f,hf,(injective_iff_map_eq_zero f).mpr ?_⟩
  intro x hx
  by_contra hne
  obtain ⟨Y,g,hY,hg,hx'⟩ := h x hne
  obtain ⟨Z,hZ,i,hi,hi'⟩ := hc X Y hX hY
  have mem : LinearMap.ker (f.prod g) ∈ S :=
    ⟨Z,_,hZ,hi.comp (hf.prod hg),LinearMap.ker_comp_of_ker_eq_bot _
      (LinearMap.ker_eq_bot.mpr hi')⟩
  have le := hp.2 mem (fun _ h => congrArg Prod.fst (LinearMap.mem_ker.mp h))
  exact hx' (congrArg Prod.snd (LinearMap.mem_ker.mp (le hx)))

private lemma prod_twist (A : Rzn V) (B : Rzn W) (t : ℤ) :
    (A.twist t).prod (B.twist t) = (A.prod B).twist t := by
  symm
  apply Rzn.Hom.id_eq
  exact ((A.hom_fst B).twist t).prod ((A.hom_snd B).twist t)

/-- Reachability in degree n and twist t. -/
def Reach (A : Rzn V) (n t : ℤ) : Prop :=
  ∃ X, A.Piece ((H X n).twist t)

structure Fuel : Prop where
  capacity : ∀ n, n ≠ 0 → Capacity (fun _ => True) n
  kunneth (X Y : QP Qbar) (n m : ℤ) :
    ((H X n).tensor (H Y m)).Piece (H (X.prod Y) (n+m))
  small : Reach Rzn.unit 1 1
  large : Reach Rzn.unit 3 2

variable {n m t u : ℤ} (s : Fuel)

lemma basic (X : QP Qbar) (n) : Reach (H X n) n 0 :=
  ⟨X,by rw [Rzn.twist_zero]⟩

namespace Reach

lemma piece (h : Reach A n t) (hp : B.Piece A) : Reach B n t := by
  obtain ⟨X,hX⟩ := h
  exact ⟨X,hp.trans hX⟩

lemma twist (h : Reach A n t) (u : ℤ) : Reach (A.twist u) n (t+u) := by
  obtain ⟨X,hX⟩ := h
  exact ⟨X,by simpa only [Rzn.twist_twist] using hX.twist u⟩

include s

lemma tensor (h : Reach A n t) (h' : Reach B m u) :
    Reach (A.tensor B) (n+m) (t+u) := by
  obtain ⟨X,hX⟩ := h
  obtain ⟨Y,hY⟩ := h'
  refine ⟨X.prod Y,(hX.tensor hY).trans ?_⟩
  rw [Rzn.tensor_twist]
  exact (s.kunneth ..).twist _

lemma prod (hne : n ≠ 0) (h : Reach A n t) (h' : Reach B n t) :
    Reach (A.prod B) n t := by
  obtain ⟨X,hX⟩ := h
  obtain ⟨Y,hY⟩ := h'
  obtain ⟨Z,_,hz⟩ := s.capacity n hne X Y trivial trivial
  refine ⟨Z,(hX.prod hY).trans ?_⟩
  rw [prod_twist]
  exact hz.piece.twist t

lemma pad (h : Reach A n t) (h' : Reach Rzn.unit m u) :
    Reach A (n+m) (t+u) :=
  (h.tensor s h').piece (A.hom_rid.piece_surj (TensorProduct.rid ℚ V).surjective)

lemma repeat_pad (h : Reach A n t) (h' : Reach Rzn.unit m u) (k : ℕ) :
    Reach A (n + m*k) (t + u*k) := by
  induction k with
  | zero => simpa
  | succ k ih => simpa only [Nat.cast_succ,mul_add,mul_one,← add_assoc] using ih.pad s h'

open Filter in
lemma uniform (h : Reach A n t) :
    ∀ᶠ r : ℕ in atTop, Reach A (4*r) (3*r) := by
  filter_upwards [eventually_ge_atTop (n-t).toNat,
    eventually_ge_atTop (3*t-2*n).toNat] with r hr hr'
  let k := ((r : ℤ) + 2*n - 3*t).toNat
  let l := ((r : ℤ) - n + t).toNat
  have ek : (k : ℤ) = _ := Int.toNat_of_nonneg (by omega)
  have el : (l : ℤ) = _ := Int.toNat_of_nonneg (by omega)
  rw [show 4 * (r : ℤ) = n + 1*k + 3*l by omega,
      show 3 * (r : ℤ) = t + 1*k + 2*l by omega]
  exact (h.repeat_pad s s.small k).repeat_pad s s.large l

end Reach

include s

open Filter in
lemma reachable (h : A.Eligible) : ∃ n t, Reach A n t := by
  induction h with
  | @of_geometric _ _ _ X h =>
    let P (M : Rzn.Obj) := ∃ n t, Reach M.X n t
    change P X.pack
    obtain ⟨Y,i,e⟩ := h.exists
    rw [e]
    exact ⟨_,_,basic Y i⟩
  | piece _ hp ih =>
    obtain ⟨_,_,h⟩ := ih
    exact ⟨_,_,h.piece hp⟩
  | tensor _ _ ih ih' =>
    obtain ⟨_,_,h⟩ := ih
    obtain ⟨_,_,h'⟩ := ih'
    exact ⟨_,_,h.tensor s h'⟩
  | prod _ _ ih ih' =>
    obtain ⟨_,_,h⟩ := ih
    obtain ⟨_,_,h'⟩ := ih'
    obtain ⟨r, ⟨hr,hr'⟩, hr0⟩ := (((h.uniform s).and (h'.uniform s)).and
      (eventually_gt_atTop 0)).exists
    exact ⟨_,_,hr.prod s (by omega) hr'⟩
  | twist _ m ih =>
    obtain ⟨_,_,h⟩ := ih
    exact ⟨_,_,h.twist m⟩

open Filter in
lemma reachable_even (h : A.Eligible) (b : ℕ) :
    ∃ r : ℕ, b < r ∧ ∃ t, Reach A (2*r) t := by
  obtain ⟨_,_,h⟩ := reachable s h
  obtain ⟨r,hr,hr'⟩ := ((h.uniform s).and (eventually_gt_atTop b)).exists
  exact ⟨2*r, by omega, 3*r, by rwa [show (2 : ℤ) * ↑(2*r) = 4*r by omega]⟩


omit s

open Sing

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

lemma bPull_const_zero {n : ℤ} (hn : n ≠ 0) (X : Type) [TopologicalSpace X]
    (y : Y) (a : Betti Y ℚ) (ha : (Betti Y ℚ).Deg n a) :
    bPull (f := fun _ : X => y) continuous_const ℚ a = 0 := by
  rw [bPull_const,←ha,bAtPt_part,_root_.ite_eq_right hn,map_zero]

private lemma test_left {f : Z → X} {g : Z → Y}
    (hf : Continuous f) (hg : Continuous g)
    {e : X → Z} (he : Continuous e)
    (y : Y) (h₁ : ∀ x, f (e x) = x) (h₂ : ∀ x, g (e x) = y)
    {n : ℤ} (hn : n ≠ 0) {a : Betti X ℚ} {b : Betti Y ℚ}
    (hb : (Betti Y ℚ).Deg n b)
    (eq : bPull hf ℚ a + bPull hg ℚ b = 0) : a = 0 := by
  replace eq := congrArg (bPull he ℚ) eq
  rw [map_zero,map_add,bPull_bPull,bPull_bPull,
    bPull_congr (hf.comp he) continuous_id _ h₁,
    bPull_congr (hg.comp he) continuous_const _ h₂,
    bPull_const_zero hn X y b hb,add_zero,bPull_id] at eq
  exact eq

private lemma embed_sections (e : Z ≃ₜ X × Y)
    (x : X) (y : Y) {n : ℤ} (hn : n ≠ 0) :
    Injective
      (((bPull e.continuous.fst ℚ).sliceQ n).coprod
        ((bPull e.continuous.snd ℚ).sliceQ n)) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨a,b⟩ eq
  have eq : bPull e.continuous.fst ℚ a.1 + bPull e.continuous.snd ℚ b.1 = 0 :=
    congrArg Subtype.val eq
  apply Prod.ext
  · refine Subtype.ext (test_left _ _
      (e.symm.continuous.comp (continuous_id.prodMk (continuous_const (y := y))))
      y ?_ ?_ hn b.2 eq) <;> simp
  · rw [add_comm] at eq
    refine Subtype.ext (test_left _ _
      (e.symm.continuous.comp ((continuous_const (y := x)).prodMk continuous_id))
      x ?_ ?_ hn a.2 eq) <;> simp

lemma capacity {P : QP Qbar → Prop}
    (hp : ∀ X Y, P X → P Y → P (X.prod Y)) {n : ℤ} (hn : n ≠ 0) :
    Capacity P n := by
  intro X Y hx hy
  let r := arch (RingHom.id Qbar)
  rcases isEmpty_or_nonempty (X.pt r) with _|⟨⟨x⟩⟩
  · exact ⟨Y,hy,embeds_right fun _ => Subsingleton.elim ..⟩
  rcases isEmpty_or_nonempty (Y.pt r) with _|⟨⟨y⟩⟩
  · exact ⟨X,hx,embeds_left fun _ => Subsingleton.elim ..⟩
  refine ⟨X.prod Y,hp _ _ hx hy,_,
    (((X.prodFst Y).hom_seat_slice _ _).coprod ((X.prodSnd Y).hom_seat_slice _ _)).of_seat,
    ?_⟩
  exact embed_sections (X.space.prodHomeo Y.space r) x y hn

def PureAffine (X : QP Qbar) : Prop :=
  IsAffine X.space.scheme.left ∧ ∃ d, X.Dim d

lemma PureAffine.prod (X Y : QP Qbar) :
    PureAffine X → PureAffine Y → PureAffine (X.prod Y) := by
  rintro ⟨_,_,hx⟩ ⟨_,_,hy⟩
  refine ⟨?_,_,hx.prod hy⟩
  have : IsAffineHom (X.prodFst Y).hom.scheme.left :=
    QP.prop_prodFst @IsAffineHom (by infer_instance)
  exact isAffine_of_isAffineHom (X.prodFst Y).hom.scheme.left

lemma embed_pure (X : QP Qbar) (hn : n ≠ 0) :
    ∃ Y, PureAffine Y ∧ Embeds (H X n) (H Y n) := by
  let r := arch (RingHom.id Qbar)
  apply consolidate ⟨QP.affine Qbar Unit,inferInstance,_,QP.affine_dim ..⟩ n
    (capacity PureAffine.prod hn)
  obtain ⟨Y,f,a,h⟩ := X.affine_model
  obtain ⟨I,_,Z,g,_,hd,_,ha,hg⟩ := Y.pure_models
  intro x hx
  replace h := (h r ℚ).1
  replace hg := hg r ℚ
  have ne := hg.ne (h.ne (fun e => hx (Subtype.ext e)))
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  refine ⟨_,_,⟨ha a i,_,hd i⟩,
    (((g i).hom_seat_slice _ _).comp (f.hom_seat_slice _ _)).of_seat,?_⟩
  intro e
  apply hi
  rw [show (0 : (Betti (X.pt r) ℚ).slice n).val = 0 from rfl,map_zero,map_zero]
  exact congrArg Subtype.val e

include s

lemma pure_even (h : A.Eligible) (b : ℕ) :
    ∃ (r : ℕ) (t : ℤ) (X : QP Qbar), b < r ∧ PureAffine X ∧
      A.Piece ((H X (2*r)).twist t) := by
  obtain ⟨r,hr,t,Y,hp⟩ := reachable_even s h b
  obtain ⟨X,hX,e⟩ := embed_pure Y (show (2 : ℤ)*r ≠ 0 by omega)
  exact ⟨r,t,X,hr,hX,hp.trans (e.piece.twist t)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Absorption
