module

public import OAI.NumberTheory.Langlands.ED.Framed.FrameBasic
public import OAI.NumberTheory.Langlands.ED.Pencil
public import OAI.NumberTheory.Langlands.AbelEnd
public import OAI.NumberTheory.Langlands.ED.PencilExtension
import OAI.NumberTheory.Langlands.ED.BoxBasic
import OAI.NumberTheory.Langlands.ED.Framed.Pull
import Mathlib.Tactic.LinearCombination

/-!
# Constant-object pencil from a frame
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ED.Framed

open Division
open scoped Ac

universe u
variable {C : Ac.{u}} {T : Target C}

lemma shortExact_split [Abel C] {X Y Z : C} (i : Mor X Y) (p : Mor Y Z)
    (r : Mor Y X) (s : Mor Z Y)
    (hz : i ≫ₐ p = 0) (hl : i ≫ₐ r = aid X) (hr : s ≫ₐ p = aid Z)
    (h : (r ≫ₐ i) + (p ≫ₐ s) = aid Y) : ShortExactA i p := by
  constructor
  · intro a b he
    simpa only [← Mor.seq_apply, hl, Mor.aid_apply] using congrArg r he
  · intro y
    constructor
    · intro hy
      refine ⟨r y, ?_⟩
      simpa [hy] using congrArg (fun f : Mor Y Y => f y) h
    · rintro ⟨x,rfl⟩
      rw [← Mor.seq_apply, hz, Mor.zero_apply]
  · intro z
    exact ⟨s z, by rw [← Mor.seq_apply, hr, Mor.aid_apply]⟩


lemma short_split (ht : T.Effective) {X Y Z : C} (i : Mor X Y) (p : Mor Y Z)
    (r : Mor Y X) (s : Mor Z Y)
    (hz : i ≫ₐ p = 0) (hl : i ≫ₐ r = aid X) (hr : s ≫ₐ p = aid Z)
    (h : (r ≫ₐ i) + (p ≫ₐ s) = aid Y) : T.short i p := by
  obtain ⟨R⟩ := ht.realization
  rw [R.short_iff]
  apply shortExact_split _ _ (R.j.map r) (R.j.map s)
  · rw [← AF.map_seq, hz, AF.map_zero]
  · rw [← AF.map_seq, hl, AF.map_aid]
  · rw [← AF.map_seq, hr, AF.map_aid]
  · rw [← AF.map_seq, ← AF.map_seq, ← AF.map_add, h, AF.map_aid]

variable {R : Type} [CommRing R] {X : C}
variable (ρ : R →+* Mor X X)

lemma short_norm (ht : T.Effective) {x y a b z : R}
    (h : a*(z*x) + b*(z*y) = 1) :
    T.short (bip.lift (ρ x) (ρ y))
      (bip.desc (ρ (-(z*y))) (ρ (z*x))) := by
  have hseq (u v) : ρ u ≫ₐ ρ v = ρ (v*u) := (map_mul ..).symm
  have h1 : aid X = ρ 1 := (map_one ..).symm
  have h0 : 0 = ρ 0 := (map_zero ..).symm
  refine short_split ht _ _ (bip.desc (ρ (a*z)) (ρ (b*z))) (bip.lift (ρ (-b)) (ρ a)) ?_ ?_ ?_ ?_

  · rw [bip.lift_desc, hseq, hseq, ← map_add, h0]
    congr 1
    ring
  · rw [bip.lift_desc, hseq, hseq, ← map_add, h1]
    congr 1
    linear_combination h
  · rw [bip.lift_desc, hseq, hseq, ← map_add, h1]
    congr 1
    linear_combination h
  · apply bip.ext_out <;> apply bip.ext_in <;>
      simp only [Mor.add_seq, Mor.seq_add, Mor.seq_assoc, Mor.aid_seq,
        bip.lift_fst, bip.lift_snd, bip.inl_desc_seq, bip.inr_desc_seq,
        bip.inl_fst, bip.inl_snd, bip.inr_fst, bip.inr_snd, hseq, ← map_add]
    · rw [h1]; congr 1; linear_combination h
    · rw [h0]; congr 1; ring
    · rw [h0]; congr 1; ring
    · rw [h1]; congr 1; linear_combination h


lemma short (ht : T.Effective) {x y x' y' : R}
    (h : IsCoprime x y) (h' : IsCoprime x' y') (e : x*y' = y*x') :
    T.short (bip.lift (ρ x) (ρ y)) (bip.desc (-ρ y') (ρ x')) := by
  obtain ⟨a,b,h⟩ := h
  let z := a*x'+b*y'
  have hx : x' = z*x := by dsimp [z]; linear_combination -x'*h-b*e
  have hy : y' = z*y := by dsimp [z]; linear_combination -y'*h+a*e
  rw [hx,hy] at h' ⊢
  rw [← map_neg]
  obtain ⟨c,d,hh⟩ := h'
  exact short_norm ρ ht hh


variable [Division] {k : Type} [Field k] [Algebra K0 k] [Algebra k R]
  {d : Type} [Fintype d]

/-- Constant-object diagram of a frame. -/
@[implicit_reducible] public def constant (p : Framed k d R) : Diagram d C where
  obj _ := X
  map a := ρ (p.eval a)

public theorem isPencil_constant [Laws] (p : Framed k d R)
    (ht : T.Effective)
    (hs : ∀ a, ρ (algebraMap k R (algebraMap K0 k a)) = T.scalar a X)
    {D} (hD : IsDomain (d := d) D) :
    IsPencil T D (p.constant ρ) where
  domain := hD
  id W _ := by
    change ρ _ = _
    rw [eval_id, map_one]; rfl
  comp _ _ _ _ _ _ a b := by
    change ρ _ = _
    rw [eval_comp, mul_comm, map_mul]; rfl
  add _ _ _ _ a b := by
    change ρ _ = _
    rw [eval_add, map_add]; rfl
  scalar W _ a := by
    change ρ _ = _
    rw [eval_smul, eval_id, Algebra.smul_def, mul_one]
    exact hs a
  pencil W _ i := by
    classical
    refine short ρ ht (p.coprime_axis W i) (p.coprime_axis _ i) ?_
    rw [← eval_comp, ← eval_comp]
    congr 1
    exact Laws.symbol_injective (by
      rw [Laws.symbol_comp, Laws.symbol_comp, Laws.symbol_s, Laws.symbol_t,
        Laws.symbol_t W, Laws.symbol_s (_ + axis i), mul_comm])



variable {e : Type} [Fintype e]

/-- To read a product frame on a pencil, it is enough to give the gauge
at split widths, checking only external-product arrows. -/
public theorem extend_constant [Laws] [PencilExtension.{u}]
    (p : Framed k (d ⊕ e) R)
    (ht : T.Effective)
    (hs : ∀ a, ρ (algebraMap k R (algebraMap K0 k a)) = T.scalar a X)
    (A : Diagram (d ⊕ e) C) (ha : IsPencil T Set.univ A)
    (i : ∀ (W : Width d) (V : Width e), IsoA (A (W.sum V)) X)
    (hi : ∀ {W W' V V'} (a : Arrow W W') (b : Arrow V V'),
      A.map (Division.box a b) ≫ₐ (i W' V').hom =
        (i W V).hom ≫ₐ ρ (p.eval (Division.box a b))) :
    ∃ j : ∀ U, IsoA (A U) X,
      (∀ {U U'} (a : Arrow U U'),
        A.map a ≫ₐ (j U').hom = (j U).hom ≫ₐ ρ (p.eval a)) ∧
      ∀ W V, j (W.sum V) = i W V := by
  rw [← joint_univ] at ha
  have hb := p.isPencil_constant ρ ht hs ha.domain
  obtain ⟨u,hu,eu⟩ := joint_full ht IsDomain.univ IsDomain.univ ha hb
    (fun W _ V _ => (i W V).hom) (fun _ _ _ _ _ _ _ _ => hi)

  have mem (U : Width (d ⊕ e)) : U ∈ joint Set.univ Set.univ := by rw [joint_univ]; trivial
  have hi' (U) : (u U).IsIso := by
    refine completed_isIso ht (IsDomain.univ.split IsDomain.univ) ha hb hu ?_ U (mem U)
    rintro _ ⟨W,hW,V,hV,rfl⟩
    rw [eu W hW V hV]
    exact (i W V).hom_isIso
  refine ⟨fun U => (hi' U).iso, fun {U U'} a => hu (mem U) (mem U') a, ?_⟩
  exact fun W V => IsoA.ext (eu W trivial V trivial)

end OAI.NumberTheory.Langlands.ED.Framed

