module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.AdicProper
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.BAPI
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.ProperConstructible.Arch
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Spatial
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Generators
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.Noetherian

/-! # Good systems are stable under proper higher direct images -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory Function NumberTheory.Langlands.AG Space

variable {ℓ : ℕ} {S : Site} {X Y Z : Spc}

namespace Sh

private lemma inj_zero_exact {A B : Sh S X} {f : A.Hom B} (h : f.Injective) :
    Exact (0 : A.Hom A) f := by
  intro p x
  exact ⟨fun e => ⟨0,h p ((map_zero _).trans e.symm)⟩,
    by rintro ⟨y,rfl⟩; exact map_zero (f.pt p)⟩

/-- Dévissage invariant: after pushing forward and then restricting,
all degrees are quiet on a given neighborhood system. -/
private lemma push_ER (f : X ⟶ Y) (u : Z ⟶ Y) (b : Beat S Z) (ℓ : ℕ) :
    ER (fun F => ∀ i, Quiet ℓ b ((F.image f i).pull u)) where
  zero F z i := by
    have e : (F.image f i).id = 0 := by
      rw [← id_image, show F.id = 0 by ext p; exact (z p).allEq ..,Hom.zero_image]
    have z' p x : x = (0 : (F.image f i).pt p) := congrArg (fun g => g.pt p x) e
    exact quiet_zero (fun p => ⟨fun x y => (z' (p.map u) x).trans (z' _ y).symm⟩)
  retract F G a b e q i := (q i).retract ((a.image f i).pull u) ((b.image f i).pull u)
    (show ((b.image f i).comp (a.image f i)).pull u = _ by
      rw [← Hom.comp_image,e,id_image]; rfl)
  ses F G H a b s p q i := by
    cases i with
    | zero =>
      exact five_quiet ((inj_zero_exact (s.image_injective f)).pull u)
        ((s.image_exact_middle f 0).pull u) ((s.image_exact_right f 0).pull u)
        (p _) (p _) (q _) (p _)
    | succ i =>
      exact five_quiet ((s.image_exact_left f i).pull u)
        ((s.image_exact_middle f _).pull u) ((s.image_exact_right f _).pull u)
        (q _) (p _) (q _) (p _)

private lemma controlled_finite {I : Type*} [Finite I] (F : I → Sh S X)
    (k : ∀ i, ∃ n : ℕ, (F i).Killed (ℓ^n)) (c : ∀ i, (F i).Constructible) :
    Controlled ℓ F := by
  refine (Stratified.all_finite (fun i => (c i).stratified)).mono ?_
  intro Y u t
  refine Formation.finite (fun i => (t i).quiet ?_)
  obtain ⟨n,h⟩ := k i
  exact ⟨n,h.pull u⟩

end Sh

variable [Concrete] [ProperBC] [ProperConstructible] [Fact ℓ.Prime]
variable {A : Adic ℓ etale X} {f : X ⟶ Y}

open Sh

private lemma controlled_noeth [NoetherianScheme Y]
    (hf : Proper f) (inv : InvertibleOn Y ℓ) (a : A.Good) (i) :
    Controlled ℓ (A.image f i).obj := by
  have := hf.finiteType.noetherian
  obtain ⟨t,ft,tc,g⟩ := a.hasGenerators
  have := ft.fintype
  obtain ⟨d,hd⟩ := ProperConstructible.bounds hf inv
  let F (j : t × Fin (d+1)) := j.1.1.image f j.2.1
  have k (B : t) : B.1.Killed (ℓ^1) := (pow_one ℓ).symm ▸ (tc B B.2).2
  have c : Controlled ℓ F :=
    controlled_finite F (fun j => ⟨1,(k j.1).image f _⟩) (fun j =>
      ProperConstructible.image hf inv (k j.1) (tc _ j.1.2).1 _)
  apply c.stratified.mono
  rintro Z u ⟨b,q⟩
  refine ⟨b,fun n => g _ (push_ER f u b ℓ) ?_ n i⟩
  intro B h j
  by_cases w : j < d+1
  · exact q (⟨B,h⟩,⟨j,w⟩)
  · exact quiet_zero (fun p => hd (k ⟨B,h⟩) (tc _ h).1 j (by omega) (p.map u))

private lemma good_noeth [NoetherianScheme Y]
    (hf : Proper f) (inv : InvertibleOn Y ℓ) :
    Adic.GoodPush ℓ etale f := by
  have := hf.finiteType.noetherian
  refine Adic.goodPush_of f ?_ (fun _ a i => controlled_noeth hf inv a i)
  intro A a q
  exact ⟨a.few, a.fg, a.finite, fun i n =>
    ((controlled_noeth hf inv a i).constructible n).finite q⟩

omit [Concrete] [ProperBC] [ProperConstructible] in
private lemma good_test (A : Adic ℓ etale X) (P : Prop)
    (h : ∀ {Z : Spc} [NoetherianScheme Z] (u : Z ⟶ X),
      (A.pull u).Good ∧ (P → (A.pull u).QZero)) :
    A.Good ∧ (P → A.QZero) := by
  have hp (p : etale.Pt X) : (A.pt p).FiniteLevels ∧ (A.pt p).FG ∧
      (P → Subsingleton (A.pt p).Q) := by
    obtain ⟨a,z⟩ := h (Z := spec p.F) p.x
    let q : etale.Pt (spec p.F) := ⟨p.probe,𝟙 _⟩
    exact ⟨a.finite q,a.fg q,fun e => z e q⟩
  refine ⟨⟨?_,fun p => (hp p).1,fun p => (hp p).2.1⟩,fun e p => (hp p).2.2 e⟩
  intro T _ _ u
  exact (h u).1.control (𝟙 (Spec T))

private lemma proper_image [IsScheme Y] (hf : Proper f) (inv : InvertibleOn Y ℓ)
    (a : A.Good) (i) : (A.image f i).Good ∧ (A.QZero → (A.image f i).QZero) := by
  apply good_test
  intro Z _ u
  have e := ProperBC.base_adic hf (inv.pull u) A (pb.isPullback f u) i
  have b := a.pull (pb.fst f u)
  have t := good_noeth (hf.base (pb.isPullback f u)) (inv.pull u)
  exact ⟨(t.good b i).iso (Adic.Iso.symm ⟨_,e⟩),
    fun z p => ⟨fun _ _ => (e.Q p).1 ((t.zero b (fun _ => z _) i p).allEq ..)⟩⟩

/-- Conditional only on the named upstream interfaces. -/
lemma properAdic : ProperAdic where
  push hf inv := ⟨fun _ a i => (proper_image hf inv a i).1,
    fun _ a z i => (proper_image hf inv a i).2 z⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
