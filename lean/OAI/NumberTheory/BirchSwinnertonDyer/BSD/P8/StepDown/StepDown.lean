module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Algebra
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Tag
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Entire.Entire
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.BinSum


set_option autoImplicit false
noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Category Limits

namespace BSD.P8.StepDown
open P3.Paired

variable {C : Type*} [Category C] [Preadditive C] {I : Type*} [AddCommGroup I] [One I]
  {A L K X Y Z : Pair C I}

/-- Tagged array of maps, e.g. the perturbation Δ. -/
abbrev Slots (X Y : Pair C I) := ∀ (t : Tag) n, X.R n ⟶ Y.R (t.dst n)
abbrev δ (X : Pair C I) : Slots X X := (X.blocks - .basic _).get

structure Down (i : L ⟶ A) where
  d : Slots A L
  mono (n) : Mono (i.f n)
  high (t n) : d t n ≫ i.f _ = δ A t n

lemma δ_inter {f : ∀ n, X.R n ⟶ Y.R n}
    (h : ∀ t n, f n ≫ δ Y t n = δ X t n ≫ f _) :
    P3.Paired.Inter X.blocks Y.blocks f := by
  simpa using (P3.Paired.Inter.of_get h).add_blocks (Blocks.basic_inter f)

@[reassoc]
lemma δ_comm (g : X ⟶ Y) (t n) :
    g.f n ≫ δ Y t n = δ X t n ≫ g.f _ :=
  (g.comm.sub_blocks (Blocks.basic_inter g.f)).get t n

variable {i : L ⟶ A}

lemma Down.low (D : Down i) (t n) : i.f n ≫ D.d t n = δ L t n := by
  have := D.mono (t.dst n)
  rw [← cancel_mono (i.f _), assoc, D.high, δ_comm]

/-- Compatibility for restriction. -/
def Down.Core (D : Down i) (j : K ⟶ A) (B : L ⟶ K) : Prop :=
  ∀ t n, j.f n ≫ D.d t n ≫ B.f _ = δ K t n

variable [HasBinaryBiproducts C]
local notation "𝖢" => Pair.complexFunctor C I

/-- −Δ h₀ − h₀ Δ. -/
def pulse (d : Slots X Y) (n : I) : ((𝖢).obj X).X n ⟶ ((𝖢).obj Y).X n :=
  - (std X.R n).mat (std Y.R n) (d .p (n - 1)) 0
    (d .a (n - 1) ≫ eqToHom (congrArg Y.R (sub_add_cancel n 1)) +
     d .c (n - 1) ≫ eqToHom (congrArg Y.R (sub_add_cancel n 1))) (d .p n)

omit [HasBinaryBiproducts C] in
private lemma mv (f : Y ⟶ Z) {w n : I} (e : w = n) :
    eqToHom (congrArg Y.R e) ≫ f.f n = f.f w ≫ eqToHom (congrArg Z.R e) := by
  subst n; simp

private lemma comp (d : Slots X Y) (n : I) (f : Y ⟶ Z) :
    pulse d n ≫ ((𝖢).map f).f n =
      pulse (X := X) (Y := Z) (fun t k => d t k ≫ f.f _) n := by
  change _ ≫ (std Y.R n).map (std Z.R n) (f.f _) (f.f _) = _
  rw [pulse, pulse, Preadditive.neg_comp, BinSum.mat_map, zero_comp,
    Preadditive.add_comp, assoc, assoc,
    mv f (show Tag.a.dst (n-1) = n from sub_add_cancel n 1), ← assoc, ← assoc]
  rfl

private lemma pre (d : Slots Y Z) (n : I) (f : X ⟶ Y) :
    ((𝖢).map f).f n ≫ pulse d n =
      pulse (X := X) (Y := Z) (fun t k => f.f _ ≫ d t k) n := by
  change (std X.R n).map (std Y.R n) (f.f _) (f.f _) ≫ _ = _
  rw [pulse, pulse, Preadditive.comp_neg, BinSum.map_mat, comp_zero,
    Preadditive.comp_add, ← assoc, ← assoc]

/-- 1 − d h₀ − h₀ d. -/
def x (X : Pair C I) : (𝖢).obj X ⟶ (𝖢).obj X :=
  𝟙 _ - X.boundary X (std _) (std _) fun _ => 𝟙 _

def xId (X : Pair C I) : Homotopy (x X) (𝟙 _) :=
  Homotopy.symm <| Homotopy.equivSubZero.symm <| (Homotopy.ofEq (by
    rw [x]; exact sub_sub_cancel _ _)).trans (X.nullHomotopy X (std _) (std _) fun _ => 𝟙 _)

lemma x_f (n : I) : (x X).f n = pulse (δ X) n := by
  rw [x, HomologicalComplex.sub_f_apply, Pair.boundary_f, HomologicalComplex.id_f, pulse]
  refine (neg_sub _ _).symm.trans (congrArg Neg.neg ?_)
  simp [off, δ]
  rw [← BinSum.mat_id, ← BinSum.mat_sub, sub_zero, sub_zero]

namespace Down
variable (D : Down i)

private lemma chain (n : I) :
    pulse D.d n ≫ ((𝖢).map i).f n = (x A).f n := by
  rw [comp, funext fun t => funext (D.high t), x_f]

def y : (𝖢).obj A ⟶ (𝖢).obj L where
  f := pulse D.d
  comm' n m _ := by
    have : Mono (((𝖢).map i).f m) := by
      have := D.mono
      rw [Pair.complexFunctor_map_f]
      infer_instance
    rw [← cancel_mono (((𝖢).map i).f m), assoc,
        ← ((𝖢).map i).comm, ← assoc, chain, assoc, chain, (x A).comm]

lemma left : D.y ≫ (𝖢).map i = x A := by
  ext n
  exact D.chain n

lemma right : (𝖢).map i ≫ D.y = x L := by
  ext n
  change _ ≫ pulse D.d n = _
  rw [pre, funext fun t => funext (D.low t), x_f]

def u (B : L ⟶ K) : (𝖢).obj A ⟶ (𝖢).obj K := D.y ≫ (𝖢).map B

lemma center {j : K ⟶ A} {B : L ⟶ K} (h : D.Core j B) :
    (𝖢).map j ≫ D.u B = x K := by
  ext n
  change _ ≫ pulse D.d n ≫ _ = _
  rw [comp, pre, funext fun t => funext (h t), x_f]

set_option backward.isDefEq.respectTransparency true in
lemma orthogonal {j : K ⟶ A} {B : L ⟶ X} (h : ∀ t n, j.f n ≫ D.d t n ≫ B.f _ = 0) :
    (𝖢).map j ≫ D.u B = 0 := by
  ext n
  change _ ≫ pulse D.d n ≫ _ = 0
  rw [comp, pre, funext fun t => funext (h t)]
  rw [pulse, zero_comp, zero_comp, add_zero, neg_eq_zero]
  exact BinSum.mat_zero ..

lemma total {N : Type*} [Fintype N] {K : N → Pair C I} (j : ∀ k, K k ⟶ A)
    (B : ∀ k, L ⟶ K k) (h : ∑ k, B k ≫ j k = i) :
    ∑ k, D.u (B k) ≫ (𝖢).map (j k) = x A := by
  simp only [u, assoc, ← Functor.map_comp, ← Preadditive.comp_sum, ← Functor.map_sum, h, left]

end Down

/-! After application of an additive functor and passage to cohomology, i becomes
invertible and the resulting projection retracts j. -/

section
variable {E : Type*} [Category E] {U M N T : E}

/-- i is invertible and B after its inverse retracts j. -/
def Balances (i : M ⟶ N) (j : T ⟶ N) (B : M ⟶ T) : Prop :=
  ∃ y : N ⟶ M, y ≫ i = 𝟙 _ ∧ i ≫ y = 𝟙 _ ∧ j ≫ y ≫ B = 𝟙 _

omit [HasBinaryBiproducts C] in
lemma Balances.transport {H H' : Pair C I ⥤ E} (e : H ≅ H')
    {j : K ⟶ A} {B : L ⟶ K}
    (h : Balances (H.map i) (H.map j) (H.map B)) :
    Balances (H'.map i) (H'.map j) (H'.map B) := by
  obtain ⟨y, l, r, t⟩ := h
  refine ⟨e.inv.app _ ≫ y ≫ e.hom.app _, ?_, ?_, ?_⟩
  · rw [assoc, assoc, ← e.hom.naturality, reassoc_of% l]
    simp
  · rw [e.inv.naturality_assoc, reassoc_of% r]
    simp
  · rw [assoc, assoc, ← e.hom.naturality, e.inv.naturality_assoc, reassoc_of% t]
    simp

/-- j presents the summand picked out by b. -/
def Summand (j : T ⟶ U) (b : U ⟶ U) : Prop :=
  ∃ p, j ≫ p = 𝟙 _ ∧ p ≫ j = b

variable {im : M ⟶ N} {j : T ⟶ N} {B : M ⟶ T}

lemma Balances.isZero [HasZeroMorphisms E] (h : Balances im j B) (hz : IsZero N) :
    IsZero T := by
  obtain ⟨_, _, _, e⟩ := h
  rw [IsZero.iff_id_eq_zero, ← e, hz.eq_of_tgt j 0, zero_comp]

lemma Balances.out (h : Balances im j B) (q : N ⟶ U) [IsIso q] {b : U ⟶ U}
    (e : B ≫ j ≫ q = im ≫ q ≫ b) : Summand (j ≫ q) b := by
  obtain ⟨y, l, _, t⟩ := h
  refine ⟨inv q ≫ y ≫ B, ?_, ?_⟩
  · simpa
  · rw [assoc, assoc, e, reassoc_of% l]
    simp

lemma Balances.into (h : Balances im j B) (q : U ⟶ N) [IsIso q] (r : U ⟶ M)
    {b : U ⟶ U} (hr : r ≫ im = q)
    (e : r ≫ B ≫ j = b ≫ q) : Summand (j ≫ inv q) b := by
  obtain ⟨y, _, s, t⟩ := h
  have hr' : q ≫ y = r := by rw [← hr, assoc, s, comp_id]
  refine ⟨r ≫ B, ?_, ?_⟩
  · rw [← hr', assoc, assoc, IsIso.inv_hom_id_assoc, t]
  · rw [assoc, reassoc_of% e]
    simp

end

section
variable {E : Type*} [Category E] [Abelian E] (F : C ⥤ E) [F.Additive] (n : I)

abbrev H : Pair C I ⥤ E :=
  (Pair.mapFunctor I F ⋙ Pair.complexFunctor E I) ⋙
    HomologicalComplex.homologyFunctor _ _ n

lemma Down.balances (D : Down i) {j : K ⟶ A} {B : L ⟶ K} (h : D.Core j B) :
    Balances ((H F n).map i) ((H F n).map j) ((H F n).map B) := by
  let W := HomologicalComplex.homologyFunctor E (ComplexShape.up I) n
  apply Balances.transport (Functor.isoWhiskerRight (Pair.complexCompare I F) W)
  let G := F.mapHomologicalComplex _ ⋙ W
  have gx (Z : Pair C I) : G.map (x Z) = 𝟙 _ := by
    rw [← G.map_id]
    exact (F.mapHomotopy (xId Z)).homologyMap_eq n
  change Balances (G.map _) (G.map _) (G.map _)
  refine ⟨G.map D.y, ?_, ?_, ?_⟩
  · rw [← G.map_comp, D.left, gx]
  · rw [← G.map_comp, D.right, gx]
  · rw [← G.map_comp, ← G.map_comp]
    rw [← Down.u, D.center h, gx]

end

/-! Availability of the sums needed above, on entire series. -/
open P3.Vol
variable {P : Probe} [P.Saturated]

def entireSum (X Y : Ban ℂ P) : BinSum (Entire.of X) (Entire.of Y) := by
  let s := Ban.bin X Y
  refine ⟨⟨Entire.of s.pt, Entire.const (Tame.of_ocost_zero Ban.ocost_bin_fst),
    Entire.const (Tame.of_ocost_zero Ban.ocost_bin_snd),
    Entire.const (Tame.of_ocost_zero Ban.ocost_bin_inl),
    Entire.const (Tame.of_ocost_zero Ban.ocost_bin_inr), ?_, ?_, ?_, ?_⟩, ?_⟩
  all_goals
    apply Entire.ext
    simp [Entire.comp_series, ← Formal.const_comp, ← Formal.const_add, BinSum.total]
  rfl

lemma entireSums : HasBinaryBiproducts (Entire (Ban ℂ P)) :=
  ⟨fun X Y => (entireSum X.base Y.base).hasBinaryBiproduct⟩

end BSD.P8.StepDown

namespace BSD.P8.StepDown
open P3.Paired

/-! Single pivots: the same calculation just on p/its cohomology. -/
variable {I : Type*} [AddCommGroup I] [One I]
  {E : Type*} [Category E] [Abelian E]
  {C : Type*} [Category C] [Preadditive C]

variable (C) in
abbrev pivot (n : I) : Pair C I ⥤ Arrow C where
  obj X := Arrow.mk (X.blocks.p n)
  map f := Arrow.homMk _ _ (f.comm.p n)
  map_id _ := rfl
  map_comp _ _ := rfl

inductive Focus
  | whole | source | target

variable (E) in
/-- Cohomology of whole pair or of single pivot (ker or coker). -/
def reading (n : I) : Focus → (Pair E I ⥤ E)
  | .whole => Pair.complexFunctor E I ⋙ HomologicalComplex.homologyFunctor _ _ n
  | .source => pivot _ n ⋙ ker _
  | .target => pivot _ n ⋙ coker _

lemma read_comparison {X Y : Pair E I} (g : X ⟶ Y)
    (k : ∀ x y, ∃ e : HomotopyEquiv (X.complex' x) (Y.complex' y),
      e.hom = Pair.complexMap' x y g)
    (h : ∀ i, Nonempty (Runup (X.blocks.p i) (Y.blocks.p i) (g.f i))) (n) (f) :
    IsIso ((reading _ n f).map g) := by
  cases f
  · let W := HomologicalComplex.homologyFunctor E (ComplexShape.up I) n
    obtain ⟨e,he⟩ := k (std _) (std _)
    change IsIso (W.map (Pair.complexMap' _ _ g))
    rw [← he]
    refine ⟨W.map e.inv, ?_, ?_⟩
    · rw [← W.map_comp, ← W.map_id]; exact e.homotopyHomInvId.homologyMap_eq n
    · rw [← W.map_comp, ← W.map_id]; exact e.homotopyInvHomId.homologyMap_eq n
  · exact isIso_kernel_map_of_isPullback (h n).some.bicartesian.toIsPullback
  · exact isIso_cokernel_map_of_isPushout (h n).some.bicartesian.toIsPushout

def square (X Y : Pair C I) (n : I) (k : X.R n ⟶ Y.R n)
    (h : k ≫ Y.blocks.p n = X.blocks.p n ≫ k) :
    (pivot _ n).obj X ⟶ (pivot _ n).obj Y :=
  Arrow.homMk _ _ h

def turn (X : Pair C I) (n : I) :
    (pivot _ n).obj X ⟶ (pivot _ n).obj X :=
  square _ _ _ (𝟙 _ - X.blocks.p n) (by simp)

variable {A L K : Pair C I} {i : L ⟶ A}

namespace Down
variable (D : Down i) (n : I)

def dropLane : A.R n ⟶ L.R n := D.d .p n

private lemma rightLane :
    (-D.dropLane n) ≫ i.f n = 𝟙 _ - A.blocks.p n := by
  rw [Preadditive.neg_comp, ← neg_sub]
  exact congrArg Neg.neg (D.high .p n)

/-- x lowered on the pivot. -/
def slope : (pivot C n).obj A ⟶ (pivot C n).obj L :=
  square _ _ _ (-D.dropLane n) (by
    have := D.mono n
    rw [← cancel_mono (i.f n), assoc, ← i.comm.p, ← assoc, rightLane, assoc, rightLane]
    simp)

lemma slope_r : D.slope n ≫ (pivot C n).map i = turn A n :=
  Arrow.hom_ext _ _ (D.rightLane n) (D.rightLane n)

lemma slope_l : (pivot C n).map i ≫ D.slope n = turn L n := by
  have h : i.f n ≫ (-D.dropLane n) = 𝟙 _ - L.blocks.p n := by
    rw [Preadditive.comp_neg, ← neg_sub]
    exact congrArg Neg.neg (D.low .p n)
  exact Arrow.hom_ext _ _ h h

variable {j : K ⟶ A} {B : L ⟶ K}

lemma slope_k (h : D.Core j B) :
    (pivot C n).map j ≫ D.slope n ≫ (pivot C n).map B = turn K n := by
  have h : j.f n ≫ (-D.dropLane n) ≫ B.f n = 𝟙 _ - K.blocks.p n := by
    rw [Preadditive.neg_comp, Preadditive.comp_neg, ← neg_sub]
    exact congrArg Neg.neg (h .p n)
  exact Arrow.hom_ext _ _ h h

omit [Abelian E] in
private lemma bal (h : D.Core j B) (H : Arrow C ⥤ E)
    (ht : ∀ X, H.map (turn X n) = 𝟙 _) :
    Balances (H.map ((pivot C n).map i)) (H.map ((pivot C n).map j))
      (H.map ((pivot C n).map B)) := by
  refine ⟨H.map (D.slope n), ?_, ?_, ?_⟩
  · rw [← H.map_comp, slope_r, ht]
  · rw [← H.map_comp, slope_l, ht]
  · rw [← H.map_comp, ← H.map_comp, D.slope_k n h, ht]

lemma read_balance [HasBinaryBiproducts C] (h : D.Core j B)
    (F : C ⥤ E) [F.Additive] (f : Focus) :
    Balances ((reading _ n f).map (Pair.mapHom F i))
      ((reading _ n f).map (Pair.mapHom F j))
      ((reading _ n f).map (Pair.mapHom F B)) := by
  cases f
  · exact D.balances F n h
  · refine D.bal n h (F.mapArrow ⋙ ker _) fun X => ?_
    let m := F.map (𝟙 _ - X.blocks.p n)
    change kernel.map (F.map (X.blocks.p n)) _ m m (by simp [m]) = 𝟙 _
    dsimp only [m]
    rw [← cancel_mono (kernel.ι _), kernel.lift_ι, F.map_sub, F.map_id]
    simp
  · refine D.bal n h (F.mapArrow ⋙ coker _) fun X => ?_
    let m := F.map (𝟙 _ - X.blocks.p n)
    change cokernel.map (F.map (X.blocks.p n)) _ m m (by simp [m]) = 𝟙 _
    dsimp only [m]
    rw [← cancel_epi (cokernel.π _), cokernel.π_desc, F.map_sub, F.map_id]
    simp

end Down

end BSD.P8.StepDown

end OAI.NumberTheory.BirchSwinnertonDyer
