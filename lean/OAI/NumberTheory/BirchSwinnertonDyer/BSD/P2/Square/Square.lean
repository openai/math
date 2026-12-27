module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Reorient
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Patch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.CohomTotal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.TotalSingle
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.CubeEnds
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Zigzag
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair
import Mathlib.Algebra.Homology.CommSq

/-!
# The square criterion

Degree ≥2 of a Boolean square total is the pullback condition;
acyclicity is the bicartesian condition. Pair slot comparison, accounting
for complement orientation and shift by 2.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Square
open SharedCat
attribute [local instance] Abelian.hasFiniteBiproducts
variable {C : Type*} [Category* C] [Abelian C]
local notation "β" => Finset Bool

section

-- Compare the sign convention in `OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.pullback_exact`.
variable {A X Y Z : C} {f : A ⟶ X} {g : A ⟶ Y} {p : X ⟶ Z} {q : Y ⟶ Z}

private lemma pb :
    IsPullback f g p q ↔
      ExactPair (biprod.lift f g) (biprod.desc p (-q)) ∧ Mono (biprod.lift f g) := by
  refine ⟨fun h => ⟨.of_isKernel _ h.isLimitKernelFork,h.mono_shortComplex'_f⟩, ?_⟩
  rintro ⟨h, _⟩
  have w : CommSq f g p q := ⟨by simpa [← sub_eq_add_neg,sub_eq_zero] using h.zero⟩
  exact .of_isLimit (w.isLimitEquivIsLimitKernelFork.symm h.isKernel)

private lemma po' :
    IsPushout f g p q ↔
      ExactPair (biprod.lift f (-g)) (biprod.desc p q) ∧ Epi (biprod.desc p q) := by
  refine ⟨fun h => ⟨.of_isCokernel _ h.isColimitCokernelCofork,h.epi_shortComplex_g⟩, ?_⟩
  rintro ⟨h, _⟩
  have w : CommSq f g p q := ⟨by simpa [← sub_eq_add_neg,sub_eq_zero] using h.zero⟩
  exact .of_isColimit (w.isColimitEquivIsColimitCokernelCofork.symm h.isCokernel)

private lemma flip (h : IsPushout f g p q) : IsPushout f (-g) p (-q) := by
  let e : Y ≅ Y := ⟨-𝟙 _, -𝟙 _, by simp, by simp⟩
  apply h.of_iso (Iso.refl _) (Iso.refl _) e (Iso.refl _) <;> simp [e]

private lemma po :
    IsPushout f g p q ↔
      ExactPair (biprod.lift f g) (biprod.desc p (-q)) ∧ Epi (biprod.desc p (-q)) := by
  simpa using (show IsPushout f g p q ↔ IsPushout f (-g) p (-q) from
    ⟨flip, fun h => by simpa using flip h⟩).trans po'

end

open Cube
local notation "s" => cube Bool
local notation "∅'" => (∅ : β)

abbrev fst (b : Bool) : ∅' ⟶ {b} := homOfLE (Finset.empty_subset _)
abbrev snd (b : Bool) : ({b} : β) ⟶ Finset.univ := homOfLE (Finset.subset_univ _)

variable (X : β ⥤ C)
local notation "K" => Cell.cochain (cube Bool) X

@[expose] def Pull : Prop :=
  IsPullback (X.map (fst false)) (X.map (fst true)) (X.map (snd false)) (X.map (snd true))

@[expose] def Push : Prop :=
  IsPushout (X.map (fst false)) (X.map (fst true)) (X.map (snd false)) (X.map (snd true))

private def m : (K).X 1 ⟶ X.obj {false} ⊞ X.obj {true} :=
  biprod.lift ((s).π X 1 {false}) ((s).π X 1 {true})

private lemma left_inc : (s).ι X 1 {false} ≫ m X = biprod.inl := by
  ext
  · simp [m,(s).ι_π X (show (s).deg {false} = 1 by simp)]
  · simp [m,(s).ι_π_ne X 1 (show ({false} : β) ≠ {true} by decide)]

private lemma right_inc : (s).ι X 1 {true} ≫ m X = biprod.inr := by
  ext
  · simp [m,(s).ι_π_ne X 1 (show ({true} : β) ≠ {false} by decide)]
  · simp [m,(s).ι_π X (show (s).deg {true} = 1 by simp)]

private lemma m_iso : IsIso (m X) := by
  refine ⟨biprod.desc ((s).ι X 1 {false}) ((s).ι X 1 {true}),?_,?_⟩
  · apply Cell.ι_ext
    intro i hi
    simp [Finset.card_eq_one] at hi
    rw [← Category.assoc,Category.comp_id]
    obtain rfl|rfl := hi <;> simp [left_inc,right_inc]
  · apply biprod.hom_ext'
    · simp [left_inc]
    · simp [right_inc]

private def f := biprod.lift (X.map (fst false)) (X.map (fst true))
private def g := biprod.desc (X.map (snd false)) (-X.map (snd true))

private lemma dm :
    (K).d 0 1 ≫ m X = (s).π X 0 ∅ ≫ f X := by
  ext <;> simp [m, f, d_π_singleton, fst]

private lemma md :
    (K).d 1 2 ≫ (s).π X 2 Finset.univ = m X ≫ g X := by
  apply Cell.ι_ext
  intro i hi
  rw [Cell.ι_d_π _ _ hi, Cell.edge_of_le _ _ (Finset.subset_univ _), ← Category.assoc]
  simp [Finset.card_eq_one] at hi
  obtain rfl|rfl := hi
  · have h : (s).inc {false} Finset.univ = 1 := by
      rw [show Finset.univ = insert true {false} by decide,cube_inc_insert (by decide)]
      decide
    rw [h,one_smul]; simp [left_inc,g,snd]
  · have h : (s).inc {true} Finset.univ = -1 := by
      rw [show Finset.univ = insert false {true} by decide,cube_inc_insert (by decide)]
      decide
    rw [h,neg_smul,one_smul]; simp [right_inc,g,snd]

private lemma hi : (K).IsStrictlyLE 2 := by simpa using Cube.isStrictlyLE X
private lemma lo : (K).IsStrictlyGE 0 := Cube.isStrictlyGE X
private lemma low_iso : IsIso ((s).π X 0 ∅) := solo_empty.isIso_π X
private lemma high_iso : IsIso ((s).π X 2 Finset.univ) := by simpa using solo_univ.isIso_π X

attribute [local instance] m_iso low_iso high_iso hi lo

private lemma zero :
    (K).ExactAt 0 ↔ Mono (f X) := by
  rw [(K).exactAt_iff' (-1) 0 1 (by simp) (by simp),
    ShortComplex.exact_iff_mono _ (((K).isZero_of_isStrictlyGE 0 (-1)).eq_of_src ..)]
  change Mono ((K).d 0 1) ↔ _
  rw [← mono_comp_iff_of_mono _ (m X), dm, mono_comp_iff_of_isIso]

private lemma one :
    (K).ExactAt 1 ↔ ExactPair (f X) (g X) := by
  rw [(K).exactAt_iff' 0 1 2 (by simp) (by simp),
    ← exactPair_iff _ _ _ (dm X).symm (md X).symm]
  exact ⟨ShortComplex.Exact.pair, ExactPair.exact⟩

private lemma two :
    (K).ExactAt 2 ↔ Epi (g X) := by
  rw [(K).exactAt_iff' 1 2 3 (by simp) (by simp),
    ShortComplex.exact_iff_epi _ (((K).isZero_of_isStrictlyLE 2 3).eq_of_tgt ..)]
  change Epi ((K).d 1 2) ↔ _
  rw [← epi_comp_iff_of_isIso _ ((s).π X 2 Finset.univ), md, epi_comp_iff_of_epi]

lemma ge_iff :
    (K).IsGE 2 ↔ Pull X := by
  rw [CochainComplex.isGE_iff,Pull,pb]
  refine ⟨fun h => ⟨(one X).mp (h _ (by decide)),(zero X).mp (h _ (by decide))⟩,?_⟩
  rintro ⟨h₁,h₀⟩ i hi'
  rcases show i < 0 ∨ i = 0 ∨ i = 1 by omega with h | rfl | rfl
  · exact (K).exactAt_of_isGE 0 _ h
  · exact (zero X).mpr h₀
  · exact (one X).mpr h₁

lemma acyclic_iff :
    (K).Acyclic ↔ Pull X ∧ Push X := by
  rw [← ge_iff,CochainComplex.isGE_iff,Push,po]
  refine ⟨fun h => ⟨fun i _ => h i,(one X).mp (h _),(two X).mp (h _)⟩,?_⟩
  rintro ⟨hl,_,h⟩ i
  rcases lt_trichotomy i 2 with hn | rfl | hn
  · exact hl _ hn
  · exact (two X).mpr h
  · exact (K).exactAt_of_isLE 2 _ hn

lemma centered (Y : ChDiagram β C) (h : ∀ u, InZero (Y.obj u)) :
    QRel ((s).total Y) ((s).cochain (H0 Y)) :=
  ((s).qRel_total (.single Y 0 (fun u => (h u).1) (fun u => (h u).2))).trans
    (.iso ((s).totalSingle₀ (H0 Y)))

open OrderDual
local notation "γ" => (Finset (Fin 2))ᵒᵈ
local notation "σ" => Cell.dual (cubeLess (Fin 2))

private def complPair : γ ≃o β where
  toFun x := Finset.univ.filter (fun b => (if b then 1 else 0) ∉ ofDual x)
  invFun y := toDual (Finset.univ.filter (fun i => decide (i = 1) ∉ y))
  left_inv := by decide
  right_inv := by decide
  map_rel_iff' := by decide

private def sign (x : γ) : ℤˣ :=
  if ofDual x = {0} then -1 else 1

private def change : (σ).Change (s) 2 where
  e := complPair
  sign := sign
  deg := by decide
  inc x y := by
    rw [Cell.dual_inc]
    have iff (i j : γ) :
        ((cubeLess _).inc (ofDual j) (ofDual i)) ≠ 0 ↔ (s).inc (complPair i) (complPair j) ≠ 0 := by
      rw [cubeLess_inc_ne_zero,cube_inc_ne_zero]
      revert i j; decide
    by_cases h : (cubeLess _).inc (ofDual y) (ofDual x) = 0
    · rw [h,not_iff_not.mp (iff x y) |>.mp h,zero_mul,mul_zero]
    obtain ⟨i,hi,e⟩ := (cubeLess_inc_ne_zero ..).mp h
    obtain ⟨j,hj,e'⟩ := (cube_inc_ne_zero ..).mp ((iff _ _).mp h)
    rw [← e, ← e', cubeLess_inc_insert hi, cube_inc_insert hj]
    clear h iff
    revert x y i j
    decide

variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable (R : ChDiagram T C)
variable {p q : Cut T} {a b c d : T}

structure Shape (p q : Cut T) (v : β ⥤ T) : Prop where
  first : v.obj ∅ + p.val = v.obj {false}
  next : v.obj ∅ + q.val = v.obj {true}
  last : v.obj {false} + q.val = v.obj Finset.univ

variable {v : β ⥤ T}

lemma diagram (h : Shape p q v) :
    Nonempty (((KSlot R [p,q]).obj (v.obj Finset.univ)) ≅ ((s).total (v ⋙ R))⟦(2 : ℤ)⟧) := by
  have e : (slotFormal [p,q]).shifts.obj (v.obj Finset.univ) = change.functor ⋙ v := by
    apply CategoryTheory.Functor.ext _ (fun _ _ _ => Subsingleton.elim ..)
    intro u
    change v.obj Finset.univ + -(∑ i ∈ (ofDual u : Finset (Fin 2)), (([p,q]).get i).val) =
      v.obj (complPair u)
    have hu (x : γ) : x = toDual ∅ ∨ x = toDual {0} ∨ x = toDual {1} ∨ x = toDual {0,1} :=
      by revert x; decide
    rcases hu u with rfl | rfl | rfl | rfl
    · simp [show complPair (toDual ∅) = Finset.univ from by decide]
    · rw [show complPair (toDual {0}) = {true} from by decide,
        ← h.next, ← h.last, ← h.first]
      simp
      abel
    · rw [show complPair (toDual {1}) = {false} from by decide, ← h.last]
      simp
    · rw [show complPair (toDual {0,1}) = ∅ from by decide, ← h.last, ← h.first]
      simp
  change Nonempty ((σ).total ((slotFormal [p,q]).shifts.obj (v.obj Finset.univ) ⋙ R) ≅ _)
  rw [e]
  exact ⟨change.totalIso (v ⋙ R)⟩

lemma acyclic (h : Shape p q v) :
    ((KSlot R [p,q]).obj (v.obj Finset.univ)).Acyclic ↔ ((s).total (v ⋙ R)).Acyclic := by
  rw [(QRel.iso (diagram R h).some).acyclic,Cell.Change.acyclic_shift]

lemma ge (h : Shape p q v) :
    ((KSlot R [p,q]).obj (v.obj Finset.univ)).IsGE 0 ↔ ((s).total (v ⋙ R)).IsGE 2 := by
  rw [(QRel.iso (diagram R h).some).isGE, CochainComplex.isGE_iff,CochainComplex.isGE_iff]
  exact ⟨fun h i hi => (Cell.Change.exact_shift _ 2 (i-2) i (by omega)).mp (h _ (by omega)),
    fun h i hi => (Cell.Change.exact_shift _ 2 i _ rfl).mpr (h _ (by omega))⟩

private lemma cases_sq (u : β) : u = ∅ ∨ u = {false} ∨ u = {true} ∨ u = Finset.univ := by
  revert u; decide

variable (hab : a + p.val = b) (hac : a + q.val = c) (hbd : b + q.val = d)
variable (t : a ⟶ b) (l : a ⟶ c) (r : b ⟶ d) (m : c ⟶ d)
variable (ha : InZero (R.obj a)) (hb : InZero (R.obj b))
variable (hc : InZero (R.obj c)) (hd : InZero (R.obj d))
include hab hac hbd ha hb hc hd

private lemma centeredPair :
    let F := H0 R
    let pb := IsPullback (F.map t) (F.map l) (F.map r) (F.map m)
    let po := IsPushout (F.map t) (F.map l) (F.map r) (F.map m)
    let K' := (KSlot R [p,q]).obj d
    (K'.IsGE 0 ↔ pb) ∧ (K'.Acyclic ↔ pb ∧ po) := by
  let v : β ⥤ T := Monotone.functor (f := fun u =>
    if u = ∅ then a else if u = {false} then b else if u = {true} then c else d) (by
      intro i j h
      rcases cases_sq i with rfl|rfl|rfl|rfl <;> rcases cases_sq j with rfl|rfl|rfl|rfl
        <;> first | exact t.le | exact l.le | exact r.le | exact m.le | exact (t ≫ r).le |
          exact le_rfl | contradiction)
  have h : Shape p q v := ⟨hab,hac,hbd⟩
  have k := centered (v ⋙ R) (fun u => by
    rcases cases_sq u with rfl|rfl|rfl|rfl
    exacts [ha,hb,hc,hd])
  constructor
  · exact (ge R h).trans ((k.isGE _).trans (ge_iff _))
  · exact (acyclic R h).trans (k.acyclic.trans (acyclic_iff _))

variable {R}

lemma pair_ge_iff :
    ((KSlot R [p,q]).obj d).IsGE 0 ↔
      IsPullback ((H0 R).map t) ((H0 R).map l) ((H0 R).map r) ((H0 R).map m) :=
  (centeredPair R hab hac hbd t l r m ha hb hc hd).1

lemma pair_acyclic_iff :
    ((KSlot R [p,q]).obj d).Acyclic ↔
      IsPullback ((H0 R).map t) ((H0 R).map l) ((H0 R).map r) ((H0 R).map m) ∧
      IsPushout ((H0 R).map t) ((H0 R).map l) ((H0 R).map r) ((H0 R).map m) :=
  (centeredPair R hab hac hbd t l r m ha hb hc hd).2

end BSD.P2.Square

end OAI.NumberTheory.BirchSwinnertonDyer
