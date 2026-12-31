module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Geometry
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Geo.GeoPoint
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.ImClosed
import OAI.NumberTheory.Langlands.AG.Finite

/-! # Graph loci under Frobenius -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Geo
open CategoryTheory NumberTheory.Langlands.AG Space QIdeal

variable {K : Type} [Field K] {X Y : Over (spec K)}

variable {U V W : Space ℤ} {p : ℕ} [Fact p.Prime]

lemma ideal_ext {I J : QIdeal U}
    (h : ∀ ⦃W : Space ℤ⦄ (f : W ⟶ U), I.pull f = ⊥ ↔ J.pull f = ⊥) :
    I = J := by
  apply le_antisymm
  · nth_rw 1 [← J.defines_zeros.imIdeal_eq]
    rw [le_imIdeal, h, ← J.defines_zeros.lift]
    exact ⟨𝟙 _, Category.id_comp _⟩
  · nth_rw 1 [← I.defines_zeros.imIdeal_eq]
    rw [le_imIdeal, ← h, ← I.defines_zeros.lift]
    exact ⟨𝟙 _, Category.id_comp _⟩

lemma diagonal_ideal {l r : Y ⟶ X} {i : X ⟶ Y}
    (sq : IsPullback l.left r.left X.hom X.hom)
    (hl : i ≫ l = 𝟙 _) (hr : i ≫ r = 𝟙 _) {I} (h : QIdeal.Defines I i.left)
    (g : W ⟶ Y.left) :
    I.pull g = ⊥ ↔ g ≫ l.left = g ≫ r.left := by
  have el : i.left ≫ l.left = 𝟙 _ := congrArg Over.Hom.left hl
  have er : i.left ≫ r.left = 𝟙 _ := congrArg Over.Hom.left hr
  rw [← h.lift]
  constructor
  · rintro ⟨u, rfl⟩
    simp [el, er]
  · intro e
    exact ⟨g ≫ l.left, sq.hom_ext (by simp [el]) (by simpa [er] using e)⟩

variable {d : ℕ}

lemma graph_eq (S : Square X d) {I} (hI : QIdeal.Defines I S.diag.left)
    (g : X ⟶ X) (f : W ⟶ X.left) :
    (I.pull (S.pair g (𝟙 X)).left).pull f = ⊥ ↔ f ≫ g.left = f := by
  rw [← QIdeal.pull_comp,
    diagonal_ideal S.sq (S.pair_l ..) (S.pair_r ..) hI]
  simp [← Over.comp_left]

lemma point_ideal (hs : Separated X.hom) (x : basePt K ⟶ X) (f : W ⟶ X.left) :
    (ptIdeal x).pull f = ⊥ ↔ f ≫ X.hom ≫ raw x = f := by
  have h : (ptIdeal x).Defines (raw x) := point_defines hs x
  rw [← h.lift]
  constructor
  · rintro ⟨u, rfl⟩
    rw [Category.assoc, ← Category.assoc (raw x), raw_w, Category.id_comp]
  · exact fun e => ⟨_, (Category.assoc ..).trans e⟩

lemma slice (S : Square X d) {I} (hI : QIdeal.Defines I S.diag.left) (x : basePt K ⟶ X) :
    I.pull (S.slice x).left = ptIdeal x := by
  apply ideal_ext
  intro W f
  rw [point_ideal S.spX.proper.separated]
  exact graph_eq S hI (toBase X ≫ x) f

open scoped Ideal.Quotient

lemma pow_kills {B : Type} [CommRing B] (hp : (p : B) = 0) {n : ℕ} (hn : 0 < n)
    {I : Ideal B} (hI : I^2 = ⊥) {x y : B} (h : (x : B ⧸ I) = (y : B ⧸ I)) :
    x^(p^n) = y^(p^n) := by
  have hz : x-y ∈ I := Ideal.Quotient.eq.mp h
  have hz2 := Ideal.pow_mem_pow hz 2
  rw [hI, Ideal.mem_bot] at hz2
  change InChar.ringPow hp n x = InChar.ringPow hp n y
  rw [← sub_eq_zero, ← map_sub]
  exact pow_eq_zero_of_le (one_lt_pow₀ (Fact.out (p := p.Prime)).one_lt hn.ne') hz2

lemma unram_of_power {R : CommAlgCat.{0} ℤ} [IsScheme U] (f : U ⟶ Spec R)
    (hp : InChar p U) {n : ℕ} (hn : 0 < n) (h : Mono (hp.power n)) :
    FormallyUnramified f := by
  apply Locally.of_onCharts
  intro A x hx
  let : Algebra R A := (f.app x).hom.toRingHom.toAlgebra
  change Algebra.FormallyUnramified R A
  rw [Algebra.FormallyUnramified.iff_comp_injective]
  intro B _ _ I hI a b e
  let S := CommAlgCat.of ℤ B
  let j (u : A →ₐ[R] B) : A ⟶ S := CommAlgCat.ofHom
    { u.toRingHom with commutes' := fun r =>
        DFunLike.congr_fun (Subsingleton.elim (u.toRingHom.comp (algebraMap ℤ A))
          (algebraMap ℤ B)) r }
  suffices j a = j b from AlgHom.ext fun s => congrArg (·.hom s) this
  have cm : Mono (ofPoint x) := (show OpenImm (ofPoint x) from hx).mono
  apply (Space.mono_iff_injective _).mp cm S
  apply (Space.mono_iff_injective _).mp h S
  have hpB := hp (U.map (j a) x)
  change U.map (InChar.algPow hpB n) (U.map (j a) x) =
    U.map (InChar.algPow hpB n) (U.map (j b) x)
  rw [← Space.map_comp, ← Space.map_comp]
  suffices j a ≫ InChar.algPow hpB n = j b ≫ InChar.algPow hpB n by rw [this]
  ext s
  exact pow_kills (B := B) hpB hn hI (AlgHom.congr_fun e s)

lemma graph [IsAlgClosed K] (S : Square X d) {I} (hI : QIdeal.Defines I S.diag.left)
    (hp : InChar p X.left) {n : ℕ} (hn : 0 < n) (g : X ⟶ X)
    (h : X.left ⟶ X.left) (hg : g.left = hp.power n ≫ h) :
    Finite (FixedPts g) ∧ PointsLocus (I.pull (S.pair g (𝟙 X)).left) (Nat.card (FixedPts g)) := by
  let J := I.pull (S.pair g (𝟙 X)).left
  let Y := Over.mk (J.zeros.ι ≫ X.hom)
  let j : Y ⟶ X := Over.homMk J.zeros.ι rfl
  have hj : J.Defines j.left := J.defines_zeros
  have := hj.mono
  have eq {W : Space ℤ} (f : W ⟶ X.left) :
      (∃ a, a ≫ j.left = f) ↔ f ≫ g.left = f :=
    (hj.lift f).trans (graph_eq S hI g f)
  have fixed := (eq j.left).mp ⟨𝟙 _, Category.id_comp _⟩
  let intoFix (y : basePt K ⟶ Y) : FixedPts g :=
    ⟨y ≫ j, by apply Over.OverMorphism.ext; simp [fixed]⟩
  have bij : Function.Bijective intoFix := by
    constructor
    · intro x y e
      apply Over.OverMorphism.ext
      exact (cancel_mono j.left).mp (congrArg (fun a => a.val.left) e)
    · rintro ⟨x, hx⟩
      obtain ⟨y, hy⟩ := (eq x.left).mpr (congrArg Over.Hom.left hx)
      have w : y ≫ Y.hom = (basePt K).hom := by
        rw [← Over.w j, ← Category.assoc, hy, Over.w]
      exact ⟨Over.homMk y w, Subtype.ext (Over.OverMorphism.ext hy)⟩
  have hm : Mono ((hp.pull j.left).power n) := by
    have m : Mono (((hp.pull j.left).power n) ≫ j.left ≫ h) := by
      rw [← Category.assoc, InChar.natural _ hp, Category.assoc, ← hg, fixed]
      exact hj.mono
    exact mono_of_mono _ (j.left ≫ h)
  have hproper := hj.closedImm.finiteMap.proper.comp S.spX.proper
  have := hproper.finiteType.locallyFiniteType.representable.scheme
  obtain ⟨hf, hl⟩ := locus S.spX j hj (unram_of_power Y.hom _ hn hm)
    (Nat.card_congr (Equiv.ofBijective intoFix bij))
  exact ⟨Finite.of_surjective _ bij.surjective, hl⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Geo
