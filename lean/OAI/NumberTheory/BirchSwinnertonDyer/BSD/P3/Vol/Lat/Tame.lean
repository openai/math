module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Controlled
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.LatRat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.VolCost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Tame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic


@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits
open scoped ENNReal

namespace BSD.P3.Vol

open Probe Probe.RAb

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

namespace Lat

variable {P : Probe.{u}} [P.Saturated]
variable {I J : Type*} {X Y Z : I → Lat P} {u v : I → ℝ} {f g : ∀ i, X i ⟶ Y i}

/-- Tame family of lattice arrows. -/
structure Tame (u : I → ℝ) (f : ∀ i, X i ⟶ Y i) : Prop where
  weight : Weight u (fun _ ↦ 0) (fun i ↦ (f i).arch)
  denom : DenomTame u f

/-- Tame singleton. -/
def Hom.IsTame {X Y : Lat P} (f : X ⟶ Y) : Prop :=
  Tame (fun _ : Unit ↦ 0) (fun _ ↦ f)

namespace Tame

theorem congr (hf : Tame u f) (h : ∀ i, f i = g i) : Tame u g := funext h ▸ hf

theorem reindex (hf : Tame u f) (r : J → I) :
    Tame (fun j ↦ u (r j)) (fun j ↦ f (r j)) :=
  ⟨hf.weight.reindex r, hf.denom.reindex r⟩

theorem mono (hf : Tame u f) (hu : Poly v u) : Tame v f :=
  ⟨hf.weight.mono hu, hf.denom.mono hu⟩

theorem single (hf : Tame u f) (i : I) : (f i).IsTame :=
  (hf.reindex (fun _ ↦ i)).mono (.const _ _)

theorem of_surjective {r : J → I} (hr : Function.Surjective r)
    (hf : Tame (fun j ↦ u (r j)) (fun j ↦ f (r j))) : Tame u f :=
  ⟨ScaledWeight.of_surjective hr hf.weight, .of_surjective hr hf.denom⟩

theorem of_seq (hf : ∀ r : ℕ → I, Tame (fun n ↦ u (r n)) (fun n ↦ f (r n))) : Tame u f :=
  ⟨ScaledWeight.of_seq (fun r ↦ (hf r).weight), .of_seq (fun r ↦ (hf r).denom)⟩

theorem cases (p : I → Prop)
    (h₁ : Tame (fun i : Subtype p ↦ u i) (fun i ↦ f i))
    (h₂ : Tame (fun i : {i // ¬p i} ↦ u i) (fun i ↦ f i)) :
    Tame u f :=
  ⟨ScaledWeight.cases p h₁.weight h₂.weight, .cases p h₁.denom h₂.denom⟩

theorem ite (p : I → Prop) [DecidablePred p] (hf : Tame u f) (hg : Tame u g) :
    Tame u (fun i ↦ if p i then f i else g i) :=
  cases p
    ((hf.reindex Subtype.val).congr fun i ↦ (_root_.ite_eq_left i.property).symm)
    ((hg.reindex Subtype.val).congr fun i ↦ (_root_.ite_eq_right i.property).symm)

theorem of_integral (hw : Weight u (fun _ ↦ 0) (fun i ↦ (f i).arch))
    (hf : ∀ i, (f i).Integral) : Tame u f :=
  ⟨hw, .of_integral hf⟩

theorem zero : Tame u (fun i ↦ (0 : X i ⟶ Y i)) := ⟨ScaledWeight.zero, .zero⟩

theorem id : Tame u (fun i ↦ 𝟙 (X i)) := ⟨ScaledWeight.id, .id⟩

theorem eqToHom (e : ∀ i, X i = Y i) : Tame u (fun i ↦ CategoryTheory.eqToHom (e i)) := by
  have h := funext e
  subst Y
  exact id

theorem neg (hf : Tame u f) : Tame u (fun i ↦ -f i) :=
  ⟨hf.weight.neg, hf.denom.neg⟩

theorem add (hf : Tame u f) (hg : Tame u g) : Tame u (fun i ↦ f i + g i) :=
  ⟨hf.weight.add hg.weight, hf.denom.add hg.denom⟩

theorem sub (hf : Tame u f) (hg : Tame u g) : Tame u (fun i ↦ f i - g i) :=
  ⟨hf.weight.sub hg.weight, hf.denom.sub hg.denom⟩

theorem comp {g : ∀ i, Y i ⟶ Z i} (hf : Tame u f) (hg : Tame u g) :
    Tame u (fun i ↦ f i ≫ g i) :=
  ⟨by simpa using hf.weight.comp hg.weight, hf.denom.comp hg.denom⟩

theorem zsmul {a : I → ℤ} (hf : Tame u f) (ha : Moderate u (fun i ↦ a i)) :
    Tame u (fun i ↦ a i • f i) := by
  refine ⟨?_, hf.denom.zsmul a⟩
  simpa [Int.cast_smul_eq_zsmul] using hf.weight.smul_moderate (a := fun i ↦ (a i : ℝ))
    (by simpa using ha.abs)

theorem nsmul {a : I → ℕ} (hf : Tame u f) (ha : Moderate u (fun i ↦ a i)) :
    Tame u (fun i ↦ a i • f i) := by
  simpa using hf.zsmul (a := fun i ↦ a i) (by simpa)

theorem smul (hf : Tame u f) (q : ℚ) : Tame u (fun i ↦ q • f i) := by
  constructor
  · simpa [Rat.cast_smul_eq_qsmul] using hf.weight.smul_moderate (a := fun _ ↦ (q : ℝ)) (.const _ _)
  · apply DenomTame.of_nsmul q.den_pos
    refine (hf.denom.zsmul (fun _ ↦ q.num)).congr (fun i ↦ ?_)
    rw [← Nat.cast_smul_eq_nsmul ℚ, ← mul_smul, Rat.den_mul_eq_num, Int.cast_smul_eq_zsmul]

theorem of_le {X' Y' : I → Lat P} {g : ∀ i, X' i ⟶ Y' i} (hf : Tame u f)
    (hc : ∀ i t, ocost (g i).arch t ≤ ocost (f i).arch t)
    (hd : ∀ (m : ℕ), 0 < m → ∀ i, (m • g i).denom ≤ (m • f i).denom) : Tame u g :=
  ⟨hf.weight.of_ocost_le hc, hf.denom.of_denom_le hd⟩

end Tame

/-- For a zero weight bound we can replace (|u| + t) in the argument
by t, if asking estimates only for t ≥ |u|. -/
theorem weight_zero_iff :
    Weight u (fun _ ↦ 0) (fun i ↦ (f i).arch) ↔
      ∃ Q : Growth, ∀ t : ℝ, 1 ≤ t →
        ∀ i, |u i| ≤ t → ocost (f i).arch (Q t) ≤ err t := by
  rw [weight_iff]
  constructor
  · rintro ⟨Q, h⟩
    refine ⟨Q.comp (Growth.id + Growth.id), fun t ht i hi ↦ ?_⟩
    apply le_trans (ocost_mono _ _) (h i t ht)
    rw [zero_add]
    exact Q.mono (add_le_add (hi.trans (le_max_right ..)) (le_max_right ..))
  · rintro ⟨Q, h⟩
    refine ⟨Q, fun i t ht ↦ ?_⟩
    have ht' : t ≤ |u i| + t := le_add_of_nonneg_left (abs_nonneg _)
    rw [zero_add]
    exact (h _ (ht.trans ht') i (by linarith)).trans (err_anti ht')

theorem Tame.arch_bound (hf : Tame u f) :
    ∃ Q : Growth, ∀ t : ℝ, 1 ≤ t →
      ∀ i, |u i| ≤ t → ocost (f i).arch (Q t) ≤ err t :=
  weight_zero_iff.mp hf.weight

namespace Hom.IsTame

variable {X Y Z : Lat P} {f g : X ⟶ Y}

theorem const (hf : f.IsTame) (u : I → ℝ) : Tame u (fun _ ↦ f) :=
  (Tame.reindex hf (fun _ ↦ ())).mono (.const _ _)

theorem zero : (0 : X ⟶ Y).IsTame := Tame.zero

theorem id : IsTame (𝟙 X) := Tame.id

theorem neg (hf : f.IsTame) : (-f).IsTame := Tame.neg hf

theorem add (hf : f.IsTame) (hg : g.IsTame) : (f + g).IsTame := Tame.add hf hg

theorem sub (hf : f.IsTame) (hg : g.IsTame) : (f - g).IsTame := Tame.sub hf hg

theorem smul (hf : f.IsTame) (q : ℚ) : (q • f).IsTame := Tame.smul hf q

theorem comp {g : Y ⟶ Z} (hf : f.IsTame) (hg : g.IsTame) : (f ≫ g).IsTame := Tame.comp hf hg

theorem arch (hf : f.IsTame) : Vol.Tame f.arch := Tame.weight hf

theorem of_integral (hw : Vol.Tame f.arch) (hf : f.Integral) : f.IsTame :=
  Tame.of_integral hw (fun _ ↦ hf)

end Hom.IsTame

end Lat
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
