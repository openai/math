module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Optics
public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Echo

/-!
# Evaluation after refined restriction
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Armor

open Studio

open Fabric

variable {K R : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Ring R]
variable {F : Fabric R (Paint K)}
variable {p : ℕ} [Fact p.Prime] {x y : ℕ} {e : Seam K} {d : Paint K}
variable {G : Fabric R (Paint K)} {m n : ℕ} {L : GField} {d' : Paint K}
variable {l h b : ℝ} {S : Finset (Place ℚ)}
variable {I : Type} [Fintype I] [DecidableEq I] {ρ : AbsGal ℚ → Matrix I I ℤ_[p]}
variable {f : Matrix I I (F.Op F {seam x y e} d)}

variable {C D : Set (Paint K)}

lemma Tinted.eval (hf : Tinted m ρ f) (hr : Sound ρ S)
    (hL : hr.banner m ≤ L) (he : Neat e)
    (hc : F.Covers {seam x y e} C)
    {σ : L.G} (hs : F.Covers {seam x y (e.piece L σ)} C)
    {g} (hg : L.proj g = σ) (i j : I) :
    Cash ((f i j).restrict hc) (chip m (ρ g) i j) :=
  (hf i j).hueCash ((hr.focus m i j).mono hL) he.nonneg hg hc hs

/-- Arbitrary operators commute after further restriction in slots
where color detection is available. -/
lemma Tinted.pass (hf : Tinted m ρ f) (hr : Sound ρ S)
    (he : Neat e) (hc : F.Covers {seam x y e} C)
    (hs : Sonar F C (Hued F x y e (hr.banner m)))
    (w : F.Op F C d') (i j : I) :
    ((f i j).restrict hc).comp w = (w.comp ((f i j).restrict hc)).pay (add_comm ..).le := by
  apply hs.detect
  rintro D cd ⟨σ, hs⟩
  rw [Op.restrict_comp _ _ _ cd, Op.restrict_pay, Op.restrict_comp _ _ _ cd,
    Op.restrict_restrict]
  obtain ⟨g,hg⟩ := (hr.banner m).surjective_proj σ
  exact (hf.eval hr le_rfl he _ hs hg i j).commutes _


variable {u v : ℕ} {e' : Seam K} {g : Matrix I I (F.Op F {seam u v e'} d')}

/-- Contraction law on a colored subslot. -/
lemma Tinted.dot (hf : Tinted m ρ f) (hg : Tinted m ρ g) (hr : Sound ρ S)
    (hL : hr.banner m ≤ L) (he : Neat e) (he' : Neat e')
    (hc : F.Covers {seam x y e} C) (hc' : F.Covers {seam u v e'} C)
    (cd : F.Covers C D) {σ τ : L.G}
    (hs : F.Covers {seam x y (e.piece L σ)} D)
    (ht : F.Covers {seam u v (e'.piece L τ)} D)
    {a b} (ha : L.proj a = σ) (hb : L.proj b = τ) (i k : I) :
    Cash ((∑ j, ((f i j).restrict hc).comp ((g j k).restrict hc')).restrict cd)
      (chip m (ρ (a*b)) i k) := by
  rw [Op.restrict_sum, hr.mul, map_mul, Matrix.mul_apply]
  refine Cash.sum (add_nonneg (hg i k).nn (hf i k).nn) _ (fun j _ => ?_)
  rw [Op.restrict_comp _ _ _ cd, Op.restrict_restrict, Op.restrict_restrict]
  exact (hf.eval hr hL he _ hs ha i j).comp (hg.eval hr hL he' _ ht hb j k)

