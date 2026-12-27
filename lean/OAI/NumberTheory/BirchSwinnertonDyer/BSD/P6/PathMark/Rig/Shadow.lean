module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Rig.Ready
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Rig.Desk
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.PathOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Variation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GraphPair

/-!
# The reduced action
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Rig

open Plate Cord Function
open scoped TensorProduct

open Common TruncPath Mesh Dia
open scoped Common.Analytic

section
variable {X : Type} [TopologicalSpace X] {x : X} {d : ℕ}

def shade : P ℚ d x x →ₗ[ℚ] P ℚ d x x :=
  LinearMap.id - LinearMap.toSpanSingleton ℚ _ 1 ∘ₗ aug

lemma shade_centered (p q : P ℚ d x x) :
    shade (centered p q) = shade p * shade q := by
  simp [shade,centered,show aug (p*q) = _ from aug_comp p q,← mul_def,sub_mul,mul_sub,smul_sub,mul_smul]
  abel
end

variable {R : Type} [CommRing R] (a : Qbar →+* R)
variable (ha : a.Smooth) [(QP.spec a ha).AffCurve] (x : (Sch.spec a).pt (.id Qbar))

abbrev moon (v : meshAlg.V) := arch (placeAlg v)
abbrev tip := specTip a placeAlg (x := x)
abbrev sky (v) := Param.spec a (moon v)
abbrev skyline (F : Dia (QP R)) := ∀ v, F.Threaded (sky a v)
abbrev stage (d : ℕ) := specPath a ha placeAlg d x x

theorem shade_hom (d) :
    (stage a ha x d).Hom (stage a ha x d) (fun _ => shade) :=
  (hom_id _).sub (((QP.spec a ha).path_one ..).hom.comp ((QP.spec a ha).path_aug ..))

variable {a} {F : Dia (QP R)} (t : skyline a F)

abbrev shadow (d : ℕ) (n : ℤ) (v) :=
  ((t v).actionN n d (tip a x v) (tip a x v)).compl₂ shade

abbrev Long (d : ℕ) (n : ℤ) := ∀ v, (t v).IndexN n (tip a x v) (d+1)

variable (r : ℤ) {n : ℤ} {d : ℕ} (h : Long x t d n)

include h

lemma shadow_pair :
    (band F x.1 r n).Pair (stage a ha x d) (band F x.1 r n)
      (shadow x t d n) :=
  ((F.variationN a ha placeAlg d x x t n h).twistLeft r).compl₂ (shade_hom ..)

lemma shadow_val (v z p) :
    shadow x t d n v z p =
      (t v).actionN n d (tip a x v) (tip a x v) z p - aug p • z := by
  change (t v).actionN _ _ (tip a x v) (tip a x v) z (p - aug p • 1) = _
  rw [map_sub,map_smul,(t v).actionN_one (h v)]

lemma shadow_assoc (v z p q) :
    shadow x t d n v z (centered p q) =
      shadow x t d n v (shadow x t d n v z p) q := by
  change (t v).actionN _ _ (tip a x v) (tip a x v) z (shade _) = _
  rw [shade_centered,(t v).actionN_mul (h v)]
  rfl

omit h

namespace Console.Moves

variable {G : Mesh} {Z : Cord G} {v : G.V} {m : ℤ} {b : Beat m}
    {S : Console b Z} {f g : Module.End ℚ (Z v)}

lemma zero : S.Moves v 0 := by constructor <;> simp [comb]

lemma add (hf : S.Moves v f) (hg : S.Moves v g) : S.Moves v (f+g) := by
  constructor
  · simp only [LinearMap.add_apply,map_add,hf.comm,hg.comm]; intros; trivial
  · intro z
    simp only [LinearMap.add_apply,comb,map_add,add_smul,Finset.sum_add_distrib]
    exact congrArg₂ _ (hf.spanned z) (hg.spanned z)

lemma smul (hf : S.Moves v f) (a : ℚ) : S.Moves v (a • f) := by
  constructor
  · simp only [LinearMap.smul_apply,map_smul,hf.comm]; intros; trivial
  · intro z
    simp only [LinearMap.smul_apply,comb,map_smul,smul_eq_mul,mul_smul,← Finset.smul_sum]
    exact congrArg _ (hf.spanned z)

end Console.Moves

variable {r x} {m : ℤ} {b : Beat m} {S : Console b (band F x.1 r n)}

abbrev Rolls {x : (Sch.spec a).pt (.id Qbar)}
    (S : Console b (band F x.1 r n)) :=
  ∀ v (p : PathQ (tip a x v) (tip a x v)), S.Moves v ((t v).stepN n p - LinearMap.id)

variable {t}

theorem Rolls.long (s : Rolls t (x := x) S) : Long x t m.toNat n :=
  fun v => Console.nilIndex _ (s v)

theorem Rolls.moves (s : Rolls t (x := x) S) (v p) :
    S.Moves v ((shadow x t m.toNat n v).flip p) := by
  induction p with
  | cls p =>
    convert s v p using 1
    apply LinearMap.ext
    intro z
    rw [LinearMap.flip_apply,shadow_val _ _ s.long,(t v).actionN_cls (s.long v),aug_cls,one_smul]
    rfl
  | zero => rw [map_zero]; exact .zero
  | add _ _ h k => rw [map_add]; exact h.add k
  | smul _ _ h => rw [map_smul]; exact h.smul _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Rig
