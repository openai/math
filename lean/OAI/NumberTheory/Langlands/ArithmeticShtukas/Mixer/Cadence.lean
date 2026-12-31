module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mixer.Tuneful
public import OAI.NumberTheory.Langlands.MarkBL

/-!
# Signed mood

Intermediate predicate: one-sided marking suffices.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mixer

open CategoryTheory.Langlands

open scoped Ac
open Cyc Jensen BLine Rack

variable {p : ℕ} [Fact p.Prime] {C : Ac.{0}}
  [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C] [LMS.CompletionTheory.{0}]
  {A B : FB C} {M : Mixer p C}
  {x x' : K p → BL A} {y : K p → BL B} {i : Side}

structure Cadence (M : Mixer p C) (i : Side) (x : K p → BL A) : Prop where
  mark {U g} : M.watch U g → ∀ a : ℤ_[p]ˣ, SignedBL U g i (x ∘ pow a)
  modest : Modest x
  tuneful : Tuneful x

lemma Valid.good (vM : M.Valid) {U g} (w : M.watch U g) {z} (hz : pt z ∈ U) : Good z :=
  pt_mem_punct.mp ((vM.domain w).2 hz)

namespace Mood

lemma signed (h : M.Mood x) (i : Side) : M.Cadence i x :=
  ⟨fun w a => (h.mark w a).signed _, h.modest, h.tuneful⟩

lemma pos (h : M.Mood x) : M.Cadence .pos x := h.signed _
lemma neg (h : M.Mood x) : M.Cadence .neg x := h.signed _

lemma base : M.Mood (fun _ => BL.base A) :=
  ⟨fun _ _ => .const _, .base, .const _⟩

lemma congr (h : M.Mood x) (vM : M.Valid) (e : ∀ z, Good z → x z = x' z) : M.Mood x' :=
  ⟨fun w a => (h.mark w a).congr (vM.domain w).1 (fun _ hz => e _ ((vM.good w hz).pow a)),
   h.modest.congr e, h.tuneful.congr e⟩

lemma act (h : M.Mood x) (e : IsoA A B) :
    M.Mood (fun z => BF.act ((bd C).iso e) (x z)) :=
  ⟨fun w a => (h.mark w a).act e, h.modest.act e, h.tuneful.act e⟩

lemma move (h : M.Mood x) (vM : M.Valid) (t : ℝ) :
    M.Mood (fun z => (x z).move (t * v z)) := by
  refine ⟨fun w a => ?_,h.modest.move t,h.tuneful.move t⟩
  simpa only [Function.comp_def, v_pow] using
    (h.mark w a).move ((harmOn_v.mono (vM.domain w).2).const_mul t)

lemma rot (h : M.Mood x) (a : ℤ_[p]ˣ) : M.Mood (x ∘ pow a) where
  mark w b := by
    simpa only [Function.comp_def, Cyc.pow_mul_apply] using h.mark w (a*b)
  modest :=
    h.modest.imp fun _ k z hz => by simpa only [Function.comp_apply,v_pow] using k _ (hz.pow a)
  tuneful ε hε := by
    obtain ⟨t,p,k⟩ := h.tuneful ε hε
    refine ⟨t,p,fun z hz w hw => ?_⟩
    have e := k _ (hz.pow a) (pow a w)
    rw [v_pow] at e
    exact e (by simpa only [Near,dist_pow_eq] using hw)

lemma tensor [Subsingleton (Eval C)] (h : M.Mood x) (k : M.Mood y) :
    M.Mood (fun z => (x z).tensor (y z)) :=
  ⟨fun w a => (h.mark w a).tensor (k.mark w a), h.modest.tensor k.modest,
   h.tuneful.tensor k.tuneful⟩

end Mood

namespace Cadence

lemma congr (h : M.Cadence i x) (vM : M.Valid) (e : ∀ z, Good z → x z = x' z) : M.Cadence i x' :=
  ⟨fun w a => (h.mark w a).congr (vM.domain w).1 (fun _ hz => e _ ((vM.good w hz).pow a)),
   h.modest.congr e, h.tuneful.congr e⟩

variable [Subsingleton (Eval C)]

lemma push (h : M.Cadence .pos x) (k : M.Cadence .pos y) (f : Mor A B) :
    M.Cadence .pos (fun z => BF.push ((bd C).map f) (x z) (y z)) :=
  ⟨fun w a => (h.mark w a).push (k.mark w a) f, h.modest.push k.modest f,
   h.tuneful.push k.tuneful f⟩

lemma sup (h : M.Cadence .pos x) (k : M.Cadence .pos x') :
    M.Cadence .pos (fun z => x z ⊔ x' z) := by
  simpa only [AF.map_aid, BF.push_aid] using h.push k (aid _)

lemma pull (h : M.Cadence .neg x) (k : M.Cadence .neg y) (f : Mor A B) :
    M.Cadence .neg (fun z => BF.pull ((bd C).map f) (x z) (y z)) :=
  ⟨fun w a => (h.mark w a).pull (k.mark w a) f, h.modest.pull k.modest f,
   h.tuneful.pull k.tuneful f⟩

lemma inf (h : M.Cadence .neg x) (k : M.Cadence .neg x') :
    M.Cadence .neg (fun z => x z ⊓ x' z) := by
  have aux (x y : BL A) : BF.pull (aid _) x y = x ⊓ y :=
    BL.ext fun _ => by simp [BF.mem_pull]
  simpa only [AF.map_aid, aux] using h.pull k (aid _)

end Cadence
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mixer
