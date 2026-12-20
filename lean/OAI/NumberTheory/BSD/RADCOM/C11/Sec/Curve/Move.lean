module

public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Curve.Model
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Curve.Twist
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Code.Cost
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Code.Vanishing

/-!
# Origin and offset movement of curve codes

Use `g.sec A x H` for zero offset, bundled twist. Lift movement of
offset to eval-preserving arrows. Pullback for steps,
in particular translating and reflecting the curve parameter.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11
open C11EC Sheet SectCode AG AG.Space OAI.NumberTheory.HeckeWeil.AR
open Ob Hom

variable {C : Sheet}

/-- Identify a pullback cut by its universal property on the source. -/
lemma comap_eq_of_forall {X : C.Ob} {f : C.Arr} (hf : f.src = X)
    {U V : C.Cut} (hu : U ≤ X.full)
    (h : ∀ W, W ≤ X.full → (f.map W ≤ V ↔ W ≤ U)) :
    f.comap V = U := by
  subst X
  have h' W hW := (Arr.map_le_iff_le_comap hW).symm.trans (h W hW)
  exact le_antisymm ((h' _ (f.comap_le_full _)).mp le_rfl) ((h' _ hu).mpr le_rfl)

namespace SectCode
attribute [scoped wt] Hom.src_arr Hom.tgt_arr
end SectCode

variable {V : C.Ob}

namespace SectCode

variable {T T' : Type} {s : SectCode V T} {s' : SectCode V T'}

theorem valAt_map (f : s.obj.Hom s'.obj) (t : T') (u : T)
    (eq : s'.eval t ⊚ₜ f = s.eval u) (X : C.Cut) :
    s'.valAt (f.arr.map X) t = s.valAt X u := by
  rw [valAt, ← Arr.map_comp, show s'.ev t ⊚ f.arr = s.ev u from congrArg arr eq, valAt]

variable [C.Length] [C.Complete]

theorem via_iff {S} {X Y} (h : X ≤ s.obj.full) :
    X ≤ s.via S Y ↔ ∀ t ∈ S, s.valAt X t ≤ Y := by
  rw [le_via_iff, and_iff_right h]; rfl

theorem through_iff {X Y} (h : X ≤ s.obj.full) :
    X ≤ s.through Y ↔ ∀ t, s.valAt X t ≤ Y := by
  rw [le_through_iff, and_iff_right h]; rfl

theorem valAt_via_le (s : SectCode V T) (S Y) {t} (ht : t ∈ S) :
    s.valAt (s.via S Y) t ≤ Y := s.map_via _ _ ht

theorem valAt_through_le (s : SectCode V T) (Y t) :
    s.valAt (s.through Y) t ≤ Y := s.map_through ..

theorem mono_of_eval_map {f : s.obj.Hom s'.obj} {S}
    (hd : s.Detects S)
    (h : ∀ u ∈ S, ∃ t, ∀ X, s'.valAt (f.arr.map X) t = s.valAt X u) :
    f.arr.Mono := by
  have hz : f.arr.map f.arr.ker = ⊥ := by simp
  suffices f.arr.ker ≤ s.via S ⊥ from bot_unique (this.trans_eq hd.via_bot)
  refine (via_iff (by wt)).mpr fun u hu ↦ ?_
  obtain ⟨t, e⟩ := h u hu
  rw [← e, hz, valAt_bot]

theorem gap_through_map {f : s.obj.Hom s'.obj} {X Y}
    (h : ∀ W, W ≤ s.obj.full → (f.arr.map W ≤ s'.through Y ↔ W ≤ s.through Y))
    (hX : X ≤ s.obj.full) :
    gap (f.arr.map X) (s'.through Y) = gap X (s.through Y) := by
  rw [Arr.gap_map _ (by wt), comap_eq_of_forall f.on.src (s.through_le_full _) h]

theorem loss_map_le {s' : SectCode V T} (f : s.obj.Hom s'.obj)
    (h : ∀ W t, s'.valAt (f.arr.map W) t ≤ s.valAt W t)
    (faith : ∀ Y W, W ≤ s.obj.full → (f.arr.map W ≤ s'.through Y ↔ W ≤ s.through Y))
    (S A B) :
    s.loss S A B ≤ s'.loss S A B := by
  rw [loss, ← gap_through_map (faith A) (s.pass_le_full ..)]
  exact s'.le_loss S ((s'.le_pass_iff ..).mpr
    ⟨by wt, fun t ↦ (h _ t).trans (s.pass_le ..),
      fun t ht ↦ (h _ t).trans (s.pass_at S A B ht)⟩)

end SectCode

variable [C.Linear KB] {I Λ : Type} [Fintype I]

namespace Grid

variable (g : Grid V I Λ) (A : Atlas I Λ) (x : I → ℤ)

/-- Curve code at zero offset. -/
def sec (H : Twist) : SectCode V Γ := g.curve A x 0 H.L

variable [Finite Λ] [CodeFacts] [C.Reg]

theorem sec_model (H : Twist) :
    (g.sec A x H).IsModel g.B (g.curveReturn x 0) (A.curveCode x 0 H.L) :=
  g.curve_model A x 0 H.isTwist

theorem sec_detects (H : Twist) {S : Finset Γ} (h : ∀ i, H.deg + A.width i x < S.card) :
    (g.sec A x H).Detects S :=
  g.curve_detects A x 0 H.isTwist h

theorem curve_offset (a) (H : Twist) :
    ∃ f, ∀ t, (g.sec A x H).eval t ⊚ₜ f = (g.curve A x a H.L).eval t := by
  apply (g.curve_model A x a H.isTwist).lift
  intro u hu k hk
  let v := fun w : GridBase I Λ ↦ u (w.1,w.2-a)
  have hv (w) : v w ∈ A.curveCode x 0 H.L w := by
    simpa only [Atlas.curveCode, Atlas.curveLine, add_zero, sub_add_cancel]
      using hu (w.1,w.2-a)
  obtain ⟨j,hj⟩ := (g.sec_model A x H).generate v hv
  refine ⟨j ⊚ₜ g.σ a, fun t ↦ ?_⟩
  have e : pathT a x t = pathT 0 x t + a := by
    funext i; simp [pathT,add_comm]
  rw [← comp_assoc, hj t, hk t, ← mul_def, curveReturn, curveReturn, e,
    g.σ_add, mul_assoc, mul_assoc, g.σ_mul_B]

omit [Finite Λ] [CodeFacts] in
theorem curveLine_step (H : Twist) (b n) (w) :
    (A.curveLine x 0 H.L w).pull (stepM b n) =
      A.curveLine (n • x) (pathT 0 x b) (H.along b n).L w := by
  have e : pathT (w.2 + 0) x b = w.2 + pathT 0 x b := by funext i; simp [pathT]
  rw [Atlas.curveLine, Line.pull_add, ← Line.pull_comp, stepM_path, e]
  rfl

theorem sec_along (H : Twist) (b n) :
    ∃ f, ∀ t,
      (g.sec A (n • x) (H.along b n)).eval t ⊚ₜ f = (g.sec A x H).eval (b + n • t) := by
  obtain ⟨j,hj⟩ := g.curve_offset A (n • x) (pathT 0 x b) (H.along b n)
  apply (g.sec_model A x H).lift
  intro u hu k hk
  let v := fun w t ↦ u w (b + n • t)
  obtain ⟨l,hl⟩ := (g.curve_model A (n • x) (pathT 0 x b) (H.along b n).isTwist).generate v
    (fun w ↦ by rw [Atlas.curveCode, ← curveLine_step]; exact code_stepM (hu w) b n)
  exact ⟨j ⊚ₜ l, fun t ↦ by
    rw [← comp_assoc, hj, hl t, hk _, curveReturn, curveReturn, pathT_step]⟩

variable [C.Length] [C.Complete]

theorem curve_loss_le (a) (H : Twist) (S U Y) :
    (g.curve A x a H.L).loss S U Y ≤ (g.sec A x H).loss S U Y := by
  obtain ⟨f,hf⟩ := g.curve_offset A x a H
  refine loss_map_le f (fun W t ↦ (valAt_map _ _ _ (hf t) W).le) ?_ S U Y
  intro Y W hW
  rw [through_iff (by wt), through_iff hW]
  simp only [valAt_map _ _ _ (hf _)]

theorem along_cut (H : Twist) (b : Γ) {n : ℤ} (hn : n ≠ 0) {X}
    (hX : X ≤ (g.sec A x H).obj.full) :
    ∃ X', X' ≤ (g.sec A (n • x) (H.along b n)).obj.full ∧ len X' = len X ∧
      ∀ t, (g.sec A (n • x) (H.along b n)).valAt X' t =
        (g.sec A x H).valAt X (b + n • t) := by
  obtain ⟨f,hf⟩ := g.sec_along A x H b n
  have hm : f.arr.Mono := by
    refine mono_of_eval_map (g.sec_model A x H).detects (fun u _ ↦ ?_)
    obtain ⟨t,ht⟩ := Γ.zsmul_surjective hn (-b + u)
    rw [← show b + n • t = u by rw [ht, add_neg_cancel_left]]
    exact ⟨t, valAt_map _ _ _ (hf t)⟩
  exact ⟨_, by wt, hm.len_map (by wt), fun t ↦ valAt_map _ _ _ (hf t) X⟩

theorem move_cut (H : Twist) (b : Γ) {X} (hX : X ≤ (g.sec A x H).obj.full) :
    ∃ X', X' ≤ (g.sec A x (H.move b)).obj.full ∧ len X' = len X ∧
      ∀ t, (g.sec A x (H.move b)).valAt X' t = (g.sec A x H).valAt X (b + t) := by
  simpa only [one_smul] using! g.along_cut A x H b one_ne_zero hX

theorem through_le_neg (H : Twist) (Y) :
    len ((g.sec A x H).through Y) ≤ len ((g.sec A (-x) (H.along 0 (-1))).through Y) := by
  have h := g.along_cut A x H 0 (n := -1) (by decide) ((g.sec A x H).through_le_full Y)
  rw [neg_one_smul] at h
  obtain ⟨X,hX,l,e⟩ := h
  rw [← l]
  exact len_mono ((through_iff hX).mpr fun t ↦ (e t).trans_le (valAt_through_le ..))

end Grid
end OAI.NumberTheory.BSD.RADCOM.C11
