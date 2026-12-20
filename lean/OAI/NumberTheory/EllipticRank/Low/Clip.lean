module
public import OAI.NumberTheory.EllipticRank.Low.Fitting

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

namespace Tune
variable {G L : Scale} {t : Tune G L} {C : L.R} {X Y : G.R}
open Oracle Filter

def clip (t : Tune G L) (C : L.R) (X : G.R) :=
  L.res (min C.val (X/t.unit).val)

theorem clip_approx (h : 0 ≤ X) :
    min C.val (X/t.unit).val =ₐ[L.v] (t.clip C X).val :=
  Scale.res_approx (by
    have : 0 ≤ X/t.unit := div_nonneg h t.pos.le
    rtrop)

theorem clip_le (h : 0 ≤ X) :
    (t.clip C X).val ≤ₐ[L.v] (X/t.unit).val := by
  trop only [clip_approx (C := C) (t := t) h]

theorem clip_mono (h : 0 ≤ X) (e : X ≤ Y) : t.clip C X ≤ t.clip C Y := by
  have : X/t.unit ≤ Y/t.unit := by gcongr; exact t.pos.le
  rtrop [clip_approx (C := C) (t := t) h,clip_approx (C := C) (t := t) (h.trans e)]

theorem clip_le_of (h : 0 ≤ X) {x} (w : t.Span X x) : t.clip C X ≤ x := by
  unfold Span at w
  rtrop [clip_le (C := C) (t := t) h]

theorem clip_span (h : 0 ≤ X) (k : t.clip C X < C) : t.Span X (t.clip C X) := by
  unfold Span
  rtrop [clip_approx (C := C) (t := t) h]

private theorem pair {r s : Read} {S : Site} {x : L.R}
    (hr : Safe S L r) (hs : Safe S L s)
    (h : max (master.eval r) (master.eval s) =ₐ[L.v] x.val) :
    Offers S (either (Oracle.single r) (Oracle.single s)) x := by
  constructor
  · simp [mem_either,hr,hs]
  · simp only [mem_either,Oracle.mem_single]
    rintro _ (rfl|rfl) <;> trop
  · rcases le_total (master.eval r) (master.eval s) with k|k
    · exact ⟨s,by simp [mem_either],by trop⟩
    · exact ⟨r,by simp [mem_either],by trop⟩

theorem penalty_clip (low : Low L) (thin : Thin G.v)
    {I : NSA.Obj} {F : I → G.R} {c : I → L.R}
    (read : Readout F (fun _ x => 0 ≤ x)) (nn : ∀ i, 0 ≤ F i) (g : Global c) :
    Penalty (fun i => t.clip (c i) (F i)) := by
  obtain ⟨r,hr,S⟩ := read
  obtain ⟨b,hb⟩ := g
  refine Reward.of_menus ⟨_,S⟩ (fun i => either (Oracle.single (iconst _ (-b i)))
    (Oracle.single (-(t.unit.val⁻¹ • (r i))))) (fun i => ?_)
  apply pair
  · exact ⟨fun _ _ _ => by rw [Observer.eval_const]; exact low.guarded (by trop only [hb i]),
      fun n => (n low).elim⟩
  · refine ⟨fun _ ω k => ?_,fun n => (n low).elim⟩
    obtain ⟨m,h⟩ := k i
    rw [Observer.eval_neg,Observer.eval_smul,← div_eq_inv_mul]
    have : 0 ≤ G.res (ω.eval (r i))/t.unit := div_nonneg h t.pos.le
    have := t.norm_approx (Scale.res_approx m)
    rtrop
  · rw [Observer.eval_const,Observer.eval_neg,Observer.eval_smul,← div_eq_inv_mul]
    rtrop [t.norm_approx (hr i),t.le,hb i,clip_approx (t := t) (C := c i) (nn i)]

end Tune
