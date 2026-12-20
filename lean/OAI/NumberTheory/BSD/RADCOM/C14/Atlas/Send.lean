module

public import OAI.NumberTheory.BSD.RADCOM.C14.Atlas.Paint

/-! Sending flags through a chart. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Atlas
open Sheet OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

variable {W : Coh} [W.Metric] [W.Strict] [BackAPI]
  {α : Type} [DecidableEq α] {base : α → W.C.Ob} {M : Type 1} [RankLat M]
  (D : Atlas base M)

def send (e : Chart W α) (f : W.G.Back.NFlag) : F M :=
  pushF (fun x => D.see e x.val) f.val

namespace Loc
variable {D} {s t : Finset α} {A B : W.C.Ob} {e d : Chart W α}
  {u v : W.C.Back.Arr}
  {f g : W.G.Back.NFlag}
  (he : D.Loc s A e)
include he

open NFlag
open scoped unitInterval

omit he in
theorem send_at (X) (hf : f.host = X) :
    D.send e f = pushF (fun x => D.see e x.val) (f.valAt X) := by
  subst X
  simp [send, valAt]

local macro "stage " X:term:max : tactic => `(tactic|
  (simp (disch := wt) only [send_at $X]; flag_at $X))

theorem cut_send (hf : f.host = W.H A) (t : ℝ) :
    OAI.NumberTheory.HeckeWeil.AR.cut (D.send e f) t = D.see e (f.cut t) := by
  stage (W.H A)
  exact he.embed.toPush.cut_pushF ..

theorem send_anchor (t : ℝ) :
    D.send e ((W.H A).anchor t) = anchor t := he.embed.toPush.pushF_anchor ..

theorem send_add (hf : f.host = W.H A) (hg : g.host = W.H A) :
    D.send e (f + g) = cadd (D.send e f) (D.send e g) := by
  stage (W.H A)
  exact he.embed.pushF_cadd ..

theorem send_sup (hf : f.host = W.H A) (hg : g.host = W.H A) :
    D.send e (f ⊔ g) = D.send e f ⊔ D.send e g := by
  stage (W.H A)
  exact he.embed.pushF_sup ..

theorem send_mix (hf : f.host = W.H A) (hg : g.host = W.H A) (a : I) :
    D.send e (f.mix g a) = chord (D.send e f) (D.send e g) a := by
  stage (W.H A)
  exact he.embed.pushF_chord ..

theorem send_smul (hf : f.host = W.H A) (t : ℝ) :
    D.send e (t • f) = dil t (D.send e f) := by
  stage (W.H A)
  exact he.embed.toPush.pushF_dil ..

theorem send_shift (hf : f.host = W.H A) (t : ℝ) :
    D.send e (f.shift t) = OAI.NumberTheory.HeckeWeil.AR.shift (D.send e f) t := by
  stage (W.H A)
  exact he.embed.toPush.pushF_shift ..

theorem len_send (hf : f.host = W.H A) :
    len (D.send e f) = f.mean := by
  stage (W.H A)
  rw [he.embed.len_pushF, one_mul]

theorem send_le (hf : f.host = W.H A) (hg : g.host = W.H A) :
    D.send e f ≤ D.send e g ↔ f ≤ g := by
  stage (W.H A)
  rw [← gap_eq_zero, he.embed.gap_pushF, one_mul, gap_eq_zero]

theorem dist_send (hf : f.host = W.H A) (hg : g.host = W.H A) :
    dist (D.send e f) (D.send e g) = f.d₂ g := by
  stage (W.H A)
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, he.embed.dist_pushF_sq, one_mul]

theorem size_send (hf : f.host = W.H A) :
    OAI.NumberTheory.HeckeWeil.AR.size (D.send e f) = f.size := by
  stage (W.H A)
  unfold OAI.NumberTheory.HeckeWeil.AR.size
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, ← he.embed.toPush.pushF_zero,
    he.embed.dist_pushF_sq, one_mul]

theorem inCap_send (hf : f.host = W.H A) {a b : ℝ} :
    OAI.NumberTheory.HeckeWeil.AR.InCap a b (D.send e f) ↔ f.InCap a b := by
  rw [inCap_iff hf, OAI.NumberTheory.HeckeWeil.AR.InCap, ← he.send_anchor, ← he.send_anchor,
    he.send_le rfl hf, he.send_le hf rfl]

theorem capped_send (hf : f.host = W.H A) (hs : f.Simple) : Capped (D.send e f) := by
  obtain ⟨_, _, h⟩ := hs.inCap
  exact ⟨_, _, (he.inCap_send hf).mpr h⟩

theorem send_pre (on : u :ₒ B.back ⟶ A.back) (i : u.Iso) (hf : f.host = W.H B) :
    D.send (e.pre u) f = D.send e ((W.Harr u).act f) := by
  refine cut_ext fun _ => ?_
  rwₒ [(he.pre on i).cut_send, he.cut_send, he.see_pre, Arr.Iso.cut_act]

variable (hd : D.Loc t B d) (dj : Disjoint s t)
include hd dj

theorem send_rr (hf : f.host = W.H A) :
    D.send (e * d) (f.rr (W.H B)) = D.send e f := by
  refine cut_ext fun _ => ?_
  rwₒ [(he.mul hd dj).cut_send, cut_rr, he.cut_send, he.see_right hd dj]

theorem send_ll (hg : g.host = W.H B) :
    D.send (e * d) (g.ll (W.H A)) = D.send d g := by
  refine cut_ext fun _ => ?_
  rwₒ [(he.mul hd dj).cut_send, cut_ll, hd.cut_send, he.see_left hd dj]

theorem send_mul (hf : f.host = W.H A) (hg : g.host = W.H B) :
    D.send (e * d) (f * g) = cadd (D.send e f) (D.send d g) := by
  rwₒ [NFlag.mul_def, hf, hg, (he.mul hd dj).send_add,
    he.send_rr hd dj, he.send_ll hd dj]

end Loc
end OAI.NumberTheory.BSD.RADCOM.C14.Atlas
