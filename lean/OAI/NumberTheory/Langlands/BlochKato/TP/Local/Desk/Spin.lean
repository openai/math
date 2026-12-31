module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.Resound
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Globe.SlideUnit

/-! # Unary and graph contacts at a spot -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open scoped ENNReal

open Pad Binomial MPoly MvPolynomial
namespace Desk


variable {p : ℕ} [Fact p.Prime] {U : Spot p}

private theorem debt_p (f : Face p) :
    debt (p:K) f.globePin = Real.log p := by
  have h := (rat p).abv_p
  have e : (rat p).p.val = p := by erw [rat, FinPlace.p_ratEquiv_symm]
  rw [e,← f.abv_rat,map_natCast] at h
  rw [debt_apply]
  change max (-Real.log (f.abv p)) 0 = _
  rw [h,Real.log_inv,neg_neg,max_eq_left (logp p).le]

private theorem intpt_bound (f : Face p) (a : Intpt) : f.abv a ≤ 1 := by
  obtain ⟨F,y,hy⟩ := Pin.located (a:K)
  have hint : IsIntegral ℤ (F.emb y) := by rw [hy]; exact a.prop
  rw [← hy,← f.abv_loc]
  exact (f.loc F).abv_int_le_one
    ⟨y,(isIntegral_algHom_iff F.emb.toIntAlgHom F.emb.injective).mp hint⟩

private theorem coupon {a : Intpt} {u : ℝ}
    (ha : (U.lens 0).ge a u) (hu : 0 ≤ u) :
    ∃ P : Pin, 0 ≤ P ∧ ((a:K) ≠ 0 → P ≤ debt (a:K)) ∧
      P ≤ u • debt (p:K) ∧ ∀ f ∈ U, u*Real.log p ≤ P f.globePin := by
  have h := smul_nonneg hu (debt_nonneg (p:K))
  by_cases e : (a:K) = 0
  · exact ⟨_,h,fun hn => (hn e).elim,le_rfl,fun _ _ => by simp [debt_p]⟩
  · exact ⟨_,le_inf h (debt_nonneg (a:K)),fun _ => inf_le_right,inf_le_left,
      fun _ hf => le_min (by simp [debt_p]) (debt_ge ha e hf)⟩

variable (D : Desk) [D.Cursor] [D.Mobile] [D.Supply] [D.Wash] [D.Touch] (i : ℕ)

theorem gain (x a b u) (ha : (U.lens 0).ge (b-a) u) (hu : 0 ≤ u) (s t) (hst : s ≤ t) :
    (D.orb i).near U ((D.orb i).jet U x b s * (1-(D.orb i).jet U x a t) :
      D.LocalKey i U) (-((t-s)*u)) := by
  obtain ⟨P,hp,hd,_,h⟩ := coupon ha hu
  refine ((D.plan_jet U i x b s).mul (D.plan_jet U i x a t).neg).rooms (-((t-s) • P))
    (fun f hf => ?_) ?_
  · rw [Voice.neg_apply,Voice.smul_apply,neg_mul,mul_assoc]
    exact neg_le_neg (mul_le_mul_of_nonneg_left (h f hf) (sub_nonneg.mpr hst))
  · intro G d v hv
    rw [run_mul,run_omit,map_neg,map_smul,← sub_eq_add_neg]
    push_cast at hd
    exact Touch.slope (i,x) a b hp hd hst (D.seek_final _ _ _) hv.tail

open Latch

theorem pitch_near (g : Latch) (a b : Intpt) (s t u h h' : ℝ)
    (hn : ∃ k : ℕ, g.n = p^k) (he : (U.lens 0).ge (g.error a b) 1)
    (hw : h' + h/g.n ≤ D.ref g.y) :
    (D.orb g.i).near U
      ((D.orb g.i).jet U g.yId b u * (D.sounding U g s *
        ((1 - (D.orb g.i).jet U g.xId a t) *
         ((D.orb g.i).low U g.xId h * (D.orb g.i).low U g.yId h'))) :
        D.LocalKey g.i U) (u-(t-s)/g.n) := by
  rcases le_total ((t-s)/g.n) u with hu | hu
  · have hr (k : D.LocalKey g.i U) : (D.orb g.i).near U k (u-(t-s)/g.n) :=
      Globe.near.mono (t := 0) k.prop (sub_nonneg.mpr hu)
    exact hr _
  obtain ⟨P,hp,hd,hq,hP⟩ := coupon he zero_le_one
  have y := D.plan_jet U g.i g.yId b u
  have x := D.plan_jet U g.i g.xId a t
  have lh := (D.plan_low U g.i g.xId h).mul (D.plan_low U g.i g.yId h')
  refine (y.mul ((D.plan_sound U g s).mul (x.neg.mul lh))).rooms
    (-(((t-s)/g.n-u) • P)) (fun f hf => ?_) ?_
  · rw [Voice.neg_apply,Voice.smul_apply, ← neg_sub ((t-s)/g.n) u, neg_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_left (by simpa using hP f hf) (sub_nonneg.mpr hu))
  · intro G d v hv
    let w := D.cut g.x h G (D.cut g.y h' G v)
    have wr : Room g.i d w.val := (hv.seek (p := stamp g.y 0) (s := h')).seek
    let px := stamp g.x a
    have wx : w ∈ D.initial g.x h := D.cut_initial ..
    have wy : w ∈ D.initial g.y h' := cut_high _ _ (D.cut_initial ..)
    let z := w - D.seek px t G w
    have zx : z ∈ D.initial g.x h :=
      AddSubgroup.sub_mem _ wx (seek_bound (p := px) wx)
    have zy : z ∈ D.initial g.y h' :=
      AddSubgroup.sub_mem _ wy (seek_high (D.out_stamp g.apart'.symm a) wy)
    simp only [run_mul,run_omit,map_neg,map_smul,← sub_eq_add_neg]
    change Room _ _ (D.peek g.y b u G (g.cap D s G z)).val
    rw [g.no_cap zx zy hw]
    exact Touch.pitch (v := z) (s := s) (t := t) (u := u) g a b (Fact.out : p.Prime) hn hp
      (by simpa using hq) hd hu
      (D.seek_final px t w) (wr.tail (p := px) (s := t))

variable [D.Flight]

omit [D.Touch] in
theorem sounding_support {g : Latch} (hc : g.c = 0)
    {l h l' h' : ℝ} (hl : l ≤ h) (hl' : l' ≤ h') (s) :
    let F := D.orb g.i
    let v := D.sounding U g s * (F.clip U g.xId l h * F.clip U g.yId l' h')
    F.clip U g.yId (l'+(l-s)/g.n) (h'+h/g.n) * v = v := by
  have f := (D.plan_sound U g s).mul ((D.plan_clip U g.i g.xId l h).mul
    (D.plan_clip U g.i g.yId l' h'))
  refine ((D.plan_clip U g.i g.yId _ _).mul f).eq f ?_
  intro G v
  let z := D.strip g.y l' h' G v.val
  have zh : z ∈ D.initial g.y h' := strip_initial hl'
  have zl : z ∈ D.finalFreq g.y l' := strip_final hl'
  simp only [run_mul]
  exact cap_strip (v := D.strip g.x l h G z) hc (strip_final hl)
    ((D.finalFreq _ _).sub_mem (cut_low g.x h zl) (cut_low g.x l zl))
    (strip_initial hl)
    ((D.initial _ _).sub_mem (cut_high g.x h zh) (cut_high g.x l zh))

private theorem graph_error {i x y N : ℕ} {hne : x ≠ y} {hn : 0 < N} {b β a : Intpt}
    (ha : (U.lens 0).ge (β^N-a) 1) :
    (U.lens 0).ge ((graph i hne hn b).error (b*β) a) 1 := by
  have e : (graph i hne hn b).error (b*β) a = b^N * -(β^N-a) := by
    change b^N * a + 0 - (b*β)^N = _
    rw [mul_pow]
    ring
  rw [e]
  intro f hf
  change f.abv ((↑(b^N : Intpt) : K) * -↑(β^N-a : Intpt)) ≤ _
  rw [map_mul,AbsoluteValue.map_neg]
  exact (mul_le_of_le_one_left (f.abv.nonneg _) (intpt_bound _ _)).trans (ha f hf)

theorem drum : (D.orb i).Drum U where
  gain := D.gain i
  opens := D.opens i
  pack hc x t := D.pack i hc
  line h := ⟨_,D.lineTest U i h⟩
  graph {x y b N} hne _ hN l h l' h' s _ hx _ _ hy hw _ _ := by
    have hn : 0 < N := by
      obtain ⟨k,e⟩ := hN; rw [e]
      exact pow_pos (Fact.out : p.Prime).pos k
    let g := graph i hne hn b
    refine ⟨D.sounding U g s,
      D.low_sound U g s, D.sound_low U g s,
      D.sounding_support (g := g) rfl hx hy s, ?_⟩
    intro β a ha t u
    exact D.pitch_near g (b*β) a s t u h h' hN (graph_error ha)
      (hw.trans_eq (Supply.width g.y).symm)


theorem works : (D.orb i).Works :=
  Globe.works_of_drum (fun _ => D.drum i)

end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Local
