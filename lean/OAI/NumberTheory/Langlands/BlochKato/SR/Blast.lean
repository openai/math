module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Sky.Celestial
public import OAI.NumberTheory.Langlands.BlochKato.SR.Patch
import OAI.Probability.Langlands.CovarianceLogVolume
import OAI.NumberTheory.Langlands.BlochKato.Eye.Readings

/-!
# Simultaneous heat saturation

Saturating the marker family by total heat. Available on lone star
or paired star lines, and preserved on tacking passive families.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open _root_.Filter
open scoped Topology

open _root_.MeasureTheory EN Lab Cal
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K}
  {T : Screen B S} {a : T.R}

namespace Kiln
variable {I : Type} {U : UFrame I} {G : Grove (Blocks n T.top)}
  {b c : T.R}
variable (p : Kiln T U G)

abbrev TraceOf (a : T.R) := p.Trace a.ι

abbrev port (d : p.TraceOf a) := p.socket (.refl a.ι) d

abbrev blast (d : p.TraceOf a) := p.fire (.refl a.ι) d

def tie (j : Join a b c) (d : p.TraceOf a) (e : p.TraceOf b) : p.TraceOf c :=
  fun i y => Sum.elim (d i y) (e i y) ∘ j.equiv.symm

lemma tie_left (j : Join a b c) (d e) : p.cut (p.tie j d e) j.left = d := by
  funext i y k
  change Sum.elim _ _ (j.equiv.symm (j.equiv (.inl k))) = _
  rw [Equiv.symm_apply_apply]; rfl

lemma tie_right (j : Join a b c) (d e) : p.cut (p.tie j d e) j.right = e := by
  funext i y k
  change Sum.elim _ _ (j.equiv.symm (j.equiv (.inr k))) = _
  rw [Equiv.symm_apply_apply]; rfl

private lemma therm {X Y Z W : Type} (f : X → Z) (x y : X) (u v : Y) (a b : W)
    {_dx : Decidable (x=y)} {_du : Decidable (u=v)}
    {_df : Decidable (f x=f y)} {_da : Decidable (a=b)}
    {s : ℝ} (hs : 0 ≤ s) (h : a=b ↔ f x=f y ∧ u=v) :
    (if a=b then (0:ℝ) else s) =
      if x=y then (if u=v then 0 else s)
      else if u=v then (if f x=f y then 0 else s)
      else max (if f x=f y then 0 else s) (if u=v then 0 else s) := by
  split_ifs <;> simp_all

private lemma blast_eq (j : Join a b c) (d) {s} (hs : 0 ≤ s) (i : I) :
    p.blast (p.tie j d 0) s i = Tone.pull (T.pack _ j).symm
      ((p.blast d s i).product (Tone.full _ s)) := by
  let R := (p.port (p.tie j d 0) i).read
  let S := (p.port d i).read
  let g := (T.pack (p.i i) j).symm
  have l x k : R x (j.left k) = S (g x).1 k := by
    change p.cut (p.tie j d 0) j.left i x.1 k + _ = _
    rw [tie_left]; rfl
  have r x k : R x (j.right k) = (g x).2 k := by
    change p.cut (p.tie j d 0) j.right i x.1 k + _ = _
    rw [tie_right]; exact zero_add _
  funext x y
  have h : R x = R y ↔ S (g x).1 = S (g y).1 ∧ (g x).2 = (g y).2 := by
    constructor
    · intro e
      exact ⟨funext fun k => by rw [←l,←l,e], funext fun k => by rw [←r,←r,e]⟩
    · rintro ⟨u,v⟩
      funext k
      obtain ⟨k|k,rfl⟩ := j.equiv.surjective k
      · exact (l x k).trans (by rw [u,←l];rfl)
      · exact (r x k).trans (by rw [v,←r];rfl)
  change (Tone.single (A := p.reg c i) R s x y) =
    Tone.product (Tone.single (A := p.reg a i) S s) (Tone.full _ s) (g x) (g y)
  unfold Tone.product Tone.single Tone.full
  exact therm _ _ _ _ _ _ _ hs h

/-- Total saturation. -/
def Blazing (q : Briar G a) (d : p.TraceOf a) : Prop :=
  ∀ s : ℝ, 0 < s → ∀ x t u,
    p.score (p.blast d s) (q.L x t) - p.score (p.blast d s) (q.L x u) =
      s * (u-t) * G.mass a

namespace Valid

open Probability.Langlands

variable {p} (h : p.Valid)
include h

lemma gran (a : T.R) : grain n a.ι = G.mass a := by
  rw [grain,speed,Grove.mass,h.timber.slots]; ring

lemma blastDose (d : p.TraceOf a) {s} (hs : 0 ≤ s) :
    p.Dose (p.blast d s) (s^2 * G.mass a) := by
  rw [←h.gran]; exact h.fire _ d hs

private lemma score_split (j : Join a b c) (d) {s} (hs : 0 ≤ s) (i y P) :
    p.w.K (p.blast (p.tie j d 0) s) i (T.ins _ j y P) =
      p.w.K (p.blast d s) i y + s * lon (T.chart (p.i i) b P) := by
  have g := (h.blastDose d hs i).left
  obtain ⟨cone,⟨_,_,law⟩,pr⟩ := h.watch.ok i
  rw [Watch.K,p.blast_eq j d hs, law.J_pull _ _ (g.product (Tone.good_full ..)),
    Screen.ins,push_symm_push,law.J_prism pr _ _ g]
  rfl

lemma score_tack (j : Join a b c) (d) {s} (hs : 0 ≤ s) (x y P Q) :
    let f := p.score (p.blast (p.tie j d 0) s)
    let g := p.score (p.blast d s)
    f (G.ins j x P) - f (G.ins j y Q) =
      g x - g y + s * (-speed n * (Cov.logVol P - Cov.logVol Q)) := by
  refine tendsto_nhds_unique_of_eventuallyEq
    (h.watch.reads_close (h.timber.metric _) (h.blastDose _ hs).calm
      (h.timber.ins j y Q) (h.timber.ins j x P))
    ((h.watch.reads (h.timber.metric _) (h.blastDose d hs).calm y x).add
      ((h.toGood.weighs.longitude b.stack Q P).const_mul s)) ?_
  refine Eventually.of_forall fun i => ?_
  beta_reduce
  rw [h.score_split _ _ hs,h.score_split _ _ hs,add_sub_add_comm, ← mul_sub]

lemma blazing_tack {q d} (z : p.Blazing q d) (j : Join a b c) :
    p.Blazing (q.tack j) (p.tie j d 0) := by
  intro s hs x t u
  dsimp only [Briar.tack,Grove.split]
  rw [h.score_tack j d hs.le,z _ hs,G.mass_join j, ←h.gran b]
  simp only [ballQ,Cov.logVol_diag,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,grain]
  ring

end Valid

end Kiln

namespace Sky
variable (Y : Sky T) (o : Bool) {f} (w : Y.stage.FaceSpot f)

abbrev pattern {l k} (j : Join (T.spotlight o l) (T.spotlight (!o) k) a) :=
  (Y.roof o w).tie j (Y.weft o w) (Y.warp o w)

namespace Ignited
variable {Y} (h : Y.Ignited) {l k : Fin 20}
include h

lemma blazing_star (u : Y.Bright l) :
    (Y.roof o w).Blazing (Y.star o l).patch (Y.weft o w) := by
  intro s hs x t r
  rw [h.spot_mass,mul_one]
  exact h.roof_calib _ u hs w x t r

lemma blazing_pair (u : Y.Bright l) (v : Y.Bright k)
    (j : Join (T.spotlight o l) (T.spotlight (!o) k) a) :
    (Y.roof o w).Blazing (duo (Y.star o l) (Y.star (!o) k) j) (Y.pattern o w j) := by
  let r := Y.roof o w
  let d := Y.pattern o w j
  let e := Function.Embedding.refl a.ι
  intro s hs x
  let y := duet (Y.star o l) (Y.star (!o) k) j x
  have pair := h.pair o u v
  have b := (h.roof o w).valid
  have two : grain n a.ι = 2 := by
    rw [b.gran a,Y.g.mass_join j,h.spot_mass,h.spot_mass]; ring
  have st (t r') (ht : t ≤ r') : r.Stoke e d (r'-t) (y r' r') (y t t) := by
    have left : r.Stoke j.left (r.cut d j.left) (r'-t) (y r' r') (y t r') := by
      dsimp only [d,pattern,y]
      rw [r.tie_left,pair.swap j,pair.swap j]
      exact h.weft_act o w j.swap u _ _ _ ht
    have right : r.Stoke j.right (r.cut d j.right) (r'-t) (y t r') (y t t) := by
      dsimp only [d,pattern]
      rw [r.tie_right]
      exact h.warp_act o w j v _ _ _ ht
    refine b.stoke_of_ge (sub_nonneg.mpr ht) (by linarith) ?_ (fun z hz => ?_)
    · unfold y; rw [two,pair.duet_metric,dist_self]; ring
    have one : grain n (Entries n) = 1 := T.entries_grain
    have p : 0 < grain n (Entries n) := by linarith
    have l1 := b.enlarge e d (F := Entries n) j.left left p hz.le
    have l2 := b.enlarge e d (F := Entries n) j.right right p hz.le
    rw [one] at l1 l2
    rw [two]
    linear_combination l1 + l2
  intro t r'
  change r.score (r.fire e d s) (y t t) - r.score (r.fire e d s) (y r' r') = _
  rw [← b.gran]
  rcases le_total t r' with l|l
  · exact (st _ _ l).gain _ hs
  · linear_combination -(st _ _ l).gain _ hs

end Ignited
end Sky
end OAI.NumberTheory.Langlands.BlochKato.SR
