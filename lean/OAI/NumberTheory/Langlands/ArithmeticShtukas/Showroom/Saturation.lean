module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Reel
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.FilmNear

/-! # Saturation by moving copies -/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom

open scoped Ac
open Filter Topology Low Display

variable [Wires.ExtensionKit.{0,0}]
  [Serre.Available.{0}] [Brew] [Blend]
  {I J M : Type} {B : Cloud} [B.Central] {D : DiskChart}
  {V : UFrame M} {S : Slots B D V} {a : Band D}
  {U : UFrame I} {W : UFrame J} {P : Pod B D} {L : Slide S a} {R : Stage B}

variable {d : ℝ} {X : (U.Spool fun _ => B)}

private def passLicense (a : Band D) (R : Stage B) (hd : 0 < d)
    (m : Slide.License B D) : ReelLicense D R d :=
  fun X f ε => ∃ g δ, m X d g δ ∧ |δ| ≤ ε ∧
    ∀ z : a.End, dist (g z) (R.door.cut hd (f z)) ≤ ε

private def lights (hd : 0 < d) (f : Reel D R d X) : Slide.Film D X d :=
  fun i z => R.door.cut hd (f (i,z))

variable [U.CI] (T : Theater L R) (h : L.Valid P) {m : Slide.License B D}

private lemma lights_of_approved (sat : L.Saturated m) {hd : 0 < d}
    {f : Reel D R d X} (hf : Approved (passLicense a R hd m) f) :
    ∃ p, L.Represents p (lights hd f) := by
  obtain ⟨ε,hε,h⟩ := hf
  unfold passLicense at h
  obtain ⟨g,hg⟩ := U.eventually_exists.mp h
  obtain ⟨δ,hδ⟩ := U.eventually_exists.mp hg
  have lim : Tendsto δ U.f (𝓝 0) := squeeze_zero_norm' (hδ.mono fun i hi => hi.2.1) hε
  obtain ⟨p,hp⟩ := sat.of_film g ⟨δ,lim,hδ.mono fun i hi => hi.1⟩
  exact ⟨p,represents_near U hp hε (hδ.mono fun i hi => hi.2.2)⟩

include h in
private lemma approved_of_pair (sat : L.Saturated m) {hd : 0 < d}
    {u : (T.scene U).act.Cut d X} {p}
    (pair : (T.scene U).act.door.Pair hd u p) :
    ∃ f, Approved (passLicense a R hd m) f ∧ (T.scene U).double.stitch f = u := by
  obtain ⟨g,hg,δ,hδ,hl⟩ := sat.of_cut p
  obtain ⟨s,t,hst⟩ := B.S.split
  let x (i) (z : a.End) := dist (B.R.moveSb s (g i z)) (B.R.moveSb t (g i z))
  have lim (z : a.Ends I) : Tendsto (fun i => x i (z i)) U.f (𝓝 0) := by
    let q := U.bsub (fun _ => B) d X (fun i => g i (z i))
    have free : (U.brew fun _ => B).R.SupportsSb ⊥ q := by
      have e : ((L.rig U).ep z).sp p = q := hg.ep z
      exact e ▸ (((T.scene U).ep (h.holds U) z).pair pair).free
    have eq := @free (U.bmove _ fun _ => s) (U.bmove _ fun _ => t) (by
      intro _ hr
      rw [le_bot_iff.mp hr, Store.act_bot, Store.act_bot])
    unfold q at eq
    rw [← U.bsub_move,← U.bsub_move] at eq
    rw [← dist_eq_zero.mpr eq]
    exact dist_bsub ..
  obtain ⟨ε,hε,hx⟩ := uniform_small U x lim
  choose f hf using fun j : I × D.Pt => T.bright.replica hd (g j.1 j.2) hst
  have near : ∀ᶠ i in U.f, ∀ z : a.End, dist (g i z) (lights hd f i z) ≤ ε i :=
    hx.mono fun i hi z => (hf (i,z)).trans (hi z)
  have hp := represents_near U hg hε near
  refine ⟨f,⟨fun i => max |δ i| (ε i), ?_, ?_⟩,
    ((((T.scene U).double_pair hd f p).mpr hp.ambient).eq pair).mp rfl⟩
  · simpa using hδ.abs.max hε
  · exact (hl.and near).mono fun i ⟨hi,hn⟩ =>
      ⟨g i, δ i, hi, le_max_left .., fun z => (hn z).trans (le_max_right ..)⟩

public theorem Theater.saturation (hd : 0 < d) :
    ∃ m, T.Saturated h hd m := by
  obtain ⟨m,sat⟩ := h.saturation
  refine ⟨passLicense a R hd m, ?_, ?_, ?_⟩
  · intro I U _ X u hu
    exact approved_of_pair T h sat hu.pair
  · intro I U _ X f hf
    obtain ⟨p,hp⟩ := lights_of_approved sat hf
    exact (((T.scene U).double_pair hd f p).mpr hp.ambient).on
  · intro I U _ X f hf z
    obtain ⟨p,hp⟩ := lights_of_approved sat hf
    have hs := ((T.scene U).double_pair hd f p).mpr hp.ambient
    exact ((((T.scene U).ep (h.holds U) z).pair hs).eq ((T.scene U).single_pair hd _)).mp
      (hp.ep z)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom
