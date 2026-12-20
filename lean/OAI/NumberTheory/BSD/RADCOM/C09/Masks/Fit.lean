module

public import OAI.NumberTheory.BSD.RADCOM.C09.Masks.Exact
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.IntMul
import OAI.NumberTheory.BSD.RADCOM.Pressure.Cap

/-! # Installing masks in the Weaver -/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C09.Masks
open Sheet Ob Arr Cut OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} [W.Core] {G : QGroup} {L : Weaver W G} {I J : Type}
variable {T : Kernel W G} {d : ℝ → ℝ → W.G.Cut}

namespace Ideal

private lemma value_nonpos [Fintype J] (p : Portions J)
    {B : W.C.Ob} (hb : W.Neutral B) (Y : W.G.Cut) (C : J → W.G.Cut)
    {t : ℝ} (ht : t ≤ 0) :
    p.value 1 B Y C t = 0 := by
  rw [p.value_one]
  have g := hb.bundle.good.restrict_le Y
  refine le_antisymm (g.feasible.P_le_iff.mpr ?_) (g.P_nonneg ..)
  intro x hx
  have hp : (p.fee C).Nonneg := fun _ => le_max_right ..
  exact sub_nonpos.mpr ((add_nonpos (hb.le hx.1)
    (mul_nonpos_of_nonpos_of_nonneg ht (Cut.len_nonneg x))).trans (hp.loss_nonneg _))

lemma press [Finite I] [Fintype J] (h : Ideal L T d) {w} (hw : T.width = max w 0)
    (p : Portions J) (v : Venue L I) (hx : W.Neutral v.X)
    {M} {C : J → W.G.Cut} (hm : W.Clear v.obj M)
    (hc : ∀ j, W.Clear v.obj (C j)) :
    p.trial v T d M C =
      ((W.D v.obj).restrict (· ≤ M ⊓ v.c.kernels v.p * host v.X)).P (p.fee C) w := by
  rw [h.trial p v hx hm hc, Portions.target, hw, Z.R_one, Venue.domain]
  simp_rw [Profile.rt_one]
  rw [← p.value_one]
  rcases le_total 0 w with e|e
  · rw [max_eq_left e]
  · rw [max_eq_right e, value_nonpos p hm.neutral _ _ le_rfl, value_nonpos p hm.neutral _ _ e]

private def emptyVenue (L : Weaver W G) : Venue L Empty :=
  ⟨⟨⟨Empty.elim, fun {x} => x.elim⟩, Empty.elim⟩, Empty.elim, (fun i => i.elim), 1⟩

private def portion (l r : ℝ) : Portions Unit :=
  ⟨fun _ => l, fun _ => r, fun _ _ e => (e rfl).elim⟩

private lemma unit_pressure (l r w : ℝ) :
    ((W.D 1).restrict (· ≤ host 1)).P ((portion l r).fee (fun _ => ⊥)) w =
      max (w - max (r-l) 0) 0 := by
  let D := (W.D 1).restrict (· ≤ host 1)
  let p := (portion l r).fee (fun _ => (⊥ : W.G.Cut))
  have obj (x) : D.pObj p w x = W.deg 1 x + (w - max (r-l) 0) * len x := by
    rw [Deg.pObj, sub_mul, ← add_sub_assoc]
    have loss : p.loss x = max (r-l) 0 * len x := by
      simp [p, portion, Weaver.fees, Pens.loss]
    rw [loss]
    rfl
  have ln : len (host (1 : W.C.Ob)) = 1 := W.r_one
  have n := W.neutral_one
  have g : D.Good := n.bundle.good.restrict_le _
  refine le_antisymm (g.feasible.P_le_iff.mpr ?_) (max_le ?_ (g.P_nonneg ..))
  · intro x hx
    rw [obj]
    refine (add_le_of_nonpos_left (n.le hx.1)).trans ?_
    exact (mul_le_mul (le_max_left ..) ((len_mono hx.2).trans_eq ln)
      (Cut.len_nonneg x) (le_max_right ..)).trans_eq (mul_one _)
  · have f := n.clear_full
    have hh := g.feasible.pObj_le_P p w ⟨f.reg, le_rfl⟩
    rwa [obj, f.eq, zero_add, ln, mul_one] at hh

lemma length (h : Ideal L T d) {w} (hw : T.width = max w 0) (l r) :
    len (d l r) = max (w - max (r-l) 0) 0 := by
  let v := emptyVenue L
  have o : v.c.obj = 1 := v.c.obj_empty
  have x : v.X = 1 := rfl
  have o' : v.obj = 1 := by rw [Venue.obj, o, x, mul_one]
  have one : host (1 : W.C.Ob) = 1 := by unfold host; rw [W.η.ob_one, full_one]
  have n : W.Neutral v.obj := o'.symm ▸ W.neutral_one
  have ker : v.c.kernels v.p = 1 := Weaver.batch_empty _
  have inc : v.c.incident T v.p = host T.obj := by
    rw [v.c.incident_meets, meets_empty, v.c.full_empty, mul_one]
  have t := h.press hw (portion l r) v W.neutral_one
    n.clear_full (C := fun _ => ⊥) (fun _ => n.clear_bot)
  unfold Portions.trial Venue.play Weaver.trialCut at t
  rw [inc, ker, x, o, o', mul_one] at t
  simp only [host, W.η.ob_one, full_one, mul_one, inf_idem, Portions.select,
    portion, meets_const, Coh.cyl, cross_bot_right] at t
  have u := unit_pressure (W := W) l r w
  rw [one] at u
  rw [inf_eq_right.mpr (h.clear l r).reg.le] at t
  exact t.trans u

variable [L.Ready] [C08.AlgebraTheory]

lemma transfer (h : Ideal L T d) {S} (e : TapeIso T S)
    (hT : T.Basic) (hS : S.Basic) (hw : T.width = S.width) :
    Ideal L S (fun l r => e.f.map (d l r)) where
  clear l r := (h.clear l r).map e.integral hS.neutral
  anti hi := e.f.map_mono (h.anti hi)
  trial p v hx _ _ hm hc := by
    rw [← hw, ← h.trial p v hx hm hc]
    exact (v.len_play hT hS e (K := p.select d)
      (fun _ => (h.clear ..).reg.le) hm.reg.le (fun j => (hc j).reg.le)).symm

public lemma install (base : ∀ w, (L.base w).Basic) (m : ℝ → ℝ → ℝ → W.G.Cut)
    (h : ∀ w, Ideal L (L.base w) (m w)) :
    Weaver.Masked { L with maskBase := m } := by
  let L' := { L with maskBase := m }
  have g (c w) : Ideal L (L.tape c w) (L'.mask c w) := by
    have iso := W.isom_enter (base w).neutral.bundle c
    let e : TapeIso (L.base w) (L.tape c w) :=
      ⟨_, iso.toIntegral, iso.iso, fun _ => rfl⟩
    exact (h w).transfer e (base w) (L.basic ..) rfl
  exact
    { clear_mask := fun c w => (g c w).clear
      mask_anti := fun c w => (g c w).anti
      len_mask := fun c w => (g c w).length rfl
      pressure d w _ _ _ _ c P hp X hx _ hm l r hd _ hc :=
        (g d w).press rfl ⟨l, r, hd⟩ ⟨⟨c.color, c.width⟩, P, hp, X⟩ hx hm hc }

end Ideal
end OAI.NumberTheory.BSD.RADCOM.C09.Masks
