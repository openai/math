module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Draft.Pickup
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Full
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Charge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Paths

/-!
# Ready for scenes

At a uniform twist present the arch scene for each index.
Ordinary raw price lets us display an arrow. Check eligibility,
and one recovery at unit multiplier, using ordinary continuation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall
open P2 P4 BSD.Bound Log _root_.CategoryTheory CategoryTheory SharedCat
open Trial Real

variable {α : Type} {b : Budget α}

namespace Draft

variable {C : Context} {P : Primary} {B : α → AxBlock ℝ Unit} {c : α → ℝ}
  {u : Draft C P b B () c} {l : Lens b} {s t : Cut (Ctrl b.loose.u ℝ)}

variable (u l)

theorem pane_concrete (s) : (u.pane l.left (l.right s)).IsConcrete :=
  Germ.glass_concrete ..

theorem negative_concrete (s) : (u.negative l s).IsConcrete :=
  (u.pane l.left (l.right s)).license_pull (u.pane_concrete l s) id b.linLe_loose.le

variable {u l}

/-- Embedding a raw recording. -/
theorem projectable {raw : u.shots l s ⟶ u.shots l t}
    (supp : ∀ i, (raw i).over (C.R.live (B i).s)) (o : Ordinary b.loose.u raw) :
    ∃ f, u.Shows l f raw := by
  refine ⟨_,⟨raw,supp,(VP.good_iff_concrete (u.negative_concrete l s)
    (u.negative_concrete l t) _).mpr ?_⟩,rfl,rfl⟩
  exact C.R.W.ordinary_plotA (u.negative_concrete l s).good (u.negative_concrete l t).good.row
    (o.mono b.loose_light.u_poly)

namespace Ready

variable (r : u.Ready l.d s)

include r in lemma spare (i : α) : ∃ y ∈ (B i).s, (B i).k () ≠ y := by
  obtain ⟨k,hk⟩ := (r.room i).spare
  exact ⟨_,(hk 0).2 (C.model.mem_pool _),fun h => (hk 0).1 ⟨(),h⟩⟩

/-- Scene for one sheet. -/
abbrev scene (i : α) : (C.R.kit P).Scene where
  x := (B i).k ()
  y := (r.spare i).choose
  pair := (r.spare i).choose_spec.2
  b := l.sets i
  a := exp (c i)
  p := l.left i
  z := l.right s i
  pos := exp_pos _

lemma scene_supp {i : α} {X Y} {f : X ⟶ Y}
    (h : (C.R.kit P).Supp (r.scene i).x (r.scene i).y f) :
    f.over (C.R.live (B i).s) := by
  have le : ({ (r.scene i).x, (r.scene i).y } : Set ℝ) ⊆ (B i).s :=
    Set.insert_subset (B i |>.mem ()) (Set.singleton_subset_iff.mpr (r.spare i).choose_spec.1)
  exact fun a b => C.R.live.mono le (h a b)

lemma width (i : α) : (r.scene i).width = l.d.width () i := (l.width i).symm

lemma control : (C.R.kit P).Control b.loose.u r.scene := by
  have h : ExpLin b.loose.u (fun i => (exp (c i))⁻¹) := by
    simpa only [exp_neg] using u.hc.neg.exp
  exact ⟨u.hc.exp, h, l.size, l.left.controlled, (l.right s).controlled⟩

lemma wide (i : α) : (r.scene i).p ≤ (C.R.kit P).mass (r.scene i).b := by
  apply sub_nonneg.mp
  rw [← Kit.Scene.width, r.width]
  exact r.nonneg i

lemma long {β : ℝ} (le : β ≤ limit C P) (i : α) :
    (r.scene i).critical β ≤ (r.scene i).z := by
  have e := r.length i
  rw [Ctrl.add_apply, ← r.width] at e
  have w : β*(r.scene i).a ≤ u.charge i := by
    simpa [charge] using mul_le_mul_of_nonneg_right
      (le.trans (limit_le_gauge ..)) (r.scene i).pos.le
  rw [Kit.Scene.critical]
  change _ ≤ (r.scene i).p + s.val i
  unfold Kit.Scene.width at e
  linarith

lemma eligible {β : ℝ} (le : β ≤ limit C P) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ i v, D * pace (b.loose.u i) ≤ v → (r.scene i).Eligible β v := by
  have mass : ExpLin b.loose.u (fun i => (C.R.kit P).mass (r.scene i).b) := by
    have w : ExpLin b.loose.u (fun i => l.d.width () i) := (l.d.width ()).controlled
    exact (w.add r.control.left).congr fun i => by
      rw [← r.width, Kit.Scene.width, sub_add_cancel]
  have buffer : ExpLin b.loose.u (fun i => (r.scene i).buffer β) :=
    mass.sub ((ExpLin.const ..).mul r.control.cutoff)
  obtain ⟨t,⟨A,hA,bt⟩,ht⟩ := r.control.fits
  obtain ⟨D,hD,h⟩ := buffer.bound
  refine ⟨A+D+1, by linarith, fun i v hv =>
    ⟨r.wide i,r.long le i,(ht i).2.mono ?_,(h i).trans (exp_le_exp.mpr ?_)⟩⟩
  · exact (((le_abs_self _).trans (bt i)).trans (mul_le_mul_of_nonneg_right
      (by linarith : A ≤ A+D+1) (pace_pos _).le)).trans hv
  · exact le_trans (mul_le_mul_of_nonneg_right (by linarith) (pace_pos _).le) hv

end Ready

lemma enough (C : Context) (P : Primary) : Enough C P (limit C P) := by
  rw [limit_eq]
  exact (enough_exists C P).choose_spec

namespace Ready

/-- Ordinary recovery when width pays at least the charge. -/
theorem ordinary {d : OTb b.loose Unit} (r : u.Ready d s)
    (p : Poly b.loose.u (u.ratio d)) (h : u.charge ≤ d.width ()) :
    ∃ g : u.Recovery d s, g.n = 1 := by
  obtain ⟨l,rfl⟩ := Lens.obtain_lens r.uniform
  obtain ⟨β,-,le,reach⟩ := (enough C P u.low).1
  have w (i) : (r.scene i).Window β (u.ratio l.d i) := by
    refine ⟨?_,?_,r.long le i⟩
    · rw [r.width]
      refine le_trans ?_ (h i)
      simpa [charge] using mul_le_mul_of_nonneg_right (le.trans (limit_le_gauge ..))
        (r.scene i).pos.le
    · rw [r.width]
      exact (div_mul_cancel₀ _ (r.scene i).pos.ne').ge
  obtain ⟨raw,hraw,o⟩ := reach.family r.control p w
  have t : Track (u := u) (l := l) (s := s) 1 raw :=
    reel_track (fun _ => 1) (fun _ => rfl) β (fun i => (hraw i).1)
  obtain ⟨g,hg,-⟩ := r.pickup p t <|
    projectable (fun i => r.scene_supp (hraw i).2) o
  exact ⟨g,hg⟩

theorem plain_rent {d : OTb b.loose Unit} (r : u.Ready d s)
    (hw : d.width () = u.rent) :
    ∃ g : u.Recovery d s, g.n = 1 := by
  refine r.ordinary ?_ (hw.symm ▸ u.charge_le_rent)
  exact (Poly.const _ (fee C P)).congr fun i => by simp [ratio,hw,rent]

end Ready

lemma Shows.paid {f} {raw : u.shots l s ⟶ u.shots l t} (showing : u.Shows l f raw)
    (p : SubQ b.loose.u raw) :
    (u.sheet l.d s).Paid (u.sheet l.d t) f := by
  obtain ⟨g,rfl,rfl⟩ := showing
  have h : Highlight b g.raw := Highlight.of_subQ (by rw [← b.loose_u]; exact p)
  apply (u.window_paid (l.aligned s)).1.comp
  refine Ward.Paid.comp ((premium_paid_vp _ _ _ true g).mpr ?_) (u.window_paid (l.aligned t)).2
  exact (paid_feed C.R true (fun _ _ h => vein_patch C.R h)
    (u.pane_concrete l s) (u.pane_concrete l t) g).mpr h

end Draft
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall
