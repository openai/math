module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Critical.Tiny
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FrameG
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist.Spectator
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PrimeSupply
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Post

/-!
# Width tuning, and guards

Uses of Chinese double vanishing (CR), guard incidence, and the
convenience operation of tuning a width without changing cohomology.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Critical

open _root_.CategoryTheory CategoryTheory P2 SharedCat BSD.Bound WX

variable {C : Context} {W : WX C}

/-- Single-axis cut. -/
abbrev peg (i : W.I) (p : Cut W.P) : Cut W.T :=
  LegTwist.pinCut i p

/-- Cut at a place. -/
abbrev nail (v : W.Plc) (t : Cut W.Depth) : Cut W.P :=
  RefinesPole.pinCutCtrl Pole v v.ctrl t


variable {i j : W.I}

lemma peg_val (p) : (peg i p).val = LegTwist.unary i p.val := rfl

lemma flat_peg (p) : Flat (peg i p).val := ⟨rfl,rfl⟩

lemma width_peg (p) : width (peg i p).val i = mass p.val := by simp [width]

lemma width_peg_out (h : j ≠ i) (p) : width (peg i p).val j = 0 := by simp [width,h]

lemma mass_nail (v : W.Plc) (t) : mass (nail v t).val = t.val :=
  RefinesPole.mass_pinCutCtrl ..

lemma pin_nail (v : W.Plc) (t : W.Depth) :
    W.pin i v t = peg i (nail v ⟨max t 0,le_sup_right⟩) := by
  have e : (v.single (max t 0)).uniform = (nail v ⟨max t 0,le_sup_right⟩).val := by
    apply Ctrl.ext; funext a
    rw [Ctrl.uniform_apply,Places.single_apply,Pole.uniform_single]
    rfl
  exact Subtype.ext (by rw [coe_pin,pole_apply,e,peg_val])


/-- Nails here miss p. -/
def Fresh (p : Cut W.P) (v : W.Plc) : Prop :=
  ∀ t, apart p.val (nail v t).val

lemma fresh_nail {v v' : W.Plc} (h : ∀ a, v a ≠ v' a) (t) : Fresh (nail v t) v' :=
  fun _ => RefinesPole.apart_pinCutCtrl Pole h v.ctrl v'.ctrl _ _


lemma fresh (p : Cut W.P) : ∃ v, Fresh p v := by
  obtain ⟨B,h⟩ := RefinesPole.fresh_outside p.val
  let n a := ⌈|B a|⌉₊
  have hn : ExpLin W.b.u (fun a => (n a : ℝ)) :=
    (B.expLin.abs.add (.const _ 1)).of_le' (fun a => by
      rw [abs_of_nonneg (by positivity)]
      exact (Nat.ceil_lt_add_one (abs_nonneg _)).le)
  let v : W.Plc :=
    ⟨fun a => .finite (⟨_,Nat.prime_nth_prime (n a)⟩ : Nat.Primes),hn.nth_prime⟩
  have hv (a) : B a ≤ ((v a).size : ℝ) :=
    (le_abs_self _).trans ((Nat.le_ceil _).trans
      (Nat.cast_le.mpr ((Nat.le_add_right ..).trans (Nat.add_two_le_nth_prime _))))
  refine ⟨v,fun t a => h a (t.val a • Pole.atBase (v a)) ?_⟩
  rintro (x | z) hx
  · have e : x.base = v a := by
      by_contra h
      simp [Pole.atBase_inl,h] at hx
    change B a ≤ (x.base.size : ℝ)
    rw [e]
    exact hv a
  · simp at hx


/-- Same relevant twist fields except one width. -/
structure Tune (i : W.I) (d e : W.T) : Prop where
  leg : e.leg = d.leg
  seam : e.twist.seam = d.twist.seam
  off : ∀ ⦃j⦄, j ≠ i → width e j = width d j


variable {d e z : W.T}

namespace Tune

lemma refl : Tune i d d := ⟨rfl,rfl,fun _ _ => rfl⟩

lemma symm (h : Tune i d e) : Tune i e d :=
  ⟨h.leg.symm,h.seam.symm,fun _ hj => (h.off hj).symm⟩

lemma trans (h : Tune i d e) (g : Tune i e z) : Tune i d z :=
  ⟨g.leg.trans h.leg,g.seam.trans h.seam,fun _ hj => (g.off hj).trans (h.off hj)⟩

lemma flat (h : Tune i d e) (hd : Flat d) : Flat e :=
  ⟨h.leg.trans hd.1,h.seam.trans hd.2⟩

lemma add_peg (p) : Tune i d (d + (peg i p).val) :=
  ⟨add_zero _,add_zero _,fun _ hj => by rw [width_add,width_peg_out hj,add_zero]⟩

lemma sub_peg (p) : Tune i d (d - (peg i p).val) :=
  ⟨by simp,by simp,fun _ hj => by rw [width_sub,width_peg_out hj,sub_zero]⟩

lemma add_right (h : Tune i d e) (z) : Tune i (d+z) (e+z) :=
  ⟨by simp [h.leg],by simp [h.seam],fun _ hj => by rw [width_add,width_add,h.off hj]⟩

end Tune


namespace Stage

variable (S : Stage W) (m : W.Mist) {ps : List (Cut W.T)}

/-- Can tune the width. -/
def Free (i : W.I) (ps : List (Cut W.T)) (d : W.T) : Prop :=
  ∀ x, ∃ e, Tune i d e ∧ width e i = x ∧
    QRel (pile (S.fog m) ps d) (pile (S.fog m) ps e)


lemma free_of_vanish (v : W.Plc)
    (h : ∀ t e, Tune i d e →
      Vanish (S.fog m) (peg i (nail v t) :: ps) e) :
    S.Free m i ps d := by
  intro x
  let y := x - width d i
  let a : Cut W.Depth := ⟨y⁺,posPart_nonneg _⟩
  let b : Cut W.Depth := ⟨y⁻,negPart_nonneg _⟩
  let td := Tune.add_peg (d:=d) (i:=i) (nail v a)
  refine ⟨_,td.trans (Tune.sub_peg (nail v b)),?_, (Vanish.rel (h a _ td) rfl).trans
    (Vanish.rel (h b _ td) (sub_add_cancel ..).symm).symm⟩
  rw [width_sub,width_add,width_peg,width_peg,mass_nail,mass_nail,add_sub_assoc,
    show a.val - b.val = y from posPart_sub_negPart _,add_sub_cancel _ _]

lemma sliced : Sliced LegTwist.plain FrameRule S.full :=
  (W.frameG _ S.h.valid_word).sliced

/-- CR also with other cuts. -/
lemma cr {p q : Cut W.P} (ha : apart p.val q.val) (hq : peg i q ∈ ps) :
    Vanish (S.fog m) (peg i p :: ps) d :=
  ((S.sliced.cr i (p:=p) (q:=q) ha).of_mem hq).post m.change d

lemma free_mark {p : Cut W.P} (hp : peg i p ∈ ps) : S.Free m i ps d := by
  obtain ⟨v,hv⟩ := fresh p
  exact S.free_of_vanish m v fun t _ _ => S.cr m (Apart.symm (hv t)) hp


/-- Seam cut facing the root. -/
abbrev blade (i : W.I) (s : Cut W.S) : Cut W.T :=
  LegTwist.edgeCut i S.r s

/-- Root mark. -/
abbrev band (p : Cut W.P) := peg S.r p

lemma width_blade (hi : i ≠ S.r) (s) :
    width (S.blade i s).val i = mass s.val := by simp [blade,width,hi]

lemma width_blade_off (hj : j ≠ i) (hr : j ≠ S.r) (s) :
    width (S.blade i s).val j = 0 := by simp [blade,width,hj,hr]


variable {s : Cut W.S} {p : Cut W.P}

/-- A capped seam and leaf-side pin have a root guard at the same place. -/
private lemma paid (hi : i ≠ S.r) (hs : s.val.Capped) (v : W.Plc) (t) :
    ∃ u,
      Clean S.full [S.blade i s, peg i (nail v t)] ∧
      IsGuard S.full [S.blade i s, peg i (nail v t)] (S.band (nail v u)) := by
  obtain ⟨u,b⟩ := RefinesPole.exists_costPin_ctrl Pole s hs v v.ctrl t
  have r := FrameRule.costPin hi (s:=s) (p:=nail v t) (q:=nail v u) b
  exact ⟨u,S.sliced.clean_guard r,(S.sliced.guarded r).guard⟩

lemma pin_guard (hi : i ≠ S.r) (hs : s.val.Capped) (v : W.Plc) (t) :
    ∃ p, IsGuard (S.fog m) [S.blade i s, peg i (nail v t)] (S.band p) := by
  obtain ⟨_,_,g⟩ := S.paid hi hs v t
  exact ⟨_,g.post _⟩


lemma incident (hi : i ≠ S.r) (hs : s.val.Capped)
    {v : W.Plc} (f : Fresh p v) (t) :
    Vanish (S.fog m) [S.blade i s, peg i (nail v t), S.band p] d := by
  obtain ⟨u,c,g⟩ := S.paid hi hs v t
  have hs := S.sliced.sound (Classical.choice PoleSite.atlas_exists)
  have z := hs.acyclic_of_guard c g (S.sliced.cr S.r (q:=p) (Apart.symm (f u)))
  apply Vanish.perm (z.post m.change d)
  exact List.perm_append_comm (l₁ := [_]) (l₂ := [_,_])


lemma clash {t : Cut W.S} (hi : i ≠ S.r) (hs : edge s.val) (ht : edge t.val)
    (ha : apart s.val t.val) :
    ∃ p, IsGuard (S.fog m) [S.blade i s,S.blade i t] (S.band p) := by
  obtain ⟨q,b⟩ := RefinesPole.exists_costEdges_ctrl Pole hs ht ha
  have r := FrameRule.costEdges hi (p:=q) hs ht ha b
  exact ⟨q,(S.sliced.guarded r).guard.post m.change⟩


abbrev stripCut (i : W.I) : Cut W.S :=
  ⟨S.h.seam i, S.h.seam_nonneg i⟩

lemma blade_cut (i) : S.blade i (S.stripCut i) = S.cut i := rfl


lemma short_cut (i) : edge (S.stripCut i).val :=
  (S.h.geo.edge (fun a => W.k a i)).short

lemma capped_cut (i) : (S.stripCut i).val.Capped :=
  Ctrl.Capped.of_edge (S.short_cut i)


/-- Only seams touching the root; no leg twists. -/
structure Star (d : W.T) : Prop where
  leg : d.leg = 0
  off : ∀ ⦃i j⦄, i ≠ S.r → j ≠ S.r → d.twist.seam i j = 0

lemma star_flat (h : Flat d) : S.Star d :=
  ⟨h.1,fun _ _ _ _ => by rw [h.2]; rfl⟩

lemma star_blade (i s) : S.Star (S.blade i s).val := by
  refine ⟨rfl, fun a b ha hb => ?_⟩
  simp [blade,SeamTuple.pair_apply,ha,hb]

lemma star_cut (i) : S.Star (S.cut i).val :=
  S.star_blade i (S.stripCut i)

namespace Star

variable {S}

lemma add (h : S.Star d) (g : S.Star e) : S.Star (d+e) :=
  ⟨by simp [h.leg,g.leg],fun _ _ hi hj => by simp [h.off hi hj,g.off hi hj]⟩

lemma sub (h : S.Star d) (g : S.Star e) : S.Star (d-e) :=
  ⟨by simp [h.leg,g.leg],fun _ _ hi hj => by simp [h.off hi hj,g.off hi hj]⟩


lemma margin (h : S.Star d) (hi : i ≠ S.r)
    (l : W.I → W.L) (hl : l i = d.leg i) :
    W.margins S.h.valid_word l i = 0 := by
  apply Ctrl.ext; funext a
  simp only [margins,Leg.sliceMargin_apply,hl,h.leg,Pi.zero_apply,
    ClosedLeg.zero_apply, Leg.margin_zero,Pose.margin_ne hi,add_zero, Ctrl.zero_apply]


/-- The two-critical rule: if two off-root axes have width zero,
lower inertia from those axes and upper inertia from all off-root axes
give acyclicity. No clearance of seams is needed. -/
lemma two (h : S.Star d)
    (hi : i ≠ S.r) (hj : j ≠ S.r) (n : i ≠ j)
    (wi : width d i = 0) (wj : width d j = 0)
    (pos : ∀ k, k ≠ S.r → 0 ≤ width d k) :
    Vanish S.full [] d := by
  have flex := W.flex_ord (.clear _) S.h.valid_word
  have hiu := flex.upper_away (U:={S.r}ᶜ) .nil d
    (fun _ _ _ => .nil)
    (fun _ hk _ _ ha => h.off hk ha)
    (fun _ hk _ l hl => (h.margin hk l hl).le.trans (pos _ hk))
  have both (k) (hk : k ∈ ({i,j} : Set W.I)) : k ≠ S.r ∧ width d k = 0 := by
    rcases hk with rfl|rfl
    · exact ⟨hi,wi⟩
    · exact ⟨hj,wj⟩

  have lo := flex.lower_away (U:={i,j}) .nil d
    (fun _ _ _ => .nil)
    (fun _ hk _ _ ha => h.off (both _ hk).1 (both _ ha).1)
    (fun k hk _ l hl => (h.margin (both _ hk).1 l hl).le.trans
      (show 0 ≤ -width d k by rw [(both k hk).2,neg_zero]))
  exact Vanish.bounds _ lo hiu (by
    rw [← Set.ncard_add_ncard_compl {S.r}]
    simp [n])

end Star
end Stage
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Critical
