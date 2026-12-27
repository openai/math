module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invoice.Endpoint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invoice.Credit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FrameG
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardBasic

/-!
Paying for the move: gain at leaf, cost to hub.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open _root_.CategoryTheory CategoryTheory P2 SharedCat LegTwist _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Invoice

variable {C : Context} {W : WX C}

open RefinesPole

variable {w : W.α → Wrd W.I} {ps : List (Cut W.T)}
variable {r i : W.I}
variable {u : W.α → Spoke}

/-- With one cut on a spoke, pay for a move to the leaf
by querying at two different places. -/
lemma pay_leaf (hw : W.Valid w) (g : Glass C.R) (n : i ≠ r)
    {s : Cut W.S} (h : edgeCut i r s ∈ ps)
    (hu : Spoke.Ctrl W.b.u u) (l : ∀ a, s.val a ≤ (u a).seam)
    (t : Ctrl W.b.u ℝ) (ht : 0 ≤ t) :
    ∃ f, Move rectangle (RΓ (W.XG g w)) ps (unitVec i t - unitVec r f) ∧
      ∀ a, f a ≤ 2 * (u a).price .three (t a) := by
  let price (v : Place ℚ) : Cut (Ctrl W.b.u ℝ) :=
    ⟨⟨_,hu.price (v := fun _ => v) (.const ..) t.expLin⟩,fun a => (u a).price_nonneg v (ht a)⟩
  let pin (v : Place ℚ) := pinCutCtrl Pole (u := W.b.u) (fun _ => v) (.const ..)
  have cost (v) : FrameRule (seamCut i r s)
      (unaryCut i (pin v ⟨t,ht⟩)) (unaryCut r (pin v (price v))) := by
    exact .costPin n (fun a => costPin_of_guards _ _ _ _ _
      (((u a).guards_price v (ht a)).weaken (by simp; exact l a) le_rfl))
  refine ⟨_,((W.frameG g hw).sliced.edge (cost .two) (cost .three)
    (apart_pinCutCtrl _ (fun _ => Place.two_ne_three) _ _ _ _)
    (by simp [pin]) (by simp [pin])).mem h, fun a => ?_⟩
  simp only [pin,mass_pinCutCtrl,Ctrl.add_apply,two_mul]
  exact add_le_add ((u a).price_mono (by simp) le_rfl) le_rfl

variable {dir : Dir} {d : W.T} {e : W.S} {p : W.P} {l : W.L} {c z : Ctrl W.b.u ℝ}
variable {U : Set W.I}

lemma wt_le_of_nonneg (dir : Dir) {x : ℝ} (h : 0 ≤ x) : dir.wt x ≤ x := by
  cases dir
  · exact le_rfl
  · simpa using (neg_nonpos.mpr h).trans h

private lemma pull_ok (dir : Dir) (u : Spoke) (z b : ℝ) {x : ℝ} (h : 0 ≤ x) (l : x ≤ u.mass) :
    dir.wt x + z ≤ dir.wt b + u.pull z b := by
  apply (add_le_add ((wt_le_of_nonneg dir h).trans l) le_rfl).trans
  have : -(dir.wt b) ≤ |b| := by cases dir <;> simp [le_abs_self, neg_le_abs]
  unfold Spoke.pull
  linarith only [this,le_abs_self z]

lemma fee_le_half_core (u : Spoke) (z b : ℝ) :
    mass (rev u.seam) + (-u.seam).credit z ≤ u.core z b / 2 := by
  rw [Spoke.core, Seam.mass_rev, mul_div_cancel_left₀ _ (by norm_num)]
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (u.price_nonneg _ (u.pull_nonneg ..)))

lemma mass_le_half_core (u : Spoke) (z b : ℝ) :
    mass (rev u.seam) ≤ u.core z b / 2 :=
  (le_add_of_nonneg_right (Seam.credit_nonneg ..)).trans (fee_le_half_core u z b)

/-- Leaf voucher for an interval cut, the lower endpoint being e.
Pay half core at the upper endpoint; if e is also nonzero, pay its
root mass and credit in addition. The leaf word margin is zero. -/
lemma voucher_active (hw : W.Valid w) (g : Glass C.R) (n : i ≠ r)
    (hz : Invoice.Scale z)
    (pos : Position d r i p l e) (hm : ∀ k, k i = l → W.margins hw k i = 0)
    {s : Cut W.S} (focus : Focus ps i (edgeCut i r s)) (he : 0 ≤ e)
    (hu : Spoke.Ctrl W.b.u u) (endpt : ∀ a, e a + s.val a = (u a).seam)
    (core : ∀ a, (u a).core (z a) (mass p a) / 2 ≤ c a)
    (extra : ∀ a, e a ≠ 0 → (u a).core (z a) (mass p a) / 2 +
      (mass (rev (e a)) + (-e a).credit (z a)) ≤ c a) :
    Voucher (RΓ (W.XG g w)) dir (W.margins hw) ps d U r i c := by
  let t : Ctrl W.b.u ℝ := ⟨_,hu.pull z.expLin (mass p).expLin⟩
  obtain ⟨f,m,hf⟩ := pay_leaf hw g n focus.mem hu
    (fun a => (le_add_of_nonneg_left (he a)).trans_eq (endpt a)) t
    (fun a => (u a).pull_nonneg ..)
  let cost a := (u a).core (z a) (mass p a) / 2
  have root (a) : mass (rev (u a).seam) + (-(u a).seam).credit (z a) ≤ cost a - f a := by
    rw [le_sub_iff_add_le]
    unfold cost
    rw [Spoke.core, Seam.mass_rev, mul_div_cancel_left₀ _ (by norm_num)]
    exact add_le_add le_rfl (hf a)
  have hf' (a) : f a ≤ cost a :=
    sub_nonneg.mp ((add_nonneg (map_nonneg _ (map_nonneg _ (u a).seam_nonneg))
      (Seam.credit_nonneg ..)).trans (root a))
  have bill (x : W.S) (h : 0 ≤ x) (k : ∀ a, x a ≤ (u a).seam)
      (paid : ∀ a, x a ≠ 0 →
        mass (rev (x a)) + (-x a).credit (z a) ≤ c a - f a) :
      Stamp dir (i ∈ U) x (dir.wt (mass p) - 0 + t) (c-f) := by
    have l (a) : dir.wt (mass (x a)) + z a ≤ (dir.wt (mass p) - 0 + t) a := by
      rw [sub_zero,Ctrl.add_apply,wt_apply]
      exact pull_ok _ _ _ _ (map_nonneg _ (h a)) (OrderHomClass.monotone mass (k a))
    refine .credit hz ?_ (fun _ a _ => l a) ?_
    · intro a y
      refine ⟨fun _ => le_trans ?_ (l a), sub_nonneg.mpr ((hf' a).trans (core a))⟩
      simpa [y] using (hz.pos a).le
    · exact fun a y => (add_le_add
        (wt_le_of_nonneg _ (map_nonneg _ (map_nonneg _ (h a)))) le_rfl).trans (paid a y)
  have between : Between ps d r i p l e (e + s.val) :=
    pos.between n focus (by rw [add_sub_cancel_left]; rfl)
  refine ⟨_,_,m,between.leaf hm
    (bill _ he (fun a => (le_add_of_nonneg_right (s.prop a)).trans_eq (endpt a)) ?_)
    (bill _ (add_nonneg he s.prop) (fun a => (endpt a).le) ?_)⟩
  · exact fun a y => le_sub_iff_add_le'.mpr
      ((add_le_add (hf' a) le_rfl).trans (extra a y))
  · intro a _
    rw [Ctrl.add_apply,endpt]
    exact (root a).trans (sub_le_sub_right (core a) _)

/-- For an added leaf (not counted in the lower test), strict
gap over the spoke mass suffices. -/
lemma voucher_added (hw : W.Valid w) (g : Glass C.R) (hz : Invoice.Scale z)
    (pos : Position d r i p l e) (hm : ∀ k, k i = l → W.margins hw k i = 0)
    (away : Away ps i) (he : 0 ≤ e) (test : i ∈ U → dir = .high)
    (leaf : mass e + z ≤ mass p)
    (hub : ∀ a, mass (rev (e a)) + (-e a).credit (z a) ≤ c a) :
    Voucher (RΓ (W.XG g w)) dir (W.margins hw) ps d U r i c := by
  refine .pure ((pos.corners away).mono (fun _ q => q.leaf hm ?_))
  simp only [sub_zero, add_zero]
  obtain ⟨x,y,b,k,j⟩ := (-e).credit_allowance z hz.pos hz.inv
  have rr : dir.wt (mass (rev e)) + y ≤ c := by
    intro a
    rw [Ctrl.add_apply,wt_apply,Ctrl.mass_apply,Ctrl.rev_apply]
    exact (add_le_add (wt_le_of_nonneg _ (map_nonneg _ (map_nonneg _ (he a)))) (j a)).trans (hub a)
  refine ⟨(le_add_of_nonneg_right b.nonneg_right).trans rr,fun t => ⟨_,_,b,?_,rr⟩⟩
  rw [test t]
  exact (add_le_add le_rfl k).trans leaf

lemma voucher_spectator (hw : W.Valid w) (g : Glass C.R)
    (pos : Position d r i p l 0) (hm : ∀ k, k i = l → W.margins hw k i = 0)
    (away : Away ps i) (test : i ∈ U → dir = .high) (leaf : 0 ≤ mass p) (hub : 0 ≤ c) :
    Voucher (RΓ (W.XG g w)) dir (W.margins hw) ps d U r i c :=
  .pure ((pos.corners away).mono (fun _ q => q.leaf hm
    (.zero (fun t => by simpa [test t]) (by simpa))))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
