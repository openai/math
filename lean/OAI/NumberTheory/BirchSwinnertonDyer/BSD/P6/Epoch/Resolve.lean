module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Burst
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prune
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PrefixSum
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.SplitSquare
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Absolute
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Intake
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.ExactTransport
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Cable.Signal.Exact

/-!
# Splitting via cable

Shrinking and subdivision satisfy absolute exactness properties at
fixed root in the fast category. Resolution using ribbon kernel triangles.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch

open _root_.CategoryTheory CategoryTheory SharedCat P3.Stars P4 Wide Ribbon Basecamp Cable _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Filter

noncomputable section

variable {s J : Finset ℝ} {I : Type} {e : Epoch} {b : Bgt I}

abbrev z (s : Finset ℝ) : I → Set ℝ := fun _ => s

abbrev height (b : Bgt I) (d : I → Dilation) (c : ℝ) (i : I) : ℝ :=
  c * b.rate i * (d i).s

abbrev frame (d : I → Dilation) (X : Caster e.toContext I) (i : I) :
    Oval (Place ℚ) e.R.A :=
  (Oval.mk (X.wide i) (X.frame i)).rescale (d i)

lemma rate_bill (e : Epoch) (s : Finset ℝ) (b : Bgt I) (c : ℝ) :
    (e.base s b).Bill (fun i => c * b.rate i) :=
  ((PBase.Bill.rate _).mul (.const ..)).congr fun _ => mul_comm ..

section

variable {d : I → Dilation} (hd : Dilation.Soft b.u d)
    {X Y Z : Caster e.toContext I} {c : ℝ}

include hd

lemma rd (hx : Range b.u (z s) (-height b d c) (height b d c) X) :
    e.signal.Ready (e.base s b) (frame d X) where
  toGood := (signal_good hx.tame hx.over).rescale hd
  bill := by
    have B := rate_bill e s b c
    refine ((PBase.Bill.const _ 3).add (B.add B)).of_le fun i => ?_
    rw [abs_of_nonneg (by positivity)]
    refine (Oval.head_bounds _).2.le.trans (add_le_add le_rfl (add_le_add ?_ ?_))
    · rw [frame]
      dsimp only [Oval.rescale]
      rw [rescale_ceil,Dilation.down_eq, abs_div, abs_of_pos (Dilation.pos _)]
      exact (div_le_iff₀ (Dilation.pos _)).mpr
        (abs_le.mpr ⟨(hx.lower i).trans (hx.order i),hx.upper i⟩)
    · rw [frame]
      dsimp only [Oval.rescale]
      rw [rescale_floor,Dilation.down_eq, abs_div, abs_of_pos (Dilation.pos _)]
      exact (div_le_iff₀ (Dilation.pos _)).mpr
        (abs_le.mpr ⟨hx.lower i, (hx.order i).trans (hx.upper i)⟩)

section
variable {U V W : I → Wide (Place ℚ) (Log.Raw e.R.A)}
    {f : ∀ i, U i ⟶ V i}

lemma rdm (hf : Travels e.toContext b.u (z s) f) :
    e.signal.ReadyMap (e.base s b) 0 (fun i => (f i).rescale (d i) (d i)) :=
  ((signal_goodMap hf.tame hf.over).rescale hd hd).ready
    (fun i => ((f i).rescale_fits_one _).mpr (hf.fits i))

lemma rack {g : ∀ i, V i ⟶ W i} (p : Bond e.toContext b.u (z s) f g) :
    e.signal.GoodESES (e.base s b) (fun i => (p.ses i).rescale (d i)) where
  tame := p.tame.rescale hd
  support i _ h := ((p.over i).mono h).tame.rescale ⟨.const ..,.const ..⟩

abbrev guardPole (b : Bgt I) (d : I → Dilation) (c : ℝ) (i : I) : Pole (Place ℚ) :=
  Finsupp.single (.infinite ()) (height b d c i)

/-- Also applies to the inverse in a kernel comparison with guard. -/
lemma rdi (hc : 0 ≤ c)
    (hf : Travels e.toContext b.u (z s) f (fun i => Fee.shift (guardPole b d c i))) :
    e.signal.ReadyMap (e.base s b) 0 (fun i => (f i).rescale (d i) (d i)) := by
  refine ((signal_goodMap hf.tame hf.over).rescale hd hd).shift (rate_bill e s b c) (fun i => ?_)
  refine ((hf.fits i).rescale _ _).mono ?_
  rw [Fee.rescale_shift, Fee.shift_le_shift, Dilation.invFee_pay, guardPole, Finsupp.smul_single,
    smul_eq_mul, height, ← div_eq_inv_mul, mul_div_cancel_right₀ _ (Dilation.pos _).ne']
  classical
  intro v
  rw [Finsupp.single_apply]
  split
  · subst v
    exact (Station.diag_mem _ _ (infinite_mem_opens ..)).ge
  rw [Station.diag_apply]
  split
  · exact mul_nonneg hc (b.rate_pos i).le
  exact le_rfl

end

variable (e s)

/-- The cable intake to the fast category, exact by the section rack. -/
@[instance_reducible]
def intake (a : ℝ) :
    Intake e.toContext b.u (z s) (-height b d a) (height b d a)
      (Fast (PCat (e.base s b))) where
  obj hx := ⟨(rd hd hx).y⟩
  map hx hy _ hf := ⟨_, (rd hd hx).mapY_del (rd hd hy) (rdm hd hf) le_rfl⟩
  id hx hf := Fast.hom_ext
    (((rd hd hx).mapY_congr _ (rdm hd hf) _ (fun _ => Hom.rescale_id ..)).trans
      (rd hd hx).mapY_id)
  comp hx hy hz _ _ hf hg := Fast.hom_ext ((rd hd hx).mapY_comp_eq
    (rd hd hy) (rd hd hz) (rdm hd hf) (rdm hd hg)
    (rdm hd (hf.comp hg hx.toFine hz.toFine)) (fun _ => Hom.rescale_comp ..))
  bond hx hy hz _ _ hf hg p := by
    have rx := rd hd hx
    have ry := rd hd hy
    have rz := rd hd hz
    have rf := rdm hd hf
    have rg := rdm hd hg
    have he := rack hd p
    let σ := rx.splitESES ry rz rf rg he
    exact AbsSES.of_split
      ⟨σ.r, (rx.splitESES_forward_r ry rz rf rg he).del⟩
      ⟨σ.s, (rx.splitESES_forward_s ry rz rf rg he).del⟩
      (Fast.hom_ext σ.zero) (Fast.hom_ext σ.i_r) (Fast.hom_ext σ.s_p) (Fast.hom_ext σ.total)

lemma sheds (a : ℝ) (hc : 0 ≤ c) :
    (intake s e hd a).Sheds (guardPole b d c) := by
  intro X Y hx hy j hom inv
  have rx := rd hd hx
  have ry := rd hd hy
  have rf := rdm hd hom
  have rg := rdi hd hc inv
  refine ⟨⟨⟨_, ry.mapY_del rx rg le_rfl⟩, Fast.hom_ext ?_, Fast.hom_ext ?_⟩⟩
  · refine (rx.mapY_comp_eq ry rx rf rg _ ?_).trans rx.mapY_id
    intro i
    rw [Hom.rescale_comp,(j i).hom_inv_id]
    exact Hom.rescale_id ..
  · refine (ry.mapY_comp_eq rx ry rg rf _ ?_).trans ry.mapY_id
    intro i
    rw [Hom.rescale_comp,(j i).inv_hom_id]
    exact Hom.rescale_id ..

end

variable {k : I → Docking} {q : I → ℝ}

lemma camp_bound (s : Finset ℝ) : Basecamp (I := I) (z s) :=
  ⟨s.card, fun _ => by simp [z]⟩

lemma Good.site {A : I → Short s} (h : e.Good b k q A) (hs : e.Zone s) :
    let H := height b (fun i => (k i).dil (A i).val.root)
    ∀ᶠ a in atTop, Site e.toContext b.u (z s) (-H a) (H a)
      (fun i => e.ribbon s (k i) (q i) (A i)) := by
  intro H
  obtain ⟨c,_,p⟩ := h.threshold_bound
  filter_upwards [eventually_ge_atTop c] with a ha
  have le (i) : H c i ≤ H a i :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (b.rate_pos i).le)
      (Dilation.pos _).le
  exact ⟨⟨h.ctrl hs,fun i => e.axes_ribbon (A i).face_subset ..⟩,
    ⟨fun i => (neg_le_neg (le i)).trans (abs_le.mp (p i).2).1,
     fun i => (abs_le.mp (p i).1).2.trans (le i)⟩⟩

namespace Prune

variable {E : I → Shrinking (short s) J} (h : e.Prune b k q E) (hs : e.Zone s)

lemma exact_split :
    (∀ (n : ℤ), 0 < n → AbsoluteExactAt ((cubeFr J).cochain (h.cube hs)) n) ∧
    (∀ {r t : Subsets J} (f : r ⟶ t), IsSplitEpi ((h.cube hs).map f)) := by
  let d (i : I) := (k i).dil (E i).base.root
  have hd : Dilation.Soft b.u d := (h.good ⟨J,le_rfl⟩).soft
  let X i (t : Subsets J) := e.ribbon s (k i) (q i) ((E i).stars.obj t)
  have g : ∀ᶠ a in atTop, ∀ t, Site e.toContext b.u (z s) (-height b d a) (height b d a)
      (fun i => X i t) :=
    eventually_all.mpr (fun t => (h.good t).site hs)
  obtain ⟨a,p⟩ := g.exists
  have peak := Peak.of_squeeze (X := X) (camp_bound s) p (fun i => e.squeeze _ _ (E i))
  let D := intake s e hd a
  rw [show h.cube hs = peak.cube D from rfl]
  exact ⟨peak.exact D, peak.split D⟩

public theorem exact (n : ℤ) (hn : 0 < n) :
    AbsoluteExactAt ((cubeFr J).cochain (h.cube hs)) n :=
  (h.exact_split hs).1 n hn

public theorem split {r t : Subsets J} (f : r ⟶ t) :
    IsSplitEpi ((h.cube hs).map f) :=
  (h.exact_split hs).2 f

end Prune

public theorem Calix.split {A : I → Petal s}
    (h : e.Calix b k q A) (hs : e.Zone s) :
    Nonempty (SplitSquare (h.L hs) (h.R hs) (h.LM hs) (h.RM hs)) := by
  obtain ⟨c,hc,clear⟩ := h.clear
  obtain ⟨a,⟨hx,hl⟩,hr,hm⟩ := (((h.top.site hs).and (h.lhs.site hs)).and
    ((h.rhs.site hs).and (h.low.site hs))).exists
  let d (i : I) := (k i).dil (A i).parent.root
  have hd : Dilation.Soft b.u d := h.top.soft
  have v := Valley.mk (x := fun i => (A i).i) (g := guardPole b d c)
    (camp_bound s) hx.toCamp hl.toCamp hr.toCamp hm.toCamp
    (fun i => clear i)
    (PoleCtrl.single (.const ..) (((ExpLin.const _ c).mul b.rate_bound).mul h.top.geo.scale))
  exact v.split (intake s e hd a) (sheds s e hd a hc.le) hx hl hr hm

end

/-! ## Subcritical insertion

In the unscaled case a subcritical insertion also splits, using
the very same `Peak` mechanism with a nonzero activation fee.
-/

noncomputable section

open Real

variable {s J : Finset ℝ} {I : Type} (e : Epoch)

namespace Mild

variable (E : Insertion (short s) J) (q : ℝ) (x : ℝ)

abbrev pile (t : Corners J) := e.ribbon s none q (bud E t)

lemma leaf (t : Corners J) :
    x ∈ (pile e E q t).leaves ↔ E.base.Leaf x ∨ x ∈ t.val := by
  rw [Ribbon.mem_leaves]
  change _ ∈ (bud E t).val.face ∧ _ ↔ _
  rw [bud_face,Finset.mem_union]
  refine ⟨fun ⟨m,n⟩ => m.imp (fun a => ⟨a,n⟩) id, ?_⟩
  rintro (⟨m,n⟩|h)
  · exact ⟨.inl m,n⟩
  · exact ⟨.inr h,fun n => Finset.disjoint_right.mp E.disjoint
      (t.property h) (show x ∈ E.base.face from n.symm ▸ E.base.root_mem)⟩


lemma sweep : Sweep (pile e E q) id where
  inj := Set.injOn_id _
  trim r t le := by
    rw [Set.image_id]
    have eq (x : ℝ) (hx : x ∈ (pile e E q r).leaves) :
        (pile e E q t).star.spoke x = (pile e E q r).star.spoke x := by
      refine Docking.spoke_congr none (A := bud E t) (B := bud E r) (x := x) rfl ?_
      change (E.base.put _ _).wind _ = (E.base.put _ _).wind _
      rw [Aster.put_wind,Aster.put_wind]
      rcases (leaf ..).mp hx with b|m
      · have n := Finset.disjoint_left.mp E.disjoint b.1
        rw [ite_eq_right (fun h => n (t.property h)),ite_eq_right (fun h => n (r.property h))]
      · rw [ite_eq_left (le m),ite_eq_left m]
    refine ⟨rfl,rfl,rfl,rfl,fun x => ?_,fun x hx => (eq x hx).le,fun x hx _ => eq x hx⟩
    rw [leaf,leaf]
    have h : x ∈ r.val → x ∈ t.val := fun m => le m
    change _ ↔ _ ∨ x ∈ t.val ∧ x ∉ r.val
    tauto

lemma diff : (pile e E q (finish J)).leaves \ (pile e E q (start J)).leaves = J := by
  ext x
  rw [Finset.mem_sdiff,leaf,leaf]
  by_cases h : x ∈ J
  · have n : ¬ E.base.Leaf x := fun l => Finset.disjoint_right.mp E.disjoint h l.1
    simp [h,n]
  · simp [h]

public lemma petalLeaf {x} (hx : x ∈ J) : (bud E (finish J)).val.Leaf x :=
  ⟨by rw [bud_face]; exact Finset.mem_union.mpr (.inr hx),
    fun n => Finset.disjoint_right.mp E.disjoint hx (n.symm ▸ E.base.root_mem)⟩

lemma width (hx : x ∈ J) : (pile e E q (finish J)).width x = e.R.b := by
  rw [pile, e.width_ribbon _ _ _ _ ((bud E _).face_subset (petalLeaf E hx).1),
    Docking.scale_none,one_mul]

lemma mass (hx : x ∈ J) :
    ((pile e E q (finish J)).star.spoke x).mass = (E.w x ()).mass := by
  change (Docking.spoke none (bud E (finish J)) _).mass = _
  rw [Docking.mass,Docking.scale_none,bud_wind E (t := finish J) hx,one_mul]

end Mild
open Mild

variable (b : Bgt I) (q : ℝ) (hs : e.Zone s) {E : I → Insertion (short s) J}
    (g : ∀ r, e.Good b (fun _ => none) (fun _ => q) (fun i => bud (E i) r))
    {c C : ℝ}
    (gap : ∀ i x, x ∈ J → exp (-(b.u i+c)) ≤ e.R.b - ((E i).w x ()).mass)
    (pay : ∀ i x, x ∈ J →
      (-(Docking.spoke none (bud (E i) (finish J)) x).seam).credit (e.R.b - ((E i).w x ()).mass)
        ≤ C * b.rate i)

include hs g gap pay

lemma can_peak : ∃ a : ℝ,
    Peak e.toContext b.u (z s) (-height b (fun _ => 1) a) (height b (fun _ => 1) a)
      (fun i => pile e (E i) q) (fun _ => id) := by
  let P i := pile e (E i) q
  have good : ∀ᶠ a in atTop, ∀ r, Site e.toContext b.u (z s)
      (-height b (fun _ => 1) a) (height b (fun _ => 1) a) (fun i => P i r) :=
    eventually_all.mpr (fun r => (g r).site hs)
  obtain ⟨a,safe⟩ := good.exists
  have lo (i : I) x (hx : x ∈ J) :
      exp (-(b.u i+c)) ≤
        (P i (finish J)).width x - ((P i (finish J)).star.spoke x).mass := by
    unfold P
    rw [Mild.width _ _ _ _ hx,Mild.mass _ _ _ _ hx]
    exact gap i x hx
  have cost (i : I) : activation (P i) ≤ J.card * (C * b.rate i) := by
    unfold activation P
    dsimp only
    rw [Mild.diff]
    refine (Finset.sum_le_sum (g := fun _ => C * b.rate i) (fun x hx => ?_)).trans (by simp)
    rw [Spoke.bonus,Mild.width _ _ _ _ hx,Mild.mass _ _ _ _ hx]
    exact pay i x hx
  refine ⟨a + J.card*C,
    ⟨camp_bound s, fun t => (safe t).toCamp,fun i => ⟨sweep .., fun x hx _ =>
      sub_pos.mp ((exp_pos _).trans_le (lo i x hx))⟩, ?_⟩, fun t => ?_⟩
  · refine ((((Lin.refl b.u).add (.const _ c)).exp).comp _).of_le' ?_
    rintro ⟨⟨i,x⟩,hx⟩
    rw [Mild.diff] at hx
    have p := (exp_pos _).trans_le (lo i x hx)
    rw [abs_of_pos (inv_pos.mpr p),inv_le_comm₀ p (exp_pos _),← exp_neg]
    exact lo i x hx
  · refine ⟨fun i => le_trans ?_ ((safe t).lower i),fun i => ((safe t).upper i).trans ?_⟩ <;>
      simp only [Pi.add_apply,Pi.neg_apply,Pi.sub_apply,height,Dilation.one_s,mul_one] <;>
      linarith [cost i]

/-- Subcritical analogue of `Prune.split`. -/
public theorem activate {r t : Subsets J} (f : r ⟶ t) :
    IsSplitEpi ((g r).frost (g t) hs (fun i => bud_mono (E i) (leOfHom f))
      (fun _ => rfl) le_rfl) := by
  obtain ⟨a,p⟩ := can_peak e b q hs g gap pay
  exact p.split (intake s e (g t).soft a) f

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch
