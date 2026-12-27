module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Lens
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.UrnOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Components

/-!
# Two-axis version of short-marker comparison

This time pad to a null twist and narrow successively in two axes. To
compare in the narrow region read the pair of markers simultaneously.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Urn

open P2 Log SharedCat Short _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.CategoryTheory CategoryTheory Filter

variable {R : Realization} [R.World]
    {α I : Type} [Finite I] [LinearOrder I]
    {b : Budget α} {B : α → AxBlock ℝ I}
    {w v : α → Wrd I} {D E : OTb b I}

structure Strong (u : Urn R b B w) (m : Profile b.u I) : Prop where
  frame : u.Frame m
  pull {γ : Type} (r : γ → α) :
    ∃ t, u.Pulls r .rfl t ∧ t.Sturdy (Ctrl.reindex r (.refl _) ∘ m)

abbrev Layer (u : Urn R b B w) (t : Urn R b B v)
    (a : BrushAll ∅ w v) {P : Panel b I} (hp : P.Safe) (D : OTb b I) : Prop :=
  (u.rig hp D).Lift (t.rig hp D) ((openOn_empty R B _).arrow a D)

variable {u : Urn R b B w} {t : Urn R b B v} {a : BrushAll ∅ w v}
    {m : Profile b.u I}

lemma pad (ht : t.Frame m) (hw : D.WideWith m) (le : D ≤ E)
    (h : u.Layer t a Panel.safe_nil E) :
    u.Layer t a Panel.safe_nil D := by
  apply (t.wire_lsm (ht.conc hw) le).lift_of_comp
  rw [rise_eq, ← (openOn_empty R B _).step (openOn_empty R B _)]
  exact (u.step _ _ _).comp h

section fan

variable {f : Fringe b} {x : I} {A : OTb b I} {N : OTb f.top I}
    {u' : Urn R f.top (B ∘ f.drop) (w ∘ f.drop)}
    {t' : Urn R f.top (B ∘ f.drop) (v ∘ f.drop)}
    (F : f.Fan x A N D)
    (p : u.Pulls f.drop .rfl u')
    (q : t.Pulls f.drop .rfl t')

include F p q

lemma via_fan (g : u.Frame m) (h : t.Frame m) (hw : A.WideWith m)
    (k : u'.Layer t' (fun i => a (f.drop i)) Panel.safe_nil N) :
    u.Layer t a Panel.safe_nil D := by
  have c := g.conc (F.wideD hw)
  apply (p.cover F (g.conc hw) c).test (Rig.resums_batch f.fits (u.wire_repr c)
    (t.wire_repr (h.conc (F.wideD hw))))
  erw [Fringe.Fan.inward, (openOn_empty R B _).into_square f.drop F.ND a]
  exact Rig.Lift.comp k (q.lift_into F.ND Panel.safe_nil Panel.safe_nil)

lemma on_leaf {P : Panel b I} (hp : P.Safe)
    {Q : Panel f.top I} (hq : Q.Safe) (eq : Q = P.higher f.drop)
    (arm : Q.Armed {x})
    (k : u.Layer t a hp D) :
    u'.Layer t' (fun i => a (f.drop i)) hq N := by
  subst Q
  apply (q.lsm_inward F hp hq arm).lift_of_comp
  erw [Fringe.Fan.inward, ← (openOn_empty R B _).into_square f.drop F.ND a]
  exact (p.lift_into F.ND hp hq).comp (Rig.Lift.pull f.drop .rfl k)

end fan

variable {x y : I} {c d : α → ℝ} (ne : x ≠ y)
    (hc : Lin b.u c) (hd : Lin b.u d)
    {s r : Span b.u}
    (hs : m x + (m x + hc.mult 1) ≤ s.val)
    (hr : m y + (m y + hd.mult 1) ≤ r.val)

section y
variable (xs : m x + D.width x ≤ s.val)
include xs

private lemma both (h : t.Frame m)
    (hn : D.Null) (hw : D.WideWith m)
    (ys : m y + D.width y ≤ r.val)
    (k : u.Layer t a (Panel.safe_windows ne s r) D) :
    u.Layer t a Panel.safe_nil D := by
  apply (h.detect_two ne hn hw xs ys).lift_of_comp
  rw [peek, ← (openOn_empty R B _).step (openOn_empty R B _)]
  exact (u.step _ _ _).comp k

include hr in
private lemma narrow_x (g : u.Sturdy m) (h : t.Sturdy m)
    (hn : D.Null) (hw : D.WideWith m)
    (k : u.Layer t a (Panel.safe_windows ne s r) D) :
    u.Layer t a Panel.safe_nil D := by
  obtain ⟨f,_,_,F,wa,n,le⟩ := Fringe.narrow hn hw y hd
  obtain ⟨u',p,_⟩ := g.pull f.drop
  obtain ⟨t',q,h'⟩ := h.pull f.drop
  let s' := s.onIndex f.drop f.lin
  let r' := r.onIndex f.drop f.lin
  apply via_fan F p q g.frame h.frame wa
  refine both ne (s := s') (r := r') ?_ h' n (F.wideN wa)
    ((add_le_add le_rfl le).trans (f.dup.monotone' hr)) ?_
  · apply (add_le_add le_rfl (Twist.width_mono F.ND x)).trans
    rw [show (f.up D).width x = f.dup (D.width x) from Twist.width_reindex ..]
    exact f.dup.monotone' xs
  · exact on_leaf F p q (Panel.safe_windows ne s r) (Panel.safe_windows ne s' r') rfl
      (Panel.armed_flag _ _ _) k

end y
include hs hr

private lemma at_null (g : u.Strong m) (h : t.Strong m)
    (hn : D.Null) (hw : D.WideWith m)
    (k : u.Layer t a (Panel.safe_windows ne s r) D) :
    u.Layer t a Panel.safe_nil D := by
  obtain ⟨f,_,_,F,wa,n,le⟩ := Fringe.narrow hn hw x hc
  obtain ⟨u',p,g'⟩ := g.pull f.drop
  obtain ⟨t',q,h'⟩ := h.pull f.drop
  let s' := s.onIndex f.drop f.lin
  let r' := r.onIndex f.drop f.lin
  apply via_fan F p q g.frame h.frame wa
  refine narrow_x ne (s := s') (r := r') (hd.comp f.drop) (f.dup.monotone' hr)
    ((add_le_add le_rfl le).trans (f.dup.monotone' hs)) g' h' n (F.wideN wa) ?_
  have arm : (Panel.windows (b := f.top) x y s' r').Armed {x} :=
    (Panel.armed_beacon _ _).subset (fun _ hx => List.mem_cons.mpr (.inr hx))
  exact on_leaf F p q (Panel.safe_windows ne s r) (Panel.safe_windows ne s' r') rfl arm k

lemma via_windows (g : u.Strong m) (h : t.Strong m)
    (k : u.Paints t (Panel.safe_windows ne s r) a) :
    u.Paints t Panel.safe_nil a := by
  apply Paints.of_high (openOn_empty R B _)
  filter_upwards [Broad.wide_high m] with D w
  obtain ⟨_,l,n,w'⟩ := D.exists_null_ge_wideWith m
  exact pad h.frame w l (at_null ne hc hd hs hr g h n w' (k.run _))

lemma compare_windows (g : u.Strong m) (h : t.Strong m) {e : WashAll ∅ w v}
    (k : u.Tints t (Panel.safe_windows ne s r) e) :
    u.Tints t Panel.safe_nil e :=
  .of_both (via_windows ne hc hd hs hr g h k.hom) (via_windows ne hc hd hs hr h g k.inv)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Urn
