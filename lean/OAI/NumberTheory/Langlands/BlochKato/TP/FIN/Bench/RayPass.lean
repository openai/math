module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Manifest
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Stripe.StripeLaw
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Rig

/-! Ray passes and comparison between widths. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Studio Local CMP Filter Function
open scoped NNReal DC

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {A : Stage K} {p : ℕ} [Fact p.Prime]
  {I : Type} [Fintype I] [DecidableEq I]

namespace Bench

variable (Q : Bench A p I)

/-- Agreement between width changes. -/
def Moves {N M : Node K A.E.R} {i i' j j'}
    (s : i' ≤ i) (t : j' ≤ j) (a : Beam N i M j) (b : Beam N i' M j') : Prop :=
  (M.up t).comp a = b.comp (N.up s)

section
variable {N M P : Node K A.E.R} {i i' j j' k k'}
    {a : Beam N i M j} {b : Beam N i' M j'}
    {c : Beam M j P k} {d : Beam M j' P k'}
    {s : i' ≤ i} {t : j' ≤ j} {u : k' ≤ k}

lemma Moves.comp (h : Moves t u c d) (w : Moves s t a b) :
    Moves s u (c.comp a) (d.comp b) := by
  unfold Moves at *
  rw [← Beam.comp_assoc,h,Beam.comp_assoc,w,Beam.comp_assoc]

lemma Moves.up (s : i' ≤ i) (t : j' ≤ j) (h : j ≤ i) (h' : j' ≤ i') (N : Node K A.E.R) :
    Moves s t (N.up h) (N.up h') :=
  (N.up_trans h t).trans (N.up_trans s h').symm

lemma Moves.at_n (h : Moves s t a b) (n : ℕ) :
    (b.slot.f n).comp ((N.up s).slot.f n) =
      ((M.up t).slot.f n).comp (a.slot.f n) :=
  congrArg (fun z => (Beam.slot z).f n) (Eq.symm h)

end


variable (n : ℕ)

lemma rootMoves (e) {i i' j j'} (s : i' ≤ i) (t : j' ≤ j) (h : j ≤ i) (h' : j' ≤ i') :
    Moves s t (Q.rootRay e h) (Q.rootRay e h') :=
  Moves.comp (Q.fits_enter e _ _ t t)
    (Moves.comp (Moves.up s t h h' _) (Q.fits_leftX e _ _ s s))

variable {Q} {ok : Holes → Holes → Prop}

lemma Rig.leafMoves (g : Q.Rig ok) (e)
    {i i' j j'} (s : i' ≤ i) (t : j' ≤ j) (h : ok i j) (h' : ok i' j') :
    Moves s t (Q.leafRay e i j) (Q.leafRay e i' j') :=
  Moves.comp (g.fits e h h' s t) (Q.fits_rightX e _ _ s s)

lemma Cool.rays (g : Q.Cool ok) {i j : Q.Reach}
    (h : j ≤ i) (fee : ok i.val j.val) :
    Q.Rays n h where
  root e := (Q.rootMoves e i.property j.property le_rfl h).at_n n
  leaf e := (g.leafMoves e i.property j.property g.access.cold fee).at_n n

lemma gap_apply {i j : Q.Reach} (h : j ≤ i) (e) (z) :
    Q.gap n h e z = Q.leafBand n i j e (z _) - Q.rootBand n h e (z _) := rfl

lemma longer_apply {i j : Q.Reach} (h : j ≤ i) (z) (x) :
    Q.longer n h z x = Q.stretch n h _ (z x) := rfl


lemma pass_sq {R : Type} [Ring R] {B C D E : Stripe R} {a b c d e₁ e₂ e₃ e₄}
    (ma : B.Maps C e₁ a) (mb : C.Maps E e₂ b) (mc : B.Maps D e₃ c) (md : D.Maps E e₄ d)
    (h : b.comp a = d.comp c) (x) :
    C.pass E b (B.pass C a x) = D.pass E d (B.pass D c x) := by
  rw [ma.pass_pass mb,mc.pass_pass md,h]

lemma Cool.longer_gap (g : Q.Cool ok) {i j i' j' : Q.Reach}
    (s : i' ≤ i) (t : j' ≤ j)
    (h : j ≤ i) (fee : ok i.val j.val) (h' : j' ≤ i') (fee' : ok i'.val j'.val)
    (e) (z) :
    Q.gap n h' e (Q.longer n s z) = Q.stretch n t (Q.y e) (Q.gap n h e z) := by
  rw [gap_apply,gap_apply,longer_apply,longer_apply,map_sub]
  have r := g.rays n h fee
  have r' := g.rays n h' fee'
  have l := pass_sq (Q.stretch_maps n s (Q.vx e.y)) (r'.leaf e)
    (r.leaf e) (Q.stretch_maps n t (Q.y e))
    ((g.leafMoves e s t fee fee').at_n n) (z e.y)
  have a := pass_sq (Q.stretch_maps n s (Q.vx e.x)) (r'.root e)
    (r.root e) (Q.stretch_maps n t (Q.y e))
    ((Q.rootMoves e (show i'.val ≤ i.val from s) (show j'.val ≤ j.val from t) h h').at_n n)
    (z e.x)
  have p := congrArg₂ (· - ·) l a
  exact p

def incidence (Q : Bench A p I) (n : ℕ) (e : Edge Q.J) (v : Q.Warm n) :
    (((Q.y e).slot Q.cold).X n).H 1 :=
  ((Q.leafRay e Q.cold Q.cold).slot.f n).H 1 (v _) -
    ((Q.rootRay e le_rfl).slot.f n).H 1 (v _)

lemma Rig.Vsound (g : Q.Rig ok) (i x) : (Q.Vstripe n i x).Sound :=
  (g.held.vx x).up_inj i.property n

lemma Rig.Esound (g : Q.Rig ok) (j e) : (Q.Estripe n j e).Sound :=
  (g.held.y e).up_inj j.property n

lemma Cool.send_gap (g : Q.Cool ok) {i j : Q.Reach}
    (h : j ≤ i) (fee : ok i.val j.val) (e) (z) :
    (Q.Estripe n j e).send (Q.gap n h e z) = Q.incidence n e (Q.address n i z) := by
  rw [gap_apply,map_sub]
  have r := g.rays n h fee
  have t := g.Esound n j e
  have d := congrArg₂ (· - ·)
    ((r.leaf e).send_pass (g.Vsound n i e.y) t (z e.y))
    ((r.root e).send_pass (g.Vsound n i e.x) t (z e.x))
  exact d

end Bench

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
