module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Adj.Forcing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PMarker

/-!
# Taylor inputs for diagonal forcing

From ordinary window transfer data.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Adj
open SharedCat P2 Marker
open scoped NNReal

variable {p : Nat.Primes}
variable {I P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [HasOrdinary P]
variable {C : Type*} [Category* C] [Abelian C]
variable {X : Sh I (Twist I P Seam) C} {i j k : I}

open TowerEnd
variable {R : Realization} [R.World] {x : ℝ}

lemma pInt_of_integer {a : Qbar} (ha : IsIntegral ℤ a) : PInt p a :=
  fun w => AbsPlace.abs_le_one (fun hw => by
    have := w.property
    rw [hw] at this
    contradiction) ha

lemma basic_pFee (o : Ori) {a} (ha : IsIntegral ℤ a) : Pole.PFee p (o.basic a) := by
  refine ⟨o.basic_nonneg _, fun w => ?_⟩
  rw [Ori.basic_inl, _root_.ite_eq_right (by simp [AbsPlace.IsArch,w.property]),
    posPart_eq_zero.mpr (Real.log_nonpos (w.val.abs.nonneg _) (pInt_of_integer ha w))]
  ring

/-- Produce unary ink from a window port. -/
def ink (o : Ori) (W : R.WindowPort p x X [window p k 1])
    (hw : ∀ f, W.fee f = fee P k f)
    {L : WindowActions p (TowerEnd X [window p k 1])}
    (hl : L.marker = W.ops)
    (hk : [(window p k 1 : Cut (Twist I P Seam))] ⊆ pairAxes p i j) :
    Ink (L.map (widen hk)) o k where
  val a d := W.transfer.action ((R.ops x).tay o a d)
  saving a b d e := by
    rw [← map_one W.transfer.action, ← map_sub, ← map_mul, ← hw]
    exact W.transfer.admits ((R.costs x).saving_admits ..)
  refundable ha := by
    rw [← hw]
    refine ⟨?_,fun _ h => W.iso (basic_pFee _ ha) _ (fun v hv => h v (hk hv))⟩
    rw [hw]
    exact map_nonneg _ (o.basic_nonneg _)
  rep {a} ha d := by
    obtain ⟨g,hg⟩ := (R.costs x).tay_admits o a d
    have hs : Simulates (W.ops.tay o a d) (W.transfer.app g) :=
      W.simulates_repl (.tay _ _ (pInt_of_integer ha)) g (basic_pFee _ ha) hg
    rw [WindowActions.map_marker, hl, ← hw]
    refine ⟨W.transfer.app g, by rw [W.transfer.motion_app,hg], hs.nonneg, fun _ h => ?_⟩
    exact hs.eq _ (fun v hv => h v (hk hv))

/-- Ink supply over matched frames. -/
def inkPair (o : Ori) {y : ℝ}
    (W : R.WindowPort p x X [window p i 1])
    (V : R.WindowPort p y X [window p j 1])
    (hw : ∀ f, W.fee f = fee P i f) (hv : ∀ f, V.fee f = fee P j f)
    (hc : ∀ d e f g, (W.transfer.app (d := d) f).Commutes (V.transfer.app (d := e) g))
    {L : WindowActions p (TowerEnd X [window p i 1])}
    {H : WindowActions p (TowerEnd X [window p j 1])}
    (hl : L.marker = W.ops) (hr : H.marker = V.ops) :
    InkPair (L.map (pairL X p i j)) (H.map (pairR X p i j)) o where
  left := ink o W hw hl (by simp [pairAxes])
  right := ink o V hv hr (by simp [pairAxes])
  comm a b d e := by
    change Commute (W.transfer.action ((R.ops x).tay o a d)) (V.transfer.action _)
    obtain ⟨f,hf⟩ := (R.costs x).tay_admits o a d
    obtain ⟨g,hg⟩ := (R.costs y).tay_admits o b e
    rw [← hf, ← hg, ← W.transfer.motion_app, ← V.transfer.motion_app]
    exact (hc _ _ _ _).motion

end BSD.P3.Adj

end OAI.NumberTheory.BirchSwinnertonDyer
