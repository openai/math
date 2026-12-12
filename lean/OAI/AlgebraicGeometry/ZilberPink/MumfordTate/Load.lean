module

public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.Imbalance
public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.SectorMeasurement

/-!
# Load criterion
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags FlagInterpolation
open scoped Matrix.Norms.Elementwise

open Nonstandard Availability

open Grid ValuedLattice Band

variable [M : World] [Arith M] [BandRules M] [AutWorld M]
variable {X : InternalSystem} {e : ★TensorExpr} [Finite (X.track e).E]
variable {k : ★ℝ} {δ : ★ℤ} {N : ℕ}
variable {I : Type} [Fintype I] [FrameIx I]
local notation "W" => Ix.E (X.track e)

def LoadControl (R : ExpressionBounds X e) (k : ★ℝ) (δ : ★ℤ) (N : ℕ)
    (f : Matrix W I (★ℤ)) (v : Matrix W Unit (★ℤ)) (y : Head X) : Prop :=
  (R.target k y).Costs k R.B →
  Both (Poly k) (Availability.chroma X e y) →
  ∀ {b β} (d : Measure k β R.v R.N b) {J}, Availability.Wide k N J →
    let B := d.run J ((R.target k y).shift δ)
    size (ValuedLattice.pull (J.zMap f) B) ≤ room k I J ∧
      Arr (J.zMap v) (d.run J (Case.marker Unit)) B

variable {R : ExpressionBounds X e} {P : Ix} {Z : ★Hall}
    {pass : ★(Pass Z X.X.H)} {b : PacketSteps Z P}
local notation "dest" => arrival X pass b
local notation "move" => returnMatrix X e pass b

lemma load_sync (B : PacketMeasurements R k pass b) (f : Matrix W I (★ℤ))
    (h : Limited (level (sLog k) δ)) {J} (j : Valid k J) :
    B.U.Sync (fun c =>
      ValuedLattice.pull (J.pMap ((move (B.pick c)).val * f.map oil))
        ((B.meter c).run J ((R.target k (dest (B.pick c))).shift δ))) := by
  apply (((B.read (j.slide h)).pull (rise (ixOf W) J (J.shift δ))
    (j.line W)).pull (J.zMap f) (j.line I)).congr
  intro c
  rw [(B.meter c).shift j (B.cost c).good h, pMap_mul,pMap_int,pull_comp,
    ← pull_comp (rise ..) (pMap ..), (twines_pMap _).1,pull_comp]

variable [DecidableEq I]

local notation "O" => ★ℤ_[2]

omit [AutWorld M] in
def Frame (r : ★ℕ) (f : Matrix W I (★ℤ)) (v : Matrix W Unit (★ℤ))
    (g : Matrix W W O) (x : Matrix I Unit O) : Prop :=
  (∃ a : GL I O, f.map oil * a.val = g * f.map oil) ∧
    ∃ z, g * f.map oil * z = v.map oil ∧
      ∀ K : Band, K.len ≤ 2*r → K.pMap z = K.pMap x

omit [AutWorld M] in
lemma pull_price {ρ : ★ℝ} {b : ValuedLattice ρ} {A C : Wire}
    {f : Grid.Hom A C} (h : f.Bij) (y : b.Obj C) :
    size (ValuedLattice.pull f y) = size y := by rw [← size_push_inj h.1, push_pull h.2]

lemma freight [JetComparison M] {D r} (p : DyadicStep D r k)
    {f : Matrix W I (★ℤ)} {v} (B : PacketMeasurements R k pass b)
    (lim : Limited (level (sLog k) δ))
    (press : ∀ i (t : CardAt (register b) i), LoadControl R k δ N f v (dest t))
    {x} (frame : ∀ i (t : CardAt (register b) i), Frame r f v (move t).val (x i))
    (roar : Imbalanced k r x) : False := by
  obtain ⟨s⟩ := shell_shape p N
  have j := s.wide.1
  have test c := press _ _ (B.cost c) (B.chroma c) (B.meter c) s.wide
  apply crisis p.huge s (load_sync B f lim j) (B.marker j) ?_ ?_ roar
  · intro c K _ le
    obtain ⟨z,e,h⟩ := (frame _ (B.pick c)).2
    rw [← h _ le]
    apply (twines_pMap z).arr
    rw [arr_pull,←pMap_mul,e,pMap_int]
    exact (test c).2
  · intro c K l pos
    have := (B.meter c).giant
    rw [(B.meter c).window j l Case.good_marker]
    exact (B.meter c).marker_hot (j.mono p.huge.log.nonneg l) (by
      simpa [Band.left] using level_mono p.huge.log.nonneg pos)
  intro c
  obtain ⟨a,e⟩ := (frame _ (B.pick c)).1
  rw [←e,pMap_mul,pMap_int,pull_comp,pull_price (pMap_GL ..)]
  exact (test c).1

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate
