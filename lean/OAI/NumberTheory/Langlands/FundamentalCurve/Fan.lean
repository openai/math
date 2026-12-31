module

public import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadChamber
public import OAI.NumberTheory.Langlands.FundamentalCurve.Arc

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowRectangle
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadBasic
import OAI.NumberTheory.Langlands.TensorPP.PPPull
import OAI.NumberTheory.Langlands.TensorPP.OfCategoryInterchange
import OAI.NumberTheory.Langlands.FundamentalCurve.Arc.WalkCompare

/-!
# Cylinder through an interval

In an AJ evaluation using separately specialized inputs, a coefficient can
already include the spectator intervals before specializing: the two
operations agree.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith
open scoped Ac

/-- With x₀,x₁ cylinders of the spectator interval endpoints (x₀≤x₁),
and y,y₁ cylinders of a predicate in its own interval and that
interval's upper endpoint (y≤y₁), this is the lift of the predicate on
the tensor interval. -/
def fan {L : Type*} [Lattice L] (x₀ x₁ y y₁ : L) :=
  (x₁ ⊓ y) ⊔ (x₀ ⊓ y₁)

private theorem fan_eq {L : Type*} [Lattice L] [IsModularLattice L]
    {x₀ x₁ y y₁ : L} (hx : x₀ ≤ x₁) (hy : y ≤ y₁) :
    fan x₀ x₁ y y₁ = (x₀ ⊔ y) ⊓ x₁ ⊓ y₁ := by
  unfold fan
  rw [sup_inf_assoc_of_le _ hx, sup_comm x₀, sup_inf_assoc_of_le _
    (le_trans inf_le_left hy), inf_comm x₁ y]

private theorem via_fan {L M : Type*} [Lattice L] [Lattice M] [IsModularLattice M]
    {f : L → M} (h : Monotone f) {x₀ x₁ y y₁ : L} (hx : x₀ ≤ x₁) (hy : y ≤ y₁)
    (a : f (x₁ ⊓ y) = f x₁ ⊓ f y)
    (b : f (x₀ ⊓ y₁) = f x₀ ⊓ f y₁)
    (c : f (x₀ ⊔ y) = f x₀ ⊔ f y) :
    f (fan x₀ x₁ y y₁) = fan (f x₀) (f x₁) (f y) (f y₁) := by
  apply le_antisymm
  · rw [fan_eq (h hx) (h hy), ← c]
    exact le_inf (le_inf
      (h (sup_le (inf_le_right.trans le_sup_right) (inf_le_left.trans le_sup_left)))
      (h (sup_le inf_le_left (inf_le_left.trans hx))))
      (h (sup_le (inf_le_right.trans hy) inf_le_right))
  · rw [fan, fan, ← a, ← b]
    exact sup_le (h le_sup_left) (h le_sup_right)

variable {R : Arith} {v : R.Place} (s : Specialization v) [s.Good]
    (a b : ℝ)
    {C : Ac.{0}} [Tensor C] {S : WireSys C}
    (F : TFun C R.B) {X Y : C}

private theorem ppSp_meet {A B : R.B} (x : R.gen.pp.pred A) (y : R.gen.pp.pred B) :
    s.ppSp a b (R.genTensor.cyl B x ⊓ R.genTensor.lcyl A y) =
      s.ppSp a b (R.genTensor.cyl B x) ⊓ s.ppSp a b (R.genTensor.lcyl A y) := by
  rw [← TensorPP.rect, R.genTensor_rect,R.genTensor_cyl,R.genTensor_lcyl,
    ← Sb.tensor_top, ← Sb.top_tensor]
  exact s.sp_rect ..

private theorem ppSp_join {A B : R.B} (x : R.gen.pp.pred A) (y : R.gen.pp.pred B) :
    s.ppSp a b (R.genTensor.cyl B x ⊔ R.genTensor.lcyl A y) =
      s.ppSp a b (R.genTensor.cyl B x) ⊔ s.ppSp a b (R.genTensor.lcyl A y) := by
  rw [R.genTensor_cyl,R.genTensor_lcyl, ← Sb.tensor_top, ← Sb.top_tensor]
  exact s.sp_cross ..

private theorem lcylOver (X) (y : (R.wireOver F).pred Y) :
    (R.wireOver F).ten.lcyl X y =
      R.gen.pp.map (F.mul X Y).hom (R.genTensor.lcyl (F X) y) := by
  change ((TensorPP.ofCategory R.G).pull (F.seq R.genT)).lcyl _ _ = _
  rw [TensorPP.pull_lcyl,R.genTensor_lcyl,TensorPP.ofCategory_lcyl]
  change (aid _ ≫ₐ _).push _ = _
  rw [Mor.aid_seq]
  rfl

private theorem pp_iso {A B : R.B} (e : IsoA A B) (x) :
    s.ppSp a b (R.gen.pp.map e.hom x) =
      (v.redPP a b).map e.hom (s.ppSp a b x) :=
  (s.spMap a b).sp_map_iso ..

theorem ppSp_fan {x₀ x₁ : (R.wireOver F).pred X}
    {y y₁ : (R.wireOver F).pred Y} (hx : x₀ ≤ x₁) (hy : y ≤ y₁) :
    let t := (R.wireOver F).ten
    s.ppSp a b (fan (t.cyl Y x₀) (t.cyl Y x₁) (t.lcyl X y) (t.lcyl X y₁)) =
      fan (s.ppSp a b (t.cyl Y x₀)) (s.ppSp a b (t.cyl Y x₁))
        (s.ppSp a b (t.lcyl X y)) (s.ppSp a b (t.lcyl X y₁)) := by
  refine via_fan (f := s.ppSp a b) (s.spMap a b).mono ((R.wireOver F).ten.cyl_mono _ hx)
    ((R.wireOver F).ten.lcyl_mono _ hy) ?_ ?_ ?_
  all_goals rw [wireOver_cyl_seq,lcylOver]
  · rw [← R.gen.pp.map_hom_inf,pp_iso,ppSp_meet,(v.redPP a b).map_hom_inf,pp_iso,pp_iso]
  · rw [← R.gen.pp.map_hom_inf,pp_iso,ppSp_meet,(v.redPP a b).map_hom_inf,pp_iso,pp_iso]
  · rw [← R.gen.pp.map_sup,pp_iso,ppSp_join,(v.redPP a b).map_sup,pp_iso,pp_iso]

/-- A map preserves interval fans. -/
def Fans (S : WireSys C) {Z : C → Type*} [∀ X, Lattice (Z X)]
    (g : ∀ {X}, S.pred X → Z X) : Prop :=
  ∀ {X Y} {x₀ x₁ : S.pred X} {y y₁ : S.pred Y}, x₀ ≤ x₁ → y ≤ y₁ →
    g (fan (S.ten.cyl Y x₀) (S.ten.cyl Y x₁) (S.ten.lcyl X y) (S.ten.lcyl X y₁)) =
      fan (g (S.ten.cyl Y x₀)) (g (S.ten.cyl Y x₁)) (g (S.ten.lcyl X y)) (g (S.ten.lcyl X y₁))

namespace WinRead

def HasFan (p : WinRead S) : Prop := Fans S p.sp

theorem chamber_fan [RankQuotients.{0}] (f : S.Emb (R.wireOver F)) (e : v.Eval) (d : ℝ) :
    (chamber e s f d).HasFan := by
  intro X Y x₀ x₁ y y₁ h k
  simp only [chamber_sp, fan, RawPP.Hom.app_sup, RawPP.Hom.app_inf,
    f.app_cyl,f.app_lcyl,Place.Eval.atSp]
  rw [← fan,ppSp_fan _ _ _ _ (f.toHom.mono h) (f.toHom.mono k)]
  simp only [fan,RawPP.Hom.app_sup, RawPP.Hom.app_inf]

theorem Same.hasFan {p q : WinRead S} (h : p.Same q) (k : q.HasFan) : p.HasFan := by
  intro X Y x₀ x₁ y y₁ hx hy
  let t : PPTrial S.pred Unit (X ⊗ₒ Y) :=
    .sup (.inf (.cut (S.ten.cyl Y x₁)) (.cut (S.ten.lcyl X y)))
      (.inf (.cut (S.ten.cyl Y x₀)) (.cut (S.ten.lcyl X y₁)))
  have e := h.dist_trial (.cut (fan (S.ten.cyl Y x₀) (S.ten.cyl Y x₁)
    (S.ten.lcyl X y) (S.ten.lcyl X y₁))) t id 0
  simp only [t, trial_cut,trial_inf,trial_sup,id_eq] at e
  exact dist_eq_zero.mp (e.trans (dist_eq_zero.mpr (k hx hy)))

end WinRead

open MeasureTheory in
theorem Arc.Walk.fans {T : NNReal → C} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {j : Arc S T Ω} {w : NNReal} {a b : Ω → ℝ} {p : Ω → WinRead S}
    (W : j.Walk μ w a b p) (h : ∀ z, (p z).HasFan) :
    Fans S (Z := fun X => S.pred (X ⊗ₒ T w)) (j.gCut w a b) := by
  intro X Y x₀ x₁ y y₁ hx hy
  refine W.eq_of_ae (W.cut _)
    (W.sup (W.inf (W.cut _) (W.cut _)) (W.inf (W.cut _) (W.cut _))) ?_
  exact Filter.Eventually.of_forall fun z => h z hx hy

end OAI.NumberTheory.Langlands.FundamentalCurve
