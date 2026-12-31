module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Wheeled
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Boost

/-! Sensor sweep expanded by any slipstream battery. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open _root_.CategoryTheory DG
open LatticeModifications PIT Supply Cuisine Emission

variable {I : Type} {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Theme I}
variable (x : Years K S) (U : UFrame I) (c : Seal.Mode) (F : Face) (m : S.Records)
variable {Z : Type}

open Lab Probe
open scoped Ac
variable {x U c F m} {σ : Type} [Fintype σ] {d : σ → ℕ}
  {s : Stencil σ F} {G : Graph} {r r' : ℝ} {wide : Qty → Prop}
variable {X : Punch (program x U F m) G (Line ℚ d)}
variable {a b : Stamp (x.machine m)} {R : Recipe U (x.lamp m) Z} {z : Z}

namespace Boost

variable {E : Battery (x.machine m)}
    (u : Steam x U F m) (f : X.Flywheel a E)
    (p : Slipstream (m.station U F) (x.viewer m) E r)
    (ta : Tested X a s r') (tb : Tested X (a.overdrive E) s (r' * r))

def iso (h : X.Dot) (l : Live (a.overdrive E) h) :=
  align p (f.via h) (u.ok ta h l) (u.ok tb h l)

private theorem natural {h k : X.Dot} (e : X.Edge h k) (l l') :
    let reader := (program x U F m).reader
    let map := fun b => reader.map (h.plate b) (k.plate b) (e.map b)
    (drive p).send.map (map a) ≫ₐ (iso u f p ta tb k l').hom =
      (iso u f p ta tb h l).hom ≫ₐ map (a.overdrive E) :=
  (drive p).natural _ _ _ _ _ _ _ _ (p.beats _ _ (f.square e))

private def spun : ((X.roll a).post (drive p).send.inRoll).Match (X.roll (a.overdrive E)) where
  live h := h
  iso v t l :=
    let i := iso u f p ta tb ⟨v,t⟩ l
    ⟨i.hom, i.inv, i.hom_inv, i.inv_hom⟩
  test v _ _ g := natural u f p ta tb (.nav v g)
  edge g t := natural u f p ta tb (.stroke g t)

variable [GeneralizedBooleanAlgebra Z]

include u p f ta tb in
theorem overdrive (pos : 0 < r)
    {fee} (good : R.Good (m.station U F) wide fee)
    (v : G.Obj) {J} (j : (showSeed x U c F m).obj (X.seeds.obj v) ⟶ J)
    (old : ProbeAt X c s a r' wide R z v j) :
    ProbeAt X c s (a.overdrive E) (r' * r) wide R z v j := by
  refine Exhibits.restrict (Exhibits.post (J := (tower x U F m).heart) old
    (drive p).send_scales pos) (spun u f p ta tb) ?_
  intro t l w
  let h : X.Dot := ⟨v,t⟩
  exact ⟨w,scaleRecipe p (f.cuts h) u.rich good w
    (u.buoyant ta h l).choose_spec (u.buoyant tb h l).choose_spec _ _ _⟩

theorem accelerate [FlywheelFactory] [CastLaw] [CanvasLaw]
    (steam : Steam x U F m) {fee} (good : R.Good (m.station U F) wide fee)
    (target : Tested X b s r)
    {v : G.Obj} {J} {j : (showSeed x U c F m).obj (X.seeds.obj v) ⟶ J}
    (bear : Bears x U c F m wide R z (X.seeds.obj v) j) :
    ∃ a, Tested X a s r ∧ Stamp.Balanced (m.station U F) a b ∧
      ProbeAt X c s a r wide R z v j := by
  obtain ⟨_,prod⟩ := steam.production
  let stamp := (program x U F m).stamp
  have ta : Tested X stamp s 1 :=
    ⟨Abacus.placed_reset (a := X.abacus b) prod.toSetup target.calibrated.accepts _,
      target.calibrated⟩
  obtain ⟨E,h,sc,bal⟩ := Stamp.assist ta.scaled target.scaled target.pos
  have tb : Tested X (stamp.overdrive E) s r :=
    ⟨⟨target.pos,sc,ta.packet,ta.seed⟩,target.calibrated⟩
  have p : Slipstream (m.station U F) (x.viewer m) E r := ⟨steam.full,target.pos.le,h⟩
  refine ⟨_,tb,bal,?_⟩
  obtain ⟨f⟩ := FlywheelFactory.makes X stamp E
  rw [← one_mul r] at tb ⊢
  apply overdrive steam f p ta tb target.pos good
  exact Exhibits.pre _ (bear.sweeps_reset (a := X.abacus b) prod target.calibrated)

end Boost
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
