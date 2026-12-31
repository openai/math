module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Abacus
import OAI.NumberTheory.Langlands.LatticeModifications.Stairs
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Abacus.Plate

/-! Bare abaci: eventual eligibility for any sensor covering all sufficiently wide widths. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open _root_.CategoryTheory DG
open LatticeModifications PIT Supply Cuisine Emission

variable {I : Type} {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Theme I}
variable (x : Years K S) (U : UFrame I) (c : Seal.Mode) (F : Face) (m : S.Records)
variable {Z : Type}

open Probe _root_.Filter Lab

def Broad (F : Face) (wide : Qty → Prop) : Prop :=
  ∃ b : F → ℚ, ∀ q, F.White q → (∀ i : F, b i < q i) → wide q

variable {x U F m}
variable {σ : Type} [Fintype σ] {d : σ → ℕ}
  {a : Wheel x m d} {s : Stencil σ F}

theorem Broad.eventually {wide} (broad : Broad F wide)
    (cal : a.ruler.Calibrated (program x U F m).edict s)
    (ent : s.route.Enters (orthant σ) F.cone)
    {b} (prod : (program x U F m).Production F.cone b)
    (v : seed x U F m) :
    ∀ᶠ t in probeHigh d, (a.roll (program x U F m)).live v t ∧ far x U F m wide a v t := by
  have live : ∀ᶠ t in probeHigh d, (a.roll (program x U F m)).live v t := by
    refine (prod.toStocked.high cal.pencil ent v).mono fun t h => (Abacus.live_iff ..).mpr ?_
    exact (Abacus.live_iff (a.reset (program x U F m)) _ _ _).mp h
  obtain ⟨l,hl⟩ := broad
  let q := (a.start (program x U F m) v).tag.width
  let dlt := qr (l - F.pack q)
  rw [probeHigh,eventually_map] at *
  filter_upwards [live, s.label_high ent dlt] with t h bh
  refine ⟨h,hl _ h (fun i => ?_)⟩
  have lab : F.pack (a.ruler.tag (bundle d t)).width = s.label t := cal.label t
  change l i < q i + _
  rw [← lab] at bh
  apply sub_lt_iff_lt_add'.mp
  apply Rat.cast_lt (K := ℝ) |>.mp
  exact sub_pos.mp (bh i)

omit [Serre.Available] in
theorem marked_swell {M : Machine I} {D : Type} {s : Station I} {p : Sheet M.N D}
    {n} (h : PIT.Marked (M := M) s n p) (w : s.F.White p.tag.width) :
    ∃ c, Swell M s p.tag.width p.box p.tag.year n c :=
  ⟨_, ⟨⟨h.approaches,h.allowed,h.term⟩,h.regular,h.badge,h.mass⟩, w,
    tendsto_bounded h.mass (.of_forall fun i =>
      mul_nonneg (weight_nonneg ..) (s.unit_pos _ i).le)⟩

variable {G : Graph} {f : G.Map (program x U F m).seeds}

omit [Fintype σ] in
theorem swell {b} (prod : (program x U F m).Production F.cone b)
    (run : a.ruler.Accepts (program x U F m).edict)
    {r} (place : a.Placed (program x U F m) r f)
    (v : G.Obj) {t}
    (h : (a.roll (program x U F m)).live (f.obj v) t) :
    let p := a.plate (program x U F m) (f.obj v) t
    ∃ c, Swell (x.machine m) (m.station U F) p.tag.width p.box p.tag.year a.stamp.mark c :=
  marked_swell (place.marked prod.toSetup run v t) h

/-- Every seed endomorphism edge acts uniquely on a bearing sensor. -/
theorem Bears.edge_loop [CastLaw] [CanvasLaw]
    {c : Seal.Mode} {v : seed x U F m}
    {J J' : (x.venue U c F m).C.Obj}
    {u : (showSeed x U c F m).obj v ⟶ J} {u' : (showSeed x U c F m).obj v ⟶ J'}
    [GeneralizedBooleanAlgebra Z] {R : Recipe U (x.lamp m) Z} {wide} {z : Z}
    (h : Bears x U c F m wide R z v u) (h' : Bears x U c F m wide R z v u')
    {fee} (good : R.Good (m.station U F) wide fee) (broad : Broad F wide)
    {b} (prod : (program x U F m).Production F.cone b)
    {l : Ruler (x.machine m) Idle (Line ℚ d)}
    (cal : l.Calibrated (program x U F m).edict s)
    (cov : s.Covers F.cone) (ent : s.route.Enters (orthant σ) F.cone)
    (e : (program x U F m).seeds.edge v v) :
    ∃! g, u ≫ g = (showSeed x U c F m).map e ≫ u' := by
  let a := Abacus.mk (program x U F m).stamp l
  refine h.abacus_edge h' prod cal cov e
    ((broad.eventually (a := a) cal ent prod v).mono ?_)
  rintro t ⟨live, w⟩
  refine ⟨live,w,live,w,?_⟩
  obtain ⟨_,sw⟩ := swell (a := a) prod cal.accepts
    (Abacus.placed_reset (a := a) prod.toSetup cal.accepts (.id _)) v live
  exact good.sends w sw w sw le_rfl (.of_forall fun _ => le_rfl)
    ((a.stroke _ e t).tape (x.viewer m).mask) z

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
