module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.ComparatorSACStock
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Full
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Encoding
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Narrow

/-! Stock from joint wires; sensor and entropy laws. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC

open BSD

open _root_.CategoryTheory CategoryTheory Limits

attribute [local instance 2000] Preorder.smallCategory

/-! ## Expressions in implementation flags -/

section

variable {M : Type*}

def Expr.term : Expr M → P2.Term M
  | .atom m => .atom m
  | .const c => .const c
  | .shift e c => .shift e.term c
  | .scale e c _ => .scale e.term c
  | .inf e f => .inf e.term f.term
  | .add e f => .add e.term f.term

variable {C : Type 1} [SmallCategory C] [Abelian C] [MonoidalCategory C]
  [SharedCat.TensorExact C] [SharedCat.Length C]
  [SharedCat.Length.Multiplicative C] [SharedCat.Length.Complete C]
variable {X : C} (v : M → P2.Score (Subobject X))

lemma Expr.weak_level (e : Expr M) :
    e.weak (fun m => (v m).level) = (e.term.eval v).level := by
  induction e with
  | atom | const => rfl
  | shift e c ih => funext; rw [weak, ih]; rfl
  | scale e c hc ih =>
    funext
    rw [weak, ih, term, P2.Term.eval, P2.Score.level_scale _ hc]
  | inf e f ih ik => funext; rw [weak, ih, ik]; rfl
  | add e f ih ik =>
    funext
    simp_rw [weak, ih, ik]
    exact (P2.Score.level_add ..).symm

lemma Expr.strict_level (e : Expr M) (t) :
    e.strict (fun m => (v m).level) t = (e.term.eval v).strict t := by
  rw [Expr.strict, Expr.weak_level]
  rfl


def asExpr : P2.Term M → Expr M
  | .atom m => .atom m
  | .const c => .const c
  | .shift e c => .shift (asExpr e) c
  | .scale e c => if h : 0 < c then .scale (asExpr e) c h else .const 0
  | .inf e f => .inf (asExpr e) (asExpr f)
  | .add e f => .add (asExpr e) (asExpr f)

omit [MonoidalCategory C] [SharedCat.TensorExact C] [SharedCat.Length.Multiplicative C] in
theorem asExpr_eval (e : P2.Term M) : (asExpr e).term.eval v = e.eval v := by
  induction e with
  | atom | const => rfl
  | shift e c ih => simp [asExpr, Expr.term, ih]
  | scale e c ih =>
    by_cases hc : 0 < c
    · simp [asExpr, Expr.term, hc, ih]
    · rw [P2.Term.eval, P2.Score.scale_of_nonpos _ (not_lt.mp hc), asExpr, _root_.dite_eq_right hc]; rfl
  | inf e f ih ik | add e f ih ik => simp [asExpr, Expr.term, ih, ik]

private theorem isSensor_iff (x : Subobject X) :
    (∀ ε : ℝ, 0 < ε → ∃ e : Expr M, ∃ t,
      gap x (e.weak (fun m => (v m).level) t) < ε ∨
      gap x (e.strict (fun m => (v m).level) t) < ε) ↔ P2.IsSensor v x := by
  constructor
  · intro h
    apply (P2.IsSensor.isClosed v).closure_subset
    refine Metric.mem_closure_iff.mpr fun ε hε => ?_
    obtain ⟨e,t,hlt|hlt⟩ := h ε hε
    · rw [Expr.weak_level] at hlt
      exact ⟨_, P2.IsSensor.level _ e.term t, hlt⟩
    · rw [Expr.strict_level] at hlt
      exact ⟨_, P2.IsSensor.strict _ e.term t, hlt⟩
  · intro h ε hε
    obtain ⟨e,hlt⟩ := h.approx hε
    refine ⟨asExpr e,0,.inl ?_⟩
    rw [Expr.weak_level,asExpr_eval]
    exact hlt

end

/-! ## Stock given a joint wire and a selection -/

abbrev Bookmarks := (s : Slot) × s.P.Point

def Tickets.send (r : Tickets) (x : Bookmarks) : P2.JetIndex :=
  ⟨r.slot x.1, r.mark _ x.2⟩

variable {u : P2.Factorial} (J : P2.Joint u) (r : Tickets)


abbrev selected (p : P2.Pole) (x : Bookmarks) := J.j p (r.send x)

def jets : Jets (wire J.W) where
  level p s x := (selected J r (poles p) ⟨s,x⟩).level
  antitone _ _ _ := P2.Score.antitone _
  left _ _ _ := P2.Score.left _
  full _ _ _ := (P2.Score.const_le_iff _).mp (J.nonneg _ _)
  bound p s x t ht := by
    have hcast : ((r.send ⟨s,x⟩).1.a : ℝ) < t := by
      simpa [Tickets.send, r.aperture]
    exact bot_unique ((P2.Score.level_le_strict _ hcast).trans
      ((P2.Score.le_const_iff _).mp (J.upper _ _)).le)
  restricts h _ _ _ := J.restricts.pull (poles_mono h) _ _

abbrev stockOf : Stock weights := stock J.W J.standard (jets J r)

/-! ## Sensors are exactly internal sensors after selection -/

def test : TestLabel → P2.Cell ⊕ Bookmarks := Sum.map cells id

lemma test_surjective : Function.Surjective test := by
  rintro (c|x)
  · obtain ⟨c,rfl⟩ := cells_surjective c
    exact ⟨.inl c,rfl⟩
  · exact ⟨.inr x,rfl⟩

-- For definality of finite tensor notation.
set_option smartUnfolding false

section

variable {C : Type 1} [SmallCategory C] [Abelian C] [MonoidalCategory C]
  [SharedCat.TensorExact C] [SharedCat.Length C]
  [SharedCat.Length.Multiplicative C] [SharedCat.Length.Complete C]
  {W : P2.Wire C}

/-- A family of implementation flags agreeing with the jet system. -/
def Backed (j : Jets (wire W))
    (b : ∀ p, Bookmarks → P2.Score (Subobject (W.obj p))) : Prop :=
  ∀ p s x, j.level p s x = (b (poles p) ⟨s,x⟩).level

namespace Backed

variable {j : Jets (wire W)} {b : ∀ p, Bookmarks → P2.Score (Subobject (W.obj p))}
variable (hb : Backed j b) (hw : W.Standard)
include hb hw

lemma probe (p : Pole) (m : TestLabel) (t) :
    probe j p m t =
      (W.readout (poles p) (b (poles p)) (test m)).level t := by
  cases m with
  | inr => exact congrFun (hb ..) t
  | inl c =>
    rw [SAC.probe, lower_eq]
    exact (W.cut_congr _ _ (by rw [Drop.pole, map_smul, poles_cell])).trans
      (((hw.below _).depth_level (cells c).pole_pos t).symm)

theorem sensor [SymmetricCategory C] {I : Type} [Finite I] (d : I → Pole)
    (x : Subobject (rectangle (wire W) d)) :
    Sensor j d x ↔
      P2.IsSensor (W.onRect b (fun i => poles (d i))) x := by
  let impl := W.onRect b (fun i => poles (d i))
  let topics (m : I × TestLabel) := impl (m.1, test m.2)
  have cylinder_eq : cylinder j d = fun m => (topics m).level := by
    funext m t
    rw [cylinder, hb.probe hw]
    rfl
  have he : P2.IsSensor topics x ↔ P2.IsSensor impl x := by
    constructor
    · exact P2.IsSensor.of_reindex _ (fun m : I × TestLabel => (m.1, test m.2))
    · intro h
      apply h.transfer
      rintro ⟨i,c⟩
      obtain ⟨a,rfl⟩ := test_surjective c
      exact P2.Readable.atom _ (i,a)
  refine Iff.trans ?_ he
  rw [Sensor, cylinder_eq]
  exact isSensor_iff topics x

theorem closure [Linear ℚ C] [SymmetricCategory C] (hr : W.Restricts b) :
    SensorClosure (stock W hw j) where
  top _ _ d := (hb.sensor hw ..).mpr (.top _)
  bot _ _ d := (hb.sensor hw ..).mpr (.bot _)
  inf d _ _ hx hy := (hb.sensor hw ..).mpr
    (.inf ((hb.sensor hw ..).mp hx) ((hb.sensor hw ..).mp hy))
  sInf d s hs := by
    change Sensor j d (sInf s)
    rw [sInf_eq_iInf']
    exact (hb.sensor hw ..).mpr (.iInf fun x => (hb.sensor hw ..).mp (hs _ x.property))
  push h _ hx :=
    (hb.sensor hw ..).mpr
      (((hb.sensor hw ..).mp hx).push_onRect hw.hasLengths hr (fun i => poles_mono (h i)))

end Backed
end

lemma backed_selected : Backed (jets J r) (selected J r) := fun _ _ _ => rfl

lemma probe_eq (p : Pole) (m : TestLabel) (t) :
    probe (jets J r) p m t =
      (J.W.readout (poles p) (selected J r (poles p)) (test m)).level t :=
  (backed_selected J r).probe J.standard p m t

variable {I : Type} [Finite I] (d : I → Pole)

theorem sensor_iff (x : Subobject (rectangle (wire J.W) d)) :
    Sensor (jets J r) d x ↔
      P2.IsSensor (J.W.onRect (selected J r) (fun i => poles (d i))) x :=
  (backed_selected J r).sensor J.standard d x

theorem sensor_imp {x : Subobject (rectangle (wire J.W) d)} (hx : Sensor (jets J r) d x) :
    P2.IsSensor (J.W.onRect J.j (fun i => poles (d i))) x := by
  refine ((sensor_iff ..).mp hx).transfer ?_
  rintro ⟨i,c|m⟩
  · have ha := P2.Readable.atom (J.W.onRect J.j (fun i => poles (d i))) (i,.inl c)
    rw [P2.Wire.onRect_inl] at ha ⊢
    exact ha
  · have ha := P2.Readable.atom (J.W.onRect J.j (fun i => poles (d i))) (i,.inr (r.send m))
    rw [P2.Wire.onRect_inr] at ha ⊢
    exact ha

/-- No internal sensors are lost in the specification, for a full joint. -/
theorem sensor_catalog (hf : J.Full) (d : I → Pole)
    (x : Subobject (rectangle (wire J.W) d)) :
    Sensor (jets J r) d x ↔ P2.IsSensor (J.W.onRect J.j (fun i => poles (d i))) x := by
  refine ⟨sensor_imp J r d, fun h => (sensor_iff ..).mpr (h.transfer ?_)⟩
  rintro ⟨i,c|⟨v,p⟩⟩
  · have ha := P2.Readable.atom (J.W.onRect (selected J r) (fun i => poles (d i))) (i,.inl c)
    rw [P2.Wire.onRect_inl] at ha ⊢
    exact ha
  · rw [P2.Wire.onRect_inr]
    by_cases hv : v.P.IsGeom
    · obtain ⟨s,rfl⟩ := r.hits v hv
      obtain ⟨p,rfl⟩ := (r.mark s).surjective p
      have ha := P2.Readable.atom (J.W.onRect (selected J r) (fun i => poles (d i)))
        (i,.inr ⟨s,p⟩)
      rw [P2.Wire.onRect_inr] at ha
      exact ha
    · rw [hf.dummy _ _ hv, P2.Score.cylinder_zero]
      exact .const _ _

theorem sensorClosure : SensorClosure (stockOf J r) :=
  (backed_selected J r).closure J.standard (J.restricts.reindex r.send)

theorem entropyLaw : EntropyLaw (jets J r) := by
  intro I _ _ d S _ x hx
  exact (J.entropy _).sectors x (fun i => sensor_imp J r _ (hx i))

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC
