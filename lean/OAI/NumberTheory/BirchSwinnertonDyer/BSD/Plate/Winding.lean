module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Low
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.CircleMark

/-!
# Winding class of a marked circle
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Plate.CircleMark
open Sing
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  (c : CircleMark X)
  {M N : Type} [AddCommGroup M] [AddCommGroup N]
  {R : Type} [CommRing R]

lemma winding_ext {a b : Betti X M} (ha : (Betti X M).Deg 1 a)
    (hb : (Betti X M).Deg 1 b) (h : evalLoop c.loop a = evalLoop c.loop b) :
    a = b := by
  have := c.pathConnectedSpace
  apply evalLoop_ext c.base ha hb
  intro γ
  obtain ⟨n,rfl⟩ := c.loop_zpow_bijective.surjective γ
  rw [evalLoop_zpow, evalLoop_zpow, h]

private lemma exists_wind (m : M) :
    ∃ a : Betti X M, (Betti X M).Deg 1 a ∧ evalLoop c.loop a = m := by
  have := c.pathConnectedSpace
  let u : Multiplicative ℤ →* Multiplicative M :=
    AddMonoidHom.toMultiplicative (zmultiplesHom M m)
  obtain ⟨a,ha,he⟩ := (existsUnique_loopHom (u.comp
    c.fundamentalGroup.symm.toMonoidHom)).exists
  refine ⟨a,ha,?_⟩
  change loopHom c.base a (c.fundamentalGroup (.ofAdd 1)) = .ofAdd m
  rw [he, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
  exact one_zsmul m


/-- Winding class with prescribed value. -/
def wind : M →+ Betti X M where
  toFun m := (c.exists_wind m).choose
  map_zero' := c.winding_ext (c.exists_wind 0).choose_spec.1 (DG.deg_zero ..)
    ((c.exists_wind 0).choose_spec.2.trans (map_zero _).symm)
  map_add' m n := c.winding_ext (c.exists_wind _).choose_spec.1
    ((c.exists_wind m).choose_spec.1.add (c.exists_wind n).choose_spec.1)
    (by rw [map_add, (c.exists_wind m).choose_spec.2, (c.exists_wind n).choose_spec.2,
      (c.exists_wind _).choose_spec.2])

lemma deg_wind (m : M) : (Betti X M).Deg 1 (c.wind m) :=
  (c.exists_wind m).choose_spec.1

lemma evalLoop_wind (m : M) : evalLoop c.loop (c.wind m) = m :=
  (c.exists_wind m).choose_spec.2

lemma bCoeff_wind (u : M →+ N) (m) :
    bCoeff X u (c.wind m) = c.wind (u m) :=
  c.winding_ext ((bCoeff X u).deg₀ (c.deg_wind _)) (c.deg_wind _)
    (by rw [evalLoop_bCoeff, evalLoop_wind, evalLoop_wind])

lemma wind_smul [Module R M] (r : R) (m : M) :
    c.wind (r • m) = r • c.wind m := by
  rw [← bCoeff_scale, bCoeff_wind]; rfl

lemma wind_evalLoop {a : Betti X M} (ha : (Betti X M).Deg 1 a) :
    c.wind (evalLoop c.loop a) = a :=
  c.winding_ext (c.deg_wind _) ha (c.evalLoop_wind _)


/-- Positive winding class of a marked circle. -/
def winding (R : Type) [CommRing R] : Betti X R := c.wind 1

lemma deg_winding : (Betti X R).Deg 1 (c.winding R) := c.deg_wind 1

lemma evalLoop_winding : evalLoop c.loop (c.winding R) = 1 := c.evalLoop_wind 1

lemma evalLoop_turnPath (n : ℤ) :
    evalLoop (.mk (c.turnPath n)) (c.winding R) = n := by
  rw [← c.loop_zpow, evalLoop_zpow, evalLoop_winding, zsmul_eq_mul, mul_one]

lemma winding_ne_zero [Nontrivial R] : c.winding R ≠ 0 := by
  intro h
  apply one_ne_zero (α := R)
  rw [← c.evalLoop_winding, h, map_zero]

lemma smul_winding (r : R) : r • c.winding R = c.wind r := by
  rw [winding, ← wind_smul, smul_eq_mul, mul_one]

lemma smul_winding_injective :
    Function.Injective (fun r : R ↦ r • c.winding R) := by
  intro x y e
  simp only [smul_winding] at e
  rw [← c.evalLoop_wind x, ← c.evalLoop_wind y, e]

lemma evalLoop_smul_winding {a : Betti X R} (ha : (Betti X R).Deg 1 a) :
    evalLoop c.loop a • c.winding R = a := by
  rw [smul_winding, c.wind_evalLoop ha]

lemma bCoeff_winding {S : Type} [CommRing S] (u : R →+* S) :
    bCoeff X u.toAddMonoidHom (c.winding R) = c.winding S := by
  rw [winding, winding, bCoeff_wind]
  exact congrArg c.wind (map_one u)


/-- Read a pullback from its behavior on a loop. -/
lemma evalLoop_bPull_of_turn (d : CircleMark Y) {f : X → Y} (hf : Continuous f)
    (n : ℤ) (h : ∀ t, f (c.turnPath 1 t) = d.turnPath n t) (a : Betti Y M) :
    evalLoop c.loop (bPull hf M a) = n • evalLoop d.loop a := by
  have e : f c.base = d.base := by simpa using h 0
  have hp : (c.turnPath 1).map hf = (d.turnPath n).cast e e :=
    Path.ext (funext h)
  rw [evalLoop_bPull]
  change evalLoop (.mk ((c.turnPath 1).map hf)) _ = _
  rw [hp]
  change evalLoop ((PathQ.mk _).cast e e) _ = _
  rw [evalLoop_cast, ← d.loop_zpow, evalLoop_zpow]

lemma bPull_wind_of_turn (d : CircleMark Y) {f : X → Y} (hf : Continuous f)
    (n : ℤ) (h : ∀ t, f (c.turnPath 1 t) = d.turnPath n t) (m : M) :
    bPull hf M (d.wind m) = n • c.wind m := by
  rw [← map_zsmul]
  apply c.winding_ext ((bPull hf M).deg₀ (d.deg_wind _)) (c.deg_wind _)
  rw [c.evalLoop_bPull_of_turn d hf n h, evalLoop_wind, evalLoop_wind]


lemma bPull_winding_of_turn (d : CircleMark Y) {f : X → Y} (hf : Continuous f)
    (n : ℤ) (h : ∀ t, f (c.turnPath 1 t) = d.turnPath n t) :
    bPull hf R (d.winding R) = n • c.winding R :=
  c.bPull_wind_of_turn d hf n h _

lemma bPull_winding (d : CircleMark Y) {f : X → Y} (hf : Continuous f)
    (h : ∀ z, f (c.run z) = d.run z) :
    bPull hf R (d.winding R) = c.winding R := by
  rw [c.bPull_winding_of_turn d hf 1 (fun _ ↦ h _), one_smul]

lemma circle_pow_winding (m : ℕ) :
    bPull (X := Circle) (continuous_id'.pow m) R (circle.winding R) =
      m • circle.winding R := by
  rw [circle.bPull_winding_of_turn circle _ (m:ℤ), natCast_zsmul]
  intro t; exact (by simpa using (turn_zpow (m:ℤ) t).symm : turn 1 t ^ m = _)

end BSD.Plate.CircleMark

namespace BSD.Plate.Sing

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {M : Type} [AddCommGroup M]

private lemma evalPush_eq {f f' : X → Y} (hf : Continuous f) (hf' : Continuous f')
    (e : f = f') {x y : X} (p : PathQ x y) (c : Co Y M) (hc : (Co Y M).Cycle c) :
    evalPath (p.push hf) c hc = evalPath (p.push hf') c hc := by
  subst f'; rfl

lemma evalPath_deck [SimplyConnectedSpace X] {f : X → Y} (hf : Continuous f)
    {g : X → X} (hg : Continuous g) (hw : ∀ x, f (g x) = f x)
    {x y} (p : PathQ x (g x)) (q : PathQ y (g y)) (c : Co Y M) (hc : (Co Y M).Cycle c) :
    evalPath (p.push hf) c hc = evalPath (q.push hf) c hc := by
  let r := PathQ.some x y
  have e : evalPath ((p.trans (r.push hg)).push hf) c hc =
      evalPath ((r.trans q).push hf) c hc := by
    rw [Subsingleton.elim (p.trans _) (r.trans q)]
  erw [PathQ.push_trans, PathQ.push_trans, evalPath_trans, evalPath_trans,
    ← PathQ.push_comp, evalPush_eq (hf.comp hg) hf (funext hw), add_comm] at e
  exact add_left_cancel e


private lemma evalPath_comp_path {f : X → Y} (hf : Continuous f)
    {x y u v} (p : Path x y) (q : Path u v) (h : ∀ t, f (p t) = q t)
    (c : Co Y M) (hc : (Co Y M).Cycle c) :
    evalPath (.mk q) c hc = evalPath ((PathQ.mk p).push hf) c hc := by
  obtain rfl : f x = u := by simpa using h 0
  obtain rfl : f y = v := by simpa using h 1
  obtain rfl : p.map hf = q := Path.ext (funext h)
  rfl

lemma evalLoop_lifts [SimplyConnectedSpace X] {f : X → Y} (hf : Continuous f)
    {g : X → X} (hg : Continuous g) (hw : ∀ x, f (g x) = f x)
    {u v} (p : Path u u) (q : Path v v)
    {x} (p' : Path x (g x)) (hp : ∀ t, f (p' t) = p t)
    {y} (q' : Path y (g y)) (hq : ∀ t, f (q' t) = q t)
    (a : Betti Y M) :
    evalLoop (.mk p) a = evalLoop (.mk q) a := by
  obtain ⟨c,hc,rfl⟩ := DG.exists_cl _ a
  rw [evalLoop_cl, evalLoop_cl, evalPath_comp_path hf _ _ hp, evalPath_comp_path hf _ _ hq]
  exact evalPath_deck hf hg hw _ _ _ _

end BSD.Plate.Sing

end OAI.NumberTheory.BirchSwinnertonDyer
