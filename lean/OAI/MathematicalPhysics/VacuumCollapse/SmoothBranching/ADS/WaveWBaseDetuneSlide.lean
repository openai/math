module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab.WBaseDetuneAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcLimits

/-!
# Locality of field operators and time translation

We work over the zoom field. No regularity required; differentiation,
even when ill-behaved, is a local operation.

* `Slide x y f g`: equality of germs after aligning the centers.
  In the main applications `x` and `y` differ just by a time translation.
* `Lab.MatchAt ...`: same, after sampling along orbits.

These predicates support a number of operations (see their namespaces).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

public section

open ZoomCalc Ext Filter
open scoped Matrix

@[expose] def Slide {X A : Type} [AddCommGroup X] [Prices X]
    (x y : X) (f g : X → A) : Prop :=
  ∀ᶠ u in nhdsZ 0, f (x+u) = g (y+u)

namespace Slide

/-! ## Basic calculus -/

section
variable {X A B C : Type} [AddCommGroup X] [Prices X]
variable {x y : X} {f f' : X → A} {g g' : X → B}

theorem const (a : A) : Slide x y (fun _ => a) (fun _ => a) :=
  Eventually.of_forall fun _ => rfl

theorem map (h : Slide x y f f') (F : A → B) :
    Slide x y (fun u => F (f u)) (fun u => F (f' u)) :=
  h.mono fun _ => congrArg F

theorem map₂ (h : Slide x y f f') (k : Slide x y g g') (F : A → B → C) :
    Slide x y (fun u => F (f u) (g u)) (fun u => F (f' u) (g' u)) :=
  (h.and k).mono fun _ e => congrArg₂ F e.1 e.2

theorem pair (h : Slide x y f f') (k : Slide x y g g') :
    Slide x y (fun u => (f u, g u)) (fun u => (f' u, g' u)) :=
  h.map₂ k _

variable [PriceGroup X]

theorem eq (h : Slide x y f f') : f x = f' y := by
  simpa only [add_zero] using of_eventually_nhdsZ h

private theorem add_tendsto (x : X) : Tendsto (x + ·) (nhdsZ 0) (nhdsZ x) := by
  simpa only [add_zero] using ((LimZ.const x).add (LimZ.id (x := 0))).tendsto

theorem eventually (h : Slide x y f f') :
    ∀ᶠ u in nhdsZ 0, Slide (x+u) (y+u) f f' := by
  filter_upwards [eventually_eventually_nhdsZ h] with u hu
  filter_upwards [(add_tendsto u).eventually hu] with v hv
  simpa only [add_assoc] using hv

theorem same : Slide x x f f' ↔ f =ᶠ[nhdsZ x] f' := by
  constructor
  · intro h
    have t : Tendsto (· - x) (nhdsZ x) (nhdsZ 0) := by
      simpa only [sub_self] using ((LimZ.id (x := x)).sub (.const x)).tendsto
    filter_upwards [t.eventually h] with _ e
    simpa using e
  · exact (add_tendsto x).eventually

variable [Zoom] [Module K X] [PriceSMul K X] [PriceFinite X]
variable [AddCommGroup A] [SMul K A] [Prices A] [PriceGroup A]

theorem dif (h : Slide x y f f') (v : X) : difZ f x v = difZ f' y v := by
  have t : Tendsto (fun t : K => t • v) (nhdsZ 0) (nhdsZ 0) := by
    simpa only [zero_add] using (limZ_line 0 v).tendsto
  exact difZ_congr_line (t.eventually h)

theorem dif_field (h : Slide x y f f') (v : X) :
    Slide x y (fun u => difZ f u v) (fun u => difZ f' u v) :=
  h.eventually.mono fun _ e => e.dif v

end

variable [Zoom]

section
variable {x y : K} {f f' : K → K}

theorem coeff (h : Slide x y f f') (n : ℕ) : Cal.coeff n f x = Cal.coeff n f' y := by
  have s : Slide x y (Cal.dot^[n] f) (Cal.dot^[n] f') := by
    induction n with
    | zero => exact h
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact ih.dif_field 1
  rw [Cal.coeff, Cal.coeff, s.eq]

theorem coeffM {ι κ : Type} {g g' : K → Matrix ι κ K} (h : Slide x y g g') (n : ℕ) :
    Cal.coeffM n g x = Cal.coeffM n g' y :=
  Matrix.ext fun i j => (h.map (fun m => m i j)).coeff n

end

/-! ## Spacetime -/

open WAction Ext.EE.Spot

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {x y : ι → K} {z z' μ μ' : (ι → K) → K}
variable {a b : (ι → K) → ι → K} {g g' h h' k k' l l' : Tensor ι K K}

theorem dm (e : Slide x y g g') :
    Slide x y (EE.Spot.dm g) (EE.Spot.dm g') :=
  e.eventually.mono fun _ s => funext fun _ =>
    Matrix.ext fun i j => (s.map (fun m => m i j)).dif _

theorem ddm (e : Slide x y g g') :
    Slide x y (EE.Spot.ddm g) (EE.Spot.ddm g') :=
  e.eventually.mono fun _ s => funext fun i => funext fun j =>
    congrFun (s.dm.map (· j)).dm.eq i

theorem dv (e : Slide x y a b) :
    Slide x y (EE.Spot.dv a) (EE.Spot.dv b) :=
  e.eventually.mono fun _ s => funext fun _ => funext fun i => (s.map (· i)).dif _

theorem dz (e : Slide x y z z') :
    Slide x y (WAction.dz K z) (WAction.dz K z') :=
  e.eventually.mono fun _ s => funext fun _ => s.dif _

theorem ddz (e : Slide x y z z') :
    Slide x y (WAction.ddz K z) (WAction.ddz K z') :=
  e.eventually.mono fun _ s =>
    Matrix.ext fun _ j => (s.dz.map (· j)).dif _

omit [Fintype ι] [DecidableEq ι] in
theorem phys (eg : Slide x y g g') (ez : Slide x y z z') :
    Slide x y (WAction.phys z g) (WAction.phys z' g') :=
  ez.map₂ eg fun t m => (t^2)⁻¹ • m

theorem vol (e : Slide x y g g') :
    Slide x y (EE.Spot.vol g) (EE.Spot.vol g') :=
  e.map (fun m => Cal.rt m.det)

theorem christ (e : Slide x y g g') :
    Slide x y (EE.Spot.christ g) (EE.Spot.christ g') :=
  e.map₂ e.dm fun m => EE.christ m⁻¹

theorem lie (ea : Slide x y a b) (eg : Slide x y g g') :
    Slide x y (lieCov a g) (lieCov b g') := by
  filter_upwards [ea, ea.dv, eg, eg.dm] with _ A B G H
  rw [lieCov, lieCov, A, B, G, H]

theorem jet (eg : Slide x y g g') : Slide x y (WAction.jet g) (WAction.jet g') :=
  eg.pair (eg.dm.pair eg.ddm)

theorem wjet (eg : Slide x y g g') (ez : Slide x y z z') :
    Slide x y (WAction.wjet z g) (WAction.wjet z' g') := by
  filter_upwards [ez, ez.dz, ez.ddz, eg.jet] with _ Z D F G
  rw [WAction.wjet, WAction.wjet, Z, D, F, G]

theorem data (eg : Slide x y g g') (ez : Slide x y z z') (eμ : Slide x y μ μ') :
    Slide x y (WAction.data z μ g) (WAction.data z' μ' g') :=
  (eg.wjet ez).pair ((eg.map (·⁻¹)).pair eμ)

section
variable (eg : Slide x y g g') (ez : Slide x y z z') (eμ : Slide x y μ μ')
variable (eh : Slide x y h h') (ek : Slide x y k k') (el : Slide x y l l')
variable (o : Kind)
include eg ez

include eμ in
theorem T : Slide x y (WAction.T o z μ g) (WAction.T o z' μ' g') :=
  (eg.data ez eμ).map (Raw.T o)

include eh

include eμ in
theorem dT : Slide x y (WAction.dT o z μ g h) (WAction.dT o z' μ' g' h') :=
  (eg.data ez eμ).map₂ (eh.wjet ez) (Raw.dT o)

include eμ ek in
theorem d2T : Slide x y (WAction.d2T o z μ g h k) (WAction.d2T o z' μ' g' h' k') := by
  filter_upwards [eg.data ez eμ, eh.wjet ez, ek.wjet ez] with _ G H I
  rw [WAction.d2T, WAction.d2T, G, H, I]

include eμ ek el in
theorem d3T : Slide x y (WAction.d3T o z μ g h k l) (WAction.d3T o z' μ' g' h' k' l') := by
  filter_upwards [eg.data ez eμ, eh.wjet ez, ek.wjet ez, el.wjet ez] with _ G H I L
  rw [WAction.d3T, WAction.d3T, G, H, I, L]

theorem divC : Slide x y (WAction.divC z g h) (WAction.divC z' g' h') := by
  filter_upwards [ez, ez.dz, eg, eg.christ, eh, eh.dm] with _ Z D G C H I
  unfold WAction.divC divCov
  rw [Z, D, G, C, H, I]

theorem divB : Slide x y (WAction.divB z g h) (WAction.divB z' g' h') := by
  filter_upwards [ez, ez.dz, eg, eg.christ, eh, eh.dm] with _ Z D G C H I
  unfold WAction.divB divDen
  rw [Z, D, G, C, H, I]

omit ez
include eμ

theorem boundary : Slide x y (EE.Spot.boundary μ g h) (EE.Spot.boundary μ' g' h') := by
  filter_upwards [eμ, eg, eg.dm, eh, eh.dm] with _ M G D H I
  unfold EE.Spot.boundary
  rw [M, G, D, H, I]

include ek in
theorem green : Slide x y (WAction.green μ g h k) (WAction.green μ' g' h' k') := by
  filter_upwards [eμ, eg, eg.jet, eh.jet, ek.jet] with _ M G D H I
  unfold WAction.green
  rw [M, G, D, H, I]

end

/-! ## Skin -/

section
variable (eg : Slide x y g g') (ea : Slide x y a b) (eμ : Slide x y μ μ')
variable (eh : Slide x y h h') (ek : Slide x y k k')
include eg ea

theorem w : Slide x y (Skin.w g a) (Skin.w g' b) := by
  filter_upwards [eg, ea] with _ A B
  unfold Skin.w
  rw [A, B]

theorem tangent : Slide x y (Skin.tangent g a) (Skin.tangent g' b) := by
  filter_upwards [eg, ea, eg.w ea] with _ A B C
  unfold Skin.tangent Skin.lsq
  rw [A, B, C]

theorem second : Slide x y (Skin.second g a) (Skin.second g' b) := by
  filter_upwards [eg.christ, ea, ea.dv] with _ A B C
  unfold Skin.second nablaCov
  rw [A, B, C]

include eμ in
theorem mom : Slide x y (Skin.mom μ g a) (Skin.mom μ' g' b) := by
  filter_upwards [eμ, eg.tangent ea, eg.second ea] with _ A B C
  unfold Skin.mom Skin.meanNum
  rw [A, B, C]

include eμ eh in
theorem corner : Slide x y (Skin.corner μ g a h) (Skin.corner μ' g' b h') := by
  filter_upwards [eμ, eg.tangent ea, eg.w ea, eh] with _ A B C D
  unfold Skin.corner
  rw [A, B, C, D]

include eh in
theorem dTangent : Slide x y (Skin.dTangent g a h) (Skin.dTangent g' b h') := by
  filter_upwards [eg.tangent ea, eh] with _ A B
  unfold Skin.dTangent
  rw [A, B]

include eh in
theorem dSecond : Slide x y (Skin.dSecond g a h) (Skin.dSecond g' b h') := by
  filter_upwards [eg, eh, ea, eg.dm, eh.dm] with _ A B C D E
  unfold Skin.dSecond linChrist
  rw [A, B, C, D, E]

include eh in
theorem dMeanNum : Slide x y (Skin.dMeanNum g a h) (Skin.dMeanNum g' b h') := by
  filter_upwards [eg.tangent ea, eg.second ea, eg.dTangent ea eh, eg.dSecond ea eh] with _ A B C D
  unfold Skin.dMeanNum
  rw [A, B, C, D]

omit ea in
include eμ eh in
theorem dVol : Slide x y (Skin.dVol μ g h) (Skin.dVol μ' g' h') := by
  filter_upwards [eμ, eg, eh] with _ A B C
  unfold Skin.dVol
  rw [A, B, C]

include eh in
theorem dWVec : Slide x y (Skin.dWVec g a h) (Skin.dWVec g' b h') := by
  filter_upwards [eg, eh, ea] with _ A B C
  unfold Skin.dWVec
  rw [A, B, C]

include eμ eh ek in
theorem dCorner : Slide x y (Skin.dCorner μ g a h k) (Skin.dCorner μ' g' b h' k') := by
  filter_upwards [eμ, ek, eg.w ea, eg.tangent ea, eg.dTangent ea eh, eg.dWVec ea eh,
    eg.corner ea (eg.dVol eμ eh) ek] with _ A B C D E F G
  unfold Skin.dCorner
  rw [A, B, C, D, E, F, G]

include eμ eh in
theorem dMom : Slide x y (Skin.dMom μ g a h) (Skin.dMom μ' g' b h') := by
  filter_upwards [eμ, eg.tangent ea, eg.second ea, eg.dTangent ea eh, eg.dSecond ea eh,
    eg.dMeanNum ea eh, eg.mom ea (eg.dVol eμ eh)] with _ A B C D E F G
  unfold Skin.dMom Skin.meanNum
  rw [A, B, C, D, E, F, G]

end

end Slide

namespace Slide

/-! ## FG collar and wall -/

open Collar

variable [Zoom]
variable {x x' : KV 4} {t t' : K} {v : KV 3}
variable {A : Type} {f f' : KV 4 → A}
variable {g g' h h' : FG.Disk K K}

/-- Compare fields depending only on space. -/
theorem spatial (e : space x = space x') (F : KV 3 → A) :
    Slide x x' (fun q => F (space q)) (fun q => F (space q)) :=
  Eventually.of_forall fun u => congrArg F (congrArg (· + space u) e)

theorem z (e : space x = space x') : Slide x x' kZ kZ :=
  spatial e (fun v => KSph.factor v - 1)

private theorem ray_lim (t : K) (v : KV 3) :
    LimZ (nhdsZ 0) (fun y => pt y t v) (put t v) := by
  have l : LimZ (nhdsZ (0 : K)) Collar.rad 1 := by
    have h := LimZ.id (x := (0 : K))
    have p := ((LimZ.const 2).sub h).mul (((LimZ.const 2).add h).inv (by norm_num))
    unfold Collar.rad
    simpa only [div_eq_mul_inv, add_zero, sub_zero, mul_inv_cancel₀ (two_ne_zero (α := K))] using p
  unfold pt
  have b : LimZ (nhdsZ (0 : K)) (fun y => Collar.rad y • v) v := by
    simpa only [one_smul] using l.smul (.const v)
  rw [limZ_pi_iff]
  intro i
  cases i using Fin.cases with
  | zero => exact .const _
  | succ i =>
    simp only [put_succ]
    exact b.apply i

private theorem offset (t t' a : K) (v w : KV 3) :
    put t' v + (put (t + a) w - put t v) = put (t' + a) w := by
  ext i
  cases i using Fin.cases <;> simp [put_succ]

private theorem pull {ι : Type} {F : Filter ι} {a : ι → K} {w : ι → KV 3}
    (e : Slide (put t v) (put t' v) f f')
    (l : LimZ F (fun i => put (t + a i) (w i)) (put t v)) :
    ∀ᶠ i in F, f (put (t + a i) (w i)) = f' (put (t' + a i) (w i)) := by
  have m := l.sub (.const (put t v))
  rw [sub_self] at m
  filter_upwards [m.tendsto.eventually e] with i h
  simpa only [offset] using h

theorem ray (e : Slide (put t v) (put t' v) f f') :
    Slide (0 : K) 0 (fun y => f (pt y t v)) (fun y => f' (pt y t' v)) := by
  apply same.mpr
  unfold pt EventuallyEq
  simpa only [add_zero] using pull (F := nhdsZ 0) (a := fun _ => 0) (w := fun y => Collar.rad y • v) e
    (by simpa only [pt, add_zero] using ray_lim t v)

theorem pack (e : Slide (put t v) (put t' v) g g') :
    Slide (0 : K) 0 (fun y => FG.pack g y t v) (fun y => FG.pack g' y t' v) := by
  filter_upwards [e.ray] with _ eq
  unfold FG.pack
  rw [eq]

theorem gamma (e : Slide (put t v) (put t' v) g g') :
    Slide (0 : K) 0 (fun y => FG.gamma g y t v) (fun y => FG.gamma g' y t' v) :=
  e.pack.map (fun m => m.submatrix Fin.succ Fin.succ)

theorem wall (e : Slide (put t v) (put t' v) g g') :
    FG.wall g t v = FG.wall g' t' v :=
  e.gamma.eq

theorem packCoef (e : Slide (put t v) (put t' v) g g') (n : ℕ) :
    FG.packCoef n g t v = FG.packCoef n g' t' v :=
  e.pack.coeffM n

theorem coef (e : Slide (put t v) (put t' v) g g') (n : ℕ) :
    FG.coef n g t v = FG.coef n g' t' v :=
  e.gamma.coeffM n

theorem strip {f f' : KV 4 → K} (e : Slide x x' f f') (p : space x = space x') (n : ℕ) :
    FG.strip n f x = FG.strip n f' x' := by
  have q : tail x = tail x' := p
  have zz : Collar.z x = Collar.z x' := (z p).eq
  unfold FG.strip
  rw [zz]
  split
  · rw [q]
    have s : Slide (put (x 0) (tail x')) (put (x' 0) (tail x')) f f' := by
      rw [put_tail (X := x'), ← q, put_tail]
      exact e
    exact s.ray.coeff n
  · rw [e.eq]

theorem stripM (e : Slide x x' g g') (p : space x = space x') (n : ℕ) :
    Slide x x' (FG.stripM n g) (FG.stripM n g') :=
  e.eventually.mono fun u h => Matrix.ext fun i j =>
    (h.map (fun m => m i j)).strip (congrArg (· + space u) p) n

theorem res {μ μ' : KV 4 → K} (e : Slide x x' g g') (p : space x = space x')
    (m : Slide x x' μ μ') :
    Slide x x' (FG.res μ g) (FG.res μ' g') :=
  (e.T (z p) m .den).stripM p 4

theorem dres {μ μ' : KV 4 → K} (e : Slide x x' g g') (p : space x = space x')
    (m : Slide x x' μ μ') (b : Slide x x' h h') :
    Slide x x' (FG.dres μ g h) (FG.dres μ' g' h') :=
  (e.dT (z p) m b .den).stripM p 4

private theorem negSch {b b' : KV 3 → KMat 3 3} (e : Slide v v b b') :
    FG.negSch b v = FG.negSch b' v := by
  unfold FG.negSch EE.Spot.ricci EE.Spot.scalar
  rw [e.eq, e.dm.eq, e.ddm.eq]

private theorem dNegSch {b b' c c' : KV 3 → KMat 3 3}
    (e : Slide v v b b') (l : Slide v v c c') :
    FG.dNegSch b c v = FG.dNegSch b' c' v := by
  unfold FG.dNegSch EE.Spot.linRicci EE.Spot.linScalar EE.Spot.scalar
  rw [e.eq, e.dm.eq, e.ddm.eq, l.eq, l.dm.eq, l.ddm.eq]

variable [Cal.ZoomTheory] [Collar.Theory]

private theorem chart_lim (p : v ⬝ᵥ v = 1) :
    LimZ (nhdsZ v) (fun w => put (t + (Collar.radius w - 1)) (Collar.unit w)) (put t v) := by
  let F := fun w => put (t + (Collar.radius w - 1)) (Collar.unit w)
  have hv : v ≠ 0 := by
    rintro rfl
    simp at p
  have n : Cal.niceV F v := by
    intro i
    cases i using Fin.cases with
    | zero =>
      exact (Cal.nice_const _).add ((Collar.nice_radius hv).sub (Cal.nice_const _))
    | succ i =>
      simpa only [F, put_succ] using Collar.nice_unit hv i
  have e : F v = put t v := by
    simp [F, Collar.radius_unit p, Collar.unit_eq p]
  rw [← e]
  exact limZ_iff.mpr (Cal.tendsto_hood n)

theorem patch (e : Slide (put t v) (put t' v) g g') (p : v ⬝ᵥ v = 1) :
    Slide v v (FG.patch (FG.wall g) t) (FG.patch (FG.wall g') t') := by
  apply same.mpr
  filter_upwards [e.pull (chart_lim p)] with w h
  have zro : Collar.rad (0 : K) = 1 := by norm_num [Collar.rad]
  simp only [FG.patch, FG.wall, FG.gamma, FG.pack, pt, zro, one_smul, add_sub_assoc, h]

variable (e : Slide (put t v) (put t' v) g g')
variable (b : Slide (put t v) (put t' v) h h')
variable (p : v ⬝ᵥ v = 1)
include e

include p in
theorem target : FG.target (FG.wall g) t v = FG.target (FG.wall g') t' v :=
  negSch (e.patch p)

include p in
theorem fix2 : FG.fix2 g t v = FG.fix2 g' t' v := by
  rw [FG.fix2, FG.fix2, e.target p, e.coef]

omit [Cal.ZoomTheory] [Collar.Theory] in
theorem fix3 : FG.fix3 g t v = FG.fix3 g' t' v := by
  unfold FG.fix3
  rw [e.wall, e.coef]

include p in
theorem clean : FG.Clean g t v ↔ FG.Clean g' t' v := by
  constructor
  · rintro ⟨a, c, d⟩
    refine ⟨by rwa [← e.coef], by rwa [← e.coef, ← e.target p], ?_⟩
    rwa [FG.CubicTF, ← e.wall, ← e.coef]
  · rintro ⟨a, c, d⟩
    refine ⟨by rwa [e.coef], by rwa [e.coef, e.target p], ?_⟩
    rwa [FG.CubicTF, e.wall, e.coef]

include b

include p in
theorem dTarget :
    FG.dTarget (FG.wall g) (FG.wall h) t v = FG.dTarget (FG.wall g') (FG.wall h') t' v :=
  dNegSch (e.patch p) (b.patch p)

include p in
theorem dFix2 : FG.dFix2 g h t v = FG.dFix2 g' h' t' v := by
  rw [FG.dFix2, FG.dFix2, e.dTarget b p, b.coef]

omit [Cal.ZoomTheory] [Collar.Theory] in
theorem dFix3 : FG.dFix3 g h t v = FG.dFix3 g' h' t' v := by
  unfold FG.dFix3
  rw [e.wall, b.wall, e.coef, b.coef]

include p in
theorem cleanVar : FG.CleanVar g h t v ↔ FG.CleanVar g' h' t' v := by
  constructor
  · rintro ⟨a, c, d⟩
    refine ⟨by rwa [← b.coef], by rwa [← b.coef, ← e.dTarget b p], ?_⟩
    rwa [← e.wall, ← b.wall, ← e.coef, ← b.coef]
  · rintro ⟨a, c, d⟩
    refine ⟨by rwa [b.coef], by rwa [b.coef, e.dTarget b p], ?_⟩
    rwa [e.wall, b.wall, e.coef, b.coef]

end Slide

namespace Wave.Lab

/-! ## Sampling -/

variable [Request] [Design] [Block] [Loom]

section
variable {A B C : Type}

/-- Matching, after sampling along orbits through the indicated phases
and spacetime points. -/
structure MatchAt (ν θ : Phase) (x : KV 4) (ν' θ' : Phase) (x' : KV 4) (f f' : TField A) :
    Prop where
  spatial : space x = space x'
  slide : Slide x x' (stamp ν f (θ - x 0 • ν)) (stamp ν' f' (θ' - x' 0 • ν'))

variable (ν : Phase)

theorem stamp_stamped₂ (P : (KV 4 → A) → (KV 4 → B) → KV 4 → C)
    (f : TField A) (g : TField B) (θ : Phase) :
    stamp ν (stamped₂ ν P f g) θ = P (stamp ν f θ) (stamp ν g θ) := by
  rw [stamped₂, stamp_unstamp]

end

/-! ### Operators on orbits -/

section

variable (ν : Phase) (g h : LabTen) (θ : Phase)

theorem stamp_phys : stamp ν (phys g) θ = WAction.phys kZ (stamp ν g θ) := rfl

theorem stamp_D {A : Type} [Sub A] [SMul K A] [Prices A] (i : Fin 4) (f : TField A) :
    stamp ν (D ν i f) θ = kDderiv i (stamp ν f θ) :=
  stamp_stamped ..
open Ext.EE.Spot (vol)

theorem stamp_N : stamp ν (N ν g) θ =
    WAction.N kZ (stamp ν g θ) := by
  rw [N, stamp_stamped]

theorem stamp_dN : stamp ν (dN ν g h) θ =
    WAction.dN kZ (stamp ν g θ) (stamp ν h θ) := by
  rw [dN, stamp_stamped₂]

theorem stamp_B : stamp ν (B ν g) θ =
    WAction.B kZ (stamp ν g θ) := by
  rw [B, stamp_stamped]

theorem stamp_dB : stamp ν (dB ν g h) θ =
    WAction.dB kZ (stamp ν g θ) (stamp ν h θ) := by
  rw [dB, stamp_stamped₂]

theorem stamp_S : stamp ν (S ν g) θ =
    WAction.S kZ (vol (stamp ν g θ)) (stamp ν g θ) := by
  rw [S, stamp_stamped]

theorem stamp_dS : stamp ν (dS ν g h) θ =
    WAction.dS kZ (vol (stamp ν g θ)) (stamp ν g θ) (stamp ν h θ) := by
  rw [dS, stamp_stamped₂]

theorem stamp_res : stamp ν (res ν g) θ =
    FG.res (vol (stamp ν g θ)) (stamp ν g θ) := by
  rw [res, stamp_stamped]

theorem stamp_linRes : stamp ν (linRes ν g h) θ =
    FG.dres (vol (stamp ν g θ)) (stamp ν g θ) (stamp ν h θ) := by
  rw [linRes, stamp_stamped₂]

theorem stamp_divC : stamp ν (divC ν g h) θ =
    WAction.divC kZ (stamp ν g θ) (stamp ν h θ) := by
  rw [divC, stamp_stamped₂]

theorem stamp_divB : stamp ν (divB ν g h) θ =
    WAction.divB kZ (stamp ν g θ) (stamp ν h θ) := by
  rw [divB, stamp_stamped₂]

theorem stamp_quadS : stamp ν (quadS ν g h) θ =
    WAction.d2S kZ (vol (stamp ν g θ)) (stamp ν g θ) (stamp ν h θ) (stamp ν h θ) := by
  rw [quadS, stamp_stamped₂]

theorem stamp_momIn : stamp ν (momIn ν g) θ =
    WAction.Skin.mom (vol (stamp ν (phys g) θ)) (stamp ν (phys g) θ) conormal := by
  rw [momIn, stamp_stamped]

theorem stamp_linMomIn : stamp ν (linMomIn ν g h) θ =
    WAction.Skin.dMom (vol (stamp ν (phys g) θ)) (stamp ν (phys g) θ)
      conormal (stamp ν (phys h) θ) := by
  rw [linMomIn, stamp_stamped₂]

theorem stamp_shift (Y : TField (KV 4)) :
    stamp ν (shift ν g Y) θ =
      fun x => kZ x ^ 2 • EE.Spot.lieCov (stamp ν Y θ) (stamp ν (phys g) θ) x := by
  rw [← stamp_stamped₂ ν EE.Spot.lieCov Y (phys g) θ]
  rfl

end

/-! ### Matching is preserved -/

namespace MatchAt

variable {ν θ ν' θ' : Phase} {x x' : KV 4}

section
variable {A : Type} {f f' : TField A}

theorem eq (e : MatchAt ν θ x ν' θ' x' f f') : f θ x = f' θ' x' := by
  simpa only [stamp_apply, sub_add_cancel] using e.slide.eq

/-- Direct description by small increments. -/
theorem iff :
    MatchAt ν θ x ν' θ' x' f f' ↔ space x = space x' ∧
      ∀ᶠ u in nhdsZ 0, f (θ + u 0 • ν) (x+u) = f' (θ' + u 0 • ν') (x'+u) := by
  constructor
  · rintro ⟨p,s⟩
    refine ⟨p, ?_⟩
    simpa only [Slide, stamp_apply, Pi.add_apply, add_smul, ← add_assoc, sub_add_cancel] using s
  · rintro ⟨p,s⟩
    refine ⟨p, ?_⟩
    simpa only [Slide, stamp_apply, Pi.add_apply, add_smul, ← add_assoc, sub_add_cancel]

theorem map {B : Type} (e : MatchAt ν θ x ν' θ' x' f f') (F : A → B) :
    MatchAt ν θ x ν' θ' x'
      (fun a y => F (f a y)) (fun a y => F (f' a y)) :=
  ⟨e.spatial, e.slide.map F⟩

theorem map₂ {B C : Type} {g g' : TField B} (e : MatchAt ν θ x ν' θ' x' f f')
    (d : MatchAt ν θ x ν' θ' x' g g') (F : A → B → C) :
    MatchAt ν θ x ν' θ' x'
      (fun a y => F (f a y) (g a y)) (fun a y => F (f' a y) (g' a y)) :=
  ⟨e.spatial, e.slide.map₂ d.slide F⟩

theorem D [AddCommGroup A] [SMul K A] [Prices A] [PriceGroup A]
    (e : MatchAt ν θ x ν' θ' x' f f') (i : Fin 4) :
    MatchAt ν θ x ν' θ' x' (Lab.D ν i f) (Lab.D ν' i f') := by
  refine ⟨e.spatial, ?_⟩
  rw [stamp_D, stamp_D]
  exact e.slide.dif_field _

end

variable {g g' h h' : LabTen}
variable (eg : MatchAt ν θ x ν' θ' x' g g') (eh : MatchAt ν θ x ν' θ' x' h h')
include eg

theorem phys : MatchAt ν θ x ν' θ' x' (Lab.phys g) (Lab.phys g') :=
  ⟨eg.spatial, eg.slide.phys (.z eg.spatial)⟩

theorem N : MatchAt ν θ x ν' θ' x' (Lab.N ν g) (Lab.N ν' g') := by
  refine ⟨eg.spatial, ?_⟩
  rw [stamp_N, stamp_N]
  exact eg.slide.T (.z eg.spatial) (.const 0) _

include eh in
theorem dN : MatchAt ν θ x ν' θ' x' (Lab.dN ν g h) (Lab.dN ν' g' h') := by
  refine ⟨eg.spatial, ?_⟩
  rw [stamp_dN, stamp_dN]
  exact eg.slide.dT (.z eg.spatial) (.const 0) eh.slide _

theorem B : MatchAt ν θ x ν' θ' x' (Lab.B ν g) (Lab.B ν' g') := by
  refine ⟨eg.spatial, ?_⟩
  rw [stamp_B, stamp_B]
  exact eg.slide.T (.z eg.spatial) (.const 0) _

include eh in
theorem dB : MatchAt ν θ x ν' θ' x' (Lab.dB ν g h) (Lab.dB ν' g' h') := by
  refine ⟨eg.spatial, ?_⟩
  rw [stamp_dB, stamp_dB]
  exact eg.slide.dT (.z eg.spatial) (.const 0) eh.slide _

theorem S : MatchAt ν θ x ν' θ' x' (Lab.S ν g) (Lab.S ν' g') := by
  refine ⟨eg.spatial, ?_⟩
  rw [stamp_S, stamp_S]
  exact eg.slide.T (.z eg.spatial) eg.slide.vol _

include eh in
theorem dS : MatchAt ν θ x ν' θ' x' (Lab.dS ν g h) (Lab.dS ν' g' h') := by
  refine ⟨eg.spatial, ?_⟩
  rw [stamp_dS, stamp_dS]
  exact eg.slide.dT (.z eg.spatial) eg.slide.vol eh.slide _

theorem res : MatchAt ν θ x ν' θ' x' (Lab.res ν g) (Lab.res ν' g') := by
  refine ⟨eg.spatial, ?_⟩
  rw [stamp_res, stamp_res]
  exact eg.slide.res eg.spatial eg.slide.vol

include eh in
theorem linRes : MatchAt ν θ x ν' θ' x' (Lab.linRes ν g h) (Lab.linRes ν' g' h') := by
  refine ⟨eg.spatial, ?_⟩
  rw [stamp_linRes, stamp_linRes]
  exact eg.slide.dres eg.spatial eg.slide.vol eh.slide

include eh in
theorem divC : MatchAt ν θ x ν' θ' x' (Lab.divC ν g h) (Lab.divC ν' g' h') := by
  refine ⟨eg.spatial, ?_⟩
  rw [stamp_divC, stamp_divC]
  exact eg.slide.divC (.z eg.spatial) eh.slide

include eh in
theorem divB : MatchAt ν θ x ν' θ' x' (Lab.divB ν g h) (Lab.divB ν' g' h') := by
  refine ⟨eg.spatial, ?_⟩
  rw [stamp_divB, stamp_divB]
  exact eg.slide.divB (.z eg.spatial) eh.slide

include eh in
theorem quadS : MatchAt ν θ x ν' θ' x' (Lab.quadS ν g h) (Lab.quadS ν' g' h') := by
  refine ⟨eg.spatial, ?_⟩
  rw [stamp_quadS, stamp_quadS]
  exact eg.slide.d2T (.z eg.spatial) eg.slide.vol eh.slide eh.slide _

omit eg [Loom] in
private theorem normal (p : space x = space x') : Slide x x' conormal conormal :=
  Slide.spatial p fun v => ktx 0 (-(krad v)⁻¹ • v)

theorem momIn : MatchAt ν θ x ν' θ' x' (Lab.momIn ν g) (Lab.momIn ν' g') := by
  refine ⟨eg.spatial, ?_⟩
  rw [stamp_momIn, stamp_momIn]
  exact eg.phys.slide.mom (normal eg.spatial) eg.phys.slide.vol

include eh in
theorem linMomIn : MatchAt ν θ x ν' θ' x' (Lab.linMomIn ν g h) (Lab.linMomIn ν' g' h') := by
  refine ⟨eg.spatial, ?_⟩
  rw [stamp_linMomIn, stamp_linMomIn]
  exact eg.phys.slide.dMom (normal eg.spatial) eg.phys.slide.vol eh.phys.slide

theorem shift {Y Y' : TField (KV 4)} (ey : MatchAt ν θ x ν' θ' x' Y Y') :
    MatchAt ν θ x ν' θ' x' (Lab.shift ν g Y) (Lab.shift ν' g' Y') := by
  refine ⟨eg.spatial, ?_⟩
  rw [stamp_shift, stamp_shift]
  exact (Slide.z eg.spatial).map₂ (ey.slide.lie eg.phys.slide) (fun z m => z ^ 2 • m)

end MatchAt

/-! ## Wall operators -/

section
variable (ν : Phase) (g : LabTen) (θ : Phase) (t : K) (v : KV 3)

theorem coef_stamp (n : ℕ) :
    FG.coef n (stamp ν g θ) t v = FG.coef n (g (θ + t • ν)) t v := rfl

theorem coef_center (n : ℕ) :
    FG.coef n (stamp ν g (θ - t • ν)) t v = FG.coef n (g θ) t v := by
  rw [coef_stamp, sub_add_cancel]

end

namespace MatchAt

variable {ν θ ν' θ' : Phase} {t t' : K} {v : KS2}
variable {σ σ' : Speed} {g g' h h' : LabTen}
variable (eg : MatchAt ν θ (ktx t v.1) ν' θ' (ktx t' v.1) g g')
variable (eh : MatchAt ν θ (ktx t v.1) ν' θ' (ktx t' v.1) h h')
include eg

theorem coef (n : ℕ) :
    Lab.coef n g θ (t,v) = Lab.coef n g' θ' (t',v) := by
  unfold Lab.coef
  rw [← coef_center ν, ← coef_center ν' _ θ' t']
  exact eg.slide.coef n

variable (d : σ.d0 = σ'.d0) (o : σ.Ω = σ'.Ω)
include d o

theorem inert_coef (n : ℕ) :
    inert σ (Lab.coef n g) θ (t,v) = inert σ' (Lab.coef n g') θ' (t',v) := by
  unfold inert wCo
  rw [d, o, eg.coef]

theorem dDrive : Lab.dDrive σ g θ (t,v) = Lab.dDrive σ' g' θ' (t',v) :=
  eg.inert_coef d o _

theorem drive : Lab.drive σ g θ (t,v) = Lab.drive σ' g' θ' (t',v) := by
  unfold Lab.drive
  rw [eg.dDrive d o]

variable (eg' : MatchAt ν θ (ktx (t + K.pi) v.1) ν' θ' (ktx (t' + K.pi) v.1) g g')
variable (eh' : MatchAt ν θ (ktx (t + K.pi) v.1) ν' θ' (ktx (t' + K.pi) v.1) h h')
include eg'

theorem mom : Lab.mom σ g θ (t,v) = Lab.mom σ' g' θ' (t',v) := by
  simp only [Lab.mom, oddW]
  rw [eg.dDrive d o, eg'.dDrive d o, eg.inert_coef d o, eg'.inert_coef d o]

include eh eh'

theorem dmom : Lab.dmom σ g h θ (t,v) = Lab.dmom σ' g' h' θ' (t',v) := by
  simp only [Lab.dmom, oddW]
  rw [eg.dDrive d o, eg'.dDrive d o, eg.inert_coef d o, eg'.inert_coef d o,
    eh.dDrive d o, eh'.dDrive d o, eh.inert_coef d o, eh'.inert_coef d o]

end MatchAt
end Wave.Lab

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
