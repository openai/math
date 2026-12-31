module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.RecipeCustoms
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BEETop
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Algebra

/-!
# Linear response of the density at a spectral coefficient

Use the formal top coefficient lemma at each spacetime point and
each setting of the dials. If the background is dial-independent,
we can also apply a linear measurement: in particular reading out
a spectral coefficient. We give both versions to support the
constraint calculation at the quiet edge as well.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.Sheet

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Series

variable {σ R S : Type} [Finite σ]

section Algebra
variable [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]

/-- Change of coefficients. -/
abbrev recode (a : Sheet (Series σ R)) (φ : R →+* S) : Sheet (Series σ S) :=
  a.map (mapRing φ)

theorem recode_vol (a : Sheet (Series σ R)) (φ : R →+* S) :
    mapRing φ a.vol = (a.recode φ).vol := by
  rw [vol, mapRing_volM, EE.map_half]; rfl

omit [Algebra ℚ R] [Algebra ℚ S] in
theorem recode_up (a : Sheet (Series σ R)) (φ : R →+* S) :
    a.up.map (mapRing φ) = (a.recode φ).up :=
  mapRing_invM φ a.di a.g

theorem recode_den (a : Sheet (Series σ R)) (φ : R →+* S) :
    a.den.map (mapRing φ) = (a.recode φ).den := by
  rw [den, EE.map_density, recode_vol, recode_up]; rfl

theorem recode_theta (a : Sheet (Series σ R)) (φ : R →+* S) (v : MJ (Series σ R)) (i) :
    mapRing φ (a.theta v i) = (a.recode φ).theta (v.map (mapRing φ)) i := by
  rw [theta, EE.map_boundary, recode_vol, recode_up]; rfl

/-- A step at grade `d`, with background `q`. -/
structure Step (d : MI σ) (q : Sheet R) (a b : Sheet (Series σ R)) : Prop where
  metric : EE.IsMetric q.g
  inverse : q.di * q.g.det = 1
  volume : IsUnit q.base
  head : a.map (fun f => f 0) = q
  lam : a.lam = b.lam
  di : a.di = b.di
  base : a.base = b.base
  agree {e} : e < d → a.map (fun f => f e) = b.map (fun f => f e)

omit [Algebra ℚ R] in
theorem good_of_head {a : Sheet (Series σ R)} {q : Sheet R}
    (ha : a.map (fun f => f 0) = q) (inv : q.di * q.g.det = 1) :
    a.Good := by
  subst q
  change a.di 0 * head a.g.det = 1
  rw [RingHom.map_det]
  exact inv

omit [Algebra ℚ R] in
private theorem up_eq {a : Sheet (Series σ R)} (ha : a.Good) : a.up = a.g⁻¹ := by
  unfold up
  refine (Matrix.inv_eq_left_inv ?_).symm
  exact invM_mul ha

def lin (q : Sheet R) :=
  EE.linDensity q.lam q.base q.g q.g⁻¹ q.dg q.ddg

abbrev KMcoef (σ R : Type) := Matrix (Fin 4) (Fin 4) (Series σ R)

/-- Change of density at the step. -/
theorem Step.den {a b : Sheet (Series σ R)} {d} {q : Sheet R}
    (h : Step d q a b) (hd : d ≠ 0) :
    Change d (mat a.den) (mat b.den)
      (EE.density q.lam q.base q.g q.g⁻¹ q.dg q.ddg)
      (q.lin (mat a.g d - mat b.g d)
        (fun i => mat (a.dg i) d - mat (b.dg i) d)
        (fun i j => mat (a.ddg i j) d - mat (b.ddg i j) d)) := by
  have ha := good_of_head h.head h.inverse
  have hb := good_of_head ((h.agree (MI.down_lt hd).zero).symm.trans h.head) h.inverse
  have met := h.metric
  have hu := h.volume
  rw [← h.head] at met hu ⊢
  have va : a.vol * a.vol = (a.base * a.base * a.di) * a.g.det :=
    volM_sq ha EE.half_add_half
  have vb : b.vol * b.vol = (a.base * a.base * a.di) * b.g.det := by
    rw [h.base, h.di]
    exact volM_sq hb EE.half_add_half
  have same : a.vol 0 = b.vol 0 := by simp [vol, h.base]
  have ma : IsUnit (a.vol 0) := by rw [volM_zero]; exact hu
  have gg : Agree {e | e < d} (mat a.g) (mat b.g) :=
    fun _ he => congrArg (fun x => x.g) (h.agree he)
  have g1 (i) : Agree {e | e < d} (mat (a.dg i)) (mat (b.dg i)) :=
    fun _ he => congrArg (fun x => x.dg i) (h.agree he)
  have g2 (i j) : Agree {e | e < d} (mat (a.ddg i j)) (mat (b.ddg i j)) :=
    fun _ he => congrArg (fun x => x.ddg i j) (h.agree he)
  have t := (Change.of_agree gg).density hd met (fun i => .of_agree (g1 i))
    (fun i j => .of_agree (g2 i j)) va vb ma same a.lam
  rw [volM_zero] at t
  rw [Sheet.den, Sheet.den, up_eq ha, up_eq hb, ← h.lam]
  exact t

end Algebra

variable [Zoom]

def sample (X : K4) (α : Dials) : Coil →+* KC :=
  (Pi.evalRingHom (fun _ => KC) X).comp (Pi.evalRingHom _ α)

/-- Evaluate all coefficients. -/
abbrev atDials (a : Sheet (Roll σ)) (X : K4) (α : Dials) :=
  a.recode (sample X α)

section Project

variable {p : (Dials → KC) →ₗ[KC] KC}
variable {V W : Type} [AddCommGroup V] [Module KC V] [AddCommGroup W] [Module KC W]

private def Projects (p : (Dials → KC) →ₗ[KC] KC) (f : Dials → V) (v : V) : Prop :=
  ∀ ℓ : V →ₗ[KC] KC, p (fun α => ℓ (f α)) = ℓ v

private theorem scalar (f : Dials → KC) : Projects p f (p f) := by
  intro ℓ
  have h (x) : ℓ x = ℓ 1 • x := by
    simpa [smul_eq_mul, mul_comm] using ℓ.map_smul x 1
  calc
    _ = p (ℓ 1 • f) := congrArg p (funext fun _ => h _)
    _ = _ := (p.map_smul _ _).trans (h _).symm

private theorem Projects.map (L : V →ₗ[KC] W) {f v} (h : Projects p f v) :
    Projects p (fun α => L (f α)) (L v) :=
  fun ℓ => h (ℓ.comp L)

private theorem Projects.add {f g : Dials → V} {v w} (h : Projects p f v) (k : Projects p g w) :
    Projects p (f + g) (v + w) := by
  intro ℓ
  simp only [Pi.add_apply, map_add, ← h ℓ, ← k ℓ]
  exact map_add p (fun α => ℓ (f α)) (fun α => ℓ (g α))

private theorem Projects.sub {f g : Dials → V} {v w} (h : Projects p f v) (k : Projects p g w) :
    Projects p (f - g) (v - w) := by
  intro ℓ
  simp only [Pi.sub_apply, map_sub, ← h ℓ, ← k ℓ]
  exact map_sub p (fun α => ℓ (f α)) (fun α => ℓ (g α))

private theorem Projects.pair {f : Dials → V} {g : Dials → W} {v w} (h : Projects p f v)
    (k : Projects p g w) :
    Projects p (fun α => (f α, g α)) (v, w) := by
  have a := (h.map (LinearMap.inl KC V W)).add (k.map (LinearMap.inr KC V W))
  simpa [Pi.add_def] using a

private theorem projects_sum {ι : Type} (t : Finset ι) (f : ι → Dials → V) (v : ι → V)
    (h : ∀ i, Projects p (f i) (v i)) :
    Projects p (∑ i ∈ t, f i) (∑ i ∈ t, v i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    intro ℓ
    simp; exact map_zero p
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i).add ih

private theorem projects_pi {ι : Type} [Fintype ι] {f : Dials → ι → V} {v : ι → V}
    (h : ∀ i, Projects p (fun α => f α i) (v i)) :
    Projects p f v := by
  classical
  let L (i : ι) : V →ₗ[KC] (ι → V) := LinearMap.single KC (fun _ => V) i
  have e (g : ι → V) : (∑ i, L i (g i)) = g := by
    ext
    simp [L, Pi.single_apply]
  have ef : (∑ i, fun α => L i (f α i)) = f :=
    funext fun α => by rw [Finset.sum_apply]; exact e _
  rw [← ef, ← e v]
  exact projects_sum _ _ _ fun i => (h i).map (L i)

private theorem Projects.uniq {f : Dials → KM} {g g'}
    (h : Projects p f g) (h' : Projects p f g') : g = g' := by
  refine Matrix.ext fun j k => ?_
  let ℓ : KM →ₗ[KC] KC := ⟨⟨fun g => g j k, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  exact (h ℓ).symm.trans (h' ℓ)

/-- Linear measurement of a family of changes. -/
private theorem project_den (d : MI σ) (a a' : Dials → Sheet (Series σ KC)) (q : Sheet KC)
    (hd : d ≠ 0) (h : ∀ α, Step d q (a α) (a' α))
    {F G : KM} {DG : Fin 4 → KM} {DDG : Fin 4 → Fin 4 → KM}
    (hF : Projects p (fun α => mat (a α).den d - mat (a' α).den d) F)
    (hG : Projects p (fun α => mat (a α).g d - mat (a' α).g d) G)
    (hD : ∀ j, Projects p (fun α => mat ((a α).dg j) d - mat ((a' α).dg j) d) (DG j))
    (hDD : ∀ j k, Projects p (fun α => mat ((a α).ddg j k) d - mat ((a' α).ddg j k) d)
      (DDG j k)) :
    F = q.lin G DG DDG := by
  refine hF.uniq ?_
  simp only [fun α => ((h α).den hd).diff]
  let L := (EE.linDensity_linear q.lam q.base q.g q.g⁻¹ q.dg q.ddg).toLinearMap
  exact (hG.pair ((projects_pi hD).pair (projects_pi (fun j => projects_pi (hDD j))))).map L

end Project

variable [Request] [Design] [Forecast]

/-- Read stored fields or density at an individual component. -/
def hear (s : Stage) (b : Book) (d : MI σ) (m : Ink b.Wave) (i : Beat) (X : K4)
    (g : KMcoef σ Coil) : KM :=
  g.map (fun x => monitor s b (x d) m i X)

theorem monitor_change (s : Stage) (b : Book) (d : MI σ) (m : Ink b.Wave) (i : Beat) (X : K4)
    (a a' : Sheet (Roll σ)) (q : Sheet KC)
    (hd : d ≠ 0) (h : ∀ α, Step d q (a.atDials X α) (a'.atDials X α)) :
    hear s b d m i X a.den - hear s b d m i X a'.den =
    q.lin (hear s b d m i X a.g - hear s b d m i X a'.g)
      (fun j => hear s b d m i X (a.dg j) - hear s b d m i X (a'.dg j))
      (fun j k => hear s b d m i X (a.ddg j k) - hear s b d m i X (a'.ddg j k)) := by
  let p := listenLinear s b m i
  have view (g : KMcoef σ Coil) (f : Dials → KMcoef σ KC)
      (hf : ∀ α, g.map (mapRing (sample X α)) = f α) :
      Projects p (fun α => mat (f α) d) (hear s b d m i X g) := by
    simp only [← hf]
    apply projects_pi
    intro j
    apply projects_pi
    intro k
    exact scalar _
  have vv (g g') (f f' : Dials → KMcoef σ KC)
      (hf : ∀ α, Matrix.map g (mapRing (sample X α)) = f α)
      (hf' : ∀ α, Matrix.map g' (mapRing (sample X α)) = f' α) :
      Projects p (fun α => mat (f α) d - mat (f' α) d)
        (hear s b d m i X g - hear s b d m i X g') :=
    (view g f hf).sub (view g' f' hf')
  apply project_den (p := p) d (a.atDials X) (a'.atDials X) q hd h
  · apply vv
    · exact fun α => recode_den a _
    · exact fun α => recode_den a' _
  · apply vv <;> exact fun _ => rfl
  · intro j; apply vv <;> exact fun _ => rfl
  · intro j k; apply vv <;> exact fun _ => rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.Sheet
