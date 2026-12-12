module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.Continuation.LabelPermutation

/-!
Affine chart continuation. Cf FlagGeneration.CurveDetection Plain and *Arithmetic estimates* Crossing.
-/

@[expose] public noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Transit

open Tangent OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Grid
open Real Matrix Adapter
open scoped Alphabet

open LocalStep PeriodCalibration HodgeBounds ShearCalibration Arena OAI.NumberTheory.Transcendence.Schanuel Circuit Filter
open scoped _root_.Topology UpperHalfPlane

variable {E : IntermediateField ℚ ℂ} {φ : Move}
section
variable {ι : Type} {P : Plain E ι} {T : Type} {y : T → P.A →+* ℂ}

private lemma extend (D : (T → ℂ) → Prop)
    (add : ∀ {f g}, D f → D g → D (fun t => f t + g t))
    (mul : ∀ {f g}, D f → D g → D (fun t => f t * g t))
    (div : ∀ {f g}, D f → D g → (∀ t, g t ≠ 0) → D (fun t => f t / g t))
    (k : ∀ a, D (fun t => y t (algebraMap E P.A a)))
    (x : ∀ i, D (fun t => y t (P.X i)))
    (b : P.A) : D (fun t => y t b) := by

  have aux (a) : D (fun t => y t (P.alg a)) := by
    induction a using MvPolynomial.induction_on with
    | C a => simpa only [show P.alg (MvPolynomial.C a) = _ from P.alg.commutes a] using k a
    | add _ _ i j => simp_rw [map_add]; exact add i j
    | mul_X _ n i => simp_rw [map_mul]; exact mul i (x n)
  obtain ⟨⟨a,c⟩,h⟩ := IsLocalization.surj (Submonoid.powers P.poly) b
  have ne (t) : y t (P.alg c.val) ≠ 0 :=
    ((IsLocalization.map_units P.A c).map (y t)).ne_zero
  have eq t := (eq_div_iff (ne t)).mpr ((map_mul (y t) b (P.alg _)).symm.trans (congrArg _ h))
  simp_rw [eq]
  exact div (aux a) (aux _) ne

lemma contin [TopologicalSpace T]
    (k : ∀ a, Continuous (fun t => y t (algebraMap E P.A a)))
    (x : ∀ i, Continuous (fun t => y t (P.X i))) :
    Continuous y :=
  continuous_points.mpr <|
    extend _ Continuous.add Continuous.mul Continuous.div k x

lemma hol {y : ℂ → P.A →+* ℂ} {z}
    (k : ∀ a, AnalyticAt ℂ (fun t => y t (algebraMap E P.A a)) z)
    (x : ∀ i, AnalyticAt ℂ (fun t => y t (P.X i)) z) (b) :
    AnalyticAt ℂ (fun t => y t b) z :=
  extend (fun f => AnalyticAt ℂ f z) AnalyticAt.add AnalyticAt.mul
    (fun a b c => a.div b (c _)) k x b
end

variable {P : Plane E} {s w : ℂ} {y : P.A →+* ℂ}

lemma At.exists (h : P.value (Transit.field φ) s w ≠ 0) :
    ∃ y : P.A →+* ℂ, At φ s w y :=
  ⟨P.pt _ _ _ h.isUnit, P.pt_k _ _ _ _,P.pt_s ..,P.pt_w ..⟩

lemma At.ne (a : At φ s w y) : P.value (Transit.field φ) s w ≠ 0 := by
  rw [← a.s_value, ← a.w_value,
    ← show y.comp P.k = Transit.field φ from RingHom.ext a.field]
  exact (P.value_map y).ne_zero

lemma At.eq {z : P.A →+* ℂ} (a : At φ s w y) (b : At φ s w z) : y = z :=
  P.ext (fun _ => (a.field _).trans (b.field _).symm)
    (a.s_value.trans b.s_value.symm) (a.w_value.trans b.w_value.symm)

lemma At.cont {T : Type} [TopologicalSpace T] {s w : T → ℂ} {y : T → P.A →+* ℂ}
    (a : ∀ t, At φ (s t) (w t) (y t)) (cs : Continuous s) (cw : Continuous w) :
    Continuous y :=
  contin (fun b => continuous_const.congr (fun t => ((a t).field b).symm)) fun
    | none => cw.congr fun t => (a t).w_value.symm
    | some _ => cs.congr fun t => (a t).s_value.symm

lemma At.analytic {s w : ℂ → ℂ} {y : ℂ → P.A →+* ℂ} {z}
    (a : ∀ᶠ t in 𝓝 z, At φ (s t) (w t) (y t)) (cs : AnalyticAt ℂ s z) (cw : AnalyticAt ℂ w z)
    (b) : AnalyticAt ℂ (fun t => y t b) z :=
  hol (fun b => analyticAt_const.congr (a.mono (fun _ h => (h.field b).symm)))
    (fun | none => cw.congr (a.mono fun _ h => h.w_value.symm)
         | some _ => cs.congr (a.mono fun _ h => h.s_value.symm)) b

variable {L : TensorBand} {O : VariationTuple} {m : PlaneChart O E} {V : TensorPresentation O L.n}

lemma Kit.lit {z : m.P.A →+* ℂ} {x} (K : Kit m V)
    (a : At φ s w z) (i : Match m z x) :
    Plane.Lit (field φ) s w (K.frame i) :=
  ⟨fun b => ((K.β i).commutes _).trans (a.field b),
    ((K.β i).commutes _).trans a.s_value, ((K.β i).commutes _).trans a.w_value⟩

lemma Walkable.lift (g : Walkable m φ) {T : Type} [TopologicalSpace T]
    [SimplyConnectedSpace T] [LocallyPathConnectedSpace T]
    {s w : T → ℂ} {z : T → m.P.A →+* ℂ}
    (a : ∀ t, At φ (s t) (w t) (z t)) (cz : Continuous z)
    {t₀ : T} {x₀} (h : Match m (z t₀) x₀) :
    ∃ x : T → O.Mark, Continuous x ∧ x t₀ = x₀ ∧ ∀ t, Match m (z t) (x t) := by
  let f (j) : C(T,(O.U j).Pt) :=
    ⟨fun t => g.point (a t) j,
     (Sol.continuous_iff _).mpr (fun _ => continuous_points.mp cz _)⟩
  choose x e m using fun j =>
    ((O.U j).mark_properties.1.existsUnique_continuousMap_lifts
      (f j) t₀ (x₀ j) (Sol.ext (RingHom.congr_fun (h j).symm))).exists
  exact ⟨fun t j => x j t, continuous_pi (fun j => (x j).continuous), funext e,
    fun t j => congrArg Sol.toRingHom (congrFun (m j).symm t)⟩

-- Adapted *Arithmetic estimates* Crossing
private lemma square {A : Type} [CommRing A] {a b c d : A →+* ℂ}
    (i : a = c) (j : b = d) (r : Path a b) (s : Path c d) (h : ∀ t, r t = s t) :
    (sail r).trans (via (.id _) j) = (via (.id _) i).trans (sail s) := by
  subst c d
  simp [via_id,show r = s by exact Path.ext (funext h)]

lemma constant (V : TensorPresentation O L.n)
    {T : Type} [TopologicalSpace T] [PathConnectedSpace T] {x y : T → O.Mark}
    (cx : Continuous x) (cy : Continuous y) (e : ∀ t, O.Same (x t) (y t)) (a b : T) :
    V.shift (e a) = V.shift (e b) := by
  apply TensorPresentation.inj_integer ℤ_[2]
  rw [← V.tr_shift, ← V.tr_shift]
  let r := PathConnectedSpace.somePath a b
  let p {x : T → O.Mark} (cx : Continuous x) : O.Route (x a) (x b) :=
    fun j => sail ((((r.map cx).map (continuous_apply j)).map
      (O.U j).loc.continuous).map (forget _).continuous)
  have u {x : T → O.Mark} (cx : Continuous x) : V.tr (p cx) = 1 :=
    V.tr_sail _ (fun j => ⟨⟦(r.map cx).map (continuous_apply j)⟧, sail_forget ..⟩)
  have sq : (p cx).then (e b).route = (e a).route.then (p cy) :=
    funext fun j => square (e a j) (e b j) _ _ (fun t => e (r t) j)
  have d := congrArg V.tr sq
  rw [V.tr_then,V.tr_then,u,u,mul_one,one_mul] at d
  exact d.symm

lemma shift_trans (V : TensorPresentation O L.n) {x y z} (i : O.Same x y) (j : O.Same y z) (k : O.Same x z) :
    V.shift k = V.shift j * V.shift i := by
  apply TensorPresentation.inj_integer ℤ_[2]
  rw [map_mul, ← V.tr_shift, ← V.tr_shift, ← V.tr_shift, ← V.tr_then]
  exact congrArg V.tr (funext fun a => via_comp _ _ (i a) (j a))

end OAI.AlgebraicGeometry.ZilberPink.Transport.Transit
