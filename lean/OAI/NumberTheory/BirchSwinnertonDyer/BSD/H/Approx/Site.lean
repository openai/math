module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx.Index
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.SiteMap.Realization
public import OAI.NumberTheory.BirchSwinnertonDyer.Ray

/-!
# Realization of site geometry

We define the row charts at every site. The ultrafilter and metric scale used are
the ones defined in `Index`; each scale is independent of temperature.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx

open _root_.Filter Filter Topology Row
open BSD.P2.Count (Scale)
open scoped NumberField

variable {F : Type} [Field F] [NumberField F] [Places F] {v : FPlace F}

instance : Nonempty Tick := ⟨⟨⟨0,1,1⟩,1⟩⟩

/-- The contraction direction. -/
def east : Axis := ⟨EuclideanSpace.basisFun (Fin 4) ℝ 0, by simp⟩

/-- The band direction. -/
def north : Axis := ⟨EuclideanSpace.basisFun (Fin 4) ℝ 1, by simp⟩

@[simp] lemma east_north : inner ℝ (east:Base) (north:Base) = 0 := by
  dsimp only [east, north]; rw [OrthonormalBasis.inner_eq_ite]; simp

@[simp] lemma north_east : inner ℝ (north:Base) (east:Base) = 0 := by
  rw [real_inner_comm, east_north]

def coeff (v : FPlace F) : 𝓞 F →+* CPlus v.p :=
  (CPlus.embed v).comp (algebraMap _ _)

lemma norm_coeff (v : FPlace F) (r : 𝓞 F) : ‖coeff v r‖ ≤ 1 := by
  change ‖CPlus.embed v ↑r‖ ≤ 1
  rw [CPlus.norm_embed]
  exact (v.norm_le_one_iff _).mpr (v.toPrime.valuation_le_one r)

def Draw.tf (i : Draw v) : BSD.Flat.TF Point (CPlus v.p) :=
  (supply F).loc v i.t i.ω

lemma Site.U_top (σ : Scale) (z : Site v) :
    Tendsto (fun i : Draw v => U σ i.toShot) z.u atTop :=
  (tickAt_U σ z.n).comp z.tick

lemma Site.temp (z : Site v) : Tendsto (fun i : Draw v => (i.t : ℝ)) z.u atTop :=
  uTemp_real.comp ((tickAt_t _).comp z.tick)

def Site.siteMap (σ : Scale) (z : Site v) :
    SiteMap Tick (𝓞 F) (Draw v) (CPlus v.p) where
  u := z.u
  e := east
  L i := U σ i.toShot
  t i := i.t
  p := Draw.tf
  L_pos i := U_pos ..
  t_pos i := by positivity
  scale := (z.U_top σ).atTop_mul_atTop₀ z.temp
  realizes i := (supply F).loc_realizes v i.t i.ω
  large i := (supply F).loc_large v i.t i.ω
  temp i := (supply F).loc_temp v i.t i.ω
  invariant i := (supply F).loc_invariant v i.t i.ω
  norm_surj h := CPlus.exists_norm_eq _ h
  σ := Draw.toTick
  ϕ := coeff v
  integral := norm_coeff v

/-- Small register sizes relative to temperature. -/
def Slow (A : Shape Tick) : Prop :=
  ∀ b : Shot, Tendsto (fun t : Temp => Real.log (A.card ⟨b,t⟩) / t) uTemp (𝓝 0)

open CategoryTheory MonoidalCategory H2

variable {m : Menu Tick} {σ : Scale} {s : Finset (FPlace F)} {X Y : m.rig (𝓞 F)}

abbrev Site.atlas (σ : Scale) (z : Site v) (m : Menu Tick) :=
  (z.siteMap σ).stage m

/-- A family of parametrized paths. We'll use only nonnegative times. -/
abbrev Trail (σ : Scale) (s : Finset (FPlace F)) (X : m.rig (𝓞 F)) :=
  ∀ v : s, ∀ z : Site v.val, ℝ → (z.atlas σ m).geo.pt X

namespace Trail

def tensor (x : Trail σ s X) (y : Trail σ s Y) : Trail σ s (X ⊗ Y) :=
  fun v z t => x v z t ⊗ₛ y v z t

def sym (x : Trail σ s X) (e : X ≅ Y) : Trail σ s Y :=
  fun v z t => e ◃ x v z t

def dil (x : Trail σ s X) (c : ℝ) : Trail σ s X :=
  fun v z t => x v z (c*t)

def basis (σ : Scale) (s : Finset (FPlace F)) (X : m.rig (𝓞 F)) {A}
    (e : Coords X.shape A (𝓞 F)) (f : Score A) : Trail σ s X :=
  fun _ z t => (z.atlas σ m).basis X e (t • f)

def Agree (x y : Trail σ s X) : Prop :=
  ∀ᶠ n in σ.f, ∀ v r, ∀ t ≥ (0:ℝ), x v ⟨n,r⟩ t = y v ⟨n,r⟩ t

end Trail

def Tester (x : Trail σ s X) : Prop :=
  ∃ A, ∃ (e : Coords X.shape A (𝓞 F)) (f : Score A), e.Small ∧ x.Agree (.basis σ s X e f)

/-- A fee is a negative Busemann difference on the ray. -/
def fee {Z : Type*} [MetricSpace Z] [Zero Z] (a : ℝ → Z) (b : Z) : ℝ :=
  limUnder atTop fun t => (dist (a t) 0 ^ 2 - dist (a t) b ^ 2) / (2*t)

/-- The comparison inequality. -/
def Follows (x y : Trail σ s X) (p : ℝ) : Prop :=
  ∀ c > (0:ℝ), ∀ ε > (0:ℝ), ∀ᶠ n in σ.f, ∀ v r,
    ∑ w : s, wf w.val * sampleMean w.val (fun r' =>
      fee (x w ⟨n,r'⟩) (y w ⟨n,r'⟩ 1)) ≤
    p + ε + (∑ w ∈ s, wf w) / c * fee (x v ⟨n,r⟩) (y v ⟨n,r⟩ c)

/-- Paths are rays at every site (eventually in n), of common scalar
component (depending on n). -/
def Trail.Straight (x : Trail σ s X) : Prop :=
  ∀ᶠ n in σ.f, ∃ b : ℝ, ∀ v r,
    x v ⟨n,r⟩ 0 = 0 ∧
    CAT.Ray (x v ⟨n,r⟩) (dist (x v ⟨n,r⟩ 1) 0) ∧
    vol (x v ⟨n,r⟩ 1) = b

/-- Left factor families. -/
abbrev Wagon (s : Finset (FPlace F)) (A : Shape Tick) :=
  ℝ → ∀ v : s, Scroll A (CPlus v.val.p)

/-- A left factor realizes a point with a moment bound from both sides. -/
def RealizesAt (σ : Scale) (X : m.rig (𝓞 F)) (z : Site v)
    (b : Scroll X.shape (CPlus v.p)) (x : (z.atlas σ m).geo.pt X) (d c : ℝ) : Prop :=
  let a := z.siteMap σ
  let y : a.RowType X := fun i => b i.toTick
  ∃ g : a.RowType X, a.Pair y g ∧ (z.atlas σ m).eval X g = x ∧
    a.quote y (.origin _) d ≤ c ∧
    a.quote (.origin _) g d ≤ c

/-- Uniformly realized by a given left factor family.
For each ratio of contraction distance to time, a constant simultaneously
bounds quote/time against origin and in reverse for all sites and times,
eventually in n. Via Mellin, this control amounts to exponential moments. -/
structure Fit (x : Trail σ s X) (b : Wagon s X.shape) : Prop where
  straight : x.Straight
  represents : ∀ d > (0:ℝ), ∃ C : ℝ, ∀ᶠ n in σ.f, ∀ v r, ∀ t > (0:ℝ),
    RealizesAt σ X (v := v.val) ⟨n,r⟩ (b t v) (x v ⟨n,r⟩ t) (t*d) (t*C)

section
variable {x x' x'' : Trail σ s X}

lemma Trail.Agree.refl (x : Trail σ s X) : x.Agree x :=
  Eventually.of_forall fun _ _ _ _ _ => rfl

lemma Trail.Agree.symm (h : x.Agree x') : x'.Agree x := by
  filter_upwards [h] with n hn v r t ht using (hn v r t ht).symm

lemma Trail.Agree.trans (h : x.Agree x') (h' : x'.Agree x'') : x.Agree x'' := by
  filter_upwards [h,h'] with n hn kn v r t ht using (hn v r t ht).trans (kn v r t ht)

lemma Tester.congr (h : Tester x) (e : x.Agree x') : Tester x' := by
  obtain ⟨A,d,f,s,h⟩ := h
  exact ⟨A,d,f,s,e.symm.trans h⟩

lemma Tester.basis {A} (e : Coords X.shape A (𝓞 F)) (f : Score A) (h : e.Small) :
    Tester (.basis σ s X e f) :=
  ⟨_,_,_,h,.refl _⟩

lemma Tester.tensor {y : Trail σ s Y} (h : Tester x) (k : Tester y) :
    Tester (x.tensor y) := by
  obtain ⟨_,d,f,a,h⟩ := h
  obtain ⟨_,e,g,b,k⟩ := k
  refine ⟨_, d.kron e, f.kron g, a.kron b, ?_⟩
  filter_upwards [h,k] with n hn kn v r t ht
  rw [Trail.tensor, hn v r t ht, kn v r t ht]
  unfold Trail.basis
  rw [← Score.kron_smul]
  exact (Stage.basis_kron ..).symm

lemma Tester.sym (h : Tester x) (e : X ≅ Y) :
    Tester (x.sym e) := by
  obtain ⟨_,d,f,a,h⟩ := h
  refine ⟨_, (Coords.iso e).mul d, f, .mul (.iso e) a, ?_⟩
  filter_upwards [h] with n hn v r t ht
  rw [Trail.sym, hn v r t ht]
  exact (Stage.basis_act ..).symm

lemma Tester.blk {Z} {y : Trail σ s Y} (h : Tester x) (k : Tester y) (p : SumFrame X Y Z) :
    Tester (fun v z t => p⟬x v z t, y v z t⟭ : Trail σ s Z) := by
  obtain ⟨_,d,f,a,h⟩ := h
  obtain ⟨_,e,g,b,k⟩ := k
  refine ⟨_, (Coords.frame p).mul (d.bidi e), f.concat g, .mul (.frame p) (a.bidi b), ?_⟩
  filter_upwards [h,k] with n hn kn v r t ht
  rw [hn v r t ht, kn v r t ht]
  unfold Trail.basis
  rw [← Score.concat_smul]
  exact (Stage.basis_blk ..).symm

lemma Tester.dil (h : Tester x) {c : ℝ} (hc : 0 ≤ c) : Tester (x.dil c) := by
  obtain ⟨_,d,f,a,h⟩ := h
  refine ⟨_, d, c • f, a, ?_⟩
  filter_upwards [h] with n hn v r t ht
  rw [Trail.dil, hn v r _ (mul_nonneg hc ht), Trail.basis, Trail.basis, smul_smul, mul_comm t]

lemma Tester.zero :
    Tester (fun _ _ _ => 0 : Trail σ s X) := by
  refine ⟨_,.refl _ _,0,.refl, Eventually.of_forall fun _ _ _ _ _ => ?_⟩
  simp [Trail.basis]

lemma Tester.shift (h : Tester x) (c : ℝ) :
    Tester (fun v z t => H2.shift (t*c) (x v z t) : Trail σ s X) := by
  obtain ⟨_,d,f,a,h⟩ := h
  refine ⟨_, d, f + .const _ c, a, ?_⟩
  filter_upwards [h] with n hn v r t ht
  rw [hn v r t ht, Trail.basis, Trail.basis, smul_add, ← Stage.basis_shift]
  rfl
end

lemma Tester.bound {x : Trail σ s X} (h : Tester x) :
    ∃ C : ℝ, ∀ᶠ n in σ.f, ∀ v r, ∀ t ≥ (0:ℝ),
      H2.shift (-(t*C)) 0 ≤ x v ⟨n,r⟩ t ∧ x v ⟨n,r⟩ t ≤ H2.shift (t*C) 0 := by
  obtain ⟨_,d,f,a,h⟩ := h
  obtain ⟨C,hC⟩ := f.bound
  refine ⟨C, ?_⟩
  filter_upwards [h] with n hn v r t ht
  rw [hn v r t ht]
  apply Stage.bound_basis
  intro i b
  rw [Score.smul_apply,abs_mul,abs_of_nonneg ht]
  exact mul_le_mul_of_nonneg_left (hC ..) ht

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx
