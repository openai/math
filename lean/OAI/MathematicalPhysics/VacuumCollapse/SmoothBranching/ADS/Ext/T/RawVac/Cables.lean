module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac.Venue

/-!
# Pages for the hard-field solver

Go between tensor pages and matrices of collar waveforms. This includes
sharp regularity, width and liftability. For use with the soft-metric
response solver (`Soft`), as well as presentation of the resulting hard
field and private restorations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Tempo

open ZoomCalc hiding box
open scoped Matrix ComplexConjugate Jazz
open Filter R Ricci Horn
open Ell Ell.Mer

variable [Request] [Design] [Block] [Radii.Spec]

structure Cable (w : ℝ) (zone : Set (KV 2)) (F : Ward.Tensor) : Prop where
  lifts : LiftsOn (Function.uncurry F) (zone ×ˢ Set.univ)
  width {Z} : Z ∈ zone → ∀ ψ, Hol (fun Y => F Y ψ) (disc (w-rVal) Z)
  reg : Luma.Reg Round.wind zone F
  sym {Z} : Z ∈ zone → ∀ ψ, (F Z ψ).IsSymm

def Fee (zone : Set (KV 2)) (p : ℝ) (F : Ward.Tensor) :=
  ∀ ⦃Z⦄, Z ∈ zone → ∀ ψ, Price p (F Z ψ)

structure Feed (w : ℝ) (zone : Set (KV 2)) (F : Ward.Tensor) : Prop extends Cable w zone F where
  cost : Fee zone (10*w) F

variable {w : ℝ} {zone : Set (KV 2)} {F G : Ward.Tensor}

lemma Cable.page [Ridge] (h : Cable w zone F) (j δ) :
    Ward.Page (space j δ zone) w F :=
  ⟨h.lifts,h.width,h.reg⟩

lemma cable_allowed [Ridge] {j δ}
    (h : Ward.Allowed (space j δ zone) w F) : Cable w zone F :=
  ⟨h.page.lifts,h.page.width,h.page.reg,fun z => h.sym z⟩

lemma Cable.mono {w' zone'} (h : Cable w zone F) (le : w ≤ w') (sub : zone' ⊆ zone) :
    Cable w' zone' F where
  lifts := h.lifts.mono (Set.prod_mono sub (Set.Subset.refl _))
  width z ψ := (h.width (sub z) ψ).mono (fun _ d => High.mono d (sub_le_sub_right le _))
  reg := h.reg.mono sub
  sym z := h.sym (sub z)

lemma Cable.zero : Cable w zone 0 where
  lifts := .const 0
  width _ _ := .const 0
  reg := .zero
  sym _ _ := Matrix.isSymm_zero

lemma Feed.zero : Feed w zone 0 := ⟨.zero,fun _ _ _ => Price.zero⟩

lemma Cable.add (h : Cable w zone F) (k : Cable w zone G) :
    Cable w zone (F+G) :=
  ⟨h.lifts.add k.lifts, fun z ψ => (h.width z ψ).add (k.width z ψ),
    h.reg.add k.reg,fun z ψ => (h.sym z ψ).add (k.sym z ψ)⟩

lemma Cable.smul (h : Cable w zone F) (c : K) : Cable w zone (c • F) :=
  ⟨(LiftsOn.const c).smul h.lifts,fun z ψ => (Hol.const c).smul (h.width z ψ),
    h.reg.linear (c • LinearMap.id),fun z ψ => (h.sym z ψ).smul c⟩

lemma Cable.sub (h : Cable w zone F) (k : Cable w zone G) :
    Cable w zone (F-G) := by
  simpa [sub_eq_add_neg] using h.add (k.smul (-1))

lemma cable_steady [Ridge] [FourierTheory] {j g}
    (h : Soft.Local j w zone g) : Cable w zone (steady j g) where
  lifts := h.lifts.comp LiftsOn.id.fst (fun _ t => t.1)
  width z _ := h.hol _ z
  reg := .plain fun _ z _ => h.core z
  sym z _ := h.symm _ z

/-! ## Mean -/

section
variable [IntegrationTheory]

lemma arc_average {f : K → Ward.Tensor} {Z}
    (h : ∀ t ∈ delta, Cable w zone (f t))
    (z : Z ∈ zone)
    (a : ∀ ψ, Arc (fun t => f t Z ψ)) :
    Arc (fun t => average (f t) Z) :=
  arc_integralZ (fun ψ _ => a ψ) fun t ht => ((h t ht).reg.trig z).lifts.integrableZ _

lemma Feed.load [FourierTheory] [GenericTheory] (h : Feed w zone F) (d : Floor w zone) :
    Soft.Load w zone (average F) where
  lifts := LiftsOn.integralZ_finite
    (h.lifts.mono (Set.prod_mono (Set.Subset.refl _) (Set.subset_univ _)))
  hol _ z := hol_integralZ (fun ψ _ => h.width z ψ)
    (fun _ y => (h.reg.trig (d.pad _ z y)).lifts.integrableZ _)
  symm Z z := by
    ext a b
    rw [Matrix.transpose_apply,average,Broadcast.integral_matrix,Broadcast.integral_matrix]
    exact integralZ_congr fun ψ _ => (h.sym z ψ).apply _ _
  price Z z := by
    rw [average, ← zero_add (10*w)]
    exact price_integralZ_finite (by simpa using (Price.one (A:=K)))
      (LiftsOn.mono (h.reg.trig z).lifts (Set.subset_univ _)) (fun _ _ => h.cost z _)
  core Z c := by
    let u t := -Luma.turn Round.wind (Z t)
    have m : Set.MapsTo Z delta zone := fun _ t => d.small _ (c.core_at t).price
    have a ψ : Arc (fun t => F (Z t) (ψ + u t)) := by
      simpa [sub_eq_add_neg,u] using h.reg.arc c m ψ
    refine (arc_integralZ (μ:=unitZ) (fun ψ _ => a ψ)
      (fun t e => ((h.reg.trig (m e)).translate (u t)).lifts.integrableZ _)).congr ?_
    intro t e
    have g := h.reg.trig (m e)
    exact unitZ_translate (u t) g.periodic g.lifts

end

/-! ## Inward -/

def listen [Arts] (F : Ward.Tensor) : Mat :=
  Matrix.of fun a b => R.snap (fun Z ψ => KC.ofK (F Z ψ a b))

lemma cable_listen [Arts] (d : Floor w zone) (h : Cable w zone F)
    {p} (b : Fee zone p F) :
    Broadcast 0 (listen F) F := by
  intro Z z ψ i j
  rw [pow_zero,one_mul,listen,Matrix.of_apply,R.snap_apply _ z]
  let L := (Algebra.linearMap K KC).comp (Matrix.entryLinearMap K K i j)
  exact {
    lifts := (h.lifts.linear L).mono (Set.prod_mono d.collar (Set.Subset.refl _))
    reg := (h.reg.linear L).mono d.collar
    bounded := ⟨p, fun _ t ψ => (b (d.collar t) ψ i j).ofK⟩
  }

omit [Radii.Spec] in
lemma stripe_switch (X : KMat 4 4) (a b) :
    switch X a b = tone (stripe true a ^^ stripe true b) * X a b := by
  let f := vec4 (-1:K) (-1) 1 (-1)
  have e i : tone (stripe true i) = f i := by fin_cases i <;> rfl
  rw [switch,flipMat,Matrix.mul_diagonal,Matrix.diagonal_mul,tone_xor,e,e,
      mul_right_comm (f a) (f b)]

namespace Broadcast

variable {n : ℕ} {M N : Mat}

lemma uniq (h : Broadcast n M F) (k : Broadcast n N F) :
    M = N := Matrix.ext fun i j => R.ext fun _ z ψ => (h z ψ i j).trans (k z ψ i j).symm

lemma real (h : Broadcast n M F) : Paired false M := by
  refine fun a b => .of fun Z z ψ => ?_
  simp [turnM,turnP,h z]

lemma reverse (h : Broadcast 0 M F)
    (r : ∀ Z ∈ collar, ∀ ψ, F (swap Z) (-ψ) = switch (F Z ψ)) :
    Paired true M := by
  refine fun a b => .of fun Z z ψ => ?_
  rw [h.plain ((turn_collar ..).mpr z), h.plain z]
  simp only [turnM, turnP, ↓reduceIte, r Z z, stripe_switch]
  cases (_ ^^ _) <;> simp

lemma symm (h : Broadcast n M F) (d : Floor w zone) (k : Cable w zone F) :
    M.IsSymm := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.transpose_apply]
  exact R.ext fun _ z ψ => by rw [h z, h z, (k.sym (d.collar z) ψ).apply]

lemma move {A : K → Mat} {f : K → Ward.Tensor}
    (h : ∀ t ∈ delta, Broadcast n (A t) (f t))
    (a : ∀ Z ∈ collar, ∀ ψ, Arc (fun t => f t Z ψ)) :
    Arc A := by
  refine arc_matrix_iff.mpr fun i j => R.arc_of fun Z z ψ => ?_
  exact ((Arc.const _).mul (arc_matrix_iff.mp (a Z z ψ) i j)).ofK.congr
    (fun t ht => (h t ht z ψ i j).symm)

lemma zero [Arts] (n) : Broadcast n 0 0 := fun _ _ _ _ _ => by simp

lemma fee (h : Broadcast n M F) (d : Floor w zone) {p} (b : Fee zone p F) :
    Price (p+n*periodVal) M :=
  h.cost.mpr fun _ z => b (d.collar z)

end Broadcast

/-! ## Outward -/

def soundOut (M : Mat) : Ward.Tensor :=
  fun Z ψ => Matrix.of fun a b => (M a b Z ψ).re

lemma R.Echo.read_real {x : R} (h : Echo false false x) (Z ψ) :
    x Z ψ = KC.ofK (x Z ψ).re := by
  have t := congrArg KC.im (show Flag false (x Z ψ) from h Z ψ).plus
  simp only [KC.conj_im] at t
  ext
  · simp
  · simp
    exact neg_eq_self.mp t

namespace soundOut

variable {M : Mat}

lemma real (h : Paired false M) (Z ψ a b) :
    M a b Z ψ = KC.ofK (soundOut M Z ψ a b) :=
  (h a b).read_real Z ψ

lemma cast (h : Paired false M) : Broadcast 0 M (soundOut M) := by
  intro Z _ ψ a b
  rw [pow_zero,one_mul]
  exact real h Z ψ a b

lemma price {p} (h : Price p M) (Z ψ) : Price p (soundOut M Z ψ) :=
  fun a b => (h a b Z ψ).re

lemma arc {f : K → Mat} (h : Arc f) (Z ψ) :
    Arc (fun t => soundOut (f t) Z ψ) :=
  arc_matrix_iff.mpr fun a b => (h a b Z ψ).re

lemma quiet (h : ∀ a b, Thin (M a b)) {Z} (z : ¬ Luma.Ring Z) :
    soundOut M Z = 0 := by
  funext ψ; ext a b
  simp [soundOut,h a b z]

lemma symm (h : M.IsSymm) (Z ψ) : (soundOut M Z ψ).IsSymm := by
  ext a b
  simp only [Matrix.transpose_apply,soundOut,Matrix.of_apply,h.apply a b]

lemma reverse (h : Paired true M) (Z ψ) :
    soundOut M (swap Z) (-ψ) = switch (soundOut M Z ψ) := by
  ext a b
  rw [stripe_switch]
  simp only [soundOut,Matrix.of_apply]
  change (M a b (turnM true Z) (turnP true ψ)).re = _
  rw [h a b]
  cases (_ ^^ _) <;> simp

lemma lifts (h : ∀ a b, Thin (M a b)) :
    Lifts (Function.uncurry (soundOut M)) :=
  LiftsOn.matrix fun a b => LiftsOn.linear (h a b).lifts KC.reₗ

variable [Arts]

private def into : (Ix → Ix → KC) →ₗ[K] KMat 4 4 where
  toFun z := Matrix.of fun a b => (z a b).re
  map_add' _ _ := Matrix.ext fun _ _ => map_add KC.reₗ _ _
  map_smul' _ _ := Matrix.ext fun _ _ => map_smul KC.reₗ _ _

lemma cable [FourierTheory] [ArcTheory] [ElemTheory]
    (h : ∀ a b, Thin (M a b)) (sy : M.IsSymm) :
    Cable (rVal+s 250) Set.univ (soundOut M) where
  lifts := LiftsOn.mono (lifts h) (Set.subset_univ _)
  width {Z} _ ψ _ c m :=
    arc_matrix_iff.mpr fun a b => ((M a b).hol_sheet Z ψ c
      (fun _ t => High.mono (m t) (by tune_time))).re
  reg :=
    have e : Luma.Reg Round.wind Set.univ (fun Z ψ a b => M a b Z ψ) :=
      .pi fun a => .pi fun b => (M a b).reg _
    e.linear into
  sym _ ψ := symm sy _ ψ

end soundOut

/-! ## The hard part, as a page -/

structure Featured (u : Ward.Tensor) : Prop where
  cable : Cable (rVal+s 250) Set.univ u
  peak (Z ψ) : Price loudVal (u Z ψ)
  ring {Z} : ¬ Luma.Ring Z → u Z = 0
  mean (Z) : average u Z = 0
  mixed (Z) (a b : Fin 4) {k : KV 2} (h : CartInt k) (hA : k 0 ≠ 0) (hB : k 1 ≠ 0) :
    Price (3*hVal) (fourierCoeffZ (fun ψ => KC.ofK (u Z ψ a b)) k)
  square (Z ψ i) : Price (4*hVal) (u Z ψ (Soft.fiber i) (Soft.fiber i))

namespace Featured

variable {u : Ward.Tensor} (f : Featured u)

include f

lemma local_cable (d : Floor w zone) : Cable w zone u :=
  f.cable.mono d.width (Set.subset_univ _)

lemma off [Ridge] (j g) : Offstage j g (steady j g + u) := by
  intro Z z
  rw [Pi.add_apply,f.ring (mt Zone.ring_in z),add_zero]

end Featured

namespace Session

variable [Arts] [FourierTheory] [ArcTheory] [ElemTheory] [IntegrationTheory]
variable [Ridge] {j : Center}

def showpiece (S : Session j) := soundOut S.hard

def act (S : Session j) (g : ProfileM) := steady j g + S.showpiece

lemma cast_act {S : Session j} {g} (e : Broadcast 0 S.field (steady j g)) :
    Broadcast 0 S.metric (S.act g) :=
  e.add (soundOut.cast S.real_hard)

variable [Ridge.Valid]

lemma Good.featured {S : Session j} (h : S.Good) : Featured S.showpiece where
  cable := soundOut.cable h.soft_hard S.symm_hard
  peak := soundOut.price h.price_hard
  ring := soundOut.quiet h.soft_hard
  square Z ψ i := (h.square i Z ψ).re
  mean Z := by
    by_cases z : Z ∈ collar
    · ext a b
      have t : Broadcast 0 S.hard S.showpiece := soundOut.cast S.real_hard
      apply KC.ofK_injective
      rw [Matrix.zero_apply, average, ← t.mean.plain z 0 a b, h.zero]; simp
    · exact average_const (soundOut.quiet h.soft_hard (mt Zone.ring_in z))
  mixed Z a b k t l0 l1 := by
    rw [show (fun ψ => KC.ofK (S.showpiece Z ψ a b)) = S.hard a b Z from
      funext fun ψ => (soundOut.real S.real_hard Z ψ a b).symm]
    by_cases n : fourierCoeffZ (S.hard a b Z) k = 0
    · rw [n]; exact .zero
    obtain ⟨m,e⟩ := (Luma.limited_lattice t).mp ((S.hard a b).trig Z |>.limited t n)
    subst k
    have nz (i) : m i ≠ 0 := by fin_cases i <;> [simpa using l0;simpa using l1]
    change Price _ (fourierCoeffZ _ (castFreq m))
    simpa [band_apply,note_apply] using
      (h.mixed nz a b Z 0).mono (show 3*hVal ≤ mixVal by tune_time)

lemma Good.show_reverse {S : Session j} (h : S.Good) (r : S.Rev) (Z ψ) :
    S.showpiece (swap Z) (-ψ) = switch (S.showpiece Z ψ) :=
  soundOut.reverse (h.reverse_hard r) Z ψ

lemma Moves.show_arc {s : K → Session j} (h : Moves s) (Z ψ) :
    Arc (fun t => (s t).showpiece Z ψ) :=
  soundOut.arc h.hard Z ψ

end Session

/-! ## Private series -/

variable [Ridge]

structure Series (j : Center) (δ : KV 2) (w : ℝ) (zone : Set (KV 2))
    (A : Ward.Tensor) (solve : Ward.Tensor → Ward.Tensor) : Prop where
  cable {f} : Feed w zone f → Cable w zone (solve f)
  cost {f} : Feed w zone f → Fee zone 0 (solve f)
  arc {f : K → Ward.Tensor} (h : ∀ t ∈ delta, Feed w zone (f t))
    (a : ∀ Z ∈ zone, ∀ ψ, Arc (fun t => f t Z ψ)) :
    ∀ Z ∈ zone, ∀ ψ, Arc (fun t => solve (f t) Z ψ)
  agree : Set.EqOn (solve 0) A zone
  recover {f} : Feed w zone f →
    Ward.Recover (space j δ zone) (solve f) ((space j δ zone).density (solve f) - f)

namespace Series

variable [ArcTheory] {j δ A solve} (h : Series j δ w zone A solve)

include h

private lemma lip {p} (f : Feed w zone F) (g : Feed w zone G)
    (d : Fee zone p (F-G)) :
    Fee zone (p-10*w) (solve F - solve G) := by
  intro Z z ψ
  by_cases e : p-10*w ≤ 0
  · exact ((h.cost f z ψ).sub (h.cost g z ψ)).mono e
  let a := mon (p-10*w)
  let L (t : K) := (t*a⁻¹) • (F-G) + G
  have m : ExactPrice (p-10*w) a := .mon _
  have u (t : K) (ht : t ∈ delta) : Feed w zone (L t) :=
    ⟨((f.toCable.sub g.toCable).smul _).add g.toCable, fun _ x y =>
      ((((show High 0 t from ht).price.mul m.inv.price).smul (d x y)).mono
        (by price [] : 10*w ≤ 0 + -(p-10*w) + p)).add (g.cost x y)⟩
  have af : Arc (fun t => solve (L t) Z ψ) :=
    h.arc u (fun _ _ _ => ((Arc.id.mul (.const _)).smul (.const _)).add (.const _)) Z z ψ
  have ha : a ∈ delta := m.high_iff.mpr (lt_of_not_ge e)
  simpa [L,m.ne_zero] using
    af.price_sub (fun t x => h.cost (u t x) z ψ) ha zero_mem_delta
      (show Price (p-10*w) (a - 0) by simpa using m.price)

lemma restorable (l : 10*w ≤ s 510) : Ward.Restorable (space j δ zone) w A := by
  have feed {f} (e : Ward.Allowed (space j δ zone) w f) : Feed w zone f :=
    ⟨cable_allowed e,fun _ z ψ => (e.cost z ψ).mono (l.trans (by tune_time))⟩
  refine ⟨solve,{
    page := fun e => (h.cable (feed e)).page _ _
    sym := fun e _ z => (h.cable (feed e)).sym z
    lip := fun e f d _ z ψ =>
      (h.lip (feed e) (feed f) d z ψ).mono (sub_le_sub_left l _)
    recover := fun e => h.recover (feed e)
    near := ?_
  }⟩
  intro f p e d Z z ψ
  have t := h.lip (feed e) .zero (p:=p) (by rw [sub_zero]; exact d) z ψ
  rw [Pi.sub_apply,h.agree z] at t
  exact t.mono (sub_le_sub_left l _)

end Series

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac
