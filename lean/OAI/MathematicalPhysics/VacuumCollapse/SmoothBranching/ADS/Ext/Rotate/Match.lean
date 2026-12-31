module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Avg.OAverageCore

/-!
# Matching terms under symmetries

Vocabulary and basic lemmas for symmetry of invocations of the WKB
solvers. Work directly with two calls in K.

* How to compare terms in those calls: combine a spacetime and scalar
  transformation `φ : Map` with a clock transformation (`Mirror` or
  `Mirrors`), momentum dilation by `c`, and a permutation `π` of the
  tags for series.
* How to compare solver parameters: we give the key assumptions
  (`OpsMatch`, `DeviceMatch`) under which we can expect matching
  inputs to give matching outputs.

These are all exact and local (restricted to a domain), including for
the full profiles as actual functions of the shifts and spacetime or
phase space point.

Also gives basic tools for series (including the transfer `InSync.eval`
to evaluation) and the symmetry theorem for the optical solver
(`OpticsTheory`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate

set_option autoImplicit false

@[expose] public section

noncomputable section

section

open ZoomCalc

/-! ## Matching -/

variable {σ : Type}

/-- Reindex a multi-index according to `π` acting on tags. -/
def perm (π : Equiv.Perm σ) (n : MI σ) : MI σ :=
  fun j => n (π.symm j)

/-- Lift a relation to series. We use this to state that two formal fields
match under a transformation, with tags being permuted by `π`, through a
set `D` of degrees. -/
def InSync {A : Type} (π : Equiv.Perm σ) (D : Set (MI σ)) (R : A → A → Prop)
    (f f' : Series σ A) : Prop :=
  ∀ ⦃n⦄, n ∈ D → R (f n) (f' (perm π n))

section

variable [Zoom] {Θ i : Type}

/-- Matching tensor fields on `U`. -/
def FieldMatch (φ : Map) (U : Set K4) (f f' : MF) : Prop :=
  ∀ ⦃x⦄, x ∈ U → f' (φ.iso.pos x) = φ.mat (f x)

/-- Matching tensor profiles, with `r` relating shifts. -/
def ProfileMatch (φ : Map) (U : Set K4) (r : Θ → Θ → Prop)
    (f f' : Raw.Profile Θ) : Prop :=
  ∀ ⦃θ θ'⦄, r θ θ' →
    ∀ ⦃x⦄, x ∈ U → f' (θ', φ.iso.pos x) = φ.mat (f (θ, x))

/-- The vacuum operators respect the matching, on sane inputs. -/
structure OpsMatch (φ : Map) (U : Set K4) (r : Θ → Θ → Prop)
    (Z Z' : Raw.Zone Θ) (o o' : Raw.Ops Θ) : Prop where
  C {f f'} : Z.saneY f → Z'.saneY f' →
    ProfileMatch φ U r f f' → ProfileMatch φ U r (o.C f) (o'.C f')
  T {f f'} : Z.saneF f → Z'.saneF f' →
    ProfileMatch φ U r f f' → ProfileMatch φ U r (o.T f) (o'.T f')

/-- Matching phase space functions, scaled by `c ^ d`. -/
def PhaseMatch (φ : Map) (Y : Avg.Port) (c : K) (d : ℕ)
    (f f' : OH) : Prop :=
  ∀ ⦃z⦄, z ∈ Y → f' (φ.lift c z) = c ^ d • φ.scalar (f z)

/-- Matching optical waves, scaled by `c ^ d`, with `r` relating shifts. -/
def WaveMatch (φ : Map) (Y : Avg.Port) (c : K) (r : Θ → Θ → Prop) (d : ℕ)
    (f f' : Avg.Wave Θ) : Prop :=
  ∀ ⦃θ θ'⦄, r θ θ' →
    ∀ ⦃z⦄, z ∈ Y → f' (θ', φ.lift c z) = c ^ d • φ.scalar (f (θ, z))

variable [Finite i]

/-- Qualification of inputs for the primitive. -/
structure Suitable (Ω : Avg.Port) (B : Avg.Guard i) (f : OP i) : Prop where
  admit : B.Admit Ω f
  well : ∃ w, Avg.Well w (Avg.over Ω) f

/-- The optical devices match, on suitable inputs. The primitive takes data
scaling with degree two to outputs scaling with degree one. -/
structure DeviceMatch (φ : Map) (Y : Avg.Port) (c : K) (flip : Bool)
    (Ω Ω' : Avg.Port) (B B' : Avg.Guard i) (D D' : Avg.Device i) : Prop where
  χ ⦃z⦄ : z ∈ Y → D'.χ (φ.lift c z) = φ.scalar (D.χ z)
  M ⦃z⦄ : z ∈ Y →
    Matrix.of (fun j k => D'.M j k (φ.lift c z)) = φ.mat (Matrix.of (fun j k => D.M j k z))
  J {f f'} : Suitable Ω B f → Suitable Ω' B' f' →
    WaveMatch φ Y c (Mirror flip) 2 f f' →
    WaveMatch φ Y c (Mirror flip) 1 (D.J f) (D'.J f')

end

/-! ## Reindexing series -/

section

variable (π : Equiv.Perm σ) (m n : MI σ)

theorem perm_apply (j : σ) : perm π n j = n (π.symm j) := rfl

@[simp] theorem perm_apply_apply (j : σ) : perm π n (π j) = n j := by simp [perm]

@[simp] theorem perm_zero : perm π 0 = 0 := rfl

theorem perm_add : perm π (m + n) = perm π m + perm π n := rfl

@[simp] theorem perm_refl : perm (Equiv.refl σ) n = n := rfl

@[simp] theorem perm_one : perm (1 : Equiv.Perm σ) n = n := rfl

theorem perm_trans (ρ : Equiv.Perm σ) : perm (π.trans ρ) n = perm ρ (perm π n) := rfl

@[simp] theorem perm_symm_perm : perm π.symm (perm π n) = n :=
  funext (perm_apply_apply π n)

@[simp] theorem perm_perm_symm : perm π (perm π.symm n) = n :=
  funext (perm_apply_apply π.symm n)

/-- The induced permutation of multi-indices. -/
def permEquiv : Equiv.Perm (MI σ) where
  toFun := perm π
  invFun := perm π.symm
  left_inv := perm_symm_perm π
  right_inv := perm_perm_symm π

@[simp] theorem permEquiv_apply : permEquiv π n = perm π n := rfl
@[simp] theorem permEquiv_symm : (permEquiv π).symm = permEquiv π.symm := rfl

variable {m n}

@[simp] theorem perm_inj : perm π m = perm π n ↔ m = n :=
  (permEquiv π).injective.eq_iff

@[simp] theorem perm_eq_zero : perm π n = 0 ↔ n = 0 :=
  perm_inj π (n := 0)

@[simp] theorem perm_le : perm π m ≤ perm π n ↔ m ≤ n := by
  constructor
  · intro h j
    simpa using h (π j)
  · exact fun h _ => h _

@[simp] theorem perm_lt : perm π m < perm π n ↔ m < n := by
  simp only [lt_iff_le_not_ge, perm_le]

@[simp] theorem perm_basis (j : σ) : perm π (MI.basis j) = MI.basis (π j) := by
  classical
  funext i
  obtain ⟨k, rfl⟩ := π.surjective i
  simp [MI.basis_apply]

variable [Finite σ]

@[simp] theorem size_perm (n) : MI.size (perm π n) = n.size := by
  induction n using MI.induction <;> simp_all [perm_add]

variable {A : Type*} [AddCommMonoid A]

theorem weight_perm (n) (w : σ → A) :
    MI.weight w (perm π n) = MI.weight (w ∘ π) n := by
  induction n using MI.induction <;> simp_all [perm_add]

/-- Reindex a sum over a degree's splits. -/
theorem split_perm (n) (f : MI σ × MI σ → A) :
    ∑ e ∈ (perm π n).split, f e =
      ∑ e ∈ n.split, f (perm π e.1, perm π e.2) := by
  symm
  exact Finset.sum_equiv ((permEquiv π).prodCongr (permEquiv π))
    (by simp [← perm_add]) (fun _ _ => rfl)

/-- Reindex an evaluation. -/
theorem eval_perm (d : ℕ) (f : Series σ A) :
    f.eval d = ∑ n ∈ MI.cap d, f (perm π n) :=
  (Finset.sum_equiv (permEquiv π) (by simp) (fun _ _ => rfl)).symm

end

/-! ## Additive properties and evaluation -/

section

variable {A : Type} [AddCommGroup A]

/-- Relation closed under addition and subtraction. -/
class AdditiveMatch (R : A → A → Prop) : Prop where
  zero : R 0 0
  sub {a b a' b'} : R a a' → R b b' → R (a - b) (a' - b')

namespace AdditiveMatch

variable {R : A → A → Prop} [AdditiveMatch R]

theorem neg {a a'} (h : R a a') : R (-a) (-a') := by
  simpa only [zero_sub] using sub zero h

theorem add {a b a' b'} (ha : R a a') (hb : R b b') : R (a + b) (a' + b') := by
  simpa only [sub_neg_eq_add] using sub ha (neg hb)

theorem sum {ι : Type*} {s : Finset ι} {f f' : ι → A} (h : ∀ i ∈ s, R (f i) (f' i)) :
    R (∑ i ∈ s, f i) (∑ i ∈ s, f' i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact add (h _ (Finset.mem_insert_self ..)) (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

instance (π : Equiv.Perm σ) (D) :
    AdditiveMatch (InSync π D R) where
  zero _ _ := zero
  sub ha hb _ hn := sub (ha hn) (hb hn)

end AdditiveMatch

namespace InSync

variable {R : A → A → Prop} {π : Equiv.Perm σ} {D : Set (MI σ)} {f f' : Series σ A}

omit [AddCommGroup A] in
theorem mono {S} (h : InSync π D R f f') (hs : S ⊆ D) :
    InSync π S R f f' :=
  fun _ hn => h (hs hn)

variable [AdditiveMatch R]

theorem single (n) {a a'} (h : R a a') :
    InSync π D R (Series.single n a) (Series.single (perm π n) a') := by
  classical
  intro k _
  simp only [Series.single_apply, perm_inj]
  split
  · exact h
  · exact AdditiveMatch.zero

/-- Matching transfers to evaluation (truncation through degree `d`). -/
theorem eval [Finite σ] (h : InSync π D R f f')
    {d} (hd : ∀ ⦃n⦄, MI.size n ≤ d → n ∈ D) :
    R (f.eval d) (f'.eval d) := by
  rw [eval_perm π d f', Series.eval]
  exact AdditiveMatch.sum fun _ hn => h (hd (MI.mem_cap.mp hn))

end InSync

end

namespace AdditiveMatch

variable [Zoom] {Θ : Type} (φ : Map) (U : Set K4) (Y : Avg.Port)
  (c : K) (r : Θ → Θ → Prop) (d : ℕ)

instance : AdditiveMatch (FieldMatch φ U) where
  zero _ _ := (map_zero _).symm
  sub ha hb x hx := by rw [Pi.sub_apply, ha hx, hb hx, Pi.sub_apply, map_sub]

instance : AdditiveMatch (PhaseMatch φ Y c d) where
  zero _ _ := by simp
  sub ha hb z hz := by rw [Pi.sub_apply, ha hz, hb hz, Pi.sub_apply, map_sub, smul_sub]

instance : AdditiveMatch (ProfileMatch φ U r) where
  zero _ _ _ _ _ := (map_zero _).symm
  sub ha hb _ _ h x hx := by rw [Pi.sub_apply, ha h hx, hb h hx, Pi.sub_apply, map_sub]

instance : AdditiveMatch (WaveMatch φ Y c r d) where
  zero _ _ _ _ _ := by simp
  sub ha hb _ _ h z hz := by rw [Pi.sub_apply, ha h hz, hb h hz, Pi.sub_apply, map_sub, smul_sub]

end AdditiveMatch

/-! ## Basic facts -/

variable [Zoom] {Θ α : Type} {φ : Map} {U : Set K4} {Y : Avg.Port} {c : K}
  {r : Θ → Θ → Prop} {θ θ' : Θ} {d : ℕ}

theorem ProfileMatch.freeze {f f'} (h : ProfileMatch φ U r f f') (ht : r θ θ') :
    FieldMatch φ U (freeze f θ) (freeze f' θ') := h ht

theorem WaveMatch.freeze {f f'} (h : WaveMatch φ Y c r d f f') (ht : r θ θ') :
    PhaseMatch φ Y c d (freeze f θ) (freeze f' θ') := h ht

theorem FieldMatch.inert {f f'} (h : FieldMatch φ U f f') :
    ProfileMatch φ U r (inert f) (inert f') := fun _ _ _ => h

theorem PhaseMatch.inert {f f'} (h : PhaseMatch φ Y c d f f') :
    WaveMatch φ Y c r d (inert f) (inert f') := fun _ _ _ => h

section

variable {ι : α → Type} {flip : α → Bool} [DecidableEq α] {θ θ' : Clocks ι}

theorem ProfileMatch.focus {f f'} (h : ProfileMatch φ U (Mirrors flip) f f')
    (ht : Mirrors flip θ θ') (a : α) :
    ProfileMatch φ U (Mirror (flip a)) (Clocks.focus a f θ) (Clocks.focus a f' θ') :=
  fun _ _ hs => h (ht.update hs)

theorem WaveMatch.focus {f f'} (h : WaveMatch φ Y c (Mirrors flip) d f f')
    (ht : Mirrors flip θ θ') (a : α) :
    WaveMatch φ Y c (Mirror (flip a)) d (Clocks.focus a f θ) (Clocks.focus a f' θ') :=
  fun _ _ hs => h (ht.update hs)

/-- Lift the match of operators from a single axis at a time. -/
theorem OpsMatch.act {a : α} {Z Z' : Clocks ι → Raw.Zone (Clock (ι a))}
    {o o' : Clocks ι → Raw.Ops (Clock (ι a))}
    (h : ∀ ⦃θ θ'⦄, Mirrors flip θ θ' →
      OpsMatch φ U (Mirror (flip a)) (Z θ) (Z' θ') (o θ) (o' θ')) :
    OpsMatch φ U (Mirrors flip) (.act a Z) (.act a Z') (.act a o) (.act a o') where
  C hf hf' e t t' ht := (h ht).C (hf t) (hf' t') (e.focus ht a) (ht a)
  T hf hf' e t t' ht := (h ht).T (hf t) (hf' t') (e.focus ht a) (ht a)

end

/-- Devices trivially match if opting out of the optics comparison. -/
theorem DeviceMatch.empty {i : Type} [Finite i] {flip : Bool} {Ω Ω' : Avg.Port}
    {B B' : Avg.Guard i} {D D' : Avg.Device i} :
    DeviceMatch φ ∅ c flip Ω Ω' B B' D D' where
  χ _ h := h.elim
  M _ h := h.elim
  J _ _ _ _ _ _ _ h := h.elim

theorem FieldMatch.symm {f f'} (h : FieldMatch φ U f f') :
    FieldMatch φ.symm (φ.iso.symm.pos ⁻¹' U) f' f := by
  intro x hx
  have h₁ := h (Set.mem_preimage.mp hx)
  rw [Iso.pos_pos_symm] at h₁
  rw [h₁, Map.mat_symm_mat, Map.iso_symm]

theorem Map.scalar_smul (φ : Map) (a : K) (b : KC) :
    φ.scalar (a • b) = a • φ.scalar b :=
  φ.scalar.toLinearMap.map_smul a b

theorem PhaseMatch.smul {f f'} (h : PhaseMatch φ Y c d f f') (s : K) :
    PhaseMatch φ Y c d (s • f) (s • f') := by
  intro z hz
  rw [Pi.smul_apply, Pi.smul_apply, h hz, Map.scalar_smul, smul_comm]

theorem WaveMatch.smul {f f'} (h : WaveMatch φ Y c r d f f') (s : K) :
    WaveMatch φ Y c r d (s • f) (s • f') :=
  fun _ _ ht => (h.freeze ht).smul s

theorem PhaseMatch.symm {f f'} (h : PhaseMatch φ Y c d f f') (hc : c ≠ 0) :
    PhaseMatch φ.symm (φ.symm.lift c⁻¹ ⁻¹' Y) c⁻¹ d f' f := by
  intro z hz
  have h₁ := h (Set.mem_preimage.mp hz)
  rw [φ.lift_lift_symm hc] at h₁
  rw [h₁, Map.scalar_smul, Map.scalar_symm, Map.scalar_scalar, inv_pow, inv_smul_smul₀ (pow_ne_zero d hc)]

theorem ProfileMatch.symm {f f'} (h : ProfileMatch φ U r f f') (hr : ∀ ⦃a b⦄, r a b → r b a) :
    ProfileMatch φ.symm (φ.iso.symm.pos ⁻¹' U) r f' f :=
  fun _ _ ht => (h.freeze (hr ht)).symm

theorem WaveMatch.symm {f f'} (h : WaveMatch φ Y c r d f f')
    (hc : c ≠ 0) (hr : ∀ ⦃a b⦄, r a b → r b a) :
    WaveMatch φ.symm (φ.symm.lift c⁻¹ ⁻¹' Y) c⁻¹ r d f' f :=
  fun _ _ ht => (h.freeze (hr ht)).symm hc

/-! ## Reality -/

open scoped ComplexConjugate

namespace Map

/-- Pure conjugation. -/
def real : Map := ⟨.ident, true⟩

@[simp] theorem iso_real : real.iso = .ident := rfl
@[simp] theorem star_real : real.star = true := rfl
@[simp] theorem scalar_real (b : KC) : real.scalar b = conj b := by simp [scalar_apply]

@[simp] theorem mat_real (b : KM) : real.mat b = b.map conj := by
  rw [mat_apply, iso_real, Iso.mat_ident]
  exact Matrix.ext fun _ _ => scalar_real _

@[simp] theorem lift_real (z) : real.lift 1 z = z := lift_ident z

theorem real_of_eq_conj {b : KC} (h : b = conj b) : (b.re : KC) = b := by
  have hi : b.im = -b.im := (congrArg KC.im h).trans b.conj_im
  ext
  · simp
  · simp [neg_eq_self.mp hi.symm]

end Map

theorem FieldMatch.real {f} (h : FieldMatch .real U f f) {x} (hx : x ∈ U) (i j) :
    ((f x i j).re : KC) = f x i j := by
  apply Map.real_of_eq_conj
  simpa using congrArg (fun b : KM => b i j) (h hx)

theorem PhaseMatch.real {f} (h : PhaseMatch .real Y 1 d f f) {z} (hz : z ∈ Y) :
    ((f z).re : KC) = f z := by
  apply Map.real_of_eq_conj
  simpa using h hz

theorem ProfileMatch.real {f} (h : ProfileMatch .real U r f f) (ht : r θ θ)
    {x} (hx : x ∈ U) (i j) :
    ((f (θ, x) i j).re : KC) = f (θ, x) i j :=
  (h.freeze ht).real hx i j

theorem WaveMatch.real {f} (h : WaveMatch .real Y 1 r d f f) (ht : r θ θ)
    {z} (hz : z ∈ Y) :
    ((f (θ, z)).re : KC) = f (θ, z) :=
  (h.freeze ht).real hz

end

open ZoomCalc

/-! ## Comparison domains -/

/-- Shared degree conditions for a comparison. -/
structure Coverage {σ : Type} (π : Equiv.Perm σ) (D S S' : Set (MI σ)) : Prop where
  down : MI.Down D
  sub : D ⊆ S
  mapsTo : Set.MapsTo (perm π) D S'

/-- An open phase comparison domain. -/
structure PhaseDomain [Zoom] (φ : Map) (Y : Avg.Port) (c : K)
    (Ω Ω' : Avg.Port) : Prop where
  ne_zero : c ≠ 0
  near ⦃z⦄ : z ∈ Y → NearZ z Y
  sub : Y ⊆ Ω
  mapsTo : Set.MapsTo (φ.lift c) Y Ω'

/-! ## Symmetry of the optical solver -/

open Avg

section

variable [Zoom] {σ : Type} [Finite σ]

/-- Matching outputs at an axis. -/
structure AxisSync (φ : Map) (Y : Port) (c : K) (flip : Bool)
    (π : Equiv.Perm σ) (D : Set (MI σ))
    {i : Type} [Finite i] (U U' : Device i) (H H' : Series σ (OP i)) : Prop where
  gen (ℓ) : InSync π D (WaveMatch φ Y c (Mirror flip) 1) (U.gen H ℓ) (U'.gen H' ℓ)
  flux (ℓ) : InSync π D (PhaseMatch φ Y c 2) (flux H (U.gen H) ℓ) (flux H' (U'.gen H') ℓ)
  gain : InSync π D (PhaseMatch φ Y c 2) (gain H (U.gen H)) (gain H' (U'.gen H'))

variable {α : Type} {ι : α → Type} [LinearOrder α] [Finite α] [∀ a, Finite (ι a)]

/-- Matching outputs of the optical solver. -/
structure OpticsSync (φ : Map) (Y : Port) (c : K) (flip : α → Bool)
    (π : Equiv.Perm σ) (D : Set (MI σ))
    (L L' : Rig ι) (H H' : Series σ (GO ι)) : Prop where
  cut {s} : IsLowerSet s → InSync π D (WaveMatch φ Y c (Mirrors flip) 2)
    (L.cut H s) (L'.cut H' s)
  axis (a) {θ θ'} : Mirrors flip θ θ' →
    AxisSync φ Y c (flip a) π D (L.dev a θ) (L'.dev a θ')
      (focusS a (L.cut H (Set.Iio a)) θ)
      (focusS a (L'.cut H' (Set.Iio a)) θ')

end

class OpticsTheory : Prop where
  /-- The optical solver respects symmetries. Operators need to match
  only on suitable operands (`DeviceMatch`); each invocation can use its
  own frame for the regularity hypotheses. -/
  sync [Zoom] {σ β β' α : Type} {ι : α → Type}
    [Finite σ] [LinearOrder α] [Finite α] [∀ a, Finite (ι a)]
    {A : Frame β σ (Clocks ι)} {L : β → Rig ι} {B Q H}
    (ha : A.Armed L B Q) (hs : A.Start Q H) (b : β)
    {A' : Frame β' σ (Clocks ι)} {L' : β' → Rig ι} {B' Q' H'}
    (ha' : A'.Armed L' B' Q') (hs' : A'.Start Q' H') (b' : β')
    {φ Y c flip π D}
    (hd : Coverage π D A.degrees A'.degrees)
    (hy : PhaseDomain φ Y c (A.Ω b) (A'.Ω b'))
    (hm : ∀ a ⦃θ θ'⦄, Mirrors flip θ θ' →
      DeviceMatch φ Y c (flip a) (A.Ω b) (A'.Ω b') (B b a θ) (B' b' a θ')
        ((L b).dev a θ) ((L' b').dev a θ'))
    (hh : InSync π D (WaveMatch φ Y c (Mirrors flip) 2) (H b) (H' b')) :
    OpticsSync φ Y c flip π D (L b) (L' b') (H b) (H' b')

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate
