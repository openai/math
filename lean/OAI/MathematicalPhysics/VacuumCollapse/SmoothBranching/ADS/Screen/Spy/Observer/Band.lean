module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Spy.Observer.Radials

/-!
# Low angular frequencies

An elementary device instead of a harmonic decomposition. We use a
polynomial kernel on the rotation group, reproducing functions in a
finite angular band. Both on the group (unit quaternions) and the
two-sphere we need price bounds for the orthonormal basis vectors of
such bands; these follow by symmetry.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Spy.Observer

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc hiding wide
open AxK Ext SS Kiosk
open scoped Matrix FastAdd

open Matrix
open KS3 (rotate equator)

variable [Zoom]

theorem read_rotate {q : KS3} {x : Ultra.Hy S3} (h : Reads q x) :
    Reads (rotate q) (S3.rotate x) :=
  fun i j => h.rotate_entry i j

theorem rotate_one : rotate 1 = 1 :=
  (read_rotate .one).eq .one (.of_forall S3.rotate_one)

theorem rotate_mul (p q : KS3) : rotate (p*q) = rotate p * rotate q :=
  let hp := Reads.rep p
  let hq := Reads.rep q
  (read_rotate (hp.mul hq)).eq ((read_rotate hp).mul (read_rotate hq))
    (.of_forall (S3.rotate_mul ..))

theorem rotate_inv (p : KS3) : rotate p⁻¹ = (rotate p)ᵀ :=
  let h := Reads.rep p
  let h' : Reads (rotate p)ᵀ (S3.rotate (rep p))ᵀ := fun i j => h.rotate_entry j i
  (read_rotate h.ks3_inv).eq h' (.of_forall (S3.rotate_inv ..))

theorem rotate_equator (n : KS2) (v : KV 3) :
    rotate (equator n) *ᵥ v = (2 * (n.val ⬝ᵥ v)) • n.val - v :=
  let hn := Reads.rep n
  let hv := Reads.rep v
  (hn.equator.rotate_mulVec hv).eq
    ((((Reads.ofNat 2).mul (hn.ksph_val.kdot hv)).smul hn.ksph_val).sub hv)
    (.of_forall (S3.rotate_equator ..))

abbrev turn (p : KS3) (n : KS2) := KS2.rotate p n

@[simp] theorem turn_one (n : KS2) : turn 1 n = n := Subtype.ext <|
  show rotate 1 *ᵥ n.val = _ by rw [rotate_one, one_mulVec]

theorem turn_comp (p q : KS3) (n : KS2) : turn p (turn q n) = turn (p*q) n :=
  Subtype.ext <| show rotate p *ᵥ rotate q *ᵥ n.val = rotate (p*q) *ᵥ n.val by
    rw [mulVec_mulVec, rotate_mul]

theorem turn_neg (p : KS3) (n : KS2) : turn p (-n) = -turn p n :=
  Subtype.ext (mulVec_neg n.val (rotate p))

theorem vv (u v w : KV 3) : vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  rw [vecMulVec_mulVec]
  ext i
  exact mul_comm _ _

def flip (v : KV 3) : KS3 := equator (KSph.toSph v)

theorem flip_matrix (v : KV 3) :
    (v ⬝ᵥ v) • rotate (flip v) =
      (2:K) • vecMulVec v v - (v ⬝ᵥ v) • 1 := by
  let n := KSph.toSph v
  let r := krad v
  have e : r • n.val = v := KSph.krad_smul_toSph v
  change _ • rotate (equator n) = _
  rw [← krad_sq]
  change r^2 • _ = _ - r^2 • _
  rw [← e]
  refine ext_of_mulVec_single fun i => ?_
  rw [smul_mulVec, rotate_equator, sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec,
    vv, smul_dotProduct, smul_eq_mul]
  module

theorem flip_sends (n m : KS2) (h : n.val + m.val ≠ 0) :
    turn (flip (n.val + m.val)) n = m := by
  let v := n.val + m.val
  have hv : v ⬝ᵥ v ≠ 0 := by rw [← krad_sq]; exact pow_ne_zero _ (KSph.krad_ne h)
  have hh : v ⬝ᵥ v = 2 * (v ⬝ᵥ n.val) := by
    simp [v, n.property, m.property, dotProduct_comm n.val m.val]
    ring
  refine Subtype.ext (smul_right_injective _ hv ?_)
  change _ • (rotate (flip v) *ᵥ n.val) = _
  rw [← smul_mulVec, flip_matrix, sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec,
    vv, hh]
  dsimp [v]
  module

def pole : KS2 := ⟨Pi.single 0 1, by simp⟩

theorem pole_turn (n : KS2) : ∃ q, turn q pole = n := by
  by_cases h : pole.val + n.val = 0
  · let u : KS2 := ⟨Pi.single 1 1, by simp⟩
    refine ⟨equator u, Subtype.ext ?_⟩
    change rotate _ *ᵥ pole.val = _
    rw [rotate_equator, show u.val ⬝ᵥ pole.val = 0 by simp [u, pole], mul_zero, zero_smul]
    exact sub_eq_iff_eq_add.mpr ((add_comm ..).trans h).symm
  exact ⟨_, flip_sends pole n h⟩

theorem transitive (n m : KS2) : ∃ q, turn q n = m := by
  obtain ⟨p, rfl⟩ := pole_turn n
  obtain ⟨q, rfl⟩ := pole_turn m
  exact ⟨q*p⁻¹, by rw [turn_comp, inv_mul_cancel_right]⟩

/-- Polynomial in the rotation matrix entries of degree at most d. -/
inductive Band : ℕ → (KS3 → K) → Prop
  | const {d} (c) : Band d (fun _ => c)
  | entry (i j) : Band 1 (fun p => rotate p i j)
  | add {d f g} : Band d f → Band d g → Band d (fun p => f p + g p)
  | mul {d e f g} : Band d f → Band e g → Band (d+e) (fun p => f p * g p)

variable {d e : ℕ} {f g : KS3 → K}

namespace Band

theorem congr (h : Band d f) (he : ∀ p, f p = g p) : Band d g :=
  funext he ▸ h

theorem up (h : Band d f) (hle : d ≤ e) : Band e f := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  simpa using h.mul (const (d := k) 1)

theorem mul_const (h : Band d f) (c) : Band d (fun p => f p * c) := h.mul (const (d := 0) _)

theorem const_mul (h : Band d f) (c) : Band d (fun p => c * f p) :=
  (h.mul_const c).congr fun _ => mul_comm ..

theorem sub (h : Band d f) (k : Band d g) : Band d (fun p => f p - g p) :=
  (h.add (k.const_mul (-1))).congr fun _ => by simp [sub_eq_add_neg]

theorem sum {ι : Type} {s : Finset ι} {g : KS3 → ι → K}
    (h : ∀ i ∈ s, Band d (fun p => g p i)) :
    Band d (fun p => ∑ i ∈ s, g p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (d := d) 0
  | insert i _ hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem comp (h : Band d f) (a : KS3 → KS3)
    (ha : ∀ i j, Band 1 (fun p => rotate (a p) i j)) :
    Band d (fun p => f (a p)) := by
  induction h with
  | const => exact const _
  | entry => exact ha _ _
  | add _ _ u v => exact u.add v
  | mul _ _ u v => exact u.mul v

theorem left (h : Band d f) (q) : Band d (fun p => f (q*p)) := by
  refine h.comp (q * ·) (fun i j => ?_)
  simp only [rotate_mul, Matrix.mul_apply]
  exact sum fun k _ => (entry k j).const_mul _

theorem right (h : Band d f) (q) : Band d (fun p => f (p*q)) := by
  refine h.comp (· * q) (fun i j => ?_)
  simp only [rotate_mul, Matrix.mul_apply]
  exact sum fun k _ => (entry i k).mul_const _

theorem inv (h : Band d f) : Band d (fun p => f p⁻¹) := by
  refine h.comp (·⁻¹) (fun i j => ?_)
  simp only [rotate_inv, transpose_apply]
  exact entry j i

theorem lifts (h : Band d f) : Lifts f := by
  induction h with
  | const => exact .const _
  | entry i j => exact ⟨fun x => S3.rotate x i j, fun _ _ _ hx => hx.rotate_entry i j⟩
  | add _ _ u v => exact u.add v
  | mul _ _ u v => exact u.mul v

end Band

def band (d : ℕ) : Submodule K (KS3 → K) where
  carrier := {f | Band d f}
  zero_mem' := Band.const 0
  add_mem' := Band.add
  smul_mem' c _ h := Band.const_mul h c

open scoped Pointwise in
instance (d : ℕ) : FiniteDimensional K (band d) := by
  let S := insert 1 (Set.range (fun i : Fin 3 × Fin 3 => fun p => rotate p i.1 i.2))
  have hf (e : ℕ) : (S^e).Finite := by
    induction e with
    | zero => rw [pow_zero]; exact Set.finite_singleton _
    | succ e ih => rw [pow_succ]; exact ih.mul ((Set.finite_range _).insert _)
  let M := Submodule.span K S
  have h1 : 1 ∈ M := Submodule.subset_span (Set.mem_insert ..)
  have hc {e f} (h : Band e f) : f ∈ M^e := by
    induction h with
    | @const e c =>
      have h1' : 1 ∈ M^e := by simpa using M.pow_mem_pow h1 e
      rw [show (fun _ => c) = c • (1 : KS3 → K) from funext fun _ => (mul_one _).symm]
      exact Submodule.smul_mem _ c h1'
    | entry i j => rw [pow_one]; exact Submodule.subset_span (Set.mem_insert_of_mem _ ⟨(i, j), rfl⟩)
    | add _ _ u v => exact Submodule.add_mem _ u v
    | mul _ _ u v => rw [pow_add]; exact Submodule.mul_mem_mul u v
  have : FiniteDimensional K ↥(M^d) := by
    rw [FiniteDimensional, Module.Finite.iff_fg, show M^d = _ from Submodule.span_pow ..]
    exact Submodule.fg_span (hf d)
  exact Submodule.finiteDimensional_of_le (S₂ := M^d) (fun _ h => hc h)

/-- Corresponding scalar angular band on the sphere. -/
structure Rolled (d : ℕ) (u : KS2 → K) : Prop where
  lifts : Lifts u
  orbit : ∀ n, Band d (fun p => u (turn p n))

theorem lifts_turn : Lifts (fun z : KS3 × KS2 => turn z.1 z.2) :=
  ⟨fun z => S2.rotate z.1 z.2, fun _ _ _ h => h.fst.ks2_rotate h.snd⟩

def rolled (d : ℕ) : Submodule K (KS2 → K) where
  carrier := {u | Rolled d u}
  zero_mem' := ⟨.const 0, fun _ => .const 0⟩
  add_mem' := by
    rintro _ _ ⟨h, h'⟩ ⟨g, g'⟩
    exact ⟨h.add g, fun n => (h' n).add (g' n)⟩
  smul_mem' := by
    rintro c _ ⟨h, h'⟩
    exact ⟨.mul (.const c) h, fun n => (h' n).const_mul c⟩

instance (d : ℕ) : FiniteDimensional K (rolled d) := by
  let L : rolled d →ₗ[K] band d :=
    { toFun := fun u => ⟨_, (show Rolled d _ from u.2).orbit pole⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine .of_injective L (fun u v e => Subtype.ext (funext (fun n => ?_)))
  obtain ⟨q, rfl⟩ := pole_turn n
  exact congrArg (fun f => f.val q) e

variable {u : KS2 → K}

theorem Rolled.rotate (h : Rolled d u) (q) : Rolled d (fun n => u (turn q n)) where
  lifts := by
    have hf : Lifts (turn q) := lifts_turn.comp (f := fun n => (q, n))
      (.pair (.const q) .id) (Set.mapsTo_univ ..)
    exact h.lifts.comp (f := turn q) hf (Set.mapsTo_univ ..)
  orbit n := by simp only [turn_comp]; exact (h.orbit n).left q

theorem Band.arc (h : Band d f) {a : K → KS3}
    (ha : Arc (fun t => rotate (a t))) : Arc (fun t => f (a t)) := by
  induction h with
  | const => exact .const _
  | entry => exact ha.entry _ _
  | add _ _ u v => exact u.add v
  | mul _ _ u v => exact u.mul v

theorem Rolled.regular [ArcTheory] (h : Rolled d u) : RegularZ 0 u Set.univ where
  lifts := h.lifts.mono (Set.subset_univ _)
  hol n _ := by
    intro z ha hm
    let v := fun t => n.val + (z t).val
    let w := fun t => v t ⬝ᵥ v t
    have av : Arc v := .add (.const _) ha.ksph_val
    have aw : Arc w := .sum (s := Finset.univ) fun i _ => (av.apply i).mul (av.apply i)
    have hw (t) (ht : t ∈ delta) : ExactPrice 0 (w t) := by
      have he : w t = 4 + 2 * (n.val ⬝ᵥ ((z t).val - n.val)) := by
        simp [w, v, dotProduct_comm (z t).val n.val, n.property, (z t).property]
        ring
      rw [he]
      have hh : High 0 ((z t).val - n.val) := hm ht
      zprice [hh, show Price 0 n.val from KSph.price_zero n]
    let a := fun t => flip (v t)
    have ar : Arc (fun t => KS3.rotate (a t)) := by
      have ai := aw.inv (fun _ ht => (hw _ ht).price) (hw _ zero_mem_delta).low
      have am : Arc (fun t => vecMulVec (v t) (v t)) := fun i j => (av.apply i).mul (av.apply j)
      refine (ai.smul (((Arc.const (2:K)).smul am).sub (aw.smul (.const 1)))).congr (fun t ht => ?_)
      dsimp only [w, a]
      have he : v t ⬝ᵥ v t ≠ 0 := (hw t ht).ne_zero
      rw [← flip_matrix, smul_smul, inv_mul_cancel₀ he, one_smul]
    refine ((h.orbit n).arc ar).congr (fun t ht => ?_)
    refine congrArg u (flip_sends n (z t) (fun e => (hw t ht).ne_zero ?_))
    change v t = 0 at e
    rw [show w t = v t ⬝ᵥ v t from rfl, e, zero_dotProduct]

/-! ### Orthonormal bases in finite angular bands -/

section

theorem orthonormal {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (B : V →ₗ[K] V →ₗ[K] K)
    (hs : ∀ x y, B x y = B y x) (hp : ∀ x, x ≠ 0 → 0 < B x x) :
    ∃ n, ∃ b : Module.Basis (Fin n) K V,
      ∀ i j, B (b i) (b j) = if i = j then 1 else 0 := by
  obtain ⟨b, hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis (B := B) ⟨hs⟩
  let u := fun i => K.sqrt (B (b i) (b i))
  have hp' (i) := hp _ (b.ne_zero i)
  have hu (i) : 0 < u i := K.sqrt_pos.mpr (hp' i)
  let w := fun i => Units.mk0 (u i)⁻¹ (inv_ne_zero (hu i).ne')
  refine ⟨_, b.unitsSMul w, fun i j => ?_⟩
  rw [Module.Basis.unitsSMul_apply, Module.Basis.unitsSMul_apply]
  change B ((u i)⁻¹ • b i) ((u j)⁻¹ • b j) = _
  rw [map_smul B, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul]
  split
  · subst j
    rw [← show u i ^ 2 = B (b i) (b i) from K.sq_sqrt (hp' i).le]
    field_simp [(hu i).ne']
  · rename_i h
    rw [show B (b i) (b j) = 0 from hb h, mul_zero, mul_zero]

variable {n : ℕ}

def moment (f g : KSph n → K) : K :=
  ∫ᶻ x, f x * g x ∂kArea n

theorem moment_symm (f g : KSph n → K) : moment f g = moment g f := by
  unfold moment; simp only [mul_comm (f _) (g _)]

structure Songs (S : Submodule K (KSph n → K)) where
  size : ℕ
  b : Fin size → KSph n → K
  mem : ∀ i, b i ∈ S
  unit : ∀ i, moment (b i) (b i) = 1
  expansion : ∀ f ∈ S, ∀ x, f x = ∑ i, moment (b i) f * b i x

namespace Songs

theorem exists_songs [KAreaDetect] (S : Submodule K (KSph n → K)) [FiniteDimensional K S]
    (hl : ∀ f ∈ S, Lifts f) : Nonempty (Songs S) := by
  let B : S →ₗ[K] S →ₗ[K] K := by
    refine LinearMap.mk₂ K (fun x y => moment x.val y.val) ?_ ?_ ?_ ?_
    · simp [moment, add_mul, integralZ_add]
    · simp [moment, mul_assoc,
        integralZ_const_mul]
    · simp [moment, mul_add, integralZ_add]
    · intro c x y
      rw [moment_symm, moment_symm x.val]
      simp [moment, mul_assoc,
        integralZ_const_mul]
  have hp (f : S) (hf : f ≠ 0) : 0 < B f f := by
    obtain ⟨x, hx⟩ : ∃ x, f.val x ≠ 0 := by
      by_contra! he; exact hf (Subtype.ext (funext he))
    let h := hl _ f.property
    exact kArea_pos (h.mul h) (fun _ => mul_self_nonneg _) (mul_self_pos.mpr hx)
  obtain ⟨m, b, hb⟩ := orthonormal B (fun _ _ => moment_symm ..) hp
  refine ⟨m, fun i => (b i).val, fun i => (b i).property,
    fun i => (hb i i).trans (ite_eq_left rfl), fun f hf x => ?_⟩
  let v : S := ⟨f, hf⟩
  have he (i) : moment (b i).val f = b.repr v i := by
    change B (b i) v = _
    nth_rw 1 [← b.sum_repr v]
    simp [-Module.Basis.sum_repr, hb]
  simp only [he]
  simpa [-Module.Basis.sum_repr, Finset.sum_apply] using congrArg (fun g : S => g.val x) (b.sum_repr v).symm

variable {S : Submodule K (KSph n → K)} (P : Songs S) {φ : KSph n → K}

def kernel (x y : KSph n) : K := ∑ i, P.b i x * P.b i y

theorem kernel_mem (x) : P.kernel x ∈ S := by
  rw [show P.kernel x = ∑ i, P.b i x • P.b i by ext; simp [kernel, Finset.sum_apply]]
  exact S.sum_mem fun i _ => S.smul_mem _ (P.mem i)

theorem kernel_symm (x y) : P.kernel x y = P.kernel y x :=
  Finset.sum_congr rfl fun _ _ => mul_comm ..

theorem reproduce (h : φ ∈ S) (x) : moment (P.kernel x) φ = φ x := by
  rw [P.expansion _ h x]
  simp only [moment, kernel, Finset.sum_mul, integralZ_sum, mul_assoc, integralZ_const_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

/-- Diagonal invariance. -/
theorem diagonal (x) (T U : KSph n → KSph n) (h : Function.LeftInverse U T)
    (ht : ∀ f ∈ S, f ∘ T ∈ S) (hu : ∀ f ∈ S, f ∘ U ∈ S)
    (he : ∀ f ∈ S, ∀ g ∈ S, moment (f ∘ T) (g ∘ T) = moment f g) :
    P.kernel (T x) (T x) = P.kernel x x := by
  have e := he _ (P.kernel_mem (T x)) _ (hu _ (P.kernel_mem x))
  rw [P.reproduce (hu _ (P.kernel_mem x))] at e
  rw [show (P.kernel x ∘ U) ∘ T = P.kernel x from
    funext fun y => congrArg _ (h y), moment_symm, P.reproduce (ht _ (P.kernel_mem (T x)))] at e
  exact e.trans (congrArg _ (h x))

theorem price_of_constant [KAreaRender]
    (h : ∀ x y, P.kernel x x = P.kernel y y) (i x) : Price 0 (P.b i x) := by
  have hd : (kArea n).mass * P.kernel x x = ∑ _ : Fin P.size, (1 : K) := by
    rw [← smul_eq_mul, ← integralZ_const,
      show (fun _ : KSph n => P.kernel x x) = fun y => P.kernel y y from funext (h x)]
    simp only [kernel, integralZ_sum]
    exact Finset.sum_congr rfl fun j _ => P.unit j
  have hp : Price 0 (P.kernel x x) := by
    have : Price 0 ((kArea n).mass * P.kernel x x) :=
      hd.symm ▸ Price.sum (fun _ _ => Price.one)
    zprice [this, exactPrice_mass_kArea n]
  have hb : P.b i x ^ 2 ≤ P.kernel x x :=
    sq (P.b i x) ▸ Finset.single_le_sum (fun j _ => mul_self_nonneg (P.b j x)) (Finset.mem_univ i)
  have hs := hp.of_abs_le ((abs_of_nonneg (sq_nonneg (P.b i x))).trans_le
    (hb.trans (le_abs_self _)))
  zprice [hs]

end Songs

end

theorem Songs.band_price [KAreaRender] [KAreaSym]
    (P : Songs (band d)) (i x) : Price 0 (P.b i x) := by
  apply P.price_of_constant
  intro x y
  let q := x*y⁻¹
  rw [show x = q*y by simp [q]]
  refine P.diagonal y (q * ·) (q⁻¹ * ·) (fun z => inv_mul_cancel_left _ _)
    (fun _ h => Band.left h _) (fun _ h => Band.left h _)
    (fun _ hf _ hg => kArea3_mul_left q ((Band.lifts hf).mul (Band.lifts hg)))

theorem Songs.rolled_price [KAreaRender] [KAreaSym]
    (P : Songs (rolled d)) (i x) : Price 0 (P.b i x) := by
  apply P.price_of_constant
  intro x y
  obtain ⟨q, rfl⟩ := transitive y x
  refine P.diagonal y (turn q) (turn q⁻¹)
    (fun z => by rw [turn_comp, inv_mul_cancel, turn_one])
    (fun _ h => Rolled.rotate h _) (fun _ h => Rolled.rotate h _)
    (fun _ hf _ hg => kArea2_rotate q ((Rolled.lifts hf).mul (Rolled.lifts hg)))

/-- Low-pass averaging kernel. -/
structure Comb (d : ℕ) (k : KS3 → K) : Prop where
  band : Band d k
  price : ∀ q, Price 0 (k q)
  reproduce : ∀ f, Band d f → moment k f = f 1

theorem comb_exists [KAreaRender] [KAreaSym] [KAreaDetect] (d : ℕ) :
    ∃ k, Comb d k := by
  obtain ⟨P⟩ := Songs.exists_songs (band d) (fun _ => Band.lifts)
  refine ⟨P.kernel 1, P.kernel_mem 1, fun x => .sum fun i _ => ?_,
    fun f h => P.reproduce h 1⟩
  simpa using (P.band_price i 1).mul (P.band_price i x)

/-- Samples for a finite dimensional function space. -/
theorem samples {α : Type} (S : Submodule K (α → K)) [FiniteDimensional K S] :
    ∃ (s : Finset α) (b : s → S),
      ∀ f ∈ S, ∀ x, f x = ∑ i : s, f i * (b i).val x := by
  classical
  let L (s : Finset α) : S →ₗ[K] (s → K) :=
    { toFun := fun f i => f.val i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨_, ⟨s, rfl⟩, hs⟩ := wellFounded_lt.has_min
    (Set.range (fun s => Module.finrank K (L s).ker))
    (Set.range_nonempty _)
  have hk : (L s).ker = ⊥ := by
    refine eq_bot_iff.mpr fun f hf => ?_
    refine (Submodule.mem_bot K).mpr (Subtype.ext (funext fun x => ?_))
    have he : (L (insert x s)).ker ≤ (L s).ker :=
      fun _ hg => LinearMap.mem_ker.mpr (funext fun i =>
        congrFun (LinearMap.mem_ker.mp hg) ⟨i, Finset.mem_insert_of_mem i.property⟩)
    rw [← Submodule.eq_of_le_of_finrank_le he (not_lt.mp (hs _ ⟨_, rfl⟩))] at hf
    exact congrFun (LinearMap.mem_ker.mp hf) ⟨x, Finset.mem_insert_self ..⟩
  obtain ⟨g, hg⟩ := (L s).exists_leftInverse_of_injective hk
  refine ⟨s, fun i => g (Pi.single i 1), fun f hf x => ?_⟩
  let v : S := ⟨f, hf⟩
  have he : L s v = ∑ i : s, f i • Pi.single i (1:K) := by
    simp only [← Pi.single_smul, smul_eq_mul, mul_one]
    exact (Finset.univ_sum_single (fun i : s => f i)).symm
  have hv : v = g (L s v) := (DFunLike.congr_fun hg v).symm
  rw [he, map_sum] at hv
  simpa [map_smul, Finset.sum_apply] using congrArg (fun w : S => w.val x) hv

/-- Averaging functions in a given band retains that band. -/
theorem Band.integral {α : Type} {F : α → KS3 → K}
    (h : ∀ a, Band d (F a)) (μ : MeasureZ α) :
    Band d (fun p => ∫ᶻ a, F a p ∂μ) := by
  obtain ⟨s, b, hb⟩ := samples (band d)
  conv => enter [2, p, 2, a]; rw [hb _ (h a)]
  simp only [integralZ_sum, integralZ_mul_const]
  exact Band.sum fun i _ => Band.const_mul (b i).property _

theorem Band.dif [ArcTheory] {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {F : KS3 → A → K} {x}
    (h : ∀ᶠ y in nhdsZ x, Band d (fun p => F p y)) (ha : ∀ p, HolAt (F p) x) (v) :
    Band d (fun p => difZ (F p) x v) := by
  obtain ⟨s, b, hb⟩ := samples (band d)
  have e (p) : difZ (F p) x v = ∑ i : s, difZ (F i) x v * (b i).val p := by
    have he : F p =ᶠ[nhdsZ x] (fun y => ∑ i : s, F i y * (b i).val p) :=
      h.mono fun _ hy => hb _ hy p
    rw [difZ_congr he, HolAt.difZ_sum (fun (i : s) _ => (ha i).mul (.const _))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(ha i).difZ_mul (.const _), difZ_const, mul_zero, add_zero]
  rw [funext e]
  exact Band.sum fun i _ => Band.const_mul (b i).property _

theorem lifts_mul : Lifts (fun z : KS3 × KS3 => z.1 * z.2) :=
  ⟨fun z => z.1 * z.2, fun _ _ _ h => h.fst.mul h.snd⟩

section
variable [KAreaSym]

theorem Band.filter (hf : Band d f) (hg : Lifts g) :
    Band d (fun p => ∫ᶻ q, f q * g (q*p) ∂kArea3) := by
  have e (p : KS3) : (∫ᶻ q, f q * g (q*p) ∂kArea3) = ∫ᶻ q, f (q*p⁻¹) * g q ∂kArea3 := by
    simpa using kArea3_mul_right p ((hf.right p⁻¹).lifts.mul hg)
  simp only [e]
  exact Band.integral (fun q => (hf.left q).inv.mul_const (g q)) _

/-! ### From tests to pointwise estimates -/

variable [KAreaRender] [GenericTheory] {r : ℝ}

/-- Weak testing against the low angular band controls filtered data
pointwise. -/
theorem filtered_price (P : Songs (rolled d)) (hf : Band d f) (hp : ∀ q, Price 0 (f q))
    (hu : Lifts u) (hm : ∀ i, Price r (moment (P.b i) u)) (n : KS2) :
    Price r (∫ᶻ q, f q * u (turn q n) ∂kArea3) := by
  let R := fun i => show Rolled d _ from P.mem i
  have ht : Lifts (fun z : KS3 × KS2 => u (turn z.1 z.2)) :=
    hu.comp lifts_turn (Set.mapsTo_univ ..)
  -- Change test within the same band.
  have test (φ) (h : Rolled d φ) (hφ : ∀ m, Price 0 (φ m)) : Price r (moment φ u) := by
    have e : moment φ u = ∑ i, moment (P.b i) φ * moment (P.b i) u := by
      unfold moment
      conv => lhs; enter [2, x, 1]; rw [P.expansion _ h]
      simp only [Finset.sum_mul, mul_assoc, integralZ_sum, integralZ_const_mul]
      rfl
    rw [e]
    refine .sum fun i _ => ?_
    have hb : Price 0 (moment (P.b i) φ) :=
      price_area ((R i).lifts.mul h.lifts) (fun m =>
        ((P.rolled_price i m).mul (hφ m)).mono (by simp))
    exact (hb.mul (hm i)).mono (by simp)

  have rot (i) (p : KS3) : Price r (moment (P.b i) (fun n => u (turn p n))) := by
    have H := (R i).rotate p⁻¹
    have e := kArea2_rotate p (H.lifts.mul hu)
    change (∫ᶻ n, P.b i (turn p⁻¹ (turn p n)) * u (turn p n) ∂kArea2) = _ at e
    simp only [turn_comp, inv_mul_cancel, turn_one] at e
    unfold moment
    rw [e]
    exact test _ H (fun _ => P.rolled_price _ _)
  let v := fun n => ∫ᶻ q, f q * u (turn q n) ∂kArea3
  have sw : Lifts (fun z : KS2 × KS3 => f z.2 * u (turn z.2 z.1)) :=
    (hf.lifts.comp LiftsOn.id.snd (Set.mapsTo_univ ..)).mul
      (ht.comp (f := Prod.swap) (.pair LiftsOn.id.snd LiftsOn.id.fst) (Set.mapsTo_univ ..))
  have hv : Rolled d v := by
    refine ⟨LiftsOn.integralZ_finite (sw.mono (Set.subset_univ _)), fun n => ?_⟩
    simp only [v, turn_comp]
    exact hf.filter (g := fun p => u (turn p n))
      (ht.comp (f := fun p => (p, n)) (.pair .id (.const n)) (Set.mapsTo_univ ..))
  have key (i) : Price r (moment (P.b i) v) := by
    have hl : Lifts (fun z : KS3 × KS2 => f z.1 * (P.b i z.2 * u (turn z.1 z.2))) :=
      (hf.lifts.comp LiftsOn.id.fst (Set.mapsTo_univ ..)).mul
        (((R i).lifts.comp LiftsOn.id.snd (Set.mapsTo_univ ..)).mul ht)
    simp only [moment, v, ← integralZ_const_mul, mul_left_comm (P.b i _) (f _)]
    rw [← integralZ_swap_finite (f := fun p m => f p * (P.b i m * u (turn p m)))
      (hl.mono (Set.subset_univ _))]
    refine price_area (LiftsOn.integralZ_finite (hl.mono (Set.subset_univ _))) (fun p => ?_)
    rw [integralZ_const_mul]
    exact ((hp p).mul (rot i p)).mono (by simp)
  change Price r (v n)
  rw [P.expansion _ hv]
  exact .sum fun i _ => ((key i).mul (P.rolled_price i n)).mono (by simp)

end

/-! ### A tangential Bernstein bound -/

theorem limited_nat (n : ℕ) : Limited (n : K) := by simpa using Limited.real (n : ℝ)

section
open Polynomial

private theorem polynomial_dif [ArcTheory] (p : K[X]) (m : ℕ)
    (h : ∀ n : ℕ, m ≤ n → Limited (p.eval ↑n)) :
    HolAt (fun t => p.eval t) 0 ∧ Limited (p.eval 0) ∧ Limited (difZ (fun t => p.eval t) 0 1) := by
  induction p using (InvImage.wf degree wellFounded_lt).induction generalizing m with
  | h p ih =>
    by_cases hp : p = 0
    · simp only [hp, eval_zero, difZ_const]
      exact ⟨.const _, .zero, .zero⟩
    let q := p /ₘ (Polynomial.X - Polynomial.C (m:K))
    have hq : q.degree < p.degree := degree_divByMonic_lt _ _ hp (by rw [degree_X_sub_C]; exact zero_lt_one)
    have e (t : K) : p.eval t = p.eval ↑m + (t-↑m) * q.eval t := by
      have he := modByMonic_add_div p (Polynomial.X - Polynomial.C (m:K))
      rw [modByMonic_X_sub_C_eq_C_eval] at he
      simpa only [eval_add, eval_mul, eval_C, eval_sub, eval_X] using congrArg (eval t) he.symm
    have h0 := h m le_rfl
    obtain ⟨ha, hv, hd⟩ := ih q hq (m+1) (by
      intro n hn
      have h1 := h n (by omega)
      have h2 : Limited ((n:K) - m)⁻¹ := by simpa using Limited.real ((n:ℝ) - m)⁻¹
      have h3 := h2.mul (h1.sub h0)
      rwa [e n, add_sub_cancel_left, inv_mul_cancel_left₀ (sub_ne_zero.mpr (by exact_mod_cast
        (show n ≠ m by omega)))] at h3)
    have hb := HolAt.id.sub (x := (0:K)) (.const (m:K))
    rw [funext e, e 0] -- function vs value
    refine ⟨.add (.const _) (hb.mul ha), h0.add ((Limited.zero.sub (limited_nat m)).mul hv), ?_⟩
    rw [(HolAt.const _).difZ_add (hb.mul ha), hb.difZ_mul ha, HolAt.id.difZ_sub (.const _),
      difZ_const, difZ_const, difZ_id, sub_zero, zero_add, one_mul]
    exact hv.add ((Limited.zero.sub (limited_nat m)).mul hd)

variable {n : KS2} {v : KV 3}

private def denom (v : KV 3) (t : K) := 1 + t^2 * (v ⬝ᵥ v)

private theorem denom_eq (hv : n.val ⬝ᵥ v = 0) (t) :
    denom v t = (n.val + t • v) ⬝ᵥ (n.val + t • v) := by
  simp [denom, hv, n.property, dotProduct_comm v n.val]
  ring

private theorem Band.poly (h : Band d f) (hv : n.val ⬝ᵥ v = 0) :
    ∃ p : K[X], ∀ t, p.eval t = denom v t ^ d * f (flip (n.val + t • v)) := by
  let D : K[X] := 1 + Polynomial.X ^ 2 * Polynomial.C (v ⬝ᵥ v)
  let U (i) : K[X] := Polynomial.C (n.val i) + Polynomial.X * Polynomial.C (v i)
  have ed (t) : D.eval t = denom v t := by simp [D, denom]; exact mul_comm ..
  have eu (i t) : (U i).eval t = (n.val + t • v) i := by simp [U]; exact mul_comm ..
  induction h with
  | @const d c => exact ⟨D^d * Polynomial.C c, fun t => by rw [eval_mul, eval_pow, eval_C, ed]⟩
  | entry i j =>
    refine ⟨2 * (U i * U j) - D * Polynomial.C ((1 : KMat 3 3) i j), fun t => ?_⟩
    rw [eval_sub, eval_mul, eval_mul, eval_mul, eu, eu, ed, eval_C, denom_eq hv, pow_one, eval_ofNat]
    exact congrArg (fun M => M i j) (flip_matrix _).symm
  | add _ _ hp hq =>
    obtain ⟨p, hp⟩ := hp
    obtain ⟨q, hq⟩ := hq
    exact ⟨p+q, fun t => by rw [eval_add, hp, hq, mul_add]⟩
  | mul _ _ hp hq =>
    obtain ⟨p, hp⟩ := hp
    obtain ⟨q, hq⟩ := hq
    exact ⟨p*q, fun t => by rw [eval_mul, hp, hq, pow_add, mul_mul_mul_comm]⟩

/-- Bound a tangential derivative in terms of mere values on the sphere.
No loss of even one power of the zoom parameter (nor any ultrafinite
growth) in finite bands. -/
theorem angular_bound [ArcTheory] {F : KV 3 → K} (ha : HolAt F n.val)
    (hb : Band d (fun q => F (rotate q *ᵥ n.val)))
    (hl : ∀ q, Limited (F (rotate q *ᵥ n.val)))
    (hv : n.val ⬝ᵥ v = 0) (hvl : Limited v) :
    Limited (difZ F n.val v) := by
  let y := fun t : K => n.val + t • v
  let z := fun t => rotate (flip (y t)) *ᵥ n.val
  obtain ⟨p, hp⟩ := hb.poly hv
  change ∀ t, p.eval t = denom v t ^ d * F (z t) at hp
  have hm := (polynomial_dif p 0 (fun m _ => by
    rw [hp]
    exact (((Limited.one.add (((limited_nat m).pow 2).mul
      (limited_dot hvl hvl)) : Limited (denom v m)).pow d).mul (hl _)))).2.2

  have hh : HolAt (denom v) 0 :=
    .add (.const _) (.mul (.pow .id 2) (.const _))
  have h0 : denom v 0 = 1 := by simp [denom]
  have hd : difZ (denom v) 0 1 = 0 := by
    unfold denom
    rw [(HolAt.const _).difZ_add ((HolAt.id.pow _).mul (.const _)),
      (HolAt.id.pow _).difZ_mul (.const _), HolAt.id.difZ_pow]
    simp
  have he (t) : denom v t ≠ 0 := by
    rw [denom, ← krad_sq]
    positivity
  have e : z = (fun t => (denom v t)⁻¹ • ((2:K) • y t) - n.val) := by
    funext t
    have ey : y t ⬝ᵥ n.val = 1 := by rw [dotProduct_comm]; simp [y, hv, n.property]
    refine smul_right_injective _ (he t) ?_
    beta_reduce
    rw [smul_sub, smul_inv_smul₀ (he t), show denom v t = y t ⬝ᵥ y t from denom_eq hv t]
    unfold z
    rw [← smul_mulVec, flip_matrix, sub_mulVec, smul_mulVec, smul_mulVec, vv, ey, one_smul, one_mulVec]
  have z0 : z 0 = n.val := by simp [e, h0, y, two_smul]
  have hy : HolAt y 0 := (HolAt.const _).add (.smul .id (.const _))
  let hi := (hh.inv (he 0)).smul ((HolAt.const 2).smul hy)
  have hz : HolAt z 0 := e.symm ▸ hi.sub (.const _)
  have dz : difZ z 0 1 = (2:K) • v := by
    have dy : difZ y 0 1 = v := by
      unfold y
      rw [(HolAt.const _).difZ_add (.smul .id (.const _)), HolAt.id.difZ_smul (.const _)]
      simp
    rw [e, hi.difZ_sub (.const _), (hh.inv (he 0)).difZ_smul (.smul (.const _) hy),
      hh.difZ_inv (he 0), hy.difZ_const_smul, dy]
    simp [hd, h0]

  let ha' : HolAt F (z 0) := z0.symm ▸ ha
  rw [funext hp, (hh.pow d).difZ_mul (ha'.comp hz),
    ha'.difZ_comp hz, hh.difZ_pow, hd, h0, dz, z0, ha.difZ_dir_smul] at hm
  simp only [mul_zero, zero_mul, zero_add, one_pow, one_mul, smul_eq_mul] at hm
  exact hm.of_abs_le (by rw [abs_mul, abs_of_pos (by norm_num : (0:K) < 2)]; linarith [abs_nonneg (difZ F n.val v)])

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Spy.Observer
