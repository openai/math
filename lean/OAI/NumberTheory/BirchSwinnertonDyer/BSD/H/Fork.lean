module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Triangle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Dynamic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
open Filter
open scoped Topology NNReal

variable {F : Type} [Field F] [NumberField F] [Places F]
variable {Λ Λ' A B C I : Type}

open Set Scales
namespace Coeff
variable {V W : Type*} [AddCommGroup V] [AddCommGroup W] {J : Set ℕ}

lemma Supp.sub {u v : Coeff V} (h : u.Supp J) (g : v.Supp J) :
    Supp (u-v) J := by simpa only [sub_eq_add_neg] using h.add g.neg

@[simp] lemma eval_sub [Module ℝ≥0 V] (u v : Coeff V) (s) :
    eval (u-v) s = u.eval s - v.eval s := by simp [sub_eq_add_neg]

variable [Module ℝ V] [Module ℝ W]

def lin (f : V →ₗ[ℝ] W) (u : Coeff V) : Coeff W :=
  u.mapRange f (map_zero _)

@[simp] lemma lin_apply (f : V →ₗ[ℝ] W) (u : Coeff V) (i) : u.lin f i = f (u i) := rfl

lemma Supp.lin {u : Coeff V} (h : u.Supp J) (f : V →ₗ[ℝ] W) :
    (u.lin f).Supp J := fun i hi => by simp [h i hi]

@[simp] lemma eval_lin (f : V →ₗ[ℝ] W) (u : Coeff V) (s) :
    (u.lin f).eval s = f (u.eval s) := by
  rw [eval, lin, Finsupp.sum_mapRange_index (by simp)]
  simp [eval, Finsupp.sum, NNReal.smul_def]

lemma exists_fork [FiniteDimensional ℝ V] (n : ℕ) (v w : V) :
    ∃ u : Coeff V, u.Supp (Ici n) ∧ u n = v ∧ u (n+1) = w ∧ Function.Surjective u.eval := by
  let b := Module.finBasis ℝ V
  let ι := Fin (Module.finrank ℝ V) × Bool
  let k : ι ↪ ℕ := ⟨fun i => n+2 + Encodable.encode i,
    fun _ _ h => Encodable.encode_injective (Nat.add_left_cancel h)⟩
  let xs : ι →₀ V := Finsupp.equivFunOnFinite.symm fun i => if i.2 then b i.1 else -b i.1
  have hk (i) : n+2 ≤ k i := Nat.le_add_right ..
  have hz (i) (hi : i < n+2) : xs.embDomain k i = 0 :=
    _root_.Finsupp.embDomain_of_notMem_range _ _ _ (by rintro ⟨i,rfl⟩; exact hi.not_ge (hk i))
  let u : Coeff V := xs.embDomain k + Finsupp.single n v + Finsupp.single (n+1) w
  refine ⟨u, Supp.add (Supp.add (fun i hi => hz i (by simp at hi; omega)) (supp_single le_rfl _))
    (supp_single (Nat.le_succ n) _), ?_, ?_, ?_⟩
  · simp [u,hz]
  · simp [u,hz]
  have hu (i : ι) : u (k i) = if i.2 then b i.1 else -b i.1 := by
    have := hk i
    simp [u, xs, show n ≠ k i by omega, show n+1 ≠ k i by omega]
  let L : Scales →ₗ[ℝ≥0] V := ⟨⟨u.eval,u.eval_plus⟩,u.eval_times⟩

  have he (i : ι) : (if i.2 then b i.1 else -b i.1) ∈ LinearMap.range L :=
    ⟨_,(u.eval_unit (k i)).trans (hu i)⟩
  intro x
  change x ∈ LinearMap.range L
  rw [← b.sum_repr x]
  refine Submodule.sum_mem _ (fun i _ => ?_)
  generalize b.repr x i = r
  rcases le_total 0 r with h|h
  · exact Submodule.smul_mem _ (⟨r,h⟩ : ℝ≥0) (he (i,true))
  rw [← neg_smul_neg]
  exact Submodule.smul_mem _ (⟨-r, by simpa⟩ : ℝ≥0) (he (i,false))

/-- Evaluate on first two slots. -/
lemma Supp.eval_two {u : Coeff V} {n : ℕ} (h : u.Supp (Ici n)) {s : Scales}
    (hs : First (n+2) s) :
    u.eval s = (s n : ℝ) • u n + (s (n+1) : ℝ) • u (n+1) := by
  have : u.eval s = u.eval (s n • Pi.single n 1 + s (n+1) • Pi.single (n+1) 1) :=
    h.dep fun i (hi : n ≤ i) => by
      simp only [Pi.add_apply,Pi.smul_apply,Pi.single_apply]
      split_ifs with g g' g'
      · omega
      · simp [g]
      · simp [g']
      · simp [hs i (by omega)]
  rw [this,eval_plus,eval_times,eval_times,eval_unit,eval_unit]
  rfl

end Coeff

namespace Stock

/-- Geometry for dividing X. -/
structure Fork (X : Stock F A) (e : Axis) (f : A → B) (v : Base) where
  joint : Coeff (Base × ℝ)
  bound : ℕ
  after : X.bound < bound
  low : joint.Supp (Ici X.bound)
  high : joint.Supp (Iio bound)
  here : joint X.bound = (e.val,1)
  next : joint (X.bound+1) = (e.val - v,1)
  surj : Function.Surjective joint.eval

end Stock

namespace Stock
variable {X : Stock F A} {e : Axis} {f : A → B} {v : Base}

namespace Fork
variable (p : Fork X e f v)

instance : Nonempty (Fork X e f v) := by
  obtain ⟨u,lo,a,b,g⟩ := Coeff.exists_fork X.bound (e.val,(1 : ℝ)) (e.val - v,1)
  obtain ⟨n,h⟩ := u.exists_supp
  exact ⟨⟨u, max n (X.bound+1), le_max_right n (X.bound + 1), lo,
    h.mono (Iio_subset_Iio (le_max_left ..)), a,b,g⟩⟩

def y : Coeff Base := p.joint.lin (.fst ..)
def l : Coeff ℝ := p.joint.lin (.snd ..)
def z : Coeff Base := p.l.lin (.toSpanSingleton ℝ Base e.val)
def delta : Coeff Base := p.z - p.y

/-- Side adjustment, for a step out along y. -/
def a (_p : Fork X e f v) : Coeff ℝ := Finsupp.single X.bound (-3/2)

/-- Side position relative to y. -/
def side : Coeff Base := p.y + p.a.lin (.toSpanSingleton ℝ Base e.val)

lemma low_y : p.y.Supp (Ici X.bound) := p.low.lin _
lemma low_l : p.l.Supp (Ici X.bound) := p.low.lin _
lemma low_z : p.z.Supp (Ici X.bound) := p.low_l.lin _
lemma low_delta : p.delta.Supp (Ici X.bound) := p.low_z.sub p.low_y
lemma low_a : p.a.Supp (Ici X.bound) := Coeff.supp_single le_rfl _
lemma low_side : p.side.Supp (Ici X.bound) := p.low_y.add (p.low_a.lin _)

lemma high_y : p.y.Supp (Iio p.bound) := p.high.lin _
lemma high_l : p.l.Supp (Iio p.bound) := p.high.lin _
lemma high_z : p.z.Supp (Iio p.bound) := p.high_l.lin _
lemma high_delta : p.delta.Supp (Iio p.bound) := p.high_z.sub p.high_y
lemma high_a : p.a.Supp (Iio p.bound) := Coeff.supp_single (show X.bound ∈ Iio p.bound from p.after) _
lemma high_side : p.side.Supp (Iio p.bound) := p.high_y.add (p.high_a.lin _)
lemma eval_y (s) : p.y.eval s = (p.joint.eval s).1 := by simp [y]

lemma eval_l (s) : p.l.eval s = (p.joint.eval s).2 := by simp [l]

lemma eval_z (s) : p.z.eval s = p.l.eval s • e.val := by simp [z]

lemma eval_delta (s) : p.delta.eval s = p.z.eval s - p.y.eval s := by simp [delta]

lemma eval_side (s) : p.side.eval s = p.y.eval s + p.a.eval s • e.val := by simp [side]

lemma here_y : p.y X.bound = e.val := by simp [y,p.here]

lemma here_z : p.z X.bound = e.val := by simp [z,l,p.here]

lemma here_side : p.side X.bound = (-1/2 : ℝ) • e.val := by
  simp [side,p.here_y,a]; module

lemma axis_ne (e : Axis) : e.val ≠ 0 := norm_ne_zero_iff.mp (by rw [e.property]; norm_num)

lemma along_y : Straight e.val p.y.eval := by
  simpa using Straight.lead (axis_ne e) _ _ p.low_y p.here_y 0

lemma along_z : Straight e.val p.z.eval := by
  simpa using Straight.lead (axis_ne e) _ _ p.low_z p.here_z 0

lemma along_side : Straight e.val (fun s => p.side.eval s + p.y.eval s) := by
  simpa using Straight.lead_mul (axis_ne e) _ _ (p.low_side.add p.low_y)
    (a := 1/2) (by norm_num) (by simp [p.here_side,p.here_y]; module) 0

lemma after_side (w : Base) : Straight e.val (fun s => w - p.side.eval s) := by
  simpa [sub_eq_add_neg,add_comm] using Straight.lead_mul (axis_ne e) _ _ p.low_side.neg
    (a := 1/2) (by norm_num) (by simp [p.here_side]; module) w

lemma along_gap (hv : v ≠ 0) : Straight v (fun s => p.delta.eval s - v) := by
  simp only [sub_eq_add_neg]
  refine Straight.lead hv _ (X.bound+1) ?_ ?_ _
  · intro i hi
    rcases eq_or_ne i X.bound with rfl|hne
    · simp [delta,p.here_z,p.here_y]
    exact p.low_delta i (by simp only [mem_Ici] at *; omega)
  simp [delta,z,l,y,p.next]

end Fork
end Stock

namespace Coeff

/-- Put a sublinear function under joint motion, using a full-rank family
of coefficients. After sending the scales to infinity in order, any
motion is exactly charged by an additive rate. Moreover on initial slots
already additive this rate agrees with the original function. -/
lemma motion {V : Type*} [AddCommGroup V] [Module ℝ≥0 V]
    (u : Coeff V) (hu : Function.Surjective u.eval) (q : V → ℝ)
    (ha : ∀ x y, q (x+y) ≤ q x + q y)
    (hs : ∀ (c : ℝ≥0) x, q (c • x) = c * q x) :
    ∃ r : V →+ ℝ,
      (∀ x, Tendsto (fun s => q (u.eval s + x) - q (u.eval s)) stream (𝓝 (r x))) ∧
      ∀ b, AddFirst (q ∘ u.eval) b → ∀ i < b, r (u i) = q (u i) := by
  have h : Regular (q ∘ u.eval) := by
    constructor
    · obtain ⟨n,h⟩ := u.exists_supp
      exact Short.map ⟨n,h.dep⟩ q
    · simpa only [Function.comp_apply,eval_plus] using fun s t => ha (u.eval s) (u.eval t)
    · simp [eval_times,hs]
    · intro y
      exact ⟨_,fun x => by
        simpa [eval_plus] using ha (u.eval (x+y)) (-u.eval y)⟩
  obtain ⟨m,hm⟩ := h.correction
  have g (t) : Tendsto (fun s => q (u.eval s + u.eval t) - q (u.eval s)) stream (𝓝 (m t)) := by
    simpa [eval_plus] using hm.increment 0 t

  let r (x : V) := limUnder stream fun s => q (u.eval s + x) - q (u.eval s)
  have eq (t) : r (u.eval t) = m t := (g t).limUnder_eq
  have add (x y) : r (x+y) = r x + r y := by
    obtain ⟨s,rfl⟩ := hu x
    obtain ⟨t,rfl⟩ := hu y
    rw [← eval_plus,eq,eq,eq,map_add]
  have zero : r 0 = 0 := by simpa using add 0 0
  refine ⟨⟨⟨r,zero⟩, add⟩, fun x => ?_, fun b ha i hi => ?_⟩
  · obtain ⟨t,rfl⟩ := hu x
    change Tendsto _ _ (𝓝 (r _))
    rw [eq]
    exact g _
  · change r _ = _
    rw [← eval_unit, eq, hm.exact_first b ha (single_first hi 1)]
    rfl

end Coeff
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
