module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift.Mass

/-!
# Preserving near-flat distances through padding

The direction packet ν_i (one for each offset i) traces an approximately
flat family's locations. Upper distances in barycentric travel are known
from a coupling. We have distant probe pairs, one per direction i→j:
changing from packet i to j makes progress on the distance from the
starting probe, up to small error after telescoping.

An arbitrary common filler pool is allowed. We pad by further packets to
get a configuration of barycenters with all distances good simultaneously,
at enlarged scale. We only use finite paths / telescoping for this.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift

open _root_.Filter Filter

section
variable {D K : Type} [Fintype D] [DecidableEq D] [Fintype K]

/-- Total after resampling coordinate d. -/
lemma resample_sum (f : (D → K) → ℝ) (d : D) :
    ∑ x, ∑ k, f (Function.update x d k) = ∑ x, (Fintype.card K : ℝ) * f x := by
  let σ (p : (D → K) × K) := (Function.update p.1 d p.2, p.1 d)
  have h : Function.Involutive σ := fun p ↦ by simp [σ]
  have h := Equiv.sum_comp h.toPerm (fun p ↦ f p.1)
  change ∑ p, f (σ p).1 = ∑ p : (D → K) × K, f p.1 at h
  simpa [Fintype.sum_prod_type, σ] using h

lemma resample_good [Nonempty K] (f : D → (D → K) → ℝ) (h : ∀ d x, 0 ≤ f d x)
    {a : ℝ}
    (hh : ∀ d x, ∑ k, f d (Function.update x d k) ≤ Fintype.card K * a) :
    ∃ x, ∀ d, f d x ≤ Fintype.card D * a := by
  have e d : ∑ x, f d x ≤ ∑ _ : D → K, a := by
    refine le_of_mul_le_mul_left ?_ (show (0:ℝ) < Fintype.card K by positivity)
    rw [Finset.mul_sum, Finset.mul_sum, ← resample_sum _ d]
    exact Finset.sum_le_sum fun x _ ↦ hh d x
  have s : ∑ x, ∑ d, f d x ≤ ∑ _ : D → K, (Fintype.card D : ℝ)*a := by
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun d _ ↦ e d).trans ?_
    rw [Finset.sum_comm]; simp
  obtain ⟨x,_,g⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty s
  exact ⟨x,fun d ↦ (Finset.single_le_sum (fun i _ ↦ h i x) (Finset.mem_univ d)).trans g⟩

end

lemma link_sum {n : ℕ} {a b : Fin (n+1) → ℝ}
    (e : ∀ i : Fin n, b i.castSucc = a i.succ) :
    ∑ i, (b i - a i) = b (Fin.last n) - a 0 := by
  rw [Finset.sum_sub_distrib, Fin.sum_univ_castSucc b, Fin.sum_univ_succ a]
  simp only [e]
  ring

variable {P U K : Type}

section Padding

def load (ν : U → Pool P) (d : U × U) {n : ℕ} (i : Fin (n+1)) : Pool P :=
  ((n:ℝ) - i) • ν d.1 + (i:ℝ) • ν d.2

variable [Fintype U]

def pad (ν : U → Pool P) {n : ℕ} (x : U × U → Fin (n+1)) : Pool P :=
  ∑ d, load ν d (x d)

variable {ν : U → Pool P} {w : ℝ} {n : ℕ}

omit [Fintype U] in
lemma load_nonneg (i : Fin (n+1)) : (0:ℝ) ≤ n-i :=
  sub_nonneg.mpr (Nat.cast_le.mpr (by omega))

lemma pad_mass (h : ∀ u, Mass (ν u) w) (x : U × U → Fin (n+1)) :
    Mass (pad ν x) (Fintype.card (U × U) * (n*w)) := by
  have hi d : Mass (load ν d (x d)) (n*w) := by
    convert ((h d.1).smul (load_nonneg (x d))).add
      ((h d.2).smul (Nat.cast_nonneg (x d).val)) using 1
    · rfl
    ring
  simpa using! Mass.sum hi

lemma pad_eval {f : P → ℝ} (h : ∀ u, ν u f ≤ w) (x : U × U → Fin (n+1)) :
    pad ν x f ≤ Fintype.card (U × U) * (n*w) := by
  rw [pad, LinearMap.sum_apply]
  have hi d : load ν d (x d) f ≤ n*w := by
    simp only [load,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left (h d.1) (load_nonneg (x d)),
      mul_le_mul_of_nonneg_left (h d.2) (Nat.cast_nonneg (x d).val)]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun d _ ↦ hi d)

lemma pad_step [DecidableEq U] (x : U × U → Fin (n+1)) (d : U × U) (i : Fin n) (μ : Pool P) :
    ν d.2 + (μ + pad ν (Function.update x d i.castSucc)) =
    ν d.1 + (μ + pad ν (Function.update x d i.succ)) := by
  have e : pad ν (Function.update x d i.succ) - pad ν (Function.update x d i.castSucc) =
      ν d.2 - ν d.1 := by
    rw [pad,pad, ← Finset.sum_sub_distrib, Fintype.sum_eq_single d]
    · simp only [Function.update_self,load,Fin.val_succ,Fin.val_castSucc,
        Nat.cast_add,Nat.cast_one]
      module
    · intro j h
      simp [Function.update_of_ne h]
  rw [sub_eq_iff_eq_add.mp e]; abel

end Padding

variable [Field K] {F : TF P K} {B : TF (Pool P) K}

def shortfall (F : TF P K) (B : TF (Pool P) K) (o : P) (w : ℝ) (μ : Pool P) :=
  μ (ceiling F o) - w * B.dist (particle o) μ

variable {μ : Pool P} {w ε : ℝ}

lemma shortfall_nonneg (e : Augments F B) (o : P) (h : Mass μ w) (p : 0 < w) :
    0 ≤ shortfall F B o w μ :=
  sub_nonneg.mpr (e.point h p o)

lemma shortfall_le (e : Augments F B) (o z : P) (h : Mass μ w) (p : 0 < w) :
    shortfall F B o w μ ≤ μ (gapPot F o z) := by
  rw [shortfall, gapPot,map_sub]
  exact sub_le_sub le_rfl (e.floor h p o z)

lemma shortfall_step {a b : Pool P} {o : P} (p : 0 < w) {D}
    (progress : D ≤ b (ceiling F o) - a (ceiling F o) + ε) :
    D+ε - w * B.dist (a+μ) (b+μ) ≤
      2*ε + (shortfall F B o w (b+μ) - shortfall F B o w (a+μ)) := by
  simp only [shortfall,LinearMap.add_apply]
  linarith only [progress,mul_le_mul_of_nonneg_left
    (B.dist_triangle (particle o) (a+μ) (b+μ)) p.le]

variable [Fintype U] {ν : U → Pool P} {r t : ℝ}

omit [Fintype U] in
lemma stretch {a b : Pool P} {n : ℕ} {o z : P} {D}
    (e : Augments F B) (p : 0 < w)
    (progress : D ≤ b (ceiling F o) - a (ceiling F o) + ε)
    (x : Fin (n+1) → Pool P)
    (link : ∀ i : Fin n, b + x i.castSucc = a + x i.succ)
    (h : Mass (a + x 0) w) (g : Mass (b + x (Fin.last n)) w) :
    ∑ i, (D+ε - w * B.dist (a + x i) (b + x i)) ≤
      ↑(n+1) * (2*ε) + (b + x (Fin.last n)) (gapPot F o z) := by
  refine (Finset.sum_le_sum (fun i _ ↦ shortfall_step p progress)).trans ?_
  rw [Finset.sum_add_distrib, link_sum (fun i ↦ by rw [link i]),
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact add_le_add le_rfl ((sub_le_self _ (shortfall_nonneg e _ h p)).trans
    (shortfall_le e _ _ g p))

def fee (U : Type) [Fintype U] : ℝ := 1 +
  Fintype.card (U × U) * (4 + (Fintype.card (U × U) : ℝ))

lemma fee_one : 1 ≤ fee U := by unfold fee; exact le_add_of_nonneg_right (by positivity)

structure Path (F : TF P K) (ν : U → Pool P) (D : U × U → ℝ) (ε : ℝ) : Prop where
  probe (d : U × U) : ∃ o z,
    D d ≤ ν d.2 (ceiling F o) - ν d.1 (ceiling F o) + ε ∧
    ∀ u, ν u (gapPot F o z) ≤ ε

lemma travel (e : Augments F B)
    (mv : ∀ u, Mass (ν u) w) (wp : 0 < w)
    (filler : Mass μ r)
    {D : U × U → ℝ} (he : 0 < ε)
    (path : Path F ν D ε)
    (upper : ∀ {x y}, Mass x y → ∀ d : U × U,
      (w+y) * B.dist (ν d.1 + x) (ν d.2 + x) ≤ D d + ε) :
    ∃ σ s, Mass σ s ∧ ∀ d : U × U,
      |(w+(r+s)) * B.dist (ν d.1 + (μ+σ)) (ν d.2 + (μ+σ)) - D d| ≤ fee U * ε := by
  classical
  choose o z progress gap using path.probe
  obtain ⟨n,gn⟩ : ∃ n : ℕ, ∀ d, μ (gapPot F (o d) (z d)) ≤ n * ε :=
    (eventually_all.mpr (fun d ↦
      (tendsto_natCast_atTop_atTop.eventually
        (eventually_ge_atTop (μ (gapPot F (o d) (z d)) / ε))).mono
        (fun _ ↦ (div_le_iff₀ he).mp))).exists
  let c := (Fintype.card (U × U) : ℝ)
  let s := c * (n*w)
  let M := w+(r+s)
  have p : 0 < M := add_pos_of_pos_of_nonneg wp (add_nonneg filler.nonneg
    (mul_nonneg (Nat.cast_nonneg _) (by positivity)))
  let f (d : U × U) (x : U × U → Fin (n+1)) :=
    D d + ε - M * B.dist (ν d.1 + (μ + pad ν x)) (ν d.2 + (μ + pad ν x))
  have pos d x : 0 ≤ f d x :=
    sub_nonneg.mpr (upper (filler.add (pad_mass mv x)) d)
  have c0 : 0 ≤ c := Nat.cast_nonneg _
  have small d x : ∑ i, f d (Function.update x d i) ≤
      (Fintype.card (Fin (n+1)):ℝ) * ((4+c)*ε) := by
    refine (stretch (z := z d) e p (progress d)
      (fun i ↦ μ + pad ν (Function.update x d i))
      (fun i ↦ pad_step x d i μ)
      ((mv _).add (filler.add (pad_mass mv _))) ((mv _).add (filler.add (pad_mass mv _)))).trans ?_
    rw [LinearMap.add_apply, LinearMap.add_apply,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
    linarith only [gap d d.2,gn d,pad_eval (gap d) (Function.update x d (Fin.last n)),
      mul_nonneg c0 he.le,mul_nonneg (Nat.cast_nonneg (α := ℝ) n) he.le,he]
  obtain ⟨x,g⟩ := resample_good f pos small
  refine ⟨_,_,pad_mass mv x,fun d ↦ ?_⟩
  have h := pos d x
  specialize g d
  dsimp only [f] at h g
  rw [fee,abs_le]
  have k : 0 ≤ c * ((4+c)*ε) := by positivity
  constructor <;> linarith only [g,h,k,he]

/-- Upper price/distance on each pulse tuple. Also progress on
distance to an anchor and small triangle gap for two anchors.
The anchors depend only on direction, not the tuple index. -/
structure Tracks {I : Type} (F : TF P K) (Y : I → U → P)
    (H : TF U K) (Z : Finset (Ten U K)) (ε : ℝ) : Prop where
  cost (i : I) : ∀ z ∈ Z, job F z (Y i) ≤ H.real z + ε
  span (i : I) (u v : U) : F.dist (Y i u) (Y i v) ≤ H.dist u v + ε
  paths (u v : U) : ∃ o p : P, ∀ i : I,
    H.dist u v ≤ F.dist o (Y i v) - F.dist o (Y i u) + ε ∧
    ∀ x, F.dist o (Y i x) + F.dist p (Y i x) ≤ F.dist o p + ε

variable {I J Q : Type} {Y : I → U → P} {Z : Finset (Ten U K)} {H : TF U K}

omit [Fintype U] in
lemma Tracks.push {G : TF Q K} (f : P → Q)
    (h : Tracks (G.pull f) Y H Z ε) (g : J → I) :
    Tracks G (fun j ↦ f ∘ Y (g j)) H Z ε := by
  refine ⟨fun j z hz ↦ ?_,fun j u v ↦ ?_,fun u v ↦ ?_⟩
  · rw [← job_pull]
    exact h.cost _ z hz
  · simpa using h.span (g j) u v
  · obtain ⟨o,p,k⟩ := h.paths u v
    exact ⟨f o,f p,fun j ↦ by simpa using k (g j)⟩

variable [Fintype I]

omit [Fintype U] in
lemma Tracks.path (h : Tracks F Y H Z ε) :
    Path F (marginal (drops Y)) (fun d ↦ Fintype.card I * H.dist d.1 d.2) (Fintype.card I * ε) := by
  constructor
  rintro ⟨u,v⟩
  obtain ⟨o,p,k⟩ := h.paths u v
  refine ⟨o,p,?_,fun x ↦ ?_⟩ <;>
    simp only [marginal,channel_apply,drops_apply, Function.comp_apply]
  · simpa [ceiling,Finset.sum_add_distrib,Finset.sum_sub_distrib] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ (k i).1)
  · have b i : gapPot F o p (Y i x) ≤ ε := by
      simp only [gapPot,ceiling,floorPot,Pi.sub_apply]
      linarith only [(k i).2 x]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ b i)

/-- Pulse-vs-grid marginal identity: marginals differ by a common pool. -/
def Aligned (x y : Pool (U → P)) :=
  ∃ c, ∀ u, marginal x u = marginal y u + c

variable [Finite P] [Nonempty P] [NumberField K] [Nonempty U]

/-- The lower bound mechanism. A pulse coupling mimicking the
reference prices and geometry on enough tests implies that *any*
grid with the right marginal differences has high cost. -/
theorem lower {t : Ten U K} (e : 0 < ε)
    (test : ∀ R : TF U K, R.Modular →
      (∀ z ∈ Z, R.real z ≤ H.real z + fee U * ε) →
      (∀ u v, |R.dist u v - H.dist u v| ≤ fee U * ε) → H.real t - 1 ≤ R.real t)
    (fm : F.Modular)
    (h : Tracks F Y H Z ε) (ne : 0 < Fintype.card I)
    {x : Pool (U → P)} (mx : Mass x r) (l : Aligned x (drops Y)) :
    Fintype.card I * (H.real t - 1) ≤ x (job F t) := by
  obtain ⟨B,b⟩ := augment fm
  let m := (Fintype.card I : ℝ)
  have p : 0 < m := Nat.cast_pos.mpr ne
  have y := drops_mass Y
  let u : U := Classical.ofNonempty
  obtain ⟨σ,s,ms,k⟩ := travel b y.marginal p (mx.marginal u) (mul_pos p e) h.path
    (fun g d ↦ by
      refine (b.dist_shift y g (add_pos_of_pos_of_nonneg p g.nonneg)
        (fun i ↦ i d.1) (fun i ↦ i d.2)).trans ?_
      rw [drops_apply]
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ h.span i d.1 d.2))
  let M := m + (r+s)
  let f (v : U) := marginal (drops Y) v + (marginal x u + σ)
  have p' : 0 < M := add_pos_of_pos_of_nonneg p (add_nonneg mx.nonneg ms.nonneg)
  have cost z (hz : z ∈ Z) : M * job B z f ≤ m * (H.real z + fee U * ε) := by
    refine (b.cost_shift z y ((mx.marginal u).add ms) p').trans ?_
    rw [drops_apply]
    refine (Finset.sum_le_sum fun i _ ↦ (h.cost i z hz)).trans ?_
    rw [Finset.sum_const, Finset.card_univ,nsmul_eq_mul]
    gcongr
    exact le_mul_of_one_le_left e.le fee_one
  have hlow := test _ ((b.mod.pull f).scale _ (div_pos p' p))
    (fun z hz ↦ by
      rw [TF.scale_real,div_mul_eq_mul_div,div_le_iff₀' p]
      exact cost z hz)
    (fun v w ↦ by
      rw [TF.scale_dist, TF.pull_dist,div_mul_eq_mul_div,
        div_sub' p.ne', abs_div,abs_of_pos p,div_le_iff₀' p,
        mul_left_comm m (fee U)]
      exact k (v,w))
  rw [TF.scale_real,div_mul_eq_mul_div, le_div_iff₀' p] at hlow
  refine hlow.trans ?_
  obtain ⟨c,l⟩ := l
  have fe : f = (fun v ↦ marginal x v + (marginal (drops Y) u + σ)) :=
    funext fun v ↦ by unfold f; rw [l,l]; abel
  have em : M = r + ((Fintype.card I : ℝ) + s) := add_left_comm ..
  rw [fe,em]
  exact b.cost_shift t mx ((y.marginal u).add ms) (em ▸ p')

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift
