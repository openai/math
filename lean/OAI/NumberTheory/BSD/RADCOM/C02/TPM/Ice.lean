module

public import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Geometry
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Split

/-!
# Cold geometry

QPrice Ice specialization to trivial norm prices and joint convexity via ERH.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter Topology
open scoped Classical

variable {K S X I : Type} [Field K] [Finite X]

namespace OAI.NumberTheory.BSD.RADCOM.TPM

namespace Ice

variable (p : Ice S K)

lemma triv_charge (c : K) :
    scaleBot 0 (logBot (trivAV K c)) = logBot (trivAV K c) := by
  rw [trivAV_apply]
  split <;> simp

def price : Price p.width (trivAV K) :=
  p.toPrice (trivAV_ultra K) triv_charge

def ofPrice {W : Finset S → ℝ} (q : Price W (trivAV K)) : Ice S K :=
  QPrice.ofPrice q le_rfl triv_charge

lemma ofPrice_width {W : Finset S → ℝ} (q : Price W (trivAV K)) {s : Finset S} (hs : s.Nonempty) :
    (ofPrice q).width s = W s :=
  QPrice.ofPrice_width q le_rfl triv_charge hs

lemma price_val (L : Layout S X) (T) : p.price.val L T = p.val L T := rfl

lemma price_real (L : Layout S X) (T) : p.price.real L T = p.real L T := rfl

lemma nonneg (L : Layout S X) (T) : 0 ≤ p.real L T := p.price.real_nonneg ..

lemma atom (a : S) (T : X → K) : p.real (Layout.atom a X) T = 0 := by
  by_cases h : T = 0
  · simp [h]
  obtain ⟨x,hx⟩ := Function.ne_iff.mp h
  have hv : trivAV K (T x) = 1 := trivAV_eq_one hx
  have hm (y) : trivAV K (T y) ≤ trivAV K (T x) := hv.symm ▸ trivAV_le_one _
  rw [← WithBot.coe_eq_coe, ← p.val_eq_real _ h, ← price_val, p.price.val_atom a T x hm, hv,
    logBot_one, WithBot.coe_zero]

lemma real_smul (L : Layout S X) (T) {c : K} (hc : c ≠ 0) :
    p.real L (c • T) = p.real L T := by
  simp [QPrice.real, p.val_smul, trivAV_eq_one hc]

lemma dist_self (a : S) : p.dist a a = 0 := by
  simp [QPrice.dist_eq, p.width_singleton_na]

lemma radius (L : Layout I X) (T) (f : I → S) (z : S) :
    p.real (L.map f) T ≤ ∑ i ∈ L.finite_supp.toFinset,
      p.dist (f i) z * Real.log (Nat.card (L.Leg i)) := by
  simpa [Layout.map_const, atom] using (abs_le.mp (p.move L T f (fun _ => z))).2

lemma radius_le (L : Layout I X) (T) (f : I → S) (z : S) {d : ℝ}
    (h : ∀ i ∈ L.supp, p.dist (f i) z ≤ d) :
    p.real (L.map f) T ≤ d * Real.log (Nat.card X) := by
  simpa [Layout.map_const, atom] using (abs_le.mp (p.move_le L T f (fun _ => z) h)).2

def Between (t : ℝ) (x y z : S) : Prop :=
  p.dist x z = t * p.dist x y ∧ p.dist z y = (1-t) * p.dist x y

lemma refl (t : ℝ) (x : S) : p.Between t x x x := by simp [Between, dist_self]

lemma joint (L : Layout I X) (T) (a b z : I → S) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ i ∈ L.supp, p.Between t (a i) (b i) (z i)) :
    p.real (L.map z) T ≤ (1-t) * p.real (L.map a) T + t * p.real (L.map b) T :=
  p.price.real_between L T a b z ht h

lemma joint_width (s : Finset I) (a b z : I → S) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ i, p.Between t (a i) (b i) (z i)) :
    (p.pull z).width s ≤ (1-t) * (p.pull a).width s + t * (p.pull b).width s := by
  simp only [QPrice.width, QPrice.pull_real, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (p.joint _ _ a b z ht (fun i _ => h i))
    (Real.log_nonneg (by norm_num))

lemma joint_dist {x y z x' y' z' : S} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (h : p.Between t x y z) (h' : p.Between t x' y' z') :
    p.dist z z' ≤ (1-t) * p.dist x x' + t * p.dist y y' := by
  have := p.joint_width {true,false} (fun i => cond i x x') (fun i => cond i y y')
    (fun i => cond i z z') ht (by rintro (_|_); exact h'; exact h)
  simpa [QPrice.pull_width, QPrice.dist_eq] using this

end Ice

lemma bounded_extrapolate {a b : ℝ} (C : ℝ)
    (h : ∀ t ∈ Set.Ioc (0:ℝ) 1, a ≤ (1-t) * b + t * C) :
    a ≤ b := by
  have ht : Tendsto (fun t : ℝ => (1-t) * b + t * C) (𝓝[>] 0) (𝓝 b) := by
    have hw : Continuous (fun t : ℝ => (1-t) * b + t * C) := by fun_prop
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) (hw.tendsto 0))
  exact ge_of_tendsto ht (mem_of_superset (Ioc_mem_nhdsGT zero_lt_one) h)

namespace Ice

variable (p : Ice S K)

lemma extrapolate (L : Layout I X) (T) (a z : I → S) (r : I → ℝ)
    (h : ∀ t ∈ Set.Ioc (0:ℝ) 1, ∃ (b : I → S) (o : S),
      (∀ i, p.Between t (a i) (b i) (z i)) ∧ ∀ i, p.dist (b i) o ≤ r i) :
    p.real (L.map z) T ≤ p.real (L.map a) T := by
  refine bounded_extrapolate (∑ i ∈ L.finite_supp.toFinset,
    r i * Real.log (Nat.card (L.Leg i))) ?_
  intro t ht
  obtain ⟨b,o,hb,ho⟩ := h t ht
  refine (p.joint L T a b z ⟨ht.1.le,ht.2⟩ (fun i _ => hb i)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left ((p.radius L T b o).trans ?_) ht.1.le))
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (ho i) ?_
  cases Nat.card (L.Leg i) with
  | zero => simp
  | succ n => exact Real.log_nonneg (by exact_mod_cast Nat.succ_pos n)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

lemma between_add (f : V → S) (d : ℝ) (hf : ∀ x y, p.dist (f x) (f y) = dist x y * d)
    (x v : V) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    p.Between t (f x) (f (x + v)) (f (x + t • v)) := by
  simp only [Between, hf]
  rw [dist_comm x, dist_self_add_left, dist_comm x, dist_self_add_left, dist_add_left,
    dist_comm (t • v),
    dist_eq_norm, show v - t • v = (1-t) • v by rw [sub_smul, one_smul], norm_smul, norm_smul,
    Real.norm_of_nonneg ht.1,
    Real.norm_of_nonneg (sub_nonneg.mpr ht.2), mul_assoc, mul_assoc]
  exact ⟨rfl,rfl⟩

lemma parallel (L : Layout I X) (T) (f : I → V → S) (d : ℝ)
    (hf : ∀ i x y, p.dist (f i x) (f i y) = dist x y * d)
    (o : V → S) (r : I → ℝ) (ho : ∀ i x, p.dist (f i x) (o x) ≤ r i)
    (x y : V) :
    p.real (L.map (fun i => f i x)) T = p.real (L.map (fun i => f i y)) T := by
  suffices ∀ x y : V, p.real (L.map (fun i => f i y)) T ≤ p.real (L.map (fun i => f i x)) T
    from le_antisymm (this _ _) (this _ _)
  intro x y
  refine p.extrapolate L T _ _ r fun t ht => ?_
  let v := t⁻¹ • (y - x)
  refine ⟨fun i => f i (x + v), o (x + v), fun i => ?_, fun _ => ho ..⟩
  simpa [v, smul_smul, ht.1.ne'] using
    p.between_add _ d (hf i) x v (t := t) ⟨ht.1.le,ht.2⟩

lemma parallel_dist (f g : V → S) (d : ℝ)
    (hf : ∀ x y, p.dist (f x) (f y) = dist x y * d)
    (hg : ∀ x y, p.dist (g x) (g y) = dist x y * d)
    (r : ℝ) (h : ∀ x, p.dist (f x) (g x) ≤ r)
    (x y : V) :
    p.dist (f x) (g x) = p.dist (f y) (g y) := by
  suffices ∀ x y : V, p.dist (f y) (g y) ≤ p.dist (f x) (g x)
    from le_antisymm (this _ _) (this _ _)
  intro x y
  refine bounded_extrapolate r fun t ht => ?_
  have ht' : t ∈ Set.Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2⟩
  let v := t⁻¹ • (y - x)
  have w := p.joint_dist ht' (p.between_add _ d hf x v ht') (p.between_add _ d hg x v ht')
  rw [show x + t • v = y by simp [v, smul_smul, ht.1.ne']] at w
  exact w.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (h _) ht.1.le))

end Ice

lemma Frost.translate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : Frost (Grove E) K) (L : Layout (Grove E) X) (T) (z : E) :
    H.ice.real (L.map (Grove.over (· + z))) T = H.ice.real L T := by
  have h := H.ice.parallel L T
    (fun i v => Grove.over (· + v) i) 1
    (fun i x y => by
      rw [H.exact_dist, mul_one, ← sq_eq_sq₀ dist_nonneg dist_nonneg, Duet.dist_sq]
      simp [Grove.over])
    (fun v => Grove.over (· + v) 0) (fun i => dist i 0)
    (fun i x => by
      rw [H.exact_dist, (Grove.over_isom (isometry_add_right x)).dist_eq])
    z 0
  rwa [show Grove.over (· + (0:E)) = id by funext; rw [Grove.over, add_zero]; rfl, Layout.map_id] at h

variable [MetricSpace S] [Zero S] [SMul ℝ S]

lemma Ice.radial (p : Ice S K) (hd : ∀ x y, p.dist x y = dist x y) (h : Charts S)
    (L : Layout S X) (T) {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) :
    p.real (L.map (r • ·)) T ≤ r * p.real L T := by
  have b (x : S) : p.Between r 0 x (r • x) := by
    obtain ⟨_,_,_,_,f,hi,hz,hs,⟨v,rfl⟩,-⟩ := h x x
    simpa only [zero_add,hz,hs _ hr.1] using p.between_add f 1
      (fun _ _ => by rw [hd, hi.dist_eq, mul_one]) 0 v hr
  simpa [Layout.map_const, atom] using
    p.joint L T (fun _ => 0) id (r • ·) hr (fun x _ => b x)

lemma Ice.radial_mono (p : Ice S K) (hd : ∀ x y, p.dist x y = dist x y) (h : Charts S)
    (L : Layout S X) (T) :
    MonotoneOn (fun r : ℝ => p.real (L.map (r • ·)) T / r) (Set.Ioi 0) := by
  intro r hr s hs hrs
  change 0 < r at hr
  change 0 < s at hs
  have hrs' := div_pos hr hs
  have a := p.radial hd h (L.map (s • ·)) T (r := r/s) ⟨hrs'.le,(div_le_one hs).mpr hrs⟩
  have e : (((r/s) • ·) : S → S) ∘ (s • ·) = (r • ·) :=
    funext fun x => by
      rw [Function.comp_apply, ← h.mul hrs'.le hs.le, div_mul_cancel₀ _ hs.ne']
  rw [← Layout.map_comp, e, div_mul_eq_mul_div, mul_div_assoc] at a
  exact (div_le_iff₀' hr).mpr a

lemma Ice.hom_of_nat (p : Ice S K) (hd : ∀ x y, p.dist x y = dist x y) (h : Charts S)
    (T : X → K)
    (hn : ∀ (n : ℕ), 0 < n → ∀ L : Layout S X,
      p.real (L.map ((n:ℝ) • ·)) T ≤ n * p.real L T)
    (L : Layout S X) {r : ℝ} (hr : 0 < r) :
    p.real (L.map (r • ·)) T = r * p.real L T := by
  have aux (M : Layout S X) {s : ℝ} (hs : 0 < s) :
      p.real (M.map (s • ·)) T ≤ s * p.real M T := by
    obtain ⟨n,hns⟩ := exists_nat_gt s
    have hnp := hs.trans hns
    exact (div_le_iff₀' hs).mp ((p.radial_mono hd h M T hs hnp hns.le).trans
      ((div_le_iff₀' hnp).mpr (hn n (by exact_mod_cast hnp) M)))
  apply le_antisymm (aux L hr)
  have a := aux (L.map (r • ·)) (inv_pos.mpr hr)
  have e : ((r⁻¹ • ·) : S → S) ∘ (r • ·) = id :=
    funext fun _ => by
      rw [Function.comp_apply, ← h.mul (inv_pos.mpr hr).le hr.le,
        inv_mul_cancel₀ hr.ne', h.one, id]
  rwa [← Layout.map_comp, e, Layout.map_id, le_inv_mul_iff₀ hr] at a

end OAI.NumberTheory.BSD.RADCOM.TPM
