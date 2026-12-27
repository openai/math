module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.CY.Resolve
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.BoxFrame

/-!
# Box norm testing; moving a radius
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

namespace CY
open Common.Hodge

variable {p : Nat.Primes} {I J K : Band}


open Box Band IsUltrametricDist

variable {R : Type} [NormedCommRing R] [NormedAlgebra ℚ_[p] R] [IsUltrametricDist R]

section

variable {X Y : Type}
  [NormedAddCommGroup X] [NormedSpace ℚ_[p] X]
  [NormedAddCommGroup Y] [NormedSpace ℚ_[p] Y]
  [IsUltrametricDist Y] [CompleteSpace Y]

omit [IsUltrametricDist R] in
lemma probe_bound (f : R →L[ℚ_[p]] ℚ_[p]) (x : Box R Y) {d : ℝ}
    (hx : ‖x‖ ≤ d) : ‖probe p f x‖ ≤ d * ‖f‖ :=
  ((probe p f).le_opNorm x).trans (by
    rw [mul_comm]
    exact mul_le_mul hx (probe_norm_le ..) (norm_nonneg _) ((norm_nonneg _).trans hx))

variable (p) in
lemma test_norm
    {x : Box R Y} {d : ℝ} (hd : 0 ≤ d)
    (test : ∀ f, ‖probe p f x‖ ≤ d * ‖f‖) : ‖x‖ ≤ d := by
  have : (1:ℝ) ∈ closure (Set.Ioi 1) := by simp
  rw [← mul_one d]
  refine closure_minimal ?_ (isClosed_le continuous_const (continuous_const.mul continuous_id')) this
  intro c hc
  change 1 < c at hc
  change ‖x‖ ≤ d*c
  obtain ⟨ι,e,fr⟩ := Frame.exists_frame p R hc
  refine le_of_tendsto' (expand p fr x).norm (fun _ =>
    norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hd fr.pos.le) (fun i _ =>
      (norm_tmul_le ..).trans ((mul_le_mul_of_nonneg_left (test _) (norm_nonneg _)).trans ?_)))
  rw [mul_comm, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((le_div_iff₀ (norm_pos_iff.mpr (fr.ne i))).mp (fr.norm_coord i)) hd


lemma probe_right [CompleteSpace X] [IsUltrametricDist X]
    (f : R →L[ℚ_[p]] ℚ_[p]) (g : X →L[ℚ_[p]] Y) (x) :
    probe p f (right p R g x)=g (probe p f x) := probe_map ..

omit [IsUltrametricDist Y] [CompleteSpace Y] in
lemma right_dense {g : X →L[ℚ_[p]] Y} (h : DenseRange g) : DenseRange (right p R g) := by
  intro x
  induction x using Box.induction with
  | tmul a y =>
    exact closure_minimal (by rintro _ ⟨z,rfl⟩; exact subset_closure ⟨_,right_tmul p g a z⟩)
      (isClosed_closure.preimage (mkL p a).continuous) (h y)
  | closed => exact isClosed_closure
  | add x y hx hy =>
    exact add_mem (s := (right p R g).range.topologicalClosure) hx hy

end

open Common

variable {V : CRep ℚ_[p] (Gp p)} {c : Coord V}

/-- Restriction after coefficient extension. -/
abbrev down (e : I ≤ J) : Box R (c.D J) →L[R] Box R (c.D I) :=
  right p R (c.res e)

lemma down_le (e : I ≤ J) (x : Box R (c.D J)) : ‖down e x‖ ≤ ‖x‖ :=
  right_contract (res_le e) x

lemma down_down (e : I ≤ J) (e' : J ≤ K) (x : Box R (c.D K)) :
    down e (down e' x)=down (e.trans e') x :=
  right_chain (a:=c.res e') (b:=c.res e) (c:=c.res (e.trans e'))
    (fun y => Subtype.ext (funext fun i => B.res_res e' e (y.val i))) x

lemma probe_down (f : R →L[ℚ_[p]] ℚ_[p]) (e : I ≤ J) (x : Box R (c.D J)) :
    probe p f (down e x)=c.res e (probe p f x) := probe_right ..

lemma probe_side (f : R →L[ℚ_[p]] ℚ_[p]) (e : I ≤ J) (x : Box R (c.D J))
    {r : ℝ} (h : ‖down e x‖ ≤ r) :
    ‖c.res e (probe p f x)‖ ≤ r*‖f‖ := by
  rw [← probe_down]
  exact probe_bound _ _ h

lemma ends_test (x : Box R (c.D J)) {r : ℝ}
    (h : ‖down J.pt_lo x‖ ≤ r) (h' : ‖down J.pt_hi x‖ ≤ r) : ‖x‖ ≤ r := by
  refine test_norm p ((norm_nonneg _).trans h) (fun f => ?_)
  rw [ends]
  exact max_le (probe_side _ _ _ h) (probe_side _ _ _ h')

lemma down_dense [IsModuleTopology ℚ_[p] V] (hc : c.Integral) (e : I ≤ J) :
    DenseRange (down (c:=c) (R:=R) e) := right_dense (res_dense c hc e)

lemma down_v (e : I ≤ J) (w : R) (x : Box R (c.D J)) :
    down e (c.v w J x)=c.v w I (down e x) := c.res_v ..

open scoped Fast

lemma interpolate {n : ℕ} (h : Ready p I n) (m : ℤ) (e : I ≤ J)
    {a : Rad} (ha : pt a ≤ I) (x : Box R (c.D J)) :
    B.radX p a n ^ m * ‖down (ha.trans e) x‖ ≤
    max (B.radX p I.lo n ^ m * ‖down (I.pt_lo.trans e) x‖)
        (B.radX p I.hi n ^ m * ‖down (I.pt_hi.trans e) x‖) := by
  let r s := B.radX p s n ^ m
  have rp s : 0 < r s := zpow_pos (Ready.rad_pos ..) _
  let b s (d : pt s ≤ I) := r s * ‖down (d.trans e) x‖
  let M := max (b _ I.pt_lo) (b _ I.pt_hi)
  have M0 : 0 ≤ M := le_max_of_le_left (mul_nonneg (rp _).le (norm_nonneg _))
  change r a * _ ≤ M
  rw [mul_comm, ← le_div_iff₀ (rp a)]
  have d0 := div_nonneg M0 (rp a).le
  refine test_norm p d0 (fun f => ?_)
  rw [probe_down]
  change ‖(c.res _ _).val‖ ≤ _
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg d0 (norm_nonneg _))).mpr (fun i => ?_)
  let x' := probe p f x
  let y := (S.mon p I n m).val * B.res e (x'.val i)
  have eq {s} (d : pt s ≤ I) :
      ‖B.res d y‖=r s*‖(c.res (d.trans e) x').val i‖ := by
    unfold y
    rw [map_mul,norm_mul,B.res_res,← S.coe_res,S.res_mon h]
    exact congrArg (· * _) (S.norm_mon_pt (h.sub d) m)
  have le {s} (d : pt s ≤ I) (db : b _ d ≤ M) : ‖B.res d y‖ ≤ M * ‖f‖ := by
    have u := probe_side f (d.trans e) x le_rfl
    rw [eq]
    exact (mul_le_mul_of_nonneg_left ((norm_le_pi_norm ..).trans u) (rp s).le).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right db (norm_nonneg _))
  rw [div_mul_eq_mul_div,le_div_iff₀ (rp a),mul_comm]
  exact (eq ha).symm.trans_le ((B.norm_res ha y).trans
    ((B.norm_boundary y).trans_le (max_le (le _ (le_max_left ..)) (le _ (le_max_right ..)))))

open Filter Topology

lemma tilt {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (ne : s ≠ t)
    (x r : ℝ) (r0 : 0 < r) : ∃ m : ℤ, s^m*x ≤ t^m*r := by
  obtain ⟨i,hi⟩ : ∃ i : ℤ, (s/t)^i < 1 := by
    rcases lt_or_gt_of_ne ne with h|h
    · exact ⟨1,by rwa [zpow_one,div_lt_one ht]⟩
    · exact ⟨-1,by rwa [zpow_neg_one,inv_div,div_lt_one hs]⟩
  have : Tendsto (fun n : ℕ => ((s/t)^i)^n*x) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hi).mul_const x
  obtain ⟨n,hn⟩ := (this.eventually (ge_mem_nhds r0)).exists
  refine ⟨i*n, ?_⟩
  rw [mul_comm _ r,← div_le_iff₀ (by positivity),mul_div_right_comm,← div_zpow,zpow_mul,zpow_natCast]
  exact hn

lemma move (e : I ≤ J) (h : I.lo < I.hi) {d s : Rad}
    (ends : d=I.lo ∧ s=I.hi ∨ s=I.lo ∧ d=I.hi)
    (x : Box R (c.D J)) {r : ℝ} (hr : 0 < r) (ed : pt d ≤ J)
    (hd : ‖down ed x‖ ≤ r) (η : ℝ) (hη : 1 < η) :
    ∃ a ∈ Set.Ioo I.lo I.hi, ∃ b : pt a ≤ J, ‖down b x‖ ≤ η*r := by
  let : OrderTopology Rad := inferInstanceAs (OrderTopology (Set.Ioi (0 : ℝ)))
  let : DenselyOrdered Rad := inferInstanceAs (DenselyOrdered (Set.Ioi (0 : ℝ)))
  have dc : d ∈ closure (Set.Ioo I.lo I.hi) := by
    rw [closure_Ioo h.ne]
    rcases ends with ⟨rfl,_⟩|⟨_,rfl⟩
    · exact ⟨le_rfl,h.le⟩
    · exact ⟨h.le,le_rfl⟩
  have ne : s ≠ d := by rcases ends with ⟨rfl,rfl⟩|⟨rfl,rfl⟩; exact h.ne'; exact h.ne
  obtain ⟨n,hn⟩ := (Ready.eventually_ready p I).exists
  obtain ⟨m,hm⟩ := tilt (Ready.rad_pos p s n) (Ready.rad_pos p d n)
    ((rad_anti ..).injective.ne ne) ‖x‖ r hr
  let f t := B.radX p t n ^ m
  have fp t : 0 < f t := zpow_pos (Ready.rad_pos ..) _
  have fc : Continuous f := by
    refine Continuous.zpow₀ ?_ _ (fun t => Or.inl (Ready.rad_pos ..).ne')
    unfold B.radX B.valX
    have := one_pos.trans (Ready.p1 p)
    fun_prop (disch := positivity)
  obtain ⟨a,fa,ha⟩ := mem_closure_iff.mp dc {t | f d < f t * η}
    (isOpen_lt continuous_const (fc.mul continuous_const)) (lt_mul_of_one_lt_right (fp d) hη)
  have ea : pt a ≤ I := ⟨ha.1.le,ha.2.le⟩
  have b (es : pt s ≤ J) := (mul_le_mul_of_nonneg_left (down_le es x) (fp s).le).trans hm
  refine ⟨a,ha,ea.trans e,?_⟩
  apply le_of_mul_le_mul_left _ (fp a)
  refine (interpolate hn m e ea x).trans (le_trans (b:=f d * r) ?_ ?_)
  · have c := mul_le_mul_of_nonneg_left hd (fp d).le
    rcases ends with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact max_le c (b _)
    · exact max_le (b _) c
  · rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_of_lt fa) hr.le

end CY
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
