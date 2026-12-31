module

public import OAI.ArithmeticGeometry.Langlands.Pack.FF.Tape
public import OAI.ArithmeticGeometry.Langlands.Pack.FF.Layers
public import OAI.ArithmeticGeometry.Langlands.Pack.Batch
public import OAI.ArithmeticGeometry.Langlands.Pack.Spill

/-!
# Finite machines in the function-field case

Build pads witnessing sweeps. Build spills from batches.
-/

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Pack.FF
open Polynomial Finset Real

variable {K k E : Type} [NormedField K] [Field k] [Field E]
    [Algebra k E] [Algebra (RatFunc k) E] [IsScalarTower k (RatFunc k) E]
    {a : Atlas k E} {b : PhaseBase K} {s : Seq K} {y : Nat.Primes → E}

/-- Get a pad at width L*d. -/
public theorem Paired.pad (h : Paired k b s y)
    {Y A : Finset Nat.Primes} {M F η : ℝ}
    (spot : a.Spot y Y M) (fp : 1 ≤ F) (far : ∀ p ∈ A, (a.H (y p) : ℝ) ≤ F)
    (ηp : 0 < η) (ηs : η ≤ 1) (G : ℝ)
    {d L : ℕ} (lp : 0 < L)
    {station upper weak : RatFunc k → Prop}
    (layers : Layers station upper weak d) (i : a.ι) :
    let n := (L : ℝ)*d
    ∃ (u : ℝ) (p : Pad K) (B : Box K),
      p.Valid ∧ p.linear ∧ p.layers = L ∧ G ≤ p.g ∧ p.g ≤ u ∧ p.margin = p.g ∧
      p.size = n*u ∧ p.size ≤ p.g ^ 2 ∧ p.depth = a.fee*(n+M)*u ∧
      B.Valid ∧ p.size ≤ B.m ∧ B.m ≤ 2*a.dim*p.size ∧ 4*B.m ≤ p.depth ∧
      B.err ≤ η*u ∧ (∀ w, p.shift w ∈ B.pts) ∧
      (∀ q ∈ A, B.Small p.depth (a.fee*F*u) (s q 1) B.carrier) ∧
      ∀ j : Fin p.layers, ∃ t, p.permits t ∧
        ∀ q ∈ Y, let x := a.coord i (y q)
          (station x → p.reads b (s q 1) t j) ∧
          (weak x → p.stops b (s q 1) t j.val) ∧
          (upper x → p.stops b (s q 1) t (j.val+1)) := by
  intro n
  obtain ⟨dp,su,wu,test⟩ := layers
  obtain ⟨P,ind,deg,probe⟩ := test L
  let w := fun _ : Fin L ↦ d
  have wd : width w = L*d := by simp [width_eq,w]
  have wp : 0 < width w := wd.symm ▸ Nat.mul_pos lp dp
  let e : Slots w ≃ Fin L × Fin d := ⟨fun z ↦ (z.1,z.2),fun z ↦ ⟨z.1,z.2⟩,
    fun _ ↦ rfl,fun _ ↦ rfl⟩
  have tape := h.tape spot fp far ηp ηs G wp (ind.comp _ e.injective)
    (fun j ↦ (deg (e j)).trans wd.ge)
  have eq : (width w : ℝ) = n := by rw [wd,Nat.cast_mul]
  have np : 1 ≤ n := eq ▸ (by exact_mod_cast wp : (1:ℝ) ≤ width w)
  rw [eq] at tape
  obtain ⟨t,B,v,sensors,bv,blo,bhi,err,pts,small⟩ := tape
  have up := v.g_le
  have gp := t.g_pos
  let p : Pad K :=
    ⟨L,d*t.copies,t.r,t.shift,a.fee*(n+M)*t.unit,t.g⟩
  have sz : p.size = n*t.unit := by
    change (L:ℝ) * ((d*t.copies : ℕ) : ℝ) * t.g = _
    rw [Nat.cast_mul,← mul_assoc,mul_assoc ((L:ℝ)*d)]
    rfl
  have dep : 8*B.m ≤ p.depth := by
    apply (mul_le_mul_of_nonneg_left bhi (by norm_num : (0:ℝ) ≤ 8)).trans
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul
      (by linarith only [a.fee_lower,a.dim_lower])
      (by linarith only [spot.1]) (by linarith only [np])
      (by linarith only [a.fee_lower,a.dim_lower])) (gp.le.trans up)
  have gm : t.g ≤ B.m :=
    up.trans ((le_mul_of_one_le_left (gp.le.trans up) np).trans blo)
  have pm := sz.le.trans blo
  have pv : p.Valid :=
    ⟨lp,Nat.mul_pos dp v.copies,t.prime.out,gp,
      show 4*(t.g+p.size) ≤ _ from by linarith only [dep,gm,pm],
      v.shift⟩
  refine ⟨_,p,B,pv,v.linear,rfl,v.big,up,rfl,sz,?_,rfl,bv,pm,
    (by rw [sz,← mul_assoc]; exact bhi), (by linarith only [gp,gm,dep]),
    err,pts,small,?_⟩
  · rw [sz,Tape.unit,← mul_assoc,← eq,sq]
    exact mul_le_mul_of_nonneg_right v.cap gp.le
  intro j
  change Fin L at j
  obtain ⟨D,key,after,same⟩ := probe j
  let x q := a.coord i (y q)
  obtain ⟨θ,cost,zero,read⟩ := sensors i j D (fun q ↦ station (x q)) (fun q ↦ key (x q))
  have tol : t.tol ≤ p.tol :=
    exp_le_exp.mpr (show -18*t.g ≤ -(2*t.g+t.g) by linarith only [gp])
  refine ⟨θ,cost,fun q qm ↦ ⟨?_,?_,?_⟩⟩
  · intro st
    obtain ⟨r,_,hr⟩ := read q qm st
    refine ⟨r,fun z z' pre m ↦ (hr z z' ?_ m).trans tol⟩
    intro l ne diff
    have le : j ≤ l := le_of_not_gt (fun lt ↦ diff (pre l lt))
    exact after _ (su _ st) l (lt_of_le_of_ne le (Ne.symm ne))
  · intro wk z z' pre m
    refine (zero q qm z z' ?_ m).trans tol
    intro l diff
    have le : j ≤ l := le_of_not_gt (fun lt ↦ diff (pre l lt))
    rcases le.eq_or_lt with e'|lt
    · subst l; exact same _ wk
    · exact after _ (wu _ wk) l lt
  · intro uq z z' pre m
    refine (zero q qm z z' ?_ m).trans tol
    intro l diff
    have le : j.val + 1 ≤ l.val := le_of_not_gt (fun lt ↦ diff (pre l lt))
    exact after _ uq l le

theorem blocks {L : Type} [Fintype L] (w : L → Tokens (Letter k))
    (apart : ∀ i j, i ≠ j → Disjoint (w i).support (w j).support)
    {d : L → ℕ} (dp : ∀ i, 0 < d i) (deg : ∀ i, (form (w i)).natDegree = d i) :
    ∃ P : Slots d → k[X], LinearIndependent k P ∧ (∀ z, (P z).natDegree ≤ width d) ∧
      (∀ i (x : RatFunc k), Packet (w i) (den x) →
        (∀ c, x * poly (blend (fun j ↦ P ⟨i,j⟩) c) ∈ localRing (form (w i)) → ∀ j, c j = 0) ∧
        ∀ l ≠ i, ∀ j, x * poly (P ⟨l,j⟩) ∈ localRing (form (w i))) := by
  classical
  let H (i : L) := ∏ l ∈ univ.erase i, form (w l)
  let P (z : Slots d) := H z.1 * monomials k (d z.1) z.2
  have cop (i) : IsCoprime (form (w i)) (H i) :=
    IsCoprime.prod_right (fun _ m ↦ form_rel (apart _ _ (Ne.symm (mem_erase.mp m).1)))
  have off (i l) (ne : l ≠ i) (j) : form (w i) ∣ P ⟨l,j⟩ :=
    dvd_mul_of_dvd_left (dvd_prod_of_mem (fun m ↦ form (w m))
      (mem_erase.mpr ⟨Ne.symm ne,mem_univ _⟩)) _
  have on (i c) (dvd : form (w i) ∣ blend (fun j ↦ P ⟨i,j⟩) c) : ∀ j, c j = 0 := by
    change _ ∣ blend (fun j ↦ H i * monomials k (d i) j) c at dvd
    rw [blend_mul] at dvd
    apply blend_faithful (monomials_ind _)
    by_contra nz
    exact (blend_deg (dp i) monomials_deg c).not_ge
      ((deg i).ge.trans (natDegree_le_of_dvd ((cop i).dvd_of_dvd_mul_left dvd) nz))
  refine ⟨P,?_,?_,?_⟩
  · rw [Fintype.linearIndependent_iff]
    rintro c eq ⟨i,j⟩
    apply on i (fun j ↦ c ⟨i,j⟩) _ j
    rw [Fintype.sum_sigma,← add_sum_erase _ _ (mem_univ i)] at eq
    rw [blend,eq_neg_of_add_eq_zero_left eq,dvd_neg]
    refine dvd_sum (fun l m ↦ dvd_sum (fun h _ ↦ ?_))
    rw [smul_eq_C_mul]
    exact dvd_mul_of_dvd_right (off i l (mem_erase.mp m).1 h) _
  · rintro ⟨i,j⟩
    apply natDegree_mul_le.trans
    change (H i).natDegree + (monomials k (d i) j).natDegree ≤ _
    rw [width_eq,← sum_erase_add _ _ (mem_univ i)]
    apply Nat.add_le_add _ (monomials_deg j).le
    unfold H
    rw [natDegree_prod_of_monic _ _ (fun _ _ ↦ form_monic _)]
    simp only [deg,le_refl]
  · intro i x pkt
    refine ⟨?_,fun l ne j ↦ regular (fun r hr ↦ (pkt r hr).ge) (off i l ne j)⟩
    intro c clean
    apply on
    apply reveal (x := x) (a := 0) (by rw [zero_add]; exact pkt.le)
    rw [show form 0 = (1 : k[X]) from coin_zero _,one_mul]
    exact clean

/-- Batch realizes a spill. -/
public theorem Paired.spill (h : Paired k b s y)
    {c : Batch (Letter k)} {T ε A M : ℝ}
    (spot : a.Spot y (band (T-1) (T+1)) M) (i : a.ι)
    (v : c.Valid (tariff k) (fun p ↦ a.tag (y p) i) T ε A) :
    let n := c.amount (tariff k)
    ∃ σ : Spill K, σ.Valid b s T ε ∧ σ.depth / σ.total = a.fee * (n+M)/n := by
  intro n
  have np : 0 < n := v.positive
  let d (j) := (form (c.bill j)).natDegree
  have charge (j) : (tariff k).cost (c.bill j) = d j := cost_eq _
  have dp (j) : 0 < d j := by
    have p := v.base.trans (v.floor j)
    rw [charge] at p
    exact_mod_cast p
  have wn : (width d : ℝ) = n := by simp [width_eq,n,Batch.amount,charge]
  obtain ⟨P,ind,deg,test⟩ := blocks _ v.apart dp (fun _ ↦ rfl)
  obtain ⟨t,_,valid,query,-⟩ := h.tape (A := ∅) spot le_rfl (by simp) one_pos le_rfl
    (max (ε*T) (T^2)) (Nat.cast_pos.mp (wn.symm ▸ np)) ind deg
  rw [wn] at query
  let depth := a.fee*(n+M)*t.unit
  let act j (θ : t.Digit j → K) w p l := b (θ l * (s p 1 * t.shift w))
  have sensor (j) : ∃ (θ : t.Digit j → K) (e : Equiv.Perm (t.Row j)),
      (∀ l, ‖θ l‖ ≤ exp (depth/2)) ∧
      (∀ w l, dist (act j θ w (c.prime j) l) (cell (e (w j) l)) ≤ t.tol) ∧
      ∀ p ∈ band (T-1) (T+1), Disjoint (c.bill j).support (a.tag (y p) i).support →
        ∀ w l, dist (act j θ w p l) 0 ≤ t.tol := by
    obtain ⟨θ,cost,zero,read⟩ := query i j (localRing (form (c.bill j)))
      (fun p ↦ Packet (c.bill j) (a.tag (y p) i)) (fun _ st ↦ (test j _ st).1)
    obtain ⟨e,e0,r⟩ := read _ (v.wide j) (v.packet j)
    refine ⟨θ,e,cost,fun w l ↦ ?_,?_⟩
    · specialize r w 0 (fun m ne _ ↦ (test j _ (v.packet j)).2 m ne) l
      have z : cell (e (0 : t.Row j) l) = 0 := by rw [e0]; simp [cell]
      rwa [show (0 : t.Word) j = 0 from rfl,z,valid.zero,sub_zero,sub_zero] at r
    · intro p hp disj w l
      specialize zero p hp w 0
      rw [valid.zero,sub_zero] at zero
      apply zero
      intro m _ l
      refine regular (a := 0) ?_ (by simp [form])
      exact fun _ hs ↦ (Finsupp.notMem_support_iff.mp (disjoint_left.mp disj hs)).le
  choose θ e cost read zero using sensor
  let enc (w : t.Word) : t.Word := fun j ↦ (e j).symm (w j)
  let σ : Spill K :=
    { J := c.n
      prime := c.prime
      digits := fun j ↦ d j * t.copies
      radix := fun _ ↦ t.r
      sensor := θ
      shift := t.shift ∘ enc
      depth := depth }
  have gp := t.g_pos
  have up := gp.trans_le valid.g_le
  have tol j : t.tol ≤ σ.tol T j := exp_le_exp.mpr (by
    change -18*t.g ≤ -(T^2 + 2*t.g)
    linarith only [gp,(le_max_right ..).trans valid.big])
  have size (j) : σ.size j = (tariff k).cost (c.bill j)*t.unit := by
    rw [charge,Tape.unit,← mul_assoc,← Nat.cast_mul]
    rfl
  have total : σ.total = n*t.unit :=
    (sum_congr rfl (fun _ _ ↦ size _)).trans (sum_mul ..).symm
  refine ⟨σ,?_,by rw [total]; exact mul_div_mul_right _ _ up.ne'⟩
  constructor
  · exact v.many
  · exact v.not_many
  · exact v.distinct
  · exact v.station
  · exact fun j ↦ Nat.mul_pos (dp j) valid.copies
  · exact fun _ ↦ t.prime.out.one_lt
  · exact fun _ ↦ (le_max_left ..).trans valid.big
  · intro j
    apply le_trans _ valid.cap
    change ((d j * t.copies : ℕ) : ℝ) ≤ _
    rw [Nat.cast_mul,wn,← charge]
    exact mul_le_mul_of_nonneg_right (c.cost_le _ j) (Nat.cast_nonneg _)
  · intro j l
    rw [size,size,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (v.pair j l) up.le
  · rw [total,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ up.le
    have : 4 ≤ a.fee := by linarith only [a.dim_lower,a.fee_lower]
    exact mul_le_mul this (by linarith only [spot.1]) np.le (by linarith only [this])
  · exact fun w ↦ (valid.shift (enc w)).trans (exp_le_one_iff.mpr (neg_nonpos.mpr gp.le))
  · exact cost
  · intro w j l
    have eq : e j (enc w j) = w j := Equiv.apply_symm_apply ..
    rw [← eq]
    exact (read j (enc w) l).trans (tol j)
  · intro j
    obtain ⟨bad,m,off⟩ := v.light j
    exact ⟨bad,m,fun p hp good w l ↦ (zero j p hp (off p hp good) (enc w) l).trans (tol j)⟩

end OAI.ArithmeticGeometry.Langlands.Pack.FF
