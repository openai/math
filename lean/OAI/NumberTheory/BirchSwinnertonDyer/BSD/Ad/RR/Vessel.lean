module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RR.Gauge

/-! # Seam lemma

A meromorphic model in disk coordinates is realized by a global section.
Its size on a collar controls both

* the section on the exterior in the bundle gauge;
* the regular correction on the disk.

The cost is fixed for the geometry. We package analytic bounds as `Soft`:
point defects ignored, norm controlled after rectification.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RR
open Set Filter Topology Metric RS
open scoped Classical

variable {X : Type} [MetricSpace X] [Surface X]


variable {R S s C B M : ℝ} {p : Gauge X} {f g : X → ℂ}
  {m n : ℂ → ℂ} {x : X} {z w : ℂ}

def Soft (R : ℝ) (m : ℂ → ℂ) (B : ℝ) : Prop :=
  ∀ z, ‖z‖ ≤ R → Depth z 0 m ∧ ‖fill m z‖ ≤ B

lemma Soft.mono (h : Soft R m B) (hB : B ≤ C) : Soft R m C :=
  fun z hz => ⟨(h z hz).1,(h z hz).2.trans hB⟩

structure Collar (R s : ℝ) (m : ℂ → ℂ) (M : ℝ) : Prop where
  nonneg : 0 ≤ M
  hol : ∀ z, ‖z‖ ∈ Icc s R → AnalyticAt ℂ m z
  bound : ∀ z, ‖z‖ ∈ Icc s R → ‖m z‖ ≤ M

structure Vessel (p : Gauge X) (R : ℝ) where
  c : Chart X
  r : X → ℂ
  src {z : ℂ} : ‖z‖ ≤ R → z ∈ c.source
  frame {z : ℂ} : ‖z‖ ≤ R → Sharp (c z) (p.d (c z)) r

lemma fill_comp {Y : Type} [MetricSpace Y] [Surface Y] {y : Y} {c : Y → X}
    (hc : ÉtAt c y) (hf : Depth (c y) 0 f) :
    fill (f ∘ c) y = fill f (c y) :=
  (fill_congr (hf.mer.fill_eq.symm.comp_tendsto hc.tendstoNE)).trans
    (hf.fill_hol.comp hc.holAt).fill_eq

namespace Vessel
variable (q : Vessel p R)

def disk : Set X := q.c '' closedBall 0 R

def core (s : ℝ) : Set X := q.c '' ball 0 s

def shrink (h : S ≤ R) : Vessel p S :=
  ⟨q.c,q.r,fun hz => q.src (hz.trans h),fun hz => q.frame (hz.trans h)⟩

lemma open_core (h : s ≤ R) : IsOpen (q.core s) :=
  q.c.isOpen_image isOpen_ball fun _ hz => q.src ((mem_ball_zero_iff.mp hz).le.trans h)

lemma core_subset (h : s ≤ R) : q.core s ⊆ q.disk :=
  image_mono (ball_subset_closedBall.trans (closedBall_subset_closedBall h))

lemma mem_core (hz : ‖z‖ < s) : q.c z ∈ q.core s := ⟨z,mem_ball_zero_iff.mpr hz,rfl⟩

lemma disk_iff : x ∈ q.disk ↔ ∃ z, ‖z‖ ≤ R ∧ q.c z = x := by simp [disk]

lemma mem (hz : ‖z‖ ≤ R) : q.c z ∈ q.disk := q.disk_iff.mpr ⟨z,hz,rfl⟩

lemma compact : IsCompact q.disk :=
  (isCompact_closedBall ..).image_of_continuousOn
    (q.c.continuousOn.mono fun _ hz => q.src (mem_closedBall_zero_iff.mp hz))

lemma ét (hz : ‖z‖ ≤ R) : ÉtAt q.c z := q.c.étAt (q.src hz)

lemma left (hz : ‖z‖ ≤ R) : q.c.symm (q.c z) = z := q.c.left_inv (q.src hz)

lemma inj (hz : ‖z‖ ≤ R) (hw : ‖w‖ ≤ R) (h : q.c z = q.c w) : z = w :=
  q.c.injOn (q.src hz) (q.src hw) h

lemma bound : ∀ᶠ C in atTop, ∀ z, ‖z‖ ≤ R → UnitBound C (p.l q.r (q.c z)) := by
  have hr x (hx : x ∈ q.disk) : Sharp x (p.d x) q.r := by
    obtain ⟨_,hz,rfl⟩ := q.disk_iff.mp hx
    exact q.frame hz
  exact (p.bound q.compact hr).mono fun C h z hz => h _ (q.mem hz)

/-- Into disk coordinates, raw. -/
def read : (X → ℂ) →ₗ[ℂ] ℂ → ℂ where
  toFun f := (f/q.r) ∘ q.c
  map_add' _ _ := funext fun _ => add_div ..
  map_smul' _ _ := funext fun _ => mul_div_assoc ..

lemma depth_read {k : ℤ} (hz : ‖z‖ ≤ R) :
    Depth z k (q.read f) ↔ Depth (q.c z) (k + p.d (q.c z)) f :=
  (q.ét hz).depth_comp.trans (q.frame hz).depth_div

lemma regular (hz : ‖z‖ ≤ R) :
    Depth z 0 (q.read f) ↔ Depth (q.c z) (p.d (q.c z)) f := by rw [q.depth_read hz,zero_add]

lemma eval (hz : ‖z‖ ≤ R) (hf : Depth (q.c z) (p.d (q.c z)) f) :
    p.l f (q.c z) = p.l q.r (q.c z) * fill (q.read f) z := by
  change _ = _ * fill ((f/q.r) ∘ q.c) z
  rw [fill_comp (q.ét hz) (regular_div hf (q.frame hz))]
  exact p.read hf (q.frame hz)

def model (m : ℂ → ℂ) : X → ℂ := q.r * (m ∘ q.c.symm)

lemma read_model (m : ℂ → ℂ) (hz : ‖z‖ ≤ R) :
    q.read (q.model m) =ᶠ[𝓝[≠] z] m := by
  filter_upwards [(q.ét hz).tendstoNE.eventually (q.frame hz).eventually_ne,
    mem_nhdsWithin_of_mem_nhds (q.c.source_mem_nhds (q.src hz))] with w hn hw
  change _ * m (q.c.symm (q.c w)) / _ = _
  rw [q.c.left_inv hw, mul_div_cancel_left₀ _ hn]

lemma model_mer (hz : ‖z‖ ≤ R) (hm : Mer z m) : Mer (q.c z) (q.model m) :=
  (q.frame hz).depth.mer.mul ((q.c.symm.étAt (q.c.map_source (q.src hz))).mer_comp.mpr
    (by rw [q.left hz]; exact hm))

structure Fits (f : X → ℂ) (m : ℂ → ℂ) : Prop where
  inner : ∀ z, ‖z‖ ≤ R → Depth z 0 (q.read f - m)
  outer : ∀ x ∉ q.disk, Depth x (p.d x) f

lemma fits_local (hz : ‖z‖ ≤ R) :
    Depth (q.c z) (p.d (q.c z)) (f - q.model m) ↔ Depth z 0 (q.read f - m) := by
  rw [← q.regular hz,map_sub]
  exact ⟨fun h => h.congr (.sub .rfl (q.read_model m hz)),
    fun h => h.congr (.sub .rfl (q.read_model m hz).symm)⟩

lemma fits_exists (hm : ∀ z, ‖z‖ ≤ R → Mer z m) :
    ∃ f, q.Fits f m ∧ ∀ x, Mer x f := by
  let data (x : X) := if x ∈ q.disk then q.model m else 0
  have h x (hx : x ∈ q.disk) : Mer x (q.model m) := by
    obtain ⟨_,hz,rfl⟩ := q.disk_iff.mp hx
    exact q.model_mer hz (hm _ hz)
  have reg x : Mer x (data x) :=
    if hx : x ∈ q.disk then by simpa [data,hx] using h x hx
    else by simp only [data,hx,_root_.ite_false]; exact mer_const 0
  have fin : {x | ¬Depth x 0 (data x)}.Finite := by
    refine (finite_not_hol q.compact h).subset ?_
    intro x (hx : ¬Depth x 0 (data x))
    by_cases hd : x ∈ q.disk
    · simp only [data,hd,_root_.ite_true] at hx
      exact ⟨hd,mt HolAt.depth hx⟩
    simp [data,hd,depth_zero] at hx
  obtain ⟨f,hf⟩ := p.a.glue data reg fin
  refine ⟨f,⟨fun z hz => (q.fits_local hz).mp ?_, fun x hx => ?_⟩,
    fun x => by simpa using (hf x).mer.add (reg x)⟩
  · simpa [data,q.mem hz] using hf (q.c z)
  · simpa [data,hx] using hf x

namespace Fits
variable {q}

lemma sub (hf : q.Fits f m) (hg : q.Fits g n) : q.Fits (f-g) (m-n) := by
  refine ⟨fun z hz => ?_, fun x hx => (hf.outer x hx).sub (hg.outer x hx)⟩
  rw [map_sub, sub_sub_sub_comm]
  exact (hf.inner z hz).sub (hg.inner z hz)

lemma smul (a : ℂ) (hf : q.Fits f m) : q.Fits (a • f) (a • m) := by
  refine ⟨fun z hz => ?_, fun x hx => (hf.outer x hx).smul _⟩
  rw [map_smul, ← smul_sub]; exact (hf.inner z hz).smul _

lemma sum {ι : Type*} {v : ι → X → ℂ} {u : ι → ℂ → ℂ} {t : Finset ι}
    (h : ∀ i ∈ t, q.Fits (v i) (u i)) : q.Fits (∑ i ∈ t, v i) (∑ i ∈ t, u i) := by
  refine ⟨fun z hz => ?_, fun x hx => depth_sum fun i hi => (h i hi).outer x hx⟩
  rw [map_sum, ← Finset.sum_sub_distrib]
  exact depth_sum fun i hi => (h i hi).inner z hz

lemma regular (hf : q.Fits f m) (hz : ‖z‖ ≤ R) (hm : Depth z 0 m) :
    Depth (q.c z) (p.d (q.c z)) f :=
  (q.regular hz).mp ((hf.inner z hz).of_sub hm)

lemma exterior (hf : q.Fits f m) (hc : Collar R s m M) (hx : x ∉ q.core s) :
    Depth x (p.d x) f := by
  by_cases hd : x ∈ q.disk
  · obtain ⟨_,hz,rfl⟩ := q.disk_iff.mp hd
    exact hf.regular hz (holAt_complex.mpr (hc.hol _ ⟨not_lt.mp (mt q.mem_core hx),hz⟩)).depth
  exact hf.outer x hd

end Fits

section
variable [CompactSpace X]

lemma jump (hs : s < R) :
    ∀ᶠ C in atTop, ∀ f m M, q.Fits f m → Collar R s m M →
      (∀ x ∉ q.core s, ‖p.l f x‖ ≤ C*M) ∧ Soft R (q.read f - m) (C*M) := by
  have cov x : (q.core s)ᶜ ∈ 𝓝 x ∨ q.disk ∈ 𝓝 x := by
    let u := q.shrink hs.le
    by_cases hx : x ∈ u.disk
    · right
      obtain ⟨_,hz,rfl⟩ := u.disk_iff.mp hx
      exact mem_of_superset ((q.open_core le_rfl).mem_nhds (q.mem_core (hz.trans_lt hs)))
        (q.core_subset le_rfl)
    · left
      exact mem_of_superset (u.compact.isClosed.isOpen_compl.mem_nhds hx)
        (compl_subset_compl.mpr (u.core_subset le_rfl))
  obtain ⟨A,hA,j⟩ := p.jump cov
  obtain ⟨B,hB,hb⟩ := (ample_pos.and q.bound).exists
  filter_upwards [eventually_ge_atTop (A*B),eventually_ge_atTop (B*(A*B))]
    with C hC hC' f m M hf hc
  have hM := hc.nonneg
  obtain ⟨ext,int⟩ := j f (f-q.model m) (B*M) (by positivity)
    (fun _ => hf.exterior hc)
    (by
      intro x hx
      obtain ⟨_,hz,rfl⟩ := q.disk_iff.mp hx
      exact (q.fits_local hz).mpr (hf.inner _ hz))
    (by
      rintro x ⟨hx,hd⟩
      obtain ⟨z,hz,rfl⟩ := q.disk_iff.mp hd
      have hw : ‖z‖ ∈ Icc s R := ⟨not_lt.mp (mt q.mem_core hx),hz⟩
      have ha := holAt_complex.mpr (hc.hol z hw)
      rw [sub_sub_cancel,q.eval hz ((q.regular hz).mp (ha.depth.congr (q.read_model m hz).symm)),
        fill_congr (q.read_model m hz), ha.fill_eq, norm_mul]
      exact mul_le_mul (hb z hz).hi (hc.bound z hw) (by positivity) hB.le)
  rw [← mul_assoc] at ext int
  refine ⟨fun x hx => (ext x hx).trans (by gcongr), fun z hz => ⟨hf.inner z hz,?_⟩⟩
  have h := int (q.c z) (q.mem hz)
  rw [q.eval hz ((q.fits_local hz).mpr (hf.inner _ hz)),map_sub,
    fill_congr (.sub .rfl (q.read_model m hz))] at h
  exact ((hb z hz).of_mul h).trans (by rw [← mul_assoc]; gcongr)

lemma jump_other (hs : s < R) (u : Vessel p S) (hd : Disjoint u.disk q.disk) :
    ∀ᶠ C in atTop, ∀ f m M, q.Fits f m → Collar R s m M → Soft S (u.read f) (C*M) := by
  obtain ⟨A,hA⟩ := (q.jump hs).exists
  obtain ⟨B,hB⟩ := u.bound.exists
  filter_upwards [eventually_ge_atTop (B*A)] with C hC f m M hf hc z hz
  have hd := Set.disjoint_left.mp hd (u.mem hz)
  have hr := hf.outer _ hd
  have h := (hA _ _ _ hf hc).1 _ (mt (fun h => q.core_subset hs.le h) hd)
  rw [u.eval hz hr] at h
  have hM := hc.nonneg
  exact ⟨(u.regular hz).mpr hr, ((hB z hz).of_mul h).trans (by rw [← mul_assoc]; gcongr)⟩

end
end Vessel

lemma jump_all [CompactSpace X] {ι : Type*} [Finite ι] [DecidableEq ι]
    (v : ι → Vessel p R) (hd : Pairwise fun i j => Disjoint (v i).disk (v j).disk) (hs : s < R) :
    ∀ᶠ C in atTop, ∀ j i f m M, (v j).Fits f m → Collar R s m M →
      Soft R ((v i).read f - if i = j then m else 0) (C*M) := by
  refine eventually_all.mpr fun j => eventually_all.mpr fun i => ?_
  by_cases h : i = j
  · subst i; simp only [_root_.ite_true]
    exact ((v j).jump hs).mono fun _ h _ _ _ hf hc => (h _ _ _ hf hc).2
  · simp only [_root_.ite_eq_right h,sub_zero]
    exact (v j).jump_other hs _ (hd h)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RR
