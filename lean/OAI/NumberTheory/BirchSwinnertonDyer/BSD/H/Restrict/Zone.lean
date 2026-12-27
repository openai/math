module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Microscope.Mesh
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Microscope.Record
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Master
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Body.Clamp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Microscope

/-!
# The lens master inequality

One component and one piece, zoom Δ. A cut cost is measured divided by
Δ. Likewise charge against a join of two clamped references
(each specializing a score between 0 and B after zoom). The source master inequality uses unclamped
references. To change references we pay for the lower tails only; for
the charge this uses the sector charge-difference inequality.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

public noncomputable section
open Set
namespace BSD.H.Restrict
namespace Microscope
open SharedCat P2 P2.Score

section
variable {L : Type} [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]
  {f : Score L}

@[expose] def clip (a b : ℝ) (f : Score L) := (f ⊔ const a) ⊓ const b

lemma clip_bounds {a b} (h : a ≤ b) (f : Score L) :
    const a ≤ clip a b f ∧ clip a b f ≤ const b :=
  ⟨le_inf le_sup_right (const_mono h),inf_le_right⟩

lemma clip_eq {a b} (h : const a ≤ f ∧ f ≤ const b) : clip a b f = f := by
  rw [clip,sup_eq_left.mpr h.1,inf_eq_left.mpr h.2]

@[expose] def lossAt (a : ℝ) (f : Score L) := -(f.shift (-a) ⊓ 0).trace

lemma loss_zero (f : Score L) : lossAt 0 f = -(f ⊓ 0).trace := by simp [lossAt]

lemma clip_deg_diff (hf : f.L1) (a b) {x y : L} (h : x ≤ y) :
    ((clip a b f).deg y - (clip a b f).deg x) - (f.deg y - f.deg x) ≤ lossAt a f := by
  have hk := hf.sup (.const a)
  unfold clip lossAt
  have h₁ := deg_delta_mono (hk.inf (.const b)) hk inf_le_left h
  have h₂ := deg_mono hf hk le_sup_left x
  have h₃ := deg_sub_le hf hk le_sup_left y
  have h₄ := trace_sup_add_inf hf (.const a)
  rw [trace_const] at h₄
  have he : f.shift (-a) ⊓ 0 = (f ⊓ const a).shift (-a) := by
    simp [shift_inf,zero_eq]
  rw [he,trace_shift (hf.inf (.const a))]
  linarith only [h₁,h₂,h₃,h₄]

lemma deg_restrict (f : Score L) {x} (y : Iic x) : (f.restrict x).deg y = f.deg y := by
  unfold deg trace
  congr 1
  apply law_eq_iff_level.mpr
  intro t
  simp [size_Iic,inf_assoc,inf_eq_right.mpr y.2]

lemma trace_support (hf : f.L1) (hz : 0 ≤ f) {x} (hx : f.strict 0 ≤ x) :
    f.trace = (f.restrict x).trace := by
  rw [← deg_top, ← deg, deg_layer hf, deg_layer hf]
  congr 1
  funext t
  by_cases ht : t ≤ 0
  · simp [ht, level_top_of_le hz ht]
  · simp [ht, inf_eq_left.mpr ((f.level_le_strict (not_le.mp ht)).trans hx)]

end

end Microscope

namespace Lens
open SharedCat P2 P2.Score Microscope

variable {L : Type} [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]
  (P : Lens L) {B : ℝ}

lemma sample_deg (f : Score L) (x) :
    (P.sample f).deg x = f.deg x / P.Δ := by
  rw [sample,zoom, deg_restrict, deg_scale _ (inv_pos.mpr P.Δ_pos).le, div_eq_inv_mul]

lemma sample_min (f : Score L) (t) :
    P.sample (f ⊓ const (t*P.Δ)) = P.sample f ⊓ const t := by
  rw [sample,zoom, scale_inf, scale_const (inv_pos.mpr P.Δ_pos).le,
    mul_comm t, inv_mul_cancel_left₀ P.Δ_pos.ne', restrict_inf]
  simp [sample,zoom,Score.restrict]

lemma sample_level (f : Score L) (t) :
    ((P.sample f).level t : L) = f.level (t*P.Δ) ⊓ P.C := by
  rw [sample,zoom,level_restrict,coe_restrictMap,
    level_scale _ (inv_pos.mpr P.Δ_pos),div_inv_eq_mul]

lemma raw_trace (f : Score L) :
    (P.sample f).trace = f.deg P.C / P.Δ :=
  (deg_top _).symm.trans (P.sample_deg f ⊤)

private lemma sample_clamp (hB : 0 ≤ B) (z : Score L) :
    P.sample (Body.clamp (B*P.Δ) P.C z) = clip 0 B (P.sample z) := by
  refine ext fun t => ?_
  rw [clip,level_inf,level_sup,level_const,level_const]
  by_cases ht : t ≤ 0
  · simp [ht,ht.trans hB]
    apply Subtype.ext
    rw [sample_level,level_top_of_le (Body.clamp_nonneg _ _ _) (mul_nonpos_of_nonpos_of_nonneg ht P.Δ_pos.le)]
    simp
  rw [_root_.ite_eq_right ht,sup_bot_eq]
  have hs : ¬ t*P.Δ ≤ 0 := (mul_pos (not_le.mp ht) P.Δ_pos).not_ge
  split <;> rename_i hb <;> apply Subtype.ext
  all_goals
    rw [sample_level,Body.clamp,level_inf,level_sup,level_zero,
      scale_ind_level (mul_nonneg hB P.Δ_pos.le)]
    simp [hs,mul_le_mul_iff_left₀ P.Δ_pos,hb,sample_level]

variable {V : Type} {wt : V → ℝ} (A : Body L wt)

lemma vol_lamp (v : V) (hB : 0 ≤ B) (z : Score L) :
    H2.vol (A.lamp v (B*P.Δ) P.C z) / P.Δ = (clip 0 B (P.sample z)).trace := by
  have h := mul_nonneg hB P.Δ_pos.le
  have k := Body.clamp_l2 h P.C z
  have s : (Body.clamp (B*P.Δ) P.C z).strict 0 ≤ P.C :=
    ((le_scale_ind_iff h ..).mp (show Body.clamp (B*P.Δ) P.C z ≤ _ from inf_le_right)).2
  rw [← P.sample_clamp hB, P.raw_trace, Body.lamp, A.vol_spec v k,
    trace_support k.l1 (Body.clamp_nonneg _ _ _) s]
  rfl

lemma red_level (v : V) (hB : 0 ≤ B) (z : Score L) {t : ℝ} (ht : 0 ≤ t) :
    A.red v (t*P.Δ) ((clip 0 B (P.sample z)).level t) ≤ A.lamp v (B*P.Δ) P.C z := by
  rw [← P.sample_clamp hB,sample_level]
  exact A.red_le_spec v (mul_nonneg ht P.Δ_pos.le)
    (Body.clamp_l2 (mul_nonneg hB P.Δ_pos.le) _ _) (Body.clamp_nonneg _ _ _) inf_le_left

variable (s : Finset V)

@[expose] def fee (B) (z d) (x : P.Piece) :=
  (∑ v ∈ s, wt v * A.oil v (B*P.Δ) P.C z d x) / P.Δ

private lemma loss_raw (z) :
    lossAt 0 (P.sample z) = (-(z ⊓ 0).deg P.C) / P.Δ := by
  have h : P.sample z ⊓ 0 = P.sample (z ⊓ 0) := by
    simpa [zero_eq] using (P.sample_min z 0).symm
  rw [loss_zero,h,P.raw_trace,neg_div]

variable {z d f : Score L}

lemma fee_diff (hB : 0 ≤ B) (hz : z.L2) (hd : d.L2)
    (he : ∀ v ∈ s, A.spec v z = A.spec v d) {x y : P.Piece} (hxy : x ≤ y) :
    (P.fee A s B z d y - P.fee A s B z d x) -
      (A.charge s y z / P.Δ - A.charge s x z / P.Δ) ≤
      (∑ v ∈ s, wt v) * (lossAt 0 (P.sample z) + lossAt 0 (P.sample d)) := by
  rw [loss_raw,loss_raw,← add_div,← mul_div_assoc,fee,fee,← sub_div,← sub_div,← sub_div]
  refine div_le_div_of_nonneg_right ?_ P.Δ_pos.le
  simp only [Body.charge, ← Finset.sum_sub_distrib, ← mul_sub, Finset.sum_mul]
  exact Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left
    (A.oil_cost v hxy y.2 (mul_nonneg hB P.Δ_pos.le) hz hd (he v hv))
    (A.ar.wt_pos v).le

private lemma bare (hf : f.L2) (z) (t) {y : Iic P.C} {r : ℝ}
    (hy : A.cost y ≤ ((r * P.Δ : ℝ) : WithTop ℝ)) :
    let x := y ⊓ (P.sample (A.solve s f z)).level t
    ∃ e : ℝ, x ≤ y ∧ A.cost x ≤ ((e * P.Δ : ℝ) : WithTop ℝ) ∧
      e - ((P.sample f).deg x + A.charge s x z / P.Δ) + t * size x ≤
        r - ((P.sample f).deg y + A.charge s y z / P.Δ) +
          (P.sample (A.solve s f z) ⊓ const t).deg y := by
  intro x
  have hx := A.master s (z := z) hf (t*P.Δ) y
  have hx' := hx.trans (add_le_add hy le_rfl)
  rw [← WithTop.coe_add] at hx'
  have ex : (x:L) = (y:L) ⊓ (A.solve s f z).level (t*P.Δ) := by
    unfold x
    rw [Iic.coe_inf,P.sample_level, inf_left_comm,inf_eq_left.mpr y.2, inf_comm]
  rw [← ex] at hx'
  obtain ⟨e,he,heq⟩ : ∃ e : ℝ, A.cost x ≤ ((e * P.Δ : ℝ) : WithTop ℝ) ∧
      e = (r*P.Δ + ((f.deg x + A.charge s x z) - (f.deg y + A.charge s y z) -
        t*P.Δ*size x + (A.solve s f z ⊓ const (t*P.Δ)).deg y)) / P.Δ :=
    ⟨_,by rw [div_mul_cancel₀ _ P.Δ_pos.ne']; exact hx',rfl⟩
  refine ⟨e,inf_le_left,he,?_⟩
  rw [heq, ← P.sample_min, P.sample_deg, P.sample_deg, P.sample_deg]
  apply le_of_eq
  have h := P.Δ_pos
  field_simp
  ring

theorem master (hf : f.L2) (hz : z.L2) (hB : 0 ≤ B)
    (hd₂ : d.L2) (he : ∀ v ∈ s, A.spec v z = A.spec v d) (a b p t)
    {y : Iic P.C} {r : ℝ}
    (hy : A.cost y ≤ ((r * P.Δ : ℝ) : WithTop ℝ)) :
    let x := y ⊓ (P.sample (A.solve s f z)).level t
    ∃ e : ℝ, A.cost x ≤ ((e * P.Δ : ℝ) : WithTop ℝ) ∧
      e - ((clip a b (P.sample f)).deg x + P.fee A s B z d x) + t * size x ≤
        r - ((clip a b (P.sample f)).deg y + P.fee A s B z d y) +
          (clip p t (P.sample (A.solve s f z))).deg y +
          lossAt a (P.sample f) + (∑ v ∈ s, wt v) * (lossAt 0 (P.sample z) + lossAt 0 (P.sample d)) := by
  dsimp only
  obtain ⟨e,hxy,hx,h⟩ := P.bare A s hf z t hy
  have hq : (P.sample (A.solve s f z)).L1 := ((A.solve_l1 ..).scale _).restrict _
  have hg : (P.sample f).L1 := (hf.l1.scale _).restrict _
  have hd : (P.sample (A.solve s f z) ⊓ const t).deg y ≤
      (clip p t (P.sample (A.solve s f z))).deg y :=
    deg_mono (hq.inf (.const _)) ((hq.sup (.const _)).inf (.const _))
      (inf_le_inf le_sup_left le_rfl) y
  exact ⟨e,hx,by linarith only [h,hd,P.fee_diff A s hB hz hd₂ he hxy,clip_deg_diff hg a b hxy]⟩

end Lens
end BSD.H.Restrict

end

/-!
# Local zone of the film

A sector of places gives a limit lattice through any fixed duration.
We recover the specializations here, and identify charge limits
with charges in this zone.
-/

@[expose] public noncomputable section
open Set _root_.Filter Filter Topology
namespace BSD.H.Restrict
open SharedCat P2
open H2 hiding score mass

namespace Lens

variable {Y : Type} [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y]
  {V : Type} {wt : V → ℝ} (P : Lens Y) (A : Body Y wt)

instance (v d x) : Fact (0 ≤ A.red v d x) := ⟨A.red_nonneg ..⟩

/-- Product of local windows (using all places, but valuing only those in our sector). -/
abbrev Window (D : ℝ) := ∀ v, Icc (0 : A.L v) (A.red v (D*P.Δ) P.C)

variable (s : Finset V) {D : ℝ}

def valn (x : P.Window A D) :=
  P.w * ((∑ v ∈ s, wt v * vol (x v : A.L v)) / P.Δ)

lemma valn_bot : P.valn A s (⊥ : P.Window A D) = 0 := by
  simp [valn]

lemma valn_mono : Monotone (P.valn A s (D := D)) :=
  fun _ _ h => mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (Finset.sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_left (vol_mono (h v)) (A.ar.wt_pos v).le) P.Δ_pos.le) P.w_pos.le

lemma valn_eq (x y : P.Window A D) :
    P.valn A s (x ⊓ y) + P.valn A s (x ⊔ y) = P.valn A s x + P.valn A s y := by
  simp only [valn, ← mul_add, ← add_div, ← Finset.sum_add_distrib, Pi.inf_apply, Pi.sup_apply,
    Icc.coe_inf,Icc.coe_sup,vol_modular]

variable {a b : ℝ}

def ray (h : a ∈ Icc 0 D) (x : P.Piece) : P.Window A D := fun v =>
  ⟨A.red v (a*P.Δ) x,A.red_nonneg ..,
    (A.red_mono _ _ x.2).trans
      (A.red_duration _ (mul_le_mul_of_nonneg_right h.2 P.Δ_pos.le) _)⟩

lemma valn_ray (h : a ∈ Icc 0 D) (x) :
    P.valn A s (P.ray A h x) = (∑ v ∈ s, wt v) * a * (P.w * size x) := by
  simp only [valn,ray,A.vol_red _ (mul_nonneg h.1 P.Δ_pos.le), ← Finset.sum_mul, size_Iic]
  field_simp [P.Δ_pos.ne']

lemma valn_top (h : 0 ≤ D) :
    P.valn A s (⊤ : P.Window A D) = (∑ v ∈ s, wt v) * D * P.rank :=
  P.valn_ray A s ⟨h,le_rfl⟩ ⊤

lemma ray_crop (ha : a ∈ Icc 0 D) (hb : b ∈ Icc 0 D) (hab : a ≤ b) (x) :
    P.ray A hb x ⊓ P.ray A ha ⊤ = P.ray A ha x := by
  funext v
  refine Subtype.ext ?_
  change A.red v _ x ⊓ A.red v _ P.C = A.red v _ x
  have e := A.red_crop v (mul_nonneg ha.1 P.Δ_pos.le)
    (mul_le_mul_of_nonneg_right hab P.Δ_pos.le)
  rw [← e, ← e x, ← inf_assoc, inf_eq_left.mpr (A.red_mono _ _ x.2)]

end Lens

namespace Microscope

/-- A bounded sector and its limiting weight. -/
structure Orbit (u : Ultrafilter ℕ) {V : ℕ → Type} (wt : ∀ n, V n → ℝ) where
  s : ∀ n, Finset (V n)
  ω : ℝ
  weight : Tendsto (fun n => ∑ v ∈ s n, wt n v) ↑u (𝓝 ω)

variable {u : Ultrafilter ℕ} {π : Plate u}
  {Y : ℕ → Type} [∀ n, CompleteLattice (Y n)] [∀ n, MetricSpace (Y n)]
  [∀ n, LengthLattice (Y n)]
  {V : ℕ → Type} {wt : ∀ n, V n → ℝ}
  {M : Microscope Y π} (F : M.Film)
  (B : ∀ n, Body (Y n) (wt n)) (S : Orbit u wt)

structure Zone (_ : M.Film) (B : ∀ n, Body (Y n) (wt n)) (S : Orbit u wt) (D : ℝ)
    extends Pool π.v (fun i => (M.row i).valn (B (π.n i)) (S.s (π.n i)) (D := D)) where
  dur : 0 ≤ D

variable {D : ℝ}

lemma Film.zone (hD : 0 ≤ D) : Nonempty (Zone F B S D) := by
  have h := ((S.weight.comp π.tendsto).mul_const D).mul F.mass
  refine Nonempty.map (fun P => ⟨P,hD⟩) (pool (π.tendsto.mono_right F.cofinal)
    (B := S.ω * D * size (⊤ : F.T) + 1) ?_ (fun i => (M.row i).valn_bot ..) (fun i => (M.row i).valn_mono _ _)
    (fun i => (M.row i).valn_eq _ _))
  simp_rw [Lens.valn_top _ _ _ hD]
  exact h.eventually (ge_mem_nhds (lt_add_one _))

namespace Zone
variable {F B S} (Z : Zone F B S D) {a : ℝ}

abbrev rayRep (_ : Zone F B S D) (h : a ∈ Icc 0 D) (x : ∀ i, M.Piece i) (i) :=
  (M.row i).ray (B (π.n i)) h (x i)

lemma size_ray (h : a ∈ Icc 0 D) (x) :
    size (Z.q (Z.rayRep h x)) = S.ω * a * size (F.q x) :=
  tendsto_nhds_unique (Z.size_limit _)
    ((((S.weight.comp π.tendsto).mul_const a).mul (F.size_limit x)).congr
      fun i => ((M.row i).valn_ray ..).symm)

lemma mono_ray (h : a ∈ Icc 0 D) {x y} (hxy : F.q x ≤ F.q y) :
    Z.q (Z.rayRep h x) ≤ Z.q (Z.rayRep h y) := by
  have k : Monotone (fun x => Z.q (Z.rayRep h x)) :=
    fun _ _ hk => OrderHomClass.mono Z.q (fun i v => (B _).red_mono _ _ (hk i))
  have eq : Z.q (Z.rayRep h (x ⊓ y)) = Z.q (Z.rayRep h x) := by
    apply eq_of_le_of_size_le (k inf_le_left)
    rw [size_ray,size_ray,InfHomClass.map_inf, inf_eq_left.mpr hxy]
  rw [← eq]
  exact k inf_le_right

def ray (a : ℝ) (x : F.T) :=
  if h : a ∈ Icc 0 D then Z.q (Z.rayRep h (F.surj x).choose) else ⊥

lemma ray_q (h : a ∈ Icc 0 D) (x) :
    Z.ray a (F.q x) = Z.q (Z.rayRep h x) := by
  rw [ray,_root_.dite_eq_left h]
  exact le_antisymm (Z.mono_ray h (F.surj _).choose_spec.le)
    (Z.mono_ray h (F.surj _).choose_spec.ge)

def mesh : Mesh F.T Z.T S.ω D where
  r := Z.ray
  mass := ge_of_tendsto' S.weight fun n => Finset.sum_nonneg fun v _ => ((B n).ar.wt_pos v).le
  dur := Z.dur
  mono h x y hxy := by
    obtain ⟨x,rfl⟩ := F.surj x
    obtain ⟨y,rfl⟩ := F.surj y
    rw [Z.ray_q h,Z.ray_q h]; exact Z.mono_ray h hxy
  size_r h x := by
    obtain ⟨x,rfl⟩ := F.surj x
    rw [Z.ray_q h,Z.size_ray]
  crop ha hab hb x := by
    obtain ⟨x,rfl⟩ := F.surj x
    rw [← TopHomClass.map_top F.q,Z.ray_q ⟨ha.trans hab,hb⟩,
      Z.ray_q ⟨ha,hab.trans hb⟩,Z.ray_q ⟨ha,hab.trans hb⟩,
      ← InfHomClass.map_inf]
    exact congrArg Z.q (funext fun i => (M.row i).ray_crop _ _ _ hab (x i))

lemma red (h : a ∈ Icc 0 D) (x) :
    Z.mesh.r a (F.q x) = Z.q (Z.rayRep h x) := Z.ray_q h x

variable [∀ n, CompleteSpace (Y n)]

def lampRep (_ : Zone F B S D) (h : a ∈ Icc 0 D)
    (z : ∀ i, Score (Y (π.n i))) (i) : (M.row i).Window (B (π.n i)) D := fun v =>
  have hn := mul_nonneg h.1 (M.row i).Δ_pos.le
  ⟨(B _).lamp v (a*(M.row i).Δ) (M.row i).C (z i),
    (B _).lamp_nonneg v hn _ _,
    ((B _).lamp_le v hn _ _).trans
      ((B _).red_duration _ (mul_le_mul_of_nonneg_right h.2 (M.row i).Δ_pos.le) _)⟩

lemma valn_lamp (h : a ∈ Icc 0 D) (z) (i) :
    (M.row i).valn (B (π.n i)) (S.s (π.n i)) (Z.lampRep h z i) =
      (∑ v ∈ S.s (π.n i), wt _ v) *
        ((M.row i).w * (clip 0 a ((M.row i).sample (z i))).trace) := by
  rw [Lens.valn,Finset.sum_div,mul_left_comm _ (M.row i).w,Finset.sum_mul]
  simp only [lampRep,mul_div_assoc,(M.row i).vol_lamp _ _ h.1]

open Score

structure Shine (F : M.Film) (z : ∀ i, Score (Y (π.n i))) (f : Score F.T) : Prop where
  tracks : Tracks F.q (fun i => (M.row i).sample (z i)) f
  l1 : f.L1
  nonneg : 0 ≤ f

variable {z d : ∀ i, Score (Y (π.n i))} {f g : Score F.T}

lemma gen (hz : Shine F z f) (h : a ∈ Icc 0 D) :
    Z.mesh.gen a f = Z.q (Z.lampRep h z) := by
  apply eq_of_le_of_size_le
  · refine iSup₂_le fun t ht => ?_
    have h' : t ∈ Icc 0 D := ⟨ht.1.le,ht.2.trans h.2⟩
    let x i := (clip 0 a ((M.row i).sample (z i))).level t
    have hx : f.strict t ≤ F.q x := by
      refine (hz.tracks.strict_le t).trans (OrderHomClass.mono F.q fun i =>
        (strict_le_level ..).trans ?_)
      unfold x
      rw [clip,level_inf,level_sup,level_const,level_const,_root_.ite_eq_right ht.1.not_ge,_root_.ite_eq_left ht.2]
      simp
    refine (Z.mesh.mono h' hx).trans ?_
    rw [Z.red h']
    exact OrderHomClass.mono Z.q fun i v =>
      (M.row i).red_level _ v h.1 (z i) h'.1
  · rw [Z.mesh.size_gen h hz.nonneg hz.l1]
    suffices Tendsto (fun i => (M.row i).w * (clip 0 a ((M.row i).sample (z i))).trace)
        ↑π.v (𝓝 (f ⊓ const a).trace) by
      exact (tendsto_nhds_unique (Z.size_limit _)
        (((S.weight.comp π.tendsto).mul this).congr fun i => (Z.valn_lamp ..).symm)).le
    have ht := (hz.tracks.sup (.const 0)).inf (.const a)
    rw [sup_eq_left.mpr (show const 0 ≤ f from hz.nonneg)] at ht
    exact F.trace_limit ht (fun _ => clip_bounds h.1 _)

lemma fee (hz : Shine F z f) (hd : Shine F d g) (h : a ∈ Icc 0 D) (x) :
    Tendsto (fun i => (M.row i).w *
      (M.row i).fee (B (π.n i)) (S.s (π.n i)) a (z i) (d i) (x i)) ↑π.v
      (𝓝 (size (Z.mesh.r a (F.q x) ⊓ (Z.mesh.gen a f ⊔ Z.mesh.gen a g)))) := by
  rw [Z.red h,Z.gen hz h,Z.gen hd h, ← SupHomClass.map_sup, ← InfHomClass.map_inf]
  refine (Z.size_limit _).congr fun i => ?_
  simp only [Lens.fee,(B _).oil_vol _ (mul_nonneg h.1 (M.row i).Δ_pos.le)]
  rfl

variable {D' : ℝ} (Z' : Zone F B S D')

lemma diff (hz : Shine F z f) (h : a ∈ Icc 0 D) (h' : a ∈ Icc 0 D') (k x) :
    Z.mesh.diff a k x f = Z'.mesh.diff a k x f := by
  have e y : size (Z.mesh.r a y ⊓ Z.mesh.gen a f) =
      size (Z'.mesh.r a y ⊓ Z'.mesh.gen a f) := by
    obtain ⟨y,rfl⟩ := F.surj y
    simpa using tendsto_nhds_unique (Z.fee hz hz h y) (Z'.fee hz hz h' y)
  rw [Mesh.diff,Mesh.diff,e,e]

end Zone
end Microscope
end BSD.H.Restrict

end
end OAI.NumberTheory.BirchSwinnertonDyer
