module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RR.Soft

/-! # A rig of vessels on a configuration -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RR
open Set Filter Topology Metric RS
open scoped Classical

variable {X : Type} [MetricSpace X] [Surface X]

open Laurent Note
open Real (exp)
variable {p : Gauge X} {x y : X} {f g : X → ℂ} {z w : ℂ}
variable {ι : Type} {H : Config X ι}


/-- Thickened exterior (fixed 1/2 so constants are not transported). -/
def coast (H : Config X ι) : Set X :=
  {x | ∀ i, x ∉ (H.hole i).map '' ball 0 (1/2)}

/-- A gauge whose divisor is supported deep in the holes is available. -/
lemma coast_gauge [GoodMetric X] [CompactSpace X] [ConnectedSpace X] [Nonempty ι]
    (H : Config X ι) : ∃ p : Gauge X, ∀ x ∈ coast H, p.d x = 0 := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  let u := H.hole i
  have ho : IsOpen (u.map '' ball 0 (1/2)) :=
    u.map.isOpen_image isOpen_ball ((ball_subset_closedBall.trans
      (closedBall_subset_closedBall (by norm_num : (1:ℝ)/2 ≤ 1))).trans u.domain)
  obtain ⟨p,hp⟩ := gauge_exists ho ⟨_,0,by norm_num,rfl⟩
  exact ⟨p,fun x hx => hp x (hx i)⟩

lemma Gauge.chart_frame (p : Gauge X) (c : Chart X) :
    ∃ f, ∀ x ∈ c.target, Sharp x (p.d x) f := by
  let s := (p.a.finite.inter_of_left c.target).toFinset
  have hs y : y ∈ s ↔ p.d y ≠ 0 ∧ y ∈ c.target := by simp [s]
  let g (y x : X) := c.symm x - c.symm y
  refine ⟨∏ y ∈ s, g y ^ p.d y, fun x hx => ?_⟩
  have e : (∑ y ∈ s, if x=y then p.d x else 0) = p.d x := by simp [hs,hx]; exact Eq.symm
  conv => arg 2; rw [← e]
  refine sharp_prod (fun y hy => ?_)
  have hg := (ét_sub_right (c.symm y) _).comp (c.symm.étAt hx)
  by_cases h : x=y
  · subst y
    rw [_root_.ite_eq_left rfl]
    simpa using! (hg.sharp (by simp)).zpow (p.d x)
  rw [_root_.ite_eq_right h]
  have hn : g y x ≠ 0 := sub_ne_zero.mpr (mt (c.symm.injOn hx ((hs y).mp hy).2) h)
  simpa using! (hg.holAt.sharp hn).zpow (p.d y)

structure Rig (p : Gauge X) (H : Config X ι) where
  R : ℝ
  gt : 1 < R
  room : H.Room R
  free : ∀ x ∈ coast H, p.d x = 0
  r : ι → X → ℂ
  sharp : ∀ i z, ‖z‖ ≤ R → Sharp ((H.hole i).map z) (p.d ((H.hole i).map z)) (r i)

namespace Rig
variable (a : Rig p H)

def v (i : ι) : Vessel p a.R :=
  ⟨(H.hole i).map,a.r i,
    fun hz => a.room.domain i (mem_closedBall_zero_iff.mpr hz),
    fun hz => a.sharp i _ hz⟩

lemma sep : Pairwise fun i j => Disjoint (a.v i).disk (a.v j).disk :=
  a.room.disjoint

lemma pos : 0 < a.R := zero_lt_one.trans a.gt

lemma half : 1/2 < a.R := lt_trans (by norm_num) a.gt

lemma zero : ‖(0:ℂ)‖ ≤ a.R := by simpa using a.pos.le

lemma center_injective : Function.Injective (fun i => (a.v i).c 0) := by
  intro i j e; dsimp only at e; by_contra h
  exact Set.disjoint_left.mp (a.sep h) ((a.v i).mem a.zero) (e.symm ▸ (a.v j).mem a.zero)

lemma unit_disk (i : ι) : (H.hole i).disk ⊆ (a.v i).disk :=
  image_mono (closedBall_subset_closedBall a.gt.le)

lemma unit_frame (i : ι) (x : X) (hx : x ∈ (H.hole i).disk) :
    Sharp x (p.d x) (a.r i) := by
  obtain ⟨_,hz,rfl⟩ := (a.v i).disk_iff.mp (a.unit_disk i hx)
  exact (a.v i).frame hz

lemma sea : x ∈ coast H ↔ ∀ i, x ∉ (a.v i).core (1/2) := Iff.rfl

lemma annulus (i : ι) (hz : ‖z‖ ∈ Icc (1/2) a.R) : (a.v i).c z ∈ coast H := by
  refine a.sea.mpr (fun j h => ?_)
  by_cases e : i = j
  · subst j
    obtain ⟨w,hw,h⟩ := h
    have hw := mem_ball_zero_iff.mp hw
    obtain rfl := (a.v i).inj (hw.trans a.half).le hz.2 h
    exact hw.not_ge hz.1
  exact Set.disjoint_left.mp (a.sep e) ((a.v i).mem hz.2) ((a.v j).core_subset a.half.le h)

lemma far (hx : x ∈ coast H) (i : ι) : x ≠ (a.v i).c 0 :=
  fun e => a.sea.mp hx i (e.symm ▸ (a.v i).mem_core (by norm_num))

include a in
lemma closed : IsClosed (coast H) := by
  rw [show coast H = ⋂ i, ((a.v i).core (1/2))ᶜ from by ext; simp [a.sea]]
  exact isClosed_iInter fun i => ((a.v i).open_core a.half.le).isClosed_compl

include a in
lemma exterior [Finite ι] : H.outside ⊆ interior (coast H) := by
  intro x hx
  rw [mem_interior_iff_mem_nhds]
  suffices ∀ᶠ y in 𝓝 x, ∀ i, y ∉ (a.v i).core (1/2) by exact this
  refine eventually_all.mpr fun i => ?_
  let q := (a.v i).shrink a.half.le
  have hn : x ∉ q.disk := fun h => H.mem_outside.mp hx i
    (image_mono (f:=q.c) (closedBall_subset_ball (by norm_num)) h)
  filter_upwards [q.compact.isClosed.isOpen_compl.mem_nhds hn]
    with y hy using fun h => hy (q.core_subset le_rfl h)

/-- Graph invariant under restriction of disk radii. -/
def col (j : ι) (m : ℕ) := (a.v j).mode 0 (minus m)

def graph : Graph ι := fun i n j m => (a.v i).tap 0 n (a.col j m)

section
variable [Finite ι]

lemma of_unit (hp : ∀ x ∈ coast H, p.d x = 0)
    (r : ι → X → ℂ) (hr : ∀ i, ∀ x ∈ (H.hole i).disk, Sharp x (p.d x) (r i)) :
    ∃ a : Rig p H, a.r = r := by
  have h : ∀ᶠ R in 𝓝 (1:ℝ), ∀ i z, ‖z‖ ≤ R →
      Sharp ((H.hole i).map z) (p.d ((H.hole i).map z)) (r i) := by
    refine eventually_all.mpr fun i => ?_
    have ho : IsOpen {x | Sharp x (p.d x) (r i)} :=
      isOpen_iff_mem_nhds.mpr fun _ hx => p.a.frame hx
    exact ((H.hole i).eventually_grow ho fun x hx => hr i x hx).mono
      fun R h z hz => h.2 ⟨z,mem_closedBall_zero_iff.mpr hz,rfl⟩
  obtain ⟨R,hR,hroom,hh⟩ := (eventually_mem_nhdsWithin.and
    ((H.eventually_room.and h).filter_mono (nhdsWithin_le_nhds (s:=Ioi (1:ℝ))))).exists
  exact ⟨⟨R,hR,hroom,hp,r,hh⟩,rfl⟩

lemma make (hp : ∀ x ∈ coast H, p.d x = 0) : Nonempty (Rig p H) := by
  choose r hr using fun i => p.chart_frame (H.hole i).map
  obtain ⟨a,_⟩ := of_unit hp r (fun i x hx => hr i x ((H.hole i).disk_target hx))
  exact ⟨a⟩

lemma enlarge {κ : Type} (e : κ ↪ ι) (b : Rig p (H.reindex e)) :
    ∃ a : Rig p H, ∀ i n j m, a.graph (e i) n (e j) m = b.graph i n j m := by
  have hp : ∀ x ∈ coast H, p.d x = 0 :=
    fun x hx => b.free x (fun i => hx (e i))
  obtain ⟨a⟩ := make hp
  let r := Function.extend e b.r a.r
  have he i : r (e i) = b.r i := e.injective.extend_apply _ _ _
  have hr i x (hx : x ∈ (H.hole i).disk) : Sharp x (p.d x) (r i) := by
    by_cases h : ∃ j, e j = i
    · obtain ⟨j,rfl⟩ := h
      rw [he]
      exact b.unit_frame j x hx
    · simpa [r,Function.extend,h] using a.unit_frame i x hx
  obtain ⟨a,ha⟩ := of_unit hp r hr
  refine ⟨a,fun i n j m => ?_⟩
  have col : a.col (e j) m = b.col j m := by
    change p.stamp _ (a.r (e j) * _) = _
    rw [ha,he]; rfl
  unfold graph
  rw [col,Vessel.tap_coeff,Vessel.look_zero]
  change coeff _ ((_ / a.r (e i)) ∘ _) = _
  rw [ha,he, Vessel.tap_coeff,Vessel.look_zero]
  rfl

end
end Rig

lemma rig_exists [GoodMetric X] [CompactSpace X] [ConnectedSpace X]
    [Finite ι] [Nonempty ι] (H : Config X ι) : ∃ p, Nonempty (Rig p H) := by
  obtain ⟨p,hp⟩ := coast_gauge H
  exact ⟨p,Rig.make hp⟩

namespace Rig

variable (a : Rig p H)

lemma col_away {j : ι} (hx : x ≠ (a.v j).c 0) (m : ℕ) :
    Depth x (p.d x) (a.col j m) := (a.v j).mode_away a.zero hx _

lemma col_fill (j : ι) (m : ℕ) : fill (a.col j m) = a.col j m := (a.v j).mode_filled a.zero _

lemma col_depth (hx : x ∈ coast H) (j : ι) (m : ℕ) : Depth x 0 (a.col j m) :=
  a.free x hx ▸ a.col_away (a.far hx j) m

lemma col_hol (j : ι) (m : ℕ) : HolOn (a.col j m) (coast H) := by
  intro x hx
  simpa only [a.col_fill] using (a.col_depth hx j m).fill_hol

def principal (i j : ι) (m : ℕ) : ℂ → ℂ :=
  if i = j then tone 0 (minus m) else 0

def err (i j : ι) (m : ℕ) :=
  (a.v i).read (a.col j m) - principal i j m

lemma coeff_err (i j : ι) (m n : ℕ) :
    coeff n (a.err i j m) = a.graph i n j m := by
  have h : coeff n (principal i j m) = 0 := by
    have hn : minus m ≠ n := (minus_neg m).trans_le (Int.natCast_nonneg n) |>.ne
    by_cases e : i=j <;> simp [principal,e,coeff_power,hn]
  rw [err,map_sub,h,sub_zero,graph,Vessel.tap_coeff,Vessel.look_zero]

def read (i : ι) (z : ℂ) := (fill (a.v i).r ((a.v i).c z))⁻¹

lemma seam_sharp (i : ι) (hz : ‖z‖ ∈ Icc (1/2) a.R) :
    Sharp ((a.v i).c z) 0 (a.v i).r :=
  a.free _ (a.annulus i hz) ▸ (a.v i).frame hz.2

lemma seam_bound [Finite ι] :
    ∀ᶠ C in atTop, ∀ i z, ‖z‖ ∈ Icc (1/2) a.R →
      UnitBound C (fill (a.v i).r ((a.v i).c z)) := by
  refine eventually_all.mpr fun i => ?_
  have hc : IsCompact {z : ℂ | ‖z‖ ∈ Icc (1/2) a.R} :=
    (isCompact_closedBall 0 a.R).of_isClosed_subset
      (isClosed_Icc.preimage continuous_norm) (fun _ hz => mem_closedBall_zero_iff.mpr hz.2)
  exact UnitBound.compact hc (fun _ hz =>
    ((a.seam_sharp i hz).depth.fill_hol.comp ((a.v i).ét hz.2).holAt).continuousAt.continuousWithinAt)
    (fun _ hz => fill_ne (a.seam_sharp i hz))

lemma remainder (hz : ‖z‖ ∈ Icc (1/2) a.R) (i j : ι) (m M : ℕ) :
    a.read i z * a.col j m ((a.v i).c z) - lar a.graph i M z j m =
      fill (a.err i j m - taylor M (a.err i j m)) z := by
  have he : HolAt (principal i j m) z := by
    unfold principal
    split
    · exact holAt_complex.mpr (tone_hol (norm_pos_iff.mp ((by norm_num : (0:ℝ) < 1/2).trans_le hz.1)) _)
    · exact holAt_const
  have hx := a.annulus i hz
  have hl : lar a.graph i M z j m = principal i j m z + taylor M (a.err i j m) z := by
    by_cases h : i=j <;> simp [lar,taylor_eq,a.coeff_err,principal,h]
  rw [hl,map_sub,Pi.sub_apply,(taylor_hol ..).fill_eq,← sub_sub]
  congr 1
  rw [err,map_sub,Pi.sub_apply,he.fill_eq,
    (a.v i).raw_eval hz.2 (a.free _ hx)
      (((a.v i).regular hz.2).mpr (a.col_away (a.far hx j) _)),
    a.col_fill]
  rfl

variable [Finite ι] [CompactSpace X]

lemma soft_err : ∃ B, ∀ i j m, Soft a.R (a.err i j m) B := by
  obtain ⟨B,h⟩ := (jump_all a.v a.sep a.gt).exists
  exact ⟨B*1, fun i j m => h j i _ _ _ ((a.v j).mode_fits a.zero _) (collar_one (by simp) _ _)⟩

lemma col_crude : ∃ C, ∀ x ∈ coast H, ∀ j m, ‖a.col j m x‖ ≤ C * exp (C*m) := by
  obtain ⟨A,hA⟩ := (p.bound a.closed.isCompact (fun x hx => one_frame (a.free x hx))).exists
  obtain ⟨B,hB⟩ := (eventually_all.mpr fun j => (a.v j).jump a.half).exists
  let t : ℝ := (1/2)⁻¹
  obtain ⟨C,hC⟩ := (crude (A*B*t) t (by unfold t; positivity)).exists
  refine ⟨C,fun x hx j m => ?_⟩
  have hf : (a.v j).Fits (a.col j m) _ := (a.v j).mode_fits a.zero (minus m)
  have h := (hB j _ _ (t^(m+1)) hf (tone_collar (by norm_num) (by simp) _ _)).1 x (a.sea.mp hx j)
  rw [p.raw (a.free x hx) (a.col_depth hx j m),a.col_fill] at h
  refine ((hA x hx).of_mul h).trans ?_
  rw [← mul_assoc,pow_succ',← mul_assoc]
  exact hC m

/-- Exterior evaluator for the graph. -/
def pane : Pane H a.graph where
  val x j m := a.col j m x
  read := a.read
  domain := coast H
  neighborhood := a.exterior
  hol := a.col_hol
  bounded := by
    obtain ⟨B,hB⟩ := a.soft_err
    exact ⟨B, fun i n j m => by rw [← a.coeff_err]; exact (hB i j m).cauchy_one a.gt.le n⟩
  crude := a.col_crude
  collar := by
    obtain ⟨α,hα,h⟩ := small_rate (lt_min a.gt (by norm_num : (1:ℝ)<2)) 2
    have hs := Real.exp_pos α
    have ht : exp α ≤ exp (2*α) := Real.exp_le_exp.mpr (by linarith)
    have hu := (lt_min_iff.mp h).1
    have hl : 1/2 ≤ exp (-α) := by
      rw [Real.exp_neg,one_div]
      exact (inv_le_inv₀ (by norm_num) hs).mpr (ht.trans (lt_min_iff.mp h).2.le)
    obtain ⟨B,hB⟩ := a.soft_err
    obtain ⟨C,hC,hK⟩ := (a.seam_bound.and (eventually_ge_atTop (tailK (exp (2*α)) a.R * B))).exists
    refine ⟨α,hα,C, fun i z hz => ?_⟩
    have hz' : ‖z‖ ∈ Icc (1/2) a.R := ⟨hl.trans hz.1,hz.2.trans (ht.trans hu.le)⟩
    refine ⟨(hC i z hz').inv.hi,(hC i z hz').inv.lo,fun M j m => ?_⟩
    change ‖_ * a.col j m ((a.v i).c z) - _‖ ≤ _
    rw [a.remainder hz']
    refine (((hB i j m).tail hs ht hu M) z hz.2).2.trans ?_
    rw [pow_exp_div,show α-2*α = -α by ring]
    gcongr

omit [Finite ι] in
lemma portable : Portable H a.graph := by
  refine ⟨fun H g => ∃ b : Rig p H, b.graph = g, ⟨?_,?_⟩, a, rfl⟩
  · rintro _ _ _ _ _ ⟨b,rfl⟩; exact ⟨b.pane⟩
  · rintro _ _ _ _ _ _ H e _ ⟨b,rfl⟩
    obtain ⟨c,h⟩ := enlarge e b
    exact ⟨_,⟨c,rfl⟩,h⟩

end Rig
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RR
