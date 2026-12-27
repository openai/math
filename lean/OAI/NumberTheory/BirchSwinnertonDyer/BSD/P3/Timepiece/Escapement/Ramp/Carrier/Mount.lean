module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ramp.Carrier.Near
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Total
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Geometry.Complete
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Lift

/-!
# Writing simultaneously for a pair of subslots

We need representatives in any band. We also need to invert a finite split
into branches; the same computation handles both. For two inks I,J over a
common K take a representative at K of data v modulo I and zero modulo J.
Either K=I and J is the unit ideal (i.e., just take a band representative),
or there is a gluing certificate giving the required inequalities. The
resulting matrix loses at most δ.

We include a finite graphical recipe for its coefficients.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ramp

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat BSDSpec.Timepiece.Comb
open scoped Classical

open FM Filter BSD.P3.Radial
attribute [-simp] CategoryTheory.End.one_def CategoryTheory.End.mul_def

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C] {W : C}
  {G : Grid (End W)} {P : G.Pair} {V : WSys C} (c : Carrier P V)

namespace Carrier

/-- Sufficient conditions for interpolation. -/
structure Joint (I J K : V.Ink) (r δ : ℝ) : Prop extends V.Knot I J K r δ where
  regI : ∃ r', c.Regular I r'
  regJ : ∃ r', c.Regular J r'
  reg : c.Regular K r

variable {R : Quad} {I J K : V.Ink} {r s t δ : ℝ} {i : Bool} {a b : ℝ}
  {u v w : Series Bool W}

private lemma deep_top {d} (h : V.Exact d) : V.Deep d ⊤ 0 where
  nonneg := le_rfl
  push_le _ := le_top
  pre p := by
    have := h.pre p
    rw [Pi.top_apply, Subobject.push_top]
    exact Subobject.image_eq_top_iff.mpr inferInstance
  tall _ := by rw [mul_zero]; exact cost_top
  cost_radial {R Z} _ _ wz t := by
    rw [Pi.top_apply, top_sup_eq, cost_top]
    apply le_antisymm (cost_nonneg _)
    refine (cost_anti bot_le).trans ?_
    rw [cost_bot, h.length, wz, mul_zero]

lemma joint_self (hi : c.Regular I r) : c.Joint I ⊤ I r 0 where
  regI := ⟨_, hi⟩
  regJ := ⟨_, deep_top c.exact, deep_top c.exact.swap⟩
  reg := hi
  left := le_rfl
  right := le_top
  nonneg := le_rfl
  beta _ := by rw [add_zero, Pi.top_apply, top_inf_eq]; exact le_sup_right
  gamma _ := by simp

lemma kernel_top : c.kernel ⊤ = ⊤ := by
  apply top_unique
  intro u _
  refine c.kernel_def.mpr fun t ↦ c.near_def.mpr (Eventually.of_forall fun R ↦ ?_)
  simp

/-- Interpolate v at I and zero at J, returning a representative on axis i.
Only used with a joint certificate over a slot of width r. -/
def mount (I J : V.Ink) (r : ℝ) (i : Bool) (a : ℝ) : LM Bool (End W) :=
  Classical.epsilon fun M ↦ ∀ v, InStrip P i a (a + r) (M.act v) ∧
    v - M.act v ∈ c.kernel I ∧ M.act v ∈ c.kernel J

namespace Joint
variable {c} (h : c.Joint I J K r δ)
include h

lemma fuse (hi : u ∈ c.near I (t + δ)) (hj : u ∈ c.near J (t + δ)) : u ∈ c.near K t := by
  rw [near_def] at hi hj ⊢
  filter_upwards [hi, hj, Quad.eventually_focus r δ t] with R hi hj hg using
    FM.mem_of_le (h.gamma hg) (mem_inf.mpr ⟨hi, hj⟩)

private lemma approx (i a t u) :
    ∃ v, InStrip P i a (a + r) v ∧ u - v ∈ c.near I t ∧ v ∈ c.near J t := by
  obtain ⟨s, hd⟩ := P.geo.exists_depth u
  obtain ⟨R, ht, hu, hf⟩ := ((Quad.eventually_tria t).and
    ((eventually_ortho P u).and (Quad.eventually_focus r δ (s - δ)))).exists
  have he := (h.beta hf).trans (sup_le_sup inf_le_left inf_le_left)
  rw [sub_add_cancel] at he
  obtain ⟨x, hx, y, hy, e⟩ := mem_sup.mp (FM.mem_of_le he (c.crop_mem_F R hd))
  obtain ⟨_, hi⟩ := h.regI
  obtain ⟨_, hj⟩ := h.regJ
  have hx' : u - c.roll R y ∈ c.near I t :=
    (c.near_iff hi ht (hu.sub (c.roll_ortho ..))).mpr (FM.mem_of_le le_sup_left (by
      rwa [map_sub, crop_roll, ← e, add_sub_cancel_right]))
  have hy' : c.roll R y ∈ c.near J t :=
    (c.near_iff hj ht (c.roll_ortho ..)).mpr (FM.mem_of_le le_sup_left (by rwa [crop_roll]))
  obtain ⟨v, hs, hv⟩ := c.near_rep h.reg i a t (c.roll R y)
  exact ⟨v, hs, by simpa using (c.near I t).add_mem hx' (c.near_le h.left t hv),
    by simpa using (c.near J t).sub_mem hy' (c.near_le h.right t hv)⟩

private lemma interpolate (i a u) :
    ∃ v, InStrip P i a (a + r) v ∧ u - v ∈ c.kernel I ∧ v ∈ c.kernel J := by
  choose f hs hi hj using fun t ↦ h.approx i a (t + δ) u
  have coh (s t) (le : s ≤ t) : P.geo.Depth (f t - f s) s := by
    apply c.depth_of_near h.reg ((hs t).sub (hs s))
    have le' : s + δ ≤ t + δ := by gcongr
    apply h.fuse
    · simpa using (c.near I _).sub_mem (hi s) (c.near_anti I le' (hi t))
    · exact (c.near J _).sub_mem (c.near_anti J le' (hj t)) (hj s)
  obtain ⟨v, hv, hd⟩ := P.geo.complete_pair i a (a + r) f (fun t ↦ strip_exp.mp (hs t)) coh
  refine ⟨v, strip_exp.mpr hv, c.kernel_def.mpr fun t ↦ ?_, c.kernel_def.mpr fun t ↦ ?_⟩
  · simpa using (c.near I t).sub_mem
      (c.near_anti I (le_add_of_nonneg_right h.nonneg) (hi t))
      (c.near_of_depth I (hd t))
  · simpa using (c.near J t).add_mem (c.near_of_depth J (hd t))
      (c.near_anti J (le_add_of_nonneg_right h.nonneg) (hj t))

lemma kernel_fuse (hi : u ∈ c.kernel I) (hj : u ∈ c.kernel J) : u ∈ c.kernel K :=
  c.kernel_def.mpr fun _ ↦ h.fuse (c.kernel_def.mp hi _) (c.kernel_def.mp hj _)

private lemma unique (hv : InStrip P i a (a + r) v) (vi : u - v ∈ c.kernel I)
    (vj : v ∈ c.kernel J) (hw : InStrip P i a (a + r) w) (wi : u - w ∈ c.kernel I)
    (wj : w ∈ c.kernel J) : v = w := by
  rw [← sub_eq_zero]
  refine c.zero_of_kernel h.reg (hv.sub hw) (h.kernel_fuse ?_ ((c.kernel J).sub_mem vj wj))
  simpa using (c.kernel I).sub_mem wi vi

private lemma est (hv : InStrip P i a (a + r) v) (vi : u - v ∈ c.kernel I)
    (vj : v ∈ c.kernel J) (hd : P.geo.Depth u t) : P.geo.Depth v (t - δ) := by
  refine c.depth_of_near h.reg hv (h.fuse ?_ (c.kernel_def.mp vj _))
  rw [sub_add_cancel]
  simpa using (c.near I t).sub_mem (c.near_of_depth I hd) (c.kernel_def.mp vi t)

theorem mount (i a) : ∀ v, InStrip P i a (a + r) ((c.mount I J r i a).act v) ∧
    v - (c.mount I J r i a).act v ∈ c.kernel I ∧ (c.mount I J r i a).act v ∈ c.kernel J := by
  choose f hs hi hj using h.interpolate i a
  let g : Series Bool W →ₗ[FM.R C] Series Bool W :=
    { toFun := f
      map_add' := fun v w ↦ h.unique (hs _) (hi _) (hj _) ((hs v).add (hs w))
        (by rw [add_sub_add_comm]; exact (c.kernel I).add_mem (hi v) (hi w))
        ((c.kernel J).add_mem (hj v) (hj w))
      map_smul' := fun x v ↦ h.unique (hs _) (hi _) (hj _) ((hs v).smul x)
        (by simpa [smul_sub] using (c.kernel I).smul_mem x (hi v))
        ((c.kernel J).smul_mem x (hj v)) }
  obtain ⟨M, hm, -⟩ := P.geo.exists_lm_strip (g := g) i a (a + r) (-δ)
    (fun t v ht ↦ by rw [← sub_eq_add_neg]; exact h.est (hs _) (hi _) (hj _) ht)
    (fun v ↦ (strip_exp.mp (hs v)).mono (fun _ h ↦ mem_slab.mp h))
  refine Classical.epsilon_spec (p := fun m : LM Bool (End W) ↦ ∀ v,
    InStrip P i a (a + r) (m.act v) ∧ v - m.act v ∈ c.kernel I ∧ m.act v ∈ c.kernel J) ?_
  refine ⟨M, fun v ↦ ?_⟩
  rw [hm]
  exact ⟨hs _, hi _, hj _⟩

lemma depth (i a) (hd : P.geo.Depth u t) :
    P.geo.Depth ((c.mount I J r i a).act u) (t - δ) :=
  let ⟨hs, hi, hj⟩ := h.mount i a u
  h.est hs hi hj hd

lemma loss (i a) : Loss P (c.mount I J r i a) δ := by
  rw [loss_iff, P.geo.raises_total_iff]
  intro t v hd
  simpa only [sub_eq_add_neg] using h.depth i a hd

lemma eq (hs : InStrip P i a (a + r) v) (hi : u - v ∈ c.kernel I) (hj : v ∈ c.kernel J) :
    (c.mount I J r i a).act u = v :=
  let ⟨hs', hi', hj'⟩ := h.mount i a u
  h.unique hs' hi' hj' hs hi hj

lemma zero (i a) (hi : u ∈ c.kernel I) : (c.mount I J r i a).act u = 0 :=
  h.eq (by simp [inStrip_iff]) (by simpa using hi) (c.kernel J).zero_mem

end Joint

/-! ### Matrix coefficient recipe -/

lemma read_crop_of_cell {m} (hin : cell P.geo.c m ≤ R.box) (u : Series Bool W) :
    ap (c.read R m) (c.crop R u) = u m := by
  have he : P.geo.proj m R.box = 1 := by
    rw [← P.geo.proj_local, inf_eq_right.mpr hin, P.geo.proj_cell, _root_.ite_eq_left rfl]
  rw [read_crop, P.geo.act_cut, he]
  exact ap_id _

variable {m n : Cell Bool}

lemma depth_cell_zero
    (hd : P.geo.Depth u (∑ j, ((n j : ℝ) + 1) * P.geo.c j)) : u n = 0 := by
  by_contra h
  obtain ⟨x, hx, ht⟩ := P.geo.point h hd
  rw [total_apply] at ht
  exact (Finset.sum_lt_sum_of_nonempty (by simp)
    (fun j _ ↦ (mem_cell.mp hx j).2)).not_ge ht

/-- Positive-primitive graph certificate for `z`. One inputs from a cell,
splits as I + J, forces the J contribution into the band, and projects
that contribution to a cell. There is a (morphism) solution realizing
`z`, and output ambiguity vanishes on the homogeneous constraints, hence
the solution relation is exactly the graph. See also `trace_graph`. -/
def Trace (I J : V.Ink) (R : Quad) (m n : Cell Bool) (i : Bool) (a b : ℝ) (z : End W) : Prop :=
  (∃ f : W ⟶ V.obj R, imageSubobject (c.send R m - f) ≤ I R ∧
    imageSubobject f ≤ J R ∧ imageSubobject f ≤ c.band R i a b ∧
    f ≫ c.read R n = z.coeHom) ∧
  I R ⊓ J R ⊓ c.band R i a b ≤ kernelSubobject (c.read R n)

lemma trace_graph {z} (h : c.Trace I J R m n i a b z) (x y : El W) :
    ap z.coeHom x = y ↔ ∃ w, ap (c.send R m) x - w ∈ I R ∧
      w ∈ J R ∧ w ∈ c.band R i a b ∧ ap (c.read R n) w = y := by
  obtain ⟨⟨f, hi, hj, hb, hz⟩, he⟩ := h
  have hf : ap f x ∈ imageSubobject f := (mem_imageSubobject ..).mpr ⟨x, rfl⟩
  have hf' : ap (c.send R m) x - ap f x ∈ I R :=
    FM.mem_of_le hi ((mem_imageSubobject ..).mpr ⟨x, by simp⟩)
  rw [← hz, ap_comp]
  constructor
  · exact fun p ↦ ⟨_, hf', FM.mem_of_le hj hf, FM.mem_of_le hb hf, p⟩
  · rintro ⟨w, wi, wj, wb, rfl⟩
    rw [← sub_eq_zero, ← map_sub, ← mem_kernelSubobject]
    apply FM.mem_of_le he
    rw [mem_inf, mem_inf]
    exact ⟨⟨by simpa using (I R).sub_mem wi hf', (J R).sub_mem (FM.mem_of_le hj hf) wj⟩,
      Subobject.sub_mem _ (FM.mem_of_le hb hf) wb⟩

theorem Joint.trace {c : Carrier P V} (h : c.Joint I J K r δ)
    (l : R.Lens P.geo.c m n i a r δ) :
    c.Trace I J R m n i a (a + r) ((c.mount I J r i a).entry n m) := by
  obtain ⟨_, hi⟩ := h.regI
  obtain ⟨_, hj⟩ := h.regJ
  constructor
  · let g := (c.mount I J r i a).act ∘ₗ Series.single m
    let f := ofEl (c.crop R ∘ₗ g)
    have fe (x) : ap f x = c.crop R (g x) := by simp [f]
    have ok (x) : ap (c.send R m) x - ap f x ∈ I R ∧ ap f x ∈ J R ∧
        ap f x ∈ c.band R i a (a + r) := by
      have su := P.geo.supp_single m x
      have ou : Ortho P R.lo (Series.single m x) :=
        su.mono fun _ hz j ↦ (l.inputLo j).trans (mem_cell.mp hz j).1
      have du : P.geo.Depth (Series.single m x) (∑ j, m j * P.geo.c j) := by
        unfold Geometry.Depth
        filter_upwards [su] with z hz
        rw [total_apply]
        exact Finset.sum_le_sum fun j _ ↦ (mem_cell.mp hz j).1
      obtain ⟨hs, si, sj⟩ := h.mount i a (Series.single m x)
      have ov := hs.other (h.depth i a du) _ l.bandLo l.floor
      rw [fe, ← crop_single, ← map_sub]
      exact ⟨(c.kernel_iff hi).mp si R (ou.sub ov), (c.kernel_iff hj).mp sj R ov,
        c.crop_mem_band R hs⟩
    refine ⟨f, ?_, ?_, ?_, ?_⟩
    · rw [FM.le_iff]
      simp only [mem_imageSubobject]
      rintro _ ⟨x, rfl⟩
      simpa using (ok x).1
    · rw [FM.le_iff]
      simp only [mem_imageSubobject]
      rintro _ ⟨x, rfl⟩
      exact (ok x).2.1
    · rw [FM.le_iff]
      simp only [mem_imageSubobject]
      rintro _ ⟨x, rfl⟩
      exact (ok x).2.2
    · have hin : cell P.geo.c n ≤ R.box := fun _ hz ↦ mem_rect.mpr fun j ↦
        ⟨(l.outputLo j).trans (mem_cell.mp hz j).1, (mem_cell.mp hz j).2.trans_le (l.outputHi j)⟩
      apply ap_ext
      intro x
      rw [ap_comp, fe, c.read_crop_of_cell hin]
      exact LM.act_single ..
  · rw [FM.le_iff]
    intro x hx
    rw [mem_inf, mem_inf, c.mem_band] at hx
    obtain ⟨⟨si, sj⟩, hs⟩ := hx
    rw [mem_kernelSubobject, ← roll_apply]
    refine depth_cell_zero (P := P) (c.depth_of_near h.reg hs (h.fuse ?_ ?_))
    · rw [c.near_iff hi l.tria (c.roll_ortho ..), crop_roll]
      exact FM.mem_of_le le_sup_left si
    · rw [c.near_iff hj l.tria (c.roll_ortho ..), crop_roll]
      exact FM.mem_of_le le_sup_left sj

end Carrier

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ramp
