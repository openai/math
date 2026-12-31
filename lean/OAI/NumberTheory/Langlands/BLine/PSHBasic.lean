module

public import OAI.NumberTheory.Langlands.BLine.SHMax
public import OAI.NumberTheory.Langlands.BLine.Trap

/-! # Locality of weak subharmonicity -/

@[expose] public section

noncomputable section

open Topology Filter Set

namespace OAI.NumberTheory.Langlands.BLine

variable {K : Type*} [NontriviallyNormedField K]

variable [IsUltrametricDist K]
variable {x : BLine K} {f g : K → ℝ} {u : BLine K → ℝ} {z : K}
variable {S U : Set (BLine K)} {b : Box K} {c : ℝ}

def BoundedAt (x : BLine K) (f : K → ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ z in x.cn, |f z| ≤ C

namespace BoundedAt

theorem congr (hf : BoundedAt x f) (h : f =ᶠ[x.cn] g) : BoundedAt x g :=
  hf.imp fun _ hf => (hf.and h).mono fun _ ⟨hz, he⟩ => he ▸ hz

theorem eventually (hf : BoundedAt x f) : ∀ᶠ y in 𝓝 x, BoundedAt y f := by
  obtain ⟨C, hf⟩ := hf
  exact (eventually_cn hf).mono fun _ hy => ⟨C, hy⟩

theorem of_bounds {a b : ℝ} (hl : ∀ᶠ z in x.cn, a ≤ f z)
    (hu : ∀ᶠ z in x.cn, f z ≤ b) : BoundedAt x f :=
  ⟨max (-a) b, (hl.and hu).mono fun _ ⟨hl, hu⟩ => abs_le'.mpr
    ⟨hu.trans (le_max_right ..), (neg_le_neg hl).trans (le_max_left ..)⟩⟩

theorem of_tendsto (h : Tendsto f x.cn (𝓝 c)) : BoundedAt x f := by
  obtain ⟨d, hd⟩ := exists_gt |c|
  exact ⟨d, h.abs (ge_mem_nhds hd)⟩

theorem bounded_above (hf : BoundedAt x f) : IsBoundedUnder (· ≤ ·) x.cn f :=
  hf.imp fun _ hf => eventually_map.mpr (hf.mono fun _ hz => (abs_le.mp hz).2)

theorem bounded_below (hf : BoundedAt x f) : IsBoundedUnder (· ≥ ·) x.cn f := by
  obtain ⟨C, hf⟩ := hf
  exact ⟨-C, eventually_map.mpr (hf.mono fun _ hz => (abs_le.mp hz).1)⟩

theorem eventually_lt (hf : BoundedAt x f) (h : extend f x < c) :
    ∀ᶠ z in x.cn, f z < c :=
  eventually_lt_of_limsup_lt h hf.bounded_above

variable [IsAlgClosed K]

theorem frequently_lt (hf : BoundedAt x f) (h : c < extend f x) :
    ∃ᶠ z in x.cn, c < f z :=
  frequently_lt_of_lt_limsup hf.bounded_below.isCoboundedUnder_le h

theorem extend_le (hf : BoundedAt x f) (h : ∀ᶠ z in x.cn, f z ≤ c) :
    extend f x ≤ c :=
  limsup_le_of_le hf.bounded_below.isCoboundedUnder_le h

theorem extend_mono (hf : BoundedAt x f) (hg : BoundedAt x g) (h : f ≤ᶠ[x.cn] g) :
    extend f x ≤ extend g x :=
  le_of_forall_gt_imp_ge_of_dense fun _ hc => hf.extend_le
    ((h.and (hg.eventually_lt hc)).mono fun _ hz => hz.1.trans hz.2.le)

omit [IsAlgClosed K] in
theorem le_extend (hf : BoundedAt x f) (h : ∃ᶠ z in x.cn, c ≤ f z) :
    c ≤ extend f x :=
  le_limsup_of_frequently_le h hf.bounded_above

theorem upper (hf : BoundedAt x f) : UpperSemicontinuousAt (extend f) x := by
  intro c hc
  obtain ⟨d, hd, hd'⟩ := exists_between hc
  filter_upwards [hf.eventually, eventually_cn (hf.eventually_lt hd)] with y hy hy'
    using (hy.extend_le (hy'.mono fun _ hz => hz.le)).trans_lt hd'

theorem extend_pt (hf : BoundedAt (pt z) f) (hu : UpperSemicontinuousAt f z) :
    extend f (pt z) = f z := by
  apply le_antisymm
  · refine le_of_forall_gt_imp_ge_of_dense fun c hc => hf.extend_le ?_
    rw [cn_pt]
    exact (hu c hc).mono fun _ hz => hz.le
  · by_contra! h
    have he := hf.eventually_lt h
    rw [cn_pt] at he
    exact lt_irrefl _ he.self_of_nhds

end BoundedAt

theorem WPSHAt.boundedAt (hf : WPSHAt x f) : BoundedAt x f := by
  obtain ⟨_, h, hf⟩ := hf
  exact hf.bounded x (mem_of_mem_nhds h)

theorem WPSHAt.upper_pt (hf : WPSHAt (pt z) f) : UpperSemicontinuousAt f z := by
  obtain ⟨_, h, hf⟩ := hf
  exact hf.upper z (mem_of_mem_nhds h)

theorem WPSHAt.eventually (hf : WPSHAt x f) : ∀ᶠ y in 𝓝 x, WPSHAt y f := by
  obtain ⟨_, h, hf⟩ := hf
  exact (eventually_mem_nhds_iff.mpr h).mono fun _ hy => ⟨_, hy, hf⟩

theorem WPSHOn.mono (hf : WPSHOn U f) (h : S ⊆ U) : WPSHOn S f :=
  fun x hx => hf x (h hx)

theorem BoundPSH.wpshOn (hf : BoundPSH U f) (h : IsOpen U) : WPSHOn U f :=
  fun _ hx => ⟨_, h.mem_nhds hx, hf⟩

variable [IsAlgClosed K]

theorem HarmAt.boundedAt (hf : HarmAt x f) : BoundedAt x f :=
  BoundedAt.of_tendsto hf.tendsto

theorem WPSHAt.extend_pt (hf : WPSHAt (pt z) f) : extend f (pt z) = f z :=
  hf.boundedAt.extend_pt hf.upper_pt

theorem WPSHAt.upper (hf : WPSHAt x f) : UpperSemicontinuousAt (extend f) x :=
  hf.boundedAt.upper

theorem WPSHAt.shPt (hf : WPSHAt x f) : SHPt (extend f) x := by
  obtain ⟨U, hU, hb⟩ := hf
  have hfx : WPSHAt x f := ⟨U, hU, hb⟩
  refine ⟨hfx.upper, U, hU, ?_⟩
  intro b hx hs
  apply le_of_forall_gt_imp_ge_of_dense
  intro r hr
  let d := r - b.avg (extend f) x
  let u (y) := extend f y + d
  have h := b.harmOn_interp u
  have he (y) (hy : y ∈ b.bd) : ∀ᶠ z in y.cn, f z ≤ b.interp u z := by
    have hy' := b.bd_subset hy
    have hlt : extend f y < extend (b.interp u) y := by
      rw [b.extend_interp_of_mem_bd u hy]
      exact lt_add_of_pos_right _ (sub_pos.mpr hr)
    obtain ⟨c, hc, hc'⟩ := exists_between hlt
    filter_upwards [BoundedAt.eventually_lt (hb.bounded y (hs hy')) hc,
      (h y hy').tendsto (lt_mem_nhds hc')] with z hz hz' using hz.le.trans (le_of_lt hz')
  calc
    _ ≤ extend (b.interp u) x := by
      apply hfx.boundedAt.extend_mono (h x (interior_subset hx)).boundedAt
      filter_upwards [tendsto_pt_cn x (mem_interior_iff_mem_nhds.mp hx)]
        with z hz using hb.compare b hs _ h he z hz
    _ = b.avg u x := b.extend_interp u (interior_subset hx)
    _ = r := by rw [b.avg_add, b.avg_const (interior_subset hx)]; exact add_sub_cancel ..

theorem WPSHOn.extend_le_sum (hf : WPSHOn b.set f) (hx : x ∈ b.set) :
    extend f x ≤ ∑ y ∈ b.bd, b.weight x y * extend f y :=
  SHPt.le_avg (fun y hy => (hf y hy).shPt) hx

theorem WPSHAt.strong_max (hf : WPSHAt x f) (hm : IsLocalMax (extend f) x) :
    ∀ᶠ y in 𝓝 x, extend f y = extend f x :=
  hf.shPt.strong_max (hf.eventually.mono fun _ hy => hy.upper) hm

theorem WPSHOn.box_le (hf : WPSHOn b.set f) (hg : HarmOn b.set g)
    (hle : ∀ y ∈ b.bd, extend f y ≤ extend g y) :
    ∀ x ∈ b.set, extend f x ≤ extend g x :=
  SHPt.box_le (fun y hy => (hf y hy).shPt) hg hle

theorem boundPSH_of_shPt
    (hb : ∀ x ∈ U, BoundedAt x f)
    (hu : ∀ x ∈ U, SHPt (extend f) x)
    (hpt : ∀ z, pt z ∈ U → UpperSemicontinuousAt f z) :
    BoundPSH U f := by
  refine ⟨hb, hpt, ?_⟩
  intro b hs g hg hbd z hz
  rw [← (hb _ (hs hz)).extend_pt (hpt z (hs hz)), ← (hg _ hz).extend_pt]
  apply SHPt.box_le (fun y hy => hu y (hs hy)) hg _ _ hz
  intro y hy
  exact (hb y (hs (b.bd_subset hy))).extend_mono (hg y (b.bd_subset hy)).boundedAt (hbd y hy)

theorem WPSHOn.boundPSH (hf : WPSHOn U f) : BoundPSH U f :=
  boundPSH_of_shPt (fun y hy => (hf y hy).boundedAt) (fun y hy => (hf y hy).shPt)
    (fun _ hz => (hf _ hz).upper_pt)

theorem wpshAt_of_shPt
    (hb : BoundedAt x f)
    (hu : ∀ᶠ y in 𝓝 x, SHPt (extend f) y)
    (hpt : ∀ᶠ z in x.cn, UpperSemicontinuousAt f z) :
    WPSHAt x f :=
  ⟨_, hb.eventually.and (hu.and (eventually_comap.mp hpt)),
    boundPSH_of_shPt (fun _ hy => hy.1) (fun _ hy => hy.2.1) (fun z hz => hz.2.2 z rfl)⟩

private theorem wpshAt_aux
    (hb : BoundedAt x f)
    (hu : ∀ᶠ y in 𝓝 x, SHPt u y)
    (hpt : ∀ᶠ z in x.cn, f z = u (pt z))
    (he : extend f =ᶠ[𝓝 x] u) :
    WPSHAt x f := by
  apply wpshAt_of_shPt hb
  · filter_upwards [hu, eventually_eventually_nhds.mpr he.symm]
      with y hy he using hy.congr he
  · filter_upwards [hpt, (tendsto_pt_cn x).eventually (hu.and (eventually_cn hpt))]
      with z hz h
    intro c hc
    rw [hz] at hc
    rw [← cn_pt]
    filter_upwards [h.2, (tendsto_pt_cn _).eventually (h.1.upper c hc)]
      with a ha ha' using ha.trans_lt ha'

theorem WPSHAt.congr (hf : WPSHAt x f) (h : f =ᶠ[x.cn] g) : WPSHAt x g :=
  wpshAt_aux (hf.boundedAt.congr h) (hf.eventually.mono fun _ hy => hy.shPt)
    ((h.symm.and ((tendsto_pt_cn x).eventually hf.eventually)).mono
      fun _ hz => hz.1.trans hz.2.extend_pt.symm)
    ((eventually_cn h.symm).mono fun _ => extend_congr)

theorem WPSHOn.congr (hf : WPSHOn S f) (h : ∀ x ∈ S, f =ᶠ[x.cn] g) : WPSHOn S g :=
  fun x hx => (hf x hx).congr (h x hx)

theorem HarmAt.wpshAt (hf : HarmAt x f) : WPSHAt x f :=
  wpshAt_aux hf.boundedAt (hf.eventually.mono fun _ hy => hy.shPt)
    (((tendsto_pt_cn x).eventually hf.eventually).mono fun _ hz => hz.extend_pt.symm)
    (EventuallyEq.refl ..)

theorem HarmOn.wpshOn (hf : HarmOn S f) : WPSHOn S f :=
  fun x hx => (hf x hx).wpshAt

theorem wpshAt_const (c : ℝ) : WPSHAt x (fun _ => c) :=
  (harmAt_const _).wpshAt

theorem wpshOn_const (c : ℝ) : WPSHOn S (fun _ => c) :=
  (harmOn_const _).wpshOn

variable [CompleteSpace K]

/-- A subharmonic representative implies weak subharmonicity and gives the
canonical extension. -/
theorem wpshAt_of_rep
    (hb : BoundedAt x f)
    (hu : ∀ᶠ y in 𝓝 x, SHPt u y)
    (hpt : ∀ᶠ z in x.cn, f z = u (pt z)) :
    WPSHAt x f ∧ extend f x = u x := by
  have he : extend f =ᶠ[𝓝 x] u := by
    filter_upwards [hu, eventually_eventually_nhds.mpr hu, eventually_cn hpt]
      with y hy hy' hpt using hy.extend_eq
        (((tendsto_pt_cn y).eventually hy').mono fun _ hz => hz.upper) hpt
  exact ⟨wpshAt_aux hb hu hpt he, he.eq_of_nhds⟩

/-- A continuous binary operation preserving `SHPt` also preserves `WPSHAt`,
and commutes with extension. -/
theorem WPSHAt.bi (hf : WPSHAt x f) (hg : WPSHAt x g) (op : ℝ → ℝ → ℝ)
    (hc : Continuous (Function.uncurry op))
    (h : ∀ u v (y : BLine K), SHPt u y → SHPt v y → SHPt (fun t => op (u t) (v t)) y) :
    WPSHAt x (fun z => op (f z) (g z)) ∧
      extend (fun z => op (f z) (g z)) x = op (extend f x) (extend g x) := by
  refine wpshAt_of_rep (u := fun y => op (extend f y) (extend g y)) ?_ ?_ ?_
  · obtain ⟨A, hA⟩ := hf.boundedAt
    obtain ⟨B, hB⟩ := hg.boundedAt
    have he : IsCompact (Icc (-A) A ×ˢ Icc (-B) B) := isCompact_Icc.prod isCompact_Icc
    obtain ⟨C, hC⟩ := (he.image hc.abs).bddAbove
    refine ⟨C, ?_⟩
    filter_upwards [hA, hB] with z ha hb using
      hC ⟨(f z, g z), ⟨abs_le.mp ha, abs_le.mp hb⟩, rfl⟩
  · filter_upwards [hf.eventually, hg.eventually] with y h₁ h₂ using h _ _ y h₁.shPt h₂.shPt
  · filter_upwards [(tendsto_pt_cn x).eventually (hf.eventually.and hg.eventually)] with z hz
    rw [hz.1.extend_pt, hz.2.extend_pt]

theorem WPSHAt.extend_add (hf : WPSHAt x f) (hg : WPSHAt x g) :
    extend (fun z => f z + g z) x = extend f x + extend g x :=
  (hf.bi hg (· + ·) (continuous_fst.add continuous_snd)
    (fun _ _ _ => SHPt.add)).2

theorem WPSHAt.add (hf : WPSHAt x f) (hg : WPSHAt x g) :
    WPSHAt x (fun z => f z + g z) :=
  (hf.bi hg (· + ·) (continuous_fst.add continuous_snd)
    (fun _ _ _ => SHPt.add)).1

theorem WPSHOn.add (hf : WPSHOn S f) (hg : WPSHOn S g) :
    WPSHOn S (fun z => f z + g z) :=
  fun x hx => (hf x hx).add (hg x hx)

theorem WPSHAt.extend_max (hf : WPSHAt x f) (hg : WPSHAt x g) :
    extend (fun z => max (f z) (g z)) x = max (extend f x) (extend g x) :=
  (hf.bi hg max (continuous_fst.max continuous_snd)
    (fun _ _ _ => SHPt.max)).2

theorem WPSHAt.max (hf : WPSHAt x f) (hg : WPSHAt x g) :
    WPSHAt x (fun z => max (f z) (g z)) :=
  (hf.bi hg Max.max (continuous_fst.max continuous_snd)
    (fun _ _ _ => SHPt.max)).1

theorem WPSHOn.max (hf : WPSHOn S f) (hg : WPSHOn S g) :
    WPSHOn S (fun z => max (f z) (g z)) :=
  fun x hx => (hf x hx).max (hg x hx)

theorem WPSHAt.extend_const_mul (hf : WPSHAt x f) (hc : 0 ≤ c) :
    extend (fun z => c * f z) x = c * extend f x :=
  (hf.bi hf (fun a _ => c * a) (continuous_const.mul continuous_fst)
    (fun _ _ _ h _ => h.const_mul hc)).2

theorem WPSHAt.const_mul (hf : WPSHAt x f) (hc : 0 ≤ c) :
    WPSHAt x (fun z => c * f z) :=
  (hf.bi hf (fun a _ => c * a) (continuous_const.mul continuous_fst)
    (fun _ _ _ h _ => h.const_mul hc)).1

theorem WPSHOn.const_mul (hf : WPSHOn S f) (hc : 0 ≤ c) :
    WPSHOn S (fun z => c * f z) :=
  fun x hx => (hf x hx).const_mul hc

variable {ι : Type*} {s : Finset ι} {w : ι → K → ℝ}

theorem WPSHAt.sum (h : ∀ i ∈ s, WPSHAt x (w i)) :
    WPSHAt x (fun z => ∑ i ∈ s, w i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using wpshAt_const (x := x) 0
  | insert _ _ hi ih =>
    rw [Finset.forall_mem_insert] at h
    simpa [hi] using h.1.add (ih h.2)

theorem WPSHOn.sum (h : ∀ i ∈ s, WPSHOn S (w i)) :
    WPSHOn S (fun z => ∑ i ∈ s, w i z) :=
  fun x hx => WPSHAt.sum (fun i hi => h i hi x hx)

theorem WPSHAt.extend_sum (h : ∀ i ∈ s, WPSHAt x (w i)) :
    extend (fun z => ∑ i ∈ s, w i z) x = ∑ i ∈ s, extend (w i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hi ih =>
    rw [Finset.forall_mem_insert] at h
    simp only [Finset.sum_insert hi]
    rw [h.1.extend_add (WPSHAt.sum h.2), ih h.2]

end OAI.NumberTheory.Langlands.BLine
