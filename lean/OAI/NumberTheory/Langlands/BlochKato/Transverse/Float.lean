module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Shadow

/-! Trails for prefixes of arbitrary tilt trajectories. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse
open Section Fam _root_.MeasureTheory Filter _root_.Topology
open scoped ENNReal RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}
  {m : Mesh} {n : ℕ}

private structure PartRate (f : ℝ → ℝ) : Prop where
  add {x y} : 0 ≤ x → 0 ≤ y → f (x+y) ≤ f x + f y
  bounded (x) : ∃ c, ∀ y ∈ Set.Icc 0 x, f y ≤ c

private lemma PartRate.upper {f} (h : PartRate f) {x r : ℝ}
    (hx : 0 < x) (lt : f x / x < r) :
    ∀ᶠ y in atTop, f y / y < r := by
  obtain ⟨c,hc⟩ := h.bounded x
  let a := f x / x
  let b := c + |a| * x
  have eq : a*x = f x := div_mul_cancel₀ _ hx.ne'
  have aux (n : ℕ) : ∀ y, 0 ≤ y → y ≤ n*x → f y ≤ a*y+b := by
    have local_bound y (hy : 0 ≤ y) (le : y ≤ x) : f y ≤ a*y+b := by
      have low := (mul_le_mul_of_nonneg_right (neg_abs_le a) hy)
      have high := mul_le_mul_of_nonneg_left le (abs_nonneg a)
      unfold b; linarith only [low, high, hc y ⟨hy,le⟩]
    induction n with
    | zero => exact fun y hy le => local_bound y hy (le.trans (by simpa using hx.le))
    | succ n ih =>
      intro y hy le
      rcases le_total y x with hi|lo
      · exact local_bound y hy hi
      rw [Nat.cast_succ, add_mul, one_mul] at le
      have step := ih (y-x) (sub_nonneg.mpr lo) (sub_le_iff_le_add.mpr le)
      have := h.add (sub_nonneg.mpr lo) hx.le
      rw [sub_add_cancel] at this
      linarith only [step,this,eq]
  filter_upwards [eventually_gt_atTop 0,eventually_gt_atTop (b/(r-a))] with y hy le
  obtain ⟨n,hn⟩ := exists_nat_gt (y/x)
  have st := aux n y hy.le ((div_lt_iff₀ hx).mp hn).le
  rw [div_lt_iff₀ hy]
  rw [div_lt_iff₀ (show 0 < r-a from sub_pos.mpr lt)] at le
  linarith only [st,le]

private lemma PartRate.limit {f h} (hf : PartRate f) (hh : PartRate h) {z}
    (lim : Tendsto (fun y => f y / y + h y / y) atTop (𝓝 z)) :
    ∃ a, Tendsto (fun y => f y / y) atTop (𝓝 a) := by
  let S := (fun y => f y / y) '' Set.Ioi (0 : ℝ)
  have bound : BddBelow S := by
    refine ⟨z - 1 - (h 1 / 1 + 1), ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    by_contra! lt
    obtain ⟨y,low,h1,h2⟩ := ((lim.eventually (lt_mem_nhds (sub_lt_self z zero_lt_one))).and
      ((hf.upper hx lt).and (hh.upper zero_lt_one (lt_add_one _)))).exists
    linarith
  refine ⟨sInf S,tendsto_order.2 ⟨fun r lt => (eventually_gt_atTop 0).mono fun y hy =>
    lt.trans_le (csInf_le bound ⟨y,hy,rfl⟩),?_⟩⟩
  intro r lt
  obtain ⟨_,⟨x,hx,rfl⟩,hi⟩ := exists_lt_of_csInf_lt (show S.Nonempty from
    ⟨_,1,(show (0:ℝ)<1 from zero_lt_one),rfl⟩) lt
  exact hf.upper hx hi

variable {g : Gap F} {p : Nat.Primes} {x : F} {s r : ℝ}
  {Y : ℝ → F}

private lemma Film.rate (f : Film g p x r) (hs : 0 < s) (h : F.Rolls p s Y)
    (fin : ∀ t, g x (Y t) ≠ ⊤) :
    PartRate (fun t => s * (g x (Y t)).toReal - r*t^2/2) := by
  have := f.nonneg
  constructor
  · intro a b ha hb
    have hv := div_nonneg ha hs.le
    have eq := mul_div_cancel₀ a hs.ne'
    let R := F.rect p b (a/s) x
    have h1 : g x (Y (a+b)) ≤ g x R + (g x (Y a) + g x (Y b)) := by
      refine (g.triangle _ R _).trans (add_le_add le_rfl ((g.sup_left ..).trans
        (add_le_add ?_ ?_)))
      · rw [← f.cut b 0 x (Y a)]
        exact g.anti_right (by simpa using h.step a hb (show 0 ≤ (0:ℝ) from le_rfl))
      · rw [← f.cut 0 (a/s) x (Y b)]
        exact g.anti_right (by simpa [eq,add_comm] using h.step b le_rfl hv)
    rw [f.rect hb hv] at h1
    have ne := ENNReal.add_ne_top.mpr ⟨fin a,fin b⟩
    have hi := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ne⟩) h1
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ne, ENNReal.toReal_add (fin _) (fin _),
      ENNReal.toReal_ofReal (by positivity)] at hi
    linarith only [mul_le_mul_of_nonneg_left hi hs.le,congrArg ((r*b)*·) eq]
  · exact fun t => ⟨s*(g x (Y t)).toReal, fun y hy =>
      (sub_le_self _ (by positivity)).trans
        (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (fin _) (g.anti_right (h.anti hy.2))) hs.le)⟩

private def mass (s r : ℝ) (v : ℝ → ℝ≥0∞) (t : ℝ) :=
  s * (v t).toReal - r*t^2/2

private lemma trail_pair {v w : ℝ → ℝ≥0∞} {q e}
    (rv : PartRate (mass s r v)) (rw : PartRate (mass s q w))
    (h : Trail s (fun t => v t + w t) (r+q) e) :
    Trail s v r (second s r v) := by
  obtain ⟨u,hu⟩ := rv.limit rw ((h.limit).congr' (f₂ := fun t => mass s r v t / t + mass s q w t / t)
    (by
      filter_upwards [h.fin,eventually_gt_atTop 0] with t fin ht
      obtain ⟨h1,h2⟩ := ENNReal.add_ne_top.mp fin
      rw [ENNReal.toReal_add h1 h2]
      unfold mass
      field_simp; ring))
  have hv : Trail s v r u := by
    refine ⟨h.fin.mono fun _ ht => (ENNReal.add_ne_top.mp ht).1, hu.congr' ?_⟩
    filter_upwards [eventually_gt_atTop 0] with t ht
    unfold mass
    field_simp
  rwa [hv.second_eq]

lemma Film.estimate (f : Film g p x r) (hs : 0 < s) (h : F.Rolls p s Y)
    {e} (w : Trail s (fun t => g x (Y t)) r (-e)) {a} (ha : 0 < a) :
    g x (Y a) ≠ ⊤ ∧ 0 ≤ (g x (Y a)).toReal - r*a^2/(2*s) + a/s*e := by
  have fin t : g x (Y t) ≠ ⊤ := by
    obtain ⟨u,hu,le⟩ := (w.fin.and (eventually_ge_atTop t)).exists
    exact ne_top_of_le_ne_top hu (g.anti_right (h.anti le))
  let c t := s * (g x (Y t)).toReal - r*t^2/2
  have le : -e ≤ c a / a := by
    refine le_of_forall_gt_imp_ge_of_dense fun b hb => le_of_tendsto w.limit ?_
    filter_upwards [eventually_gt_atTop 0,(f.rate hs h fin).upper ha hb] with t ht hi
    refine Eq.trans_le ?_ hi.le
    field_simp
  refine ⟨fin a, ?_⟩
  unfold c at le
  field_simp at le ⊢
  linarith only [le]

namespace Shadow
open Model

lemma Floats.finite {o : Shadow F} {e} (h : o.Floats s Y e) (x : F.Generic) (t) :
    o.g (o.M.tip x) (Y t) ≠ ⊤ := by
  obtain ⟨u,hi,hu⟩ := ((eventually_ge_atTop t).and h.total.fin).exists
  exact ne_top_of_le_ne_top hu (o.g.mono (o.M.tip_le _) (h.rolls.anti hi))

variable [F.Sound] [AxisAPI] [BasicAPI]

lemma Floats.read {o : Shadow F} {e} (h : o.Floats s Y e) (hs : 0 < s) {x}
    (f : Film o.g o.p (o.M.tip x) (rk x))
    (f' : Film o.g o.p (o.M.sect x ⊤) (rk (⊤ : F.Generic)-rk x))
    (fin : ding o.g o.M x ⊤ ≠ ⊤) :
    Trail s (fun t => o.g (o.M.tip x) (Y t)) (rk x) (-o.depth s Y x) := by
  let w := fun t => o.g (o.M.sect x ⊤) (fragment o.M x ⊤ (Y t))
  have split t := fragment_split o.M o.g (x := x) le_top (Y t)
  have finite t : w t ≠ ⊤ :=
    (ENNReal.add_ne_top.mp ((split t) ▸ ENNReal.add_ne_top.mpr ⟨fin,h.finite _ t⟩)).1
  rw [depth,neg_neg]
  refine trail_pair (f.rate hs h.rolls (h.finite x))
    (f'.rate hs (fragment_rolls o.M x ⊤ h.rolls) finite)
    (((Trail.const fin).add h.total).cast (by rw [add_sub_cancel,F.basic.rk_top,zero_add]) rfl
      |>.transfer (Eventually.of_forall fun t => ?_))
  dsimp only
  rw [add_comm,← split,tip_top]

/-- A flag with the local film and finiteness conditions. -/
structure Clean (o : Shadow F) (C : FlagChain F.Generic n) : Prop where
  positive (i) : 0 < C.mass i
  film : Film o.g o.p o.M.val 1
  prefix_film (i) : Film o.g o.p (o.M.tip (C.cut i)) (rk (C.cut i))
  complement (i) : Film o.g o.p (o.M.sect (C.cut i) ⊤) (rk (⊤ : F.Generic)-rk (C.cut i))
  cost (i) : ding o.g o.M (C.cut i) ⊤ ≠ ⊤
  frames (i) : Film o.g o.p (o.space C i) (C.mass i)
  intact : Intact o.g o.M C

variable {o : Shadow F} {C : FlagChain F.Generic n} {e : ℝ}

lemma Clean.read (c : o.Clean C) (h : o.Floats s Y e) (hs : 0 < s) (i) :
    Trail s (fun t => o.g (o.M.tip (C.cut i)) (Y t)) (rk (C.cut i)) (-o.depth s Y (C.cut i)) :=
  h.read hs (c.prefix_film i) (c.complement i) (c.cost i)

omit [BasicAPI] in
lemma contained {i} {k : F} :
    fragment o.M (C.lo i) (C.hi i) k ≤ o.space C i := by
  unfold fragment space
  rw [← sect_tip]
  exact sup_le (inf_le_right.trans (sect_mono le_rfl bot_le le_rfl)) (o.M.sect_lower (C.le i))

lemma Clean.berth (c : o.Clean C) (h : o.Floats s Y e) (hs : 0 < s) (i) :
    Berth o.g o.p (o.space C i) (o.fragmentAt Y C i) s (C.mass i) (o.step s Y C i) := by
  refine ⟨c.frames i,hs,fragment_rolls _ _ _ h.rolls,fun _ => contained,?_⟩
  exact (((Trail.const (c.intact i)).add (c.read h hs i.succ)).drop
    (c.read h hs i.castSucc) (Eventually.of_forall fun _ => fragment_split _ _ (C.le i) _)).cast
      (by rw [zero_add]; rfl) (by simp; unfold step FlagChain.lo FlagChain.hi; ring)

lemma clean_ae [RRAPI] {R : Radar F} (jet : R.JetLaws) {M : F.Model} (hm : M.Admissible)
    (hc : RegularFlag C) (hp : p ∈ B.good) :
    ∀ᵐ z ∂legMeasure G p, (shadow R M p z).Clean C := by
  have cell i := (hc.1 i).cell F.rr.regular_top le_top
  filter_upwards [jet.intact hp hm hc.1, eventually_all.mpr fun i =>
    jet.ding_local hp hm (cell i)] with z intact cost
  exact ⟨hc.2, jet.film_model hp z hm, fun i => jet.film_tip hp z hm (hc.1 i),
    fun i => jet.film hp z hm (cell i), cost,fun i => jet.film hp z hm (link hc.1 i),intact⟩
