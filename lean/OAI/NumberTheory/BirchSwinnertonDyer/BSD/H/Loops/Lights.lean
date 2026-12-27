module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Loops.Portray
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.IsProfile.Realization

/-!
# Rotatable detection on a shell and ramp tests
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Loops

open _root_.Filter Filter Topology MeasureTheory Model Approx P2.Count

variable {p : Nat.Primes} {D E : Type}
  [AddCommGroup D] [AddCommGroup E]

/-- Blot-compatible horizontal tests (tent-like roofs). -/
def Bubbly (T : Tests p D ℝ) : Prop :=
  ∀ i, IsProfile (fun q => T.threshold i (horizontal north q))

lemma Bubbly.nice {T : Tests p D ℝ} (h : Bubbly T) :
    (lift T).Nice (first p) := by
  constructor
  · exact fun i => (h i).continuous.lowerSemicontinuous.lowerSemicontinuousOn _
  intro i
  obtain ⟨C,b⟩ := (h i).bounded
  exact (integrable_const C).mono' (h i).continuous.aestronglyMeasurable
    (.of_forall fun q => (Real.norm_of_nonneg ((h i).nonneg q)).le.trans (b q))

def Fits (T : Tests p D ℝ) (s : Shell p) : Prop :=
  ∀ i r, |r| ∉ Set.Ioo s.a s.b → T.threshold i r ≤ 0

abbrev Turn := Base ≃ₗᵢ[ℝ] Base
def turn (R : Turn) :
    Reel Temp (CPlus p) D →* Reel Temp (CPlus p) D :=
  Reel.map (fun _ => Space.map R)

/-- Detector, also in rotated coordinates. -/
def Calls (T : Tests p D ℝ) (Y : Reel Temp (CPlus p) D) : Prop :=
  ∀ (R : Turn) (P : Page) (s : Shell p), Fits T s →
    R (north:Base) = s.axis →
      Detector ((T.reindex (horizontal s.axis)).gaze P s) (turn R Y)


lemma Calls.base {T : Tests p D ℝ} {Y : Reel Temp (CPlus p) D}
    (h : Calls T Y) (P : Page) (s : Shell p) (f : Fits T s)
    (e : s.axis = north) :
    Detector ((lift T).gaze P s) Y := by
  have d := h (.refl ..) P s f (congrArg Subtype.val e.symm)
  change Detector _ (Reel.map (fun _ => Space.map id) Y) at d
  rwa [show (Space.map id : Point → Point) = id from funext Space.map_id,
    Reel.map_id,e] at d

lemma Bubbly.exists_detect {T : Tests p D ℝ} (h : Bubbly T) :
    ∃ Y, Close Y ∧ Calls T Y := by
  let : Fintype T.ι := Fintype.ofFinite _
  choose X near det using fun i => (h i).exists_blot (T.row i).read (T.row i).k
  refine ⟨∏ i, X i, Close.prod fun i _ => ?_, fun R P s f e => ?_⟩
  · obtain ⟨u,a,b⟩ := near i
    obtain ⟨C,c⟩ := (a.image (fun v => dist (Base.place v) 0)).bddAbove
    exact ⟨C, fun t => (b t).mono (by rintro _ ⟨v,hv,rfl⟩; exact ⟨⟨_,rfl⟩,c ⟨v,hv,rfl⟩⟩)⟩
  rw [map_prod]
  refine (Detector.prod_univ (fun i => det i R P)).congr ?_
  intro A m
  rw [Tests.gaze_global_iff _ (fun q h i => f i _ h)]

  have eq (q : Plane) : horizontal north (Span.map R.symm.toLinearIsometry q) =
      horizontal s.axis q := by
    rw [horizontal_fst,horizontal_fst,Span.map_fst,← e,R.inner_map_eq_flip]
    rfl
  simp [eq,Tests.Pass]
  rfl


/-- Open-band tent. -/
def tent (R : ℕ+) (a b r : ℝ) :=
  max 0 (min r (min (R*(r-a)) (R*(b-r))))

@[fun_prop] lemma tent_continuous (R : ℕ+) (a b) : Continuous (tent R a b) := by
  unfold tent; fun_prop

namespace Tent
variable (R : ℕ+) {a b r : ℝ}

lemma nn : 0 ≤ tent R a b r := le_max_left ..

lemma le : tent R a b r ≤ r⁺ :=
  max_le (posPart_nonneg _) ((min_le_left ..).trans (le_posPart _))

lemma off (h : r ∉ Set.Ioo a b) : tent R a b r = 0 := by
  unfold tent
  apply max_eq_left
  apply min_le_of_right_le
  rcases not_and_or.mp h with h|h
  · exact min_le_of_left_le (mul_nonpos_of_nonneg_of_nonpos
      (by positivity) (sub_nonpos.mpr (not_lt.mp h)))
  · exact min_le_of_right_le (mul_nonpos_of_nonneg_of_nonpos
      (by positivity) (sub_nonpos.mpr (not_lt.mp h)))

lemma bound : tent R a b r ≤ b⁺ := by
  by_cases h : r ∈ Set.Ioo a b
  · exact (le R).trans (max_le_max h.2.le le_rfl)
  · rw [off R h]; exact posPart_nonneg _

lemma eventually (h : r ∈ Set.Ioo a b) :
    ∀ᶠ R in atTop, tent R a b r = r⁺ := by
  have l : Tendsto (fun R : ℕ+ => (R:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop.2 fun n =>
      (eventually_ge_atTop (⟨n+1,Nat.succ_pos _⟩ : ℕ+)).mono fun _ h => le_trans (Nat.le_succ n) h)

  filter_upwards [(l.atTop_mul_const (sub_pos.mpr h.1)).eventually (eventually_ge_atTop r),
    (l.atTop_mul_const (sub_pos.mpr h.2)).eventually (eventually_ge_atTop r)] with R h g
  rw [tent,min_eq_left (le_min h g),max_comm]
  rfl

lemma profile (ha : 0 < a) :
    IsProfile (fun q => tent R a b (horizontal north q)) := by
  refine IsProfile.of_roof ((IsRoof.axis north).min
    ((((IsRoof.axis north).sub_const a).mul (Nat.cast_nonneg (R:ℕ))).min ?_))
    ?_ b⁺ (fun q => (le_max_right ..).trans (bound R))
  · have roof : IsRoof (fun q => b-horizontal north q) :=
      ((IsRoof.const b).add (IsRoof.slope north (-1))).congr fun _ => by ring
    exact roof.mul (by positivity)
  · rw [map_zero]
    exact (min_le_right ..).trans_lt ((min_le_left ..).trans_lt
      (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr ha)))

lemma pulse : Collar.Pulse (tent R a b) :=
  ⟨(tent_continuous ..).measurable, fun _ =>
    (abs_of_nonneg (nn R)).le.trans ((le R).trans (max_le (le_abs_self _) (abs_nonneg _)))⟩

end Tent


namespace Smooth

variable (k : ℝ) (f : Profile p D) (R : ℕ+)

def tests : Tests p D ℝ where
  ι := f.ι
  row := f.row
  threshold i r := (k * f.d i)⁺ * tent R (max 1 (f.l i)) (min p (f.u i)) r

lemma dim : (tests k f R).Dim := by
  intro i r hr
  simp only [tests]
  exact mul_nonpos_of_nonneg_of_nonpos (posPart_nonneg _)
    ((Tent.le R).trans (max_le hr le_rfl))

lemma bubbly : Bubbly (tests k f R) :=
  fun _ => (Tent.profile R (zero_lt_one.trans_le (le_max_left ..))).mul (posPart_nonneg _)

lemma fits : Fits (tests k f R) (first p) := by
  intro i r hr
  simp only [tests]
  rw [Tent.off R _,mul_zero]
  rintro ⟨l,u⟩
  apply hr
  rw [abs_of_pos (zero_lt_one.trans (max_lt_iff.mp l).1)]
  simpa [first,Shell.b] using And.intro (max_lt_iff.mp l).1 (lt_min_iff.mp u).1


lemma ribbon : ∃ m, ∀ R, (tests k f R).Ribbon m := by
  obtain ⟨c,h⟩ := (Set.finite_range fun i => (k * f.d i)⁺).bddAbove
  refine ⟨c⁺,fun R => ⟨posPart_nonneg _,?_,?_⟩⟩
  · intro i; simp only [tests]; fun_prop
  intro i r hr
  exact mul_le_mul ((h (Set.mem_range_self i)).trans (le_posPart _))
    ((Tent.le R).trans (max_le le_rfl (belt_pos p hr).le))
    (Tent.nn R) (posPart_nonneg _)

lemma avoid (p : Nat.Primes) (x : ℝ) : ∀ᵐ r ∂ringMeasure p, r ≠ x := by
  rw [ringMeasure,Lam_real,ae_iff]
  simp

lemma stable_row (i : f.ι) :
    ∀ᵐ r ∂ringMeasure p, ∀ᶠ R in atTop,
      (tests k f R).threshold i r = ((f.tests k).threshold i r)⁺ := by
  filter_upwards [belt_ae p,avoid p p,avoid p (f.u i)] with r hr hne hnu
  simp only [tests,Profile.tests]
  by_cases h : r ∈ Set.Ioc (f.l i) (f.u i)
  · have hin : r ∈ Set.Ioo (max 1 (f.l i)) (min p (f.u i)) :=
      ⟨max_lt hr.1 h.1,lt_min (hr.2.lt_of_ne hne) (h.2.lt_of_ne hnu)⟩
    filter_upwards [Tent.eventually hin] with R he

    rw [he,posPart_of_nonneg (belt_pos p hr).le,Set.indicator_of_mem h]
    change max _ _ * r = max (k * r * _) 0
    rw [max_mul_of_nonneg _ _ (belt_pos p hr).le,zero_mul,mul_right_comm]
  · refine Eventually.of_forall fun R => ?_
    rw [Tent.off R _,Set.indicator_of_notMem h,posPart_zero,mul_zero]
    rintro ⟨l,u⟩
    exact h ⟨(max_lt_iff.mp l).2,(lt_min_iff.mp u).2.le⟩

lemma stable : Tests.Stabilizes atTop (tests k f) (f.tests k) := by
  filter_upwards [eventually_all.mpr (stable_row k f)] with r hr
  filter_upwards [eventually_all.mpr hr] with R h
  exact iInf_congr (fun i => by rw [h i,DRow.ker_posPart]; rfl)

end Smooth

/-- Build a loop from closed reels by recording, with cash. -/
def tack {D : Type} (Y : ℕ+ → Reel Temp (CPlus p) D) (h : ∀ R, Close (Y R))
    (c : ℕ+ → ℝ) : Loop (CPlus p) D where
  reel R := Reel.record 0 id * Y R * coin (c R)
  close R := ((Close.record_zero _).mul (h R)).mul (.cash _)
  holds _ _ := ((Factor.holds_record ..).mul _).mul _

lemma exists_portray (k : ℝ) (f : Profile p D) :
    ∃ x, Portrays x k f := by
  choose Y h a using fun R => (Smooth.bubbly k f R).exists_detect
  obtain ⟨m,b⟩ := Smooth.ribbon k f
  exact ⟨tack Y h _,_,m, fun R =>
    ⟨b R,Smooth.dim k f R,(Smooth.bubbly k f R).nice,Y R,rfl,
      (a R).base _ (first p) (Smooth.fits k f R) rfl⟩,Smooth.stable ..⟩

/-! ## Pages -/

open P2 H2 Sync

variable {σ : Scale} {F : Level} {S : Finset (FPlace F)}
  {D E : CountCat σ}

def printed (f : Trace p D) : Leaves p D :=
  fun n => (exists_portray (σ.k n) (f.val n)).choose

lemma printed_ok (f : Trace p D) (n) :
    Portrays (printed f n) (σ.k n) (f.val n) :=
  (exists_portray ..).choose_spec

lemma kpos (σ : Scale) (n) : (0:ℝ) < σ.k n := Nat.cast_pos.mpr (σ.k_pos n)

lemma printed_act (f : Trace p D) (n) : (printed f n).Act :=
  Portrays.act (f.dies n) (kpos σ n) (printed_ok f n)

variable (v : S)

def page (z : Site v.val) (f : Trace v.val.p D) :
    (stage σ z).geo.pt ((labels σ F).obj (tag D)) :=
  play σ z (edition (printed f))

lemma page_vol (z : Site v.val) (f : Trace v.val.p D) :
    vol (page v z f) = 0 := Edition.vol z (printed_act ..)

lemma page_dist (f g : Trace v.val.p D) :
    ∃ a : ℕ → ℝ, Tendsto a σ.f (𝓝 (f.energy g)) ∧
      ∀ z, dist (page v z f) (page v z g)^2 = a z.n := by
  refine ⟨_,f.energy_limit g,fun z => ?_⟩
  rw [page,page,Edition.dist_sq z (printed_act ..) (printed_act ..)
    (Portrays.earn (f.dies _) (kpos ..) (printed_ok ..) (printed_ok ..)),
    power,normalizer,sq,mul_assoc,mul_div_mul_left _ _ (kpos ..).ne']


lemma page_eq (z : Site v.val) (f : Trace v.val.p D) (x : Leaves v.val.p D)
    (h : Portrays (x z.n) (σ.k z.n) (f.val z.n)) :
    page v z f = play σ z (edition x) :=
  Edition.eq z (printed_act ..) (Portrays.act (f.dies _) (kpos ..) h)
    (Portrays.tied (f.dies _) (kpos ..) (printed_ok ..) h (fun _ _ => rfl))

lemma page_full (z : Site v.val) (d : ∀ n, Dies v.val.p (D n))
    {t : ℝ} (ht : 0 ≤ t) :
    page v z (Trace.full d t) = trail (anchors S (tag D)) v z t := by
  let x : Leaves v.val.p D := fun n => pole (σ.k n * t)
  have eq : edition x = towers σ v.val.p (tag D) t := funext fun _ => pole_pull ..
  exact (page_eq v z (Trace.full d t) x (Portrays.pole (d _) (kpos ..).le ht)).trans
    (congrArg (play σ z) eq)

lemma page_emit (z : Site v.val) (f : Trace v.val.p D)
    (g : Trace v.val.p E) (e : ∀ n, D n →+ E n)
    (h : ∀ r ∈ belt v.val.p,
      f.ker z.n r ≤ (g.ker z.n r).comap (Bits.map v.val.p (e z.n))) :
    (assignment σ F).emits (page v z f) (asTag D E fun n => e n) (page v z g) :=
  Edition.emit z (printed_act ..) (printed_act ..)
    (Portrays.link (f.dies _) (g.dies _) (kpos ..) (printed_ok ..) (printed_ok ..) _ h)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Loops
