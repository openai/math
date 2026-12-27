module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Scene
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.FieldTable


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Scene

open _root_.CategoryTheory CategoryTheory Filter SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count CountCat
variable {K : Type} [Fintype K] [DecidableEq K] {F : Level} {pens : K → Pencil}

section
open Subobject Panel
variable (B : Scene F pens) (L : Site F pens) (k : K)
variable {p : Pole} {w : Weight} {c : ℝ} (ad : L.Admits p w c)

include ad in
omit [Fintype K] [DecidableEq K] in
lemma wt_le {t : ℝ} (ht : t ≤ c) : w.val * t ≤ endpt L p :=
  (mul_le_mul_of_nonneg_left ht w.property.1.le).trans ((le_div_iff₀ L.S.mass_pos).mpr ad.fits)

include ad
/-- Prefix tests in the reference room: table for any admitted cap c. -/
public def table :
    Table (Subobject (B.room p)) (B.a k) c (cross k B.a * L.S.mass * w.val) where
  test y t := pull (B.iso L p) (test B.coords (B.early L k y) L.S.place _ (w.val*t))
  nonneg := ad.pos.le
  anti {x y _ _} e h u := pull_mono _ (anti _ _ _ _
    (fun n _ g ↦ le_trans g (mul_le_mul_of_nonneg_left
      (Rat.cast_le.mpr e) (Rat.cast_nonneg.mpr (mag_pos n).le)))
    (mul_le_mul_of_nonneg_left h w.property.1.le) (wt_le L ad u))
  split _ h u := by
    rw [← pull_sup]
    exact pull_mono _ (split _ _ _ _ (mul_le_mul_of_nonneg_left h w.property.1.le)
      (wt_le L ad u))
  cost x t u := by
    rw [Panel.cost _ _ _ (wt_le L ad u),
      B.vol_early L k (Rat.cast_nonneg.mpr x.property.1) (Rat.cast_le.mpr x.property.2)]
    rw [show (w.val*t)⁺ = w.val*t⁺ by
      rw [posPart_def t,mul_max_of_nonneg _ _ w.property.1.le,mul_zero]; rfl,
      ← Spot.mass]
    ring

/-- Literal reading of any rectangle. -/
lemma read_test {I : Index} {x : B.Lists I} (hx : B.Fits p x) (y : Line (B.a k))
    {t} (ht : t ≤ c) :
    In (B.read p x) ((B.table L k ad).test y t) ↔
      ∀ᶠ r in pairs B.σ I, ∀ j, B.early L k y r.n j →
        L.S.abs ((L.encode (B.deg r.n)).mulVec (delta x r) j) ≤
          Real.exp (mag r.n * -(w.val*t)) := by
  simp only [table,in_pull,cast_mag]
  exact in_block _ _ _ _ (B.coding_ok L) (wt_le L ad ht)
    (base_valid F p) (zero_base L p).le hx

end

/-! ## From rectangles to value tests -/

section
variable (B : Scene F pens) (L : Site F pens) (k : K) {p : Pole} {w : Weight} {c : ℝ}

private lemma mesh {a : ℚ} (ha : 0 ≤ a) {δ : ℝ} (hd : 0 < δ) :
    ∃ f : Finset (Line a), ∀ x ∈ Set.Icc (0:ℝ) a,
      ∃ y ∈ f, x ≤ y.val ∧ (y.val:ℝ) < x+δ := by
  let u (q : ℚ) := Set.Ioo ((q:ℝ)-δ) q
  obtain ⟨g,hg⟩ := (isCompact_Icc (a := (0:ℝ)) (b := a)).elim_finite_subcover u
    (fun _ ↦ isOpen_Ioo) (by
      intro x _
      obtain ⟨q,h,h'⟩ := exists_rat_btwn (lt_add_of_pos_right x hd)
      exact Set.mem_iUnion.mpr ⟨q, by linarith, h⟩)
  let clip (q : ℚ) : Line a :=
    ⟨min a (max 0 q),le_min ha (le_max_left ..),min_le_left ..⟩
  refine ⟨g.image clip,fun x hx ↦ ?_⟩
  obtain ⟨q,hq,h,h'⟩ := Set.mem_iUnion₂.mp (hg hx)
  refine ⟨_,Finset.mem_image_of_mem clip hq,?_⟩
  simp only [clip,Rat.cast_min,Rat.cast_max,Rat.cast_zero,max_eq_right (hx.1.trans h'.le)]
  exact ⟨le_min hx.2 h'.le,(min_le_right ..).trans_lt (by linarith)⟩

variable {I : Index} {x : B.Lists I}

/-- Literal requirement on pairs for score t. -/
public lemma pairs_value (ad : L.Admits p w c) {t s : ℝ} (hx : B.Fits p x)
    (m : In (B.read p x) ((B.table L k ad).score.level t)) (ht : t ≤ c) (hs : s < t) :
    ∀ᶠ r in pairs B.σ I, L.Value (.single k w) (B.sec r.n (delta x r)) (mag r.n * (w.val * s)) := by
  obtain ⟨f,hf⟩ := mesh (B.wide k).le (sub_pos.mpr hs)
  rw [(B.table L k ad).level ht,in_iInf] at m
  filter_upwards [(pairs_tendsto _ I).eventually (B.eventually_dvd L),
    (pairs_tendsto _ I).eventually (B.eventually_wide k),
    (eventually_all_finset f).mpr
      (fun y _ ↦ (B.read_test L k ad hx y
        ((sub_le_self _ (Rat.cast_nonneg.mpr y.property.1)).trans ht)).mp (m y))]
    with r hn hw g
  apply (Site.adapted hn (Tilt.small_single k w) _ _).mpr
  intro j
  rw [Tilt.single_dot]
  have mp : 0 < (mag r.n:ℝ) := Rat.cast_pos.mpr (mag_pos _)
  have hj : L.num j k ≤ (mag r.n:ℝ)*(B.a k:ℝ) :=
    (Nat.cast_le.mpr (Site.tag_le hn k (j k))).trans_eq hw
  obtain ⟨y,hy,e,b⟩ := hf _ ⟨by positivity,(div_le_iff₀' mp).mpr hj⟩
  refine (g y hy j ((div_le_iff₀' mp).mp e)).trans (Real.exp_le_exp.mpr ?_)
  rw [←sub_lt_iff_lt_add, lt_div_iff₀ mp] at b
  linear_combination mul_le_mul_of_nonneg_left b.le w.property.1.le

lemma of_value (ad : L.Admits p w c) {t : ℝ} (hx : B.Fits p x) (ht : t ≤ c)
    (h : ∀ᶠ r in pairs B.σ I, L.Value (.single k w)
      (B.sec r.n (delta x r)) (mag r.n * (w.val * t))) :
    In (B.read p x) ((B.table L k ad).score.level t) := by
  rw [(B.table L k ad).level ht,in_iInf]
  intro y
  apply (B.read_test L k ad hx y
    ((sub_le_self _ (Rat.cast_nonneg.mpr y.property.1)).trans ht)).mpr
  filter_upwards [h,(pairs_tendsto _ I).eventually (B.eventually_dvd L)] with r hv hn j hj
  refine ((Site.adapted hn (Tilt.small_single k w) _ _).mp hv j).trans (Real.exp_le_exp.mpr ?_)
  rw [Tilt.single_dot]
  unfold early at hj
  linear_combination mul_le_mul_of_nonneg_left hj w.property.1.le

lemma jet_test (hx : B.Fits p x) {a} (good : (pens k).GoodPoint a F) (t : ℝ) :
    In (B.read p x) ((B.jet p k a).level t) ↔
      ∀ᶠ r in pairs B.σ I, Canvas.Vanish pens (B.deg r.n) k a (upto t r.n) (delta x r) := by
  let := B.arith k
  have h : B.canvas.Rows (upto t) t⁺ := (Canvas.Rows.rows B.canvas t).add_one
  rw [jet,Canvas.jetScore_level_eq (base_valid F p) good h]
  exact Canvas.in_jetCut (base_valid F p) good h hx

/-- For the cap equal to the marker width, the jet is bounded by this local score. -/
public lemma jet_le (ad : L.Admits p w (B.a k))
    {a} (good : (pens k).GoodPoint a F) (e : L.pt k = a) :
    B.jet p k a ≤ (B.table L k ad).score := by
  subst a
  let := B.arith k
  intro t
  obtain ht | ht := le_total (B.a k:ℝ) t
  · refine ((B.jet p k _).antitone ht).trans ?_
    exact (Canvas.jetScore_end (base_valid F p) good).trans_le bot_le
  apply le_of_in
  intro I z hz
  obtain ⟨x,hx,rfl⟩ := B.surj z
  apply B.of_value L k ad hx ht
  filter_upwards [(B.jet_test k hx good t).mp hz, hx.exact] with r hv g
  rw [cast_mag,mul_left_comm]
  apply Site.value_of_vanish (B.natural g).entire
  rw [Canvas.vanish_iff_order] at hv
  intro j hj
  by_contra! g
  exact not_lt_of_ge (Nat.cast_le.mp (hv.trans hj))
    (Nat.lt_succ_of_le (Nat.le_floor g.le))

end

open Real

/-! ## Product formula -/

section

variable {k : K} {x : (pens k).Point} {A : Set (Site F pens)}
    (h : Abundant k x A) {r : ℝ} (hr : 0 < r)

include h hr
omit [Fintype K] [DecidableEq K]

/-- A finite list of places on which normalized precision r with overall
envelope q forces vanishing. -/
lemma stop {q : Pole} (hq : q.Valid F) :
    ∃ s : Finset (Site F pens), (∀ L ∈ s, L ∈ A) ∧ s.Nonempty ∧
      ∀ {N : ℝ}, 0 < N → ∀ {a : Qbar}, (N • q).Fits a →
        (∀ L ∈ s, ∀ v : AbsPlace, Sum.inl v ∈ L.S.cell.set → v.abs a ≤ exp (N * -r)) →
        a = 0 := by
  classical
  let c := r * (1 / F.degree)
  have cp : 0 < c := mul_pos hr (one_div_pos.mpr (by exact_mod_cast F.degree_pos))
  obtain ⟨n, hn⟩ := exists_nat_gt (q.width/c)
  rw [div_lt_iff₀ cp] at hn
  induction n generalizing q with
  | zero =>
    obtain ⟨L,ha,-⟩ := h.escape q
    refine ⟨{L},by simpa,Finset.singleton_nonempty _,?_⟩
    intro N hp a g _
    by_contra ne
    have := g.width_nonneg ne
    simp only [Nat.cast_zero,zero_mul] at hn
    rw [(hq.smul _).1.pin_eq,Pole.width_smul] at this
    exact (mul_neg_of_pos_of_neg hp hn).not_ge this
  | succ n ih =>
    obtain ⟨L,ha,on⟩ := h.escape q
    have w : (q - r • L.S.cell.pole).width < (n:ℝ)*c := by
      rw [Pole.width_sub,Pole.width_smul,Cell.width_pole,Spot.mass_cell]
      rw [Nat.cast_succ,add_mul,one_mul] at hn
      exact (sub_le_sub_left (mul_le_mul_of_nonneg_left L.S.mass_lower hr.le) _).trans_lt
        (sub_lt_iff_lt_add.mpr hn)
    obtain ⟨s,hs,-,stop⟩ := ih (hq.sub ((Pole.Valid.place F _).smul _)) w
    refine ⟨insert L s,by simpa [ha],Finset.insert_nonempty ..,?_⟩
    intro N hp a g f
    refine stop hp ?_ (fun l hl ↦ f l (Finset.mem_insert_of_mem hl))
    change (N • (q - r • L.S.cell.pole)).Fits a
    intro v
    by_cases m : Sum.inl v ∈ L.S.cell.set
    · simpa [on _ m,m] using f L (by simp) v m
    · simpa [m] using g v

end

variable (B : Scene F pens) (k : K) {x : (pens k).Point}

def mat (x : (pens k).Point) (y : ℝ) (n : ℕ) :=
  Canvas.matrix pens B.a k x n 0 (upto y n)

/-- Each matrix entry on applying to a row is also the corresponding
Taylor coefficient (for some choice of spectator monomial). -/
lemma entry (x : (pens k).Point) (y : ℝ) (n) (z : B.Row n)
    (j : Canvas.Window pens B.a k n (upto y n)) :
    ∃ m, (B.mat k x y n).mulVec z j =
      (PowerSeries.coeff j.1.val (Sec.jet pens k x (B.sec n z))).coeff m := by
  obtain ⟨j,l⟩ := j
  rw [mat,Canvas.matrix,Canvas.strip_zero,Canvas.block_mulVec]
  obtain ⟨a,e⟩ := (Canvas.split pens B.a k n).surjective (Classical.ofNonempty, l)
  have el : _ = l := congrArg Prod.snd e
  subst l
  refine ⟨MMon.put pens (Canvas.mon pens (B.deg n) a) k (pens k).mOne, ?_⟩
  rw [Sec.coeff_coeff_jet,sec,Canvas.slice_inflate, Pencil.taylor_mulVec]
  simp only [Equiv.refl_apply,Canvas.split_update]

omit [Fintype K] in
lemma envelope (p : Pole) (good : (pens k).GoodPoint x F) :
    ∃ q : Pole, q.Valid F ∧ ∀ y : ℝ, 0 ≤ y → y ≤ B.a k →
      MatBound B.σ F (q - base p) (B.mat k x y) := by
  let := B.arith k
  obtain ⟨d,v,-,h⟩ := Canvas.matrix_bound (C := B.canvas) B.a good (B.a k)
  refine ⟨d+base p,v.add (base_valid F p),fun y hy le ↦ ?_⟩
  rw [add_sub_cancel_right]
  exact h (B.rows hy) le (fun _ ↦ 0)

lemma global {p q : Pole} (valid : q.Valid F)
    {y : ℝ} (hy : 0 ≤ y) (h : MatBound B.σ F (q - base p) (B.mat k x y))
    {I : Index} {z : B.Lists I} (hz : B.Fits p z) :
    ∀ᶠ r in pairs B.σ I, ∀ j,
      Exact B.σ F q r.n ((B.mat k x y r.n).mulVec (delta z r) j) := by
  let d := B.canvas.window pens B.a k (B.rows hy)
  have g := MatBound.run (c := B.coords) (c' := d) h hz
  have e := BB.pairs_exact d g valid
  simp only [delta_run] at e
  exact e

variable {p : Pole} {w : Weight}

lemma precision (L : Site F pens) (focus : L.pt k = x) (ad : L.Admits p w (B.a k))
    {t ε : ℝ} (ht : t ≤ B.a k) (he : 0 < ε) (hy : 0 ≤ t-ε)
    {I : Index} {z : B.Lists I} (hz : B.Fits p z)
    (m : In (B.read p z) ((B.table L k ad).score.level t)) :
    ∀ᶠ r in pairs B.σ I, ∀ j,
      L.S.abs ((B.mat k x (t-ε) r.n).mulVec (delta z r) j) ≤
        exp (mag r.n * -(w.val * (ε/2))) := by
  subst x
  filter_upwards [B.pairs_value L k ad hz m ht (sub_lt_self _ (half_pos he)),
    (pairs_tendsto _ I).eventually (B.eventually_dvd L)] with r hv hn j
  obtain ⟨a,eq⟩ := B.entry k (L.pt k) (t-ε) r.n (delta z r) j
  rw [eq]
  refine ((Site.single_iff hn (Canvas.pure_inflate _ _ _) k w _).mp hv _ a).trans
    (exp_le_exp.mpr ?_)
  have le : (j.1.val:ℝ) ≤ mag r.n * (t-ε) := by
    rw [cast_mag]
    exact (Nat.cast_le.mpr (Nat.le_of_lt_succ j.1.isLt)).trans (Nat.floor_le (by positivity))
  linear_combination mul_le_mul_of_nonneg_left le w.property.1.le

omit [Fintype K] [DecidableEq K] in
private lemma same (S : Spot F) (v : AbsPlace) (m : Sum.inl v ∈ S.cell.set)
    {a : Qbar} (ha : a ∈ F.toIntermediateField) :
    v.abs a = S.abs a := by
  have e : v.res F = S.place := by simpa [Spot.cell] using m
  let z : F := ⟨a,ha⟩
  change v.abs z = S.w.abs z
  rw [AbsPlace.abs_coe, AbsPlace.abs_coe,e,S.res]

/-- A finite backstop works over all field enlargements. -/
public lemma back {x} (good : (pens k).GoodPoint x F) {A : Set (Site F pens)}
    (h : Abundant k x A) {ε : ℝ} (he : 0 < ε) :
    ∃ s : Finset (Site F pens), (∀ L ∈ s, L ∈ A) ∧ s.Nonempty ∧
      ∀ {F' : Level} (_ : F ≤ F') (spare : Spare F' pens) (T : ∀ L : s, Tower L.val F')
        (ad : ∀ L i, ((T L).lift i).Admits p w (B.a k)) (t : ℝ),
      (⨅ L, ⨅ i, ((B.change spare).table ((T L).lift i) k (ad L i)).score.level t) ≤
        ((B.change spare).jet p k x).level (t-ε) := by
  obtain ⟨q,v,g⟩ := B.envelope k p good
  obtain ⟨s,hs,ne,finish⟩ := stop h (mul_pos w.property.1 (half_pos he)) v
  refine ⟨s,hs,ne,?_⟩
  intro F' le spare T ad t
  let C := B.change spare
  let := B.arith k
  have good' := good.mono le
  rcases le_or_gt t (B.a k) with ht|ht
  swap
  · let L : s := ⟨_,ne.choose_spec⟩
    refine iInf₂_le_of_le L (Classical.ofNonempty) ?_
    exact (Table.bot _ ht).trans_le bot_le
  rcases le_total (t-ε) 0 with hy|hy
  · refine le_top.trans ((Canvas.jetScore_zero (base_valid F' p) good').symm.trans_le ?_)
    exact (C.jet p k x).antitone hy
  have matOK : MatBound C.σ F' (q-base p) (C.mat k x (t-ε)) := by
    have a := g (t-ε) hy ((sub_lt_self _ he).le.trans ht)
    exact ⟨a.mem.mono fun _ hn i ↦ le (hn i),a.point,a.outside⟩
  apply le_of_in
  intro I e m
  obtain ⟨z,hz,rfl⟩ := C.surj e
  simp only [in_iInf] at m
  apply (C.jet_test k hz good' _).mpr
  have pt (L : s) (i) : ((T L).lift i).pt k = x := by
    rw [(T L).pt]
    exact h.focus L (hs L L.property)
  filter_upwards [C.global k (v.mono le) hy matOK hz,
    eventually_all.mpr (fun L ↦ eventually_all.mpr
      (fun i ↦ C.precision k _ (pt L i) (ad L i) ht he hy hz (m L i)))] with r cost high
  apply (Canvas.vanish_matrix ..).mpr
  funext j
  apply finish (show 0 < (mag r.n:ℝ) from Rat.cast_pos.mpr (mag_pos _))
  · rw [cast_mag]
    exact (cost j).2
  · intro l hl v m
    let L : s := ⟨l,hl⟩
    obtain ⟨i,e⟩ := ((T L).cover _).mp m
    exact (same _ v e (cost j).1).trans_le (high L i j)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Scene
