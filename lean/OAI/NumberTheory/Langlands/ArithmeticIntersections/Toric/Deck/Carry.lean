module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck.Tile
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Axis.Mesh

/-!
# Mesh approximations

Coordinate staircases are direct sums, globally and locally. Every
coordinate lower set is also a direct sum along a fixed mesh
(possibly with more complicated components).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck
open Axis First _root_.NumberField
open scoped Ac

open Axis.Mesh

variable {g : ℕ} {τ : PlaceTower} {F : GField}

structure Drop (a : Vec g) (h : ℝ) (f : Vec g → ℝ) : Prop where
  anti {y z} : Depth a y → Depth a z → y ≤ z → f z ≤ f y
  cap {y} : Depth a y → f y ≤ h

def stair (M : Press g τ) (W : Width g) (a : Vec g) (c : F.G) (I : Band) (P : Mark g)
    (m : ℕ) (f : Vec g → ℝ) : Cut M W a F :=
  ⨆ j : Mesh.Grid g m, tile M W a c I P (f (hi a j)) (hi a j)

variable {M : Press g τ} {W : Width g} {a : Vec g} {c : F.G} {I : Band} {h : ℝ} {P : Mark g}
  {m : ℕ} {f : Vec g → ℝ}

/-! ## Mesh array -/

abbrev cell (F : GField) (a : Vec g) (j : Mesh.Grid g m) : Coeff F (Mesh.span m a) a :=
  padIn F a (Mesh.span m a) (lo a j)

lemma cell_bound {j : Mesh.Grid g m} : Bound (cell F a j) 0 :=
  bound_pad _

lemma hi_depth (ha : Pos a) (j : Mesh.Grid g m) : Depth a (hi a j) :=
  ⟨hi_pos ha j, hi_le ha j⟩

def mesh (W : Width g) (F : GField) (ha : Pos a) (m : ℕ) :
    Bus (Mesh.Grid g m) (Page W (Mesh.span m a) F) (Page W a F) where
  leg j := row W W (cell F a j)
  out j := row W W (tr (cell F a j))
  same j := by
    rw [row_cmul _ _ (tall_same (bound_tr cell_bound)), ← row_one]
    exact row_congr _ _ (win_inv ha j _)
  diff {i j} ne := by
    rw [row_cmul _ _ (tall_same (bound_tr cell_bound))]
    exact (row_congr (A' := 0) _ _ (orth ha _ ne)).trans (map_zero _)

abbrev array (M : Press g τ) (W : Width g) (F : GField) (ha : Pos a) (m : ℕ) :=
  (mesh W F ha m).map M.gen

lemma total_rank :
    rk (⊤ : Cut M W a F) = area a * F.d * W.w :=
  M.mass ..

lemma array_full (ha : Pos a) :
    (array M W F ha m).fill Finset.univ (fun _ => ⊤) = ⊤ := by
  refine eq_rank le_top ?_
  rw [Bus.rank_fill, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    total_rank, total_rank, ← mul_assoc, ← mul_assoc, area_span ha]

lemma array_test (ha : Pos a) (u : Mesh.Grid g m → Cut M W (Mesh.span m a) F)
    {x : Cut M W a F} (hx : ∀ j, ((array M W F ha m).out j).push x ≤ u j) :
    x ≤ (array M W F ha m).fill Finset.univ u :=
  Bus.test _ _ _ _ (le_top.trans (array_full ha).ge) (fun i _ => hx i)

open scoped Matrix
section
variable {y z : Vec g} [Powered M]

omit [Powered M] in
lemma coord_tile_eq (hy : Pos y) :
    tile M W a c I zeroMark h y = span M W (profile c I h) (padIn F a y 0) := by
  rw [tile_eq hy]
  apply span_congr
  exact .of_forall fun n => by
    rw [actual_zero, Rmat, rows, T_zeroMark, Matrix.mul_one]


lemma coord_support {A : Coeff F z a} (ha : Safe A) (hy : Depth a y) (e : Fits W F I h)
    (s : ∀ᶠ n in U.f, ∀ i (k : Slot a n), A n i k ≠ 0 → Low k y) :
    span M W (profile c I h) A ≤ tile M W a c I zeroMark h y :=
  span_le_tile (zeroMark_over F) hy e ha (s.mono fun _ hs _ _ he => by
    rw [actual_zero, D_zeroMark, Matrix.mul_one] at he
    exact hs _ _ he)

lemma leg_rect (ha : Pos a) (e : Fits W F I h) (j : Mesh.Grid g m) :
    ((array M W F ha m).leg j).push (rect M W (Mesh.span m a) c I h) ≤
      tile M W a c I zeroMark h (hi a j) := by
  refine le_trans (send_span (A := cell F a j) (tall_same cell_bound))
    (coord_support (safe_pad _) (hi_depth ha j) e ?_)
  exact (low_iff ha j j).mono fun _ hu _ _ hk => (hu _ (ins_in hk)).mpr le_rfl

lemma out_disjoint (ha : Pos a) (e : Fits W F I h)
    {j k : Mesh.Grid g m} (ne : ¬ j ≤ k) :
    ((array M W F ha m).out j).push (tile M W a c I zeroMark h (hi a k)) = ⊥ := by
  change (M.gen.map (row W W (tr (cell F a j)))).push _ = _
  rw [coord_tile_eq (hi_pos ha k), push_span e.loaded (safe_pad _)
    (tall_same (bound_tr cell_bound))]
  refine (span_congr ?_).trans span_zero
  refine (low_iff ha j k).mono fun n hu => ?_
  ext i x : 1
  rw [cmul_apply, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun p _ => ?_
  by_contra hp
  obtain ⟨hk,hj⟩ := mul_ne_zero_iff.mp hp
  exact ne ((hu p (ins_in hj)).mp (in_zero_iff.mp (ins_in hk)))

lemma out_rect (ha : Pos a) (j : Mesh.Grid g m) :
    ((array M W F ha m).out j).push (rect M W a c I h) ≤
      rect M W (Mesh.span m a) c I h :=
  push_slot profile_step (tall_same (bound_tr cell_bound))

lemma array_rect (ha : Pos a) :
    (array M W F ha m).fill Finset.univ
      (fun _ => rect M W (Mesh.span m a) c I h) =
        rect M W a c I h :=
  le_antisymm
    (Finset.sup_le fun _ _ => push_slot profile_step (tall_same cell_bound))
    (array_test ha _ (out_rect ha))

lemma stable_tile (ha : Pos a) (j : Mesh.Grid g m) (e : Fits W F I h) (hy : Depth a y) :
    ((array M W F ha m).leg j).push
        (((array M W F ha m).out j).push (tile M W a c I zeroMark h y)) ≤
      tile M W a c I zeroMark h y := by
  classical
  change (M.gen.map (row W W (cell F a j))).push
      ((M.gen.map (row W W (tr (cell F a j)))).push _) ≤ _
  have tl := tall_same (W := W) (A := cell F a j) cell_bound
  have tb := (tall_same (bound_tr (cell_bound (j := j)))).mul tl
  rw [← send_seq, row_cmul _ _ tl]
  conv_lhs => rw [coord_tile_eq hy.pos, push_span e.loaded (safe_pad _) tb]
  refine coord_support ((safe_pad _).mul tb.safe) hy e ?_
  refine .of_forall fun n i k hk => ?_
  rw [cmul_apply, cmul_apply, tr_apply] at hk
  unfold cell padIn at hk
  rw [ins_cols, Matrix.mul_diagonal] at hk
  exact in_zero_iff.mp (ins_in (mul_ne_zero_iff.mp hk).1)

lemma Drop.fits (p : Drop a h f) (e : Fits W F I h) (d : Depth a y) :
    Fits W F I (f y) :=
  e.mono (p.cap d)

lemma Drop.hi (p : Drop a h f) (e : Fits W F I h) (ha : Pos a)
    (j : Mesh.Grid g m) : Fits W F I (f (hi a j)) :=
  p.fits e (hi_depth ha j)

lemma array_low (ha : Pos a) (e : Fits W F I h) (p : Drop a h f) (m : ℕ) :
    let x := low M W a c I zeroMark f
    x = (array M W F ha m).fill Finset.univ
      (fun j => ((array M W F ha m).out j).push x) := by
  exact Bus.of_full _ _ (array_full ha) _ (fun j _ =>
    Mor.push_le_iff.mpr (Mor.push_le_iff.mpr (low_le.mpr fun y hy t ht hl =>
      Mor.push_le_iff.mp (Mor.push_le_iff.mp
        ((stable_tile ha j ((p.fits e hy).mono hl.le) hy).trans (tile_le_low hy ht hl))))))

lemma stair_array (ha : Pos a) (e : Fits W F I h) (p : Drop a h f) :
    stair M W a c I zeroMark m f = (array M W F ha m).fill Finset.univ
      (fun j => rect M W (Mesh.span m a) c I (f (hi a j))) := by
  refine le_antisymm (iSup_le fun k => array_test ha _ (fun j => ?_))
    (Finset.sup_le fun j _ => le_iSup_of_le j (leg_rect ha (p.hi e ha j) _))
  by_cases ne : j ≤ k
  · exact le_trans (Mor.push_mono _ tile_le_rect)
      ((out_rect ha j).trans (rect_mono le_rfl
        (p.anti (hi_depth ha j) (hi_depth ha k) (hi_mono ha ne))))
  · rw [out_disjoint ha (p.hi e ha k) ne]
    exact bot_le

end

/-! ## Limit -/

variable [Powered M]
open Filter _root_.Topology

lemma stair_le (ha : Pos a) (hp : Over F P) (e : Fits W F I h) (p : Drop a h f) :
    stair M W a c I P m f ≤ low M W a c I P f :=
  iSup_le fun j => tile_closed hp (p.hi e ha j) (hi_depth ha j) le_rfl

private lemma squeeze {L : Type} [CompleteLattice L] [Ranked L] [RankCC L]
    [MetricSpace L] [RankMetric L] {f : ℕ → L} {x : L}
    (e : ∀ n, f n ≤ x) (h : x ≤ ⨆ m, ⨅ n ≥ m, f n) :
    Tendsto f atTop (𝓝 x) := by
  let g (m) := ⨅ n ≥ m, f n
  have ge (n) : g n ≤ f n := iInf₂_le_of_le n le_rfl le_rfl
  have he : (⨆ m, g m) = x :=
    le_antisymm (iSup_le fun m => (ge m).trans (e m)) h
  let := RankMetric.supConvergenceClass L
  have ht : Tendsto g atTop (𝓝 x) := he ▸ tendsto_atTop_iSup
    (fun _ _ le => le_iInf₂ fun n hn => iInf₂_le_of_le n (le.trans hn) le_rfl)
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
    (fun n => ?_) (tendsto_iff_dist_tendsto_zero.mp ht))
  rw [dist_eq_rdist, dist_eq_rdist, rdist_of_le (e _), rdist_of_le ((ge _).trans (e _))]
  gcongr
  exact rk_mono (ge n)

lemma stair_limit (ha : Pos a) (hp : Over F P) (e : Fits W F I h) (p : Drop a h f) :
    Tendsto (fun m => stair M W a c I P m f) atTop (𝓝 (low M W a c I P f)) := by
  refine squeeze (fun _ => stair_le ha hp e p) (low_le.mpr fun y dy u _ eu =>
    tile_dense hp ((p.fits e dy).mono eu.le) dy.le (fun t z _ et dz ez => ?_))
  obtain ⟨m,g⟩ := eventually_atTop.mp (Mesh.dense ha dz.le dy.le ez)
  refine le_iSup_of_le m (le_iInf₂ fun n hn => ?_)
  obtain ⟨j,l,r⟩ := g n hn
  exact le_iSup_of_le j <|
    (tile_base le_rfl ((et.trans eu).le.trans (p.anti (hi_depth ha j) dy r))).trans
      (tile_mono hp (p.hi e ha j) l (hi_le ha j))

/-! ## Lattice operations -/

variable {q : Vec g → ℝ}

lemma Drop.sup (p : Drop a h f) (r : Drop a h q) : Drop a h (f ⊔ q) :=
  ⟨fun d d' e => sup_le_sup (p.anti d d' e) (r.anti d d' e),
   fun d => sup_le (p.cap d) (r.cap d)⟩

lemma Drop.inf (p : Drop a h f) (r : Drop a h q) : Drop a h (f ⊓ q) :=
  ⟨fun d d' e => inf_le_inf (p.anti d d' e) (r.anti d d' e),
   fun d => inf_le_left.trans (p.cap d)⟩

lemma stair_sup :
    stair M W a c I P m (f ⊔ q) =
      stair M W a c I P m f ⊔ stair M W a c I P m q := by
  rw [stair, stair, stair, ← iSup_sup_eq]
  refine iSup_congr fun i => ?_
  rw [Pi.sup_apply, Monotone.map_sup (f := fun h => tile M W a c I P h (hi a i))
    (fun _ _ => tile_base le_rfl)]

lemma array_inf (ha : Pos a) (e : Fits W F I h) (p : Drop a h f) (pq : Drop a h q) :
    stair M W a c I zeroMark m (f ⊓ q) =
      stair M W a c I zeroMark m f ⊓ stair M W a c I zeroMark m q := by
  rw [stair_array ha e (p.inf pq), stair_array ha e p, stair_array ha e pq, ← Bus.fill_inf]
  exact congrArg _ (funext fun j =>
    Monotone.map_inf (f := rect M W (Mesh.span m a) c I)
      (fun _ _ => rect_mono le_rfl) ..)

lemma array_sp (r : Glass τ F) (ha : Pos a) (e : Fits W F I h) (p : Drop a h f) :
    r.sp (stair M W a c I zeroMark m f) =
      ⨆ j : Mesh.Grid g m, r.sp (tile M W a c I zeroMark (f (hi a j)) (hi a j)) := by
  refine le_antisymm ?_ (iSup_le fun j => r.mono (le_iSup_of_le j le_rfl))
  rw [stair_array ha e p, array, Bus.sp_fill]
  exact Finset.sup_le fun j _ => le_iSup_of_le j (r.push_le (leg_rect ha (p.hi e ha j) j))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck

/-!
## Changing frames, lattice identities
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck
open Axis First _root_.NumberField
open scoped Ac

variable {g : ℕ} {τ : PlaceTower} {F : GField}
variable {M : Press g τ} {W : Width g} {a : Vec g} {c : F.G} {I : Band} {h : ℝ} {P : Mark g}

lemma push_iSup {C : Ac} [Abel C] [Measured C] [LengthComplete C]
    {X Y : C} (f : Mor X Y) {ι : Sort*} (A : ι → Sb X) :
    f.push (⨆ i, A i) = ⨆ i, f.push (A i) :=
  f.gc.l_iSup

structure Carries (M : Press g τ) {V W : Width g}
    (w : Mor (Page V a F) (Page W a F)) (c : F.G) (I : Band) (P Q : Mark g) (h : ℝ) :
    Prop where
  tile {t y} : t ≤ h → Depth a y →
    (M.gen.map w).push (tile M V a c I P t y) = tile M W a c I Q t y

variable {V : Width g} {Q : Mark g} {w : Mor (Page V a F) (Page W a F)}
  {f q : Vec g → ℝ} {m : ℕ}

lemma Carries.stair (ha : Pos a) (l : Carries M w c I P Q h) (p : Drop a h f) :
    (M.gen.map w).push (stair M V a c I P m f) = stair M W a c I Q m f := by
  rw [Deck.stair, push_iSup]
  exact iSup_congr fun j => l.tile (p.cap (hi_depth ha j)) (hi_depth ha j)

lemma Carries.low (l : Carries M w c I P Q h) (p : Drop a h f) :
    (M.gen.map w).push (low M V a c I P f) = low M W a c I Q f := by
  simp only [Deck.low,push_iSup]
  exact iSup_congr fun _ => iSup_congr fun d => iSup_congr fun _ => iSup_congr fun eu =>
    l.tile (eu.2.le.trans (p.cap d)) d

variable [Powered M]

lemma carry_rad (hp : Over F P) (e : Fits W F I h)
    {j} (hj : Mixed.Hop V.w W.w j) :
    Carries M (rad F (axes a) V W j) c I P P h where
  tile le d := by
    rw [tile_eq d.pos, tile_eq d.pos]
    exact rad_span (e.mono le).loaded (safe_R (actual_over hp c) d) hj

lemma carry_T (e : Fits W F I h)
    (ht : Tall V W (Tmat F (actual c P) a)) :
    Carries M (row V W (Tmat F (actual c P) a)) c I zeroMark P h where
  tile le d := by
    rw [coord_tile_eq d.pos, tile_eq d.pos]
    exact push_span (e.mono le).loaded (safe_pad _) ht

lemma carry_D (hp : Over F P) (e : Fits W F I h)
    (ht : Tall V W (Dmat F (actual c P) a)) :
    Carries M (row V W (Dmat F (actual c P) a)) c I P zeroMark h where
  tile le d := by
    rw [coord_tile_eq d.pos, tile_eq d.pos,
      push_span (e.mono le).loaded (safe_R (actual_over hp c) d) ht]
    exact span_congr (.of_forall fun _ => rows_D (actual_over hp c))

lemma stair_rect (ha : Pos a) (p : Drop a h f) :
    stair M W a c I P m f ≤ rect M W a c I h :=
  iSup_le fun j => tile_le_rect.trans (rect_mono le_rfl (p.cap (hi_depth ha j)))

lemma low_rect (p : Drop a h f) :
    low M W a c I P f ≤ rect M W a c I h :=
  low_le.mpr fun _ d _ _ eu =>
    tile_le_rect.trans (rect_mono le_rfl (eu.le.trans (p.cap d)))

lemma from_coord (ha : Pos a) (hp : Over F P) (e : Fits W F I h) :
    ∃ (V : Width g) (_ : Fits V F I h) (w : Mor (Page V a F) (Page W a F)),
      Carries M w c I zeroMark P h ∧
      Sharp (M.gen.map w) (rect M V a c I h) ∧
      ∀ r : Glass τ F, Sharp (r.seg M w) (r.sp (rect M V a c I h)) := by
  have p := actual_over hp c
  obtain ⟨V,ht⟩ := ((safe_T p ha).tall W).exists
  exact ⟨V,e.wider ht.1,_,carry_T e ht,
    (split_T p).sharp e.loaded ht, fun r =>
      local_sharp r e.loaded ht ((split_T p).plenty r)⟩

lemma stair_inf (ha : Pos a) (hp : Over F P) (e : Fits W F I h)
    (p : Drop a h f) (pq : Drop a h q) :
    stair M W a c I P m (f ⊓ q) =
      stair M W a c I P m f ⊓ stair M W a c I P m q := by
  obtain ⟨V,ev,w,l,s,_⟩ := from_coord (M := M) (c := c) ha hp e
  rw [← l.stair ha (p.inf pq), array_inf ha ev p pq,
    s.push_inf (stair_rect ha p) (stair_rect ha pq),
    l.stair ha p, l.stair ha pq]

lemma low_inf (ha : Pos a) (hp : Over F P) (e : Fits W F I h)
    (p : Drop a h f) (pq : Drop a h q) :
    low M W a c I P (f ⊓ q) =
      low M W a c I P f ⊓ low M W a c I P q := by
  let := RankMetric.topologicalLattice (Cut M W a F)
  refine tendsto_nhds_unique (stair_limit ha hp e (p.inf pq)) ?_
  simp_rw [stair_inf ha hp e p pq]
  exact (stair_limit ha hp e p).inf_nhds (stair_limit ha hp e pq)

open Axis.Mesh

lemma stair_sp (r : Glass τ F) (ha : Pos a) (hp : Over F P) (e : Fits W F I h)
    (p : Drop a h f) :
    r.sp (stair M W a c I P m f) =
      ⨆ j : Mesh.Grid g m, r.sp (tile M W a c I P (f (hi a j)) (hi a j)) := by
  obtain ⟨V,ev,w,l,_,s⟩ := from_coord (M := M) (c := c) ha hp e
  refine le_antisymm ?_ (iSup_le fun j => r.mono (le_iSup_of_le j le_rfl))
  rw [← l.stair ha p, r.sp_send ((s r).mono (r.mono (stair_rect ha p))),
    array_sp r ha ev p, push_iSup]
  exact iSup_mono fun j => r.push_le (l.tile (p.cap (hi_depth ha j)) (hi_depth ha j)).le

lemma tile_sp_age (r : Glass τ F) (hp : Over F P) (e : Fits W F I h)
    {y} (dy : Depth a y) :
    r.sp (tile M W a c I P h y) =
      ⨆ t, ⨆ _ : 0 < t ∧ t < h, r.sp (tile M W a c I P t y) := by
  refine (eq_rank
    (iSup₂_le fun _ et => r.mono (tile_base le_rfl et.2.le)) ?_).symm
  rcases le_or_gt h 0 with hh|hh
  · rw [tile_bot hh, r.sp_bot]
    exact rk_mono bot_le
  rw [r.rk_sp, tile_rank hp dy.le e]
  let ht : Filter.Tendsto (fun t : ℝ => t) (nhdsWithin h (Set.Iio h)) (nhds h) :=
    nhdsWithin_le_nhds
  refine le_of_tendsto ((((ht.max tendsto_const_nhds).mul_const _).const_mul _).const_mul _) ?_
  filter_upwards [Ioo_mem_nhdsLT hh] with t et
  have hr := (r.rk_sp (tile M W a c I P t y)).trans
    (congrArg _ (tile_rank hp dy.le (e.mono et.2.le)))
  exact hr.ge.trans (rk_mono (le_iSup₂_of_le t et le_rfl))

attribute [local instance] RankMetric.orderClosedTopology

lemma low_sp (r : Glass τ F) (ha : Pos a) (hp : Over F P) (e : Fits W F I h)
    (p : Drop a h f) :
    r.sp (low M W a c I P f) =
      ⨆ y, ⨆ _ : Depth a y, ⨆ u, ⨆ _ : 0 < u ∧ u < f y,
        r.sp (tile M W a c I P u y) := by
  refine le_antisymm ?_ (iSup₂_le fun _ dy => iSup₂_le fun _ hu =>
    r.mono (tile_le_low dy hu.1 hu.2))
  refine le_of_tendsto (r.continuous_sp.continuousAt.tendsto.comp (stair_limit ha hp e p)) ?_
  refine .of_forall fun m => ?_
  rw [Function.comp_apply, stair_sp r ha hp e p]
  exact iSup_le fun j =>
    le_iSup₂_of_le _ (hi_depth ha j) (tile_sp_age r hp (p.hi e ha j) (hi_depth ha j)).le


lemma sp_stair_sup (r : Glass τ F) (ha : Pos a) (hp : Over F P) (e : Fits W F I h)
    (p : Drop a h f) (pq : Drop a h q) :
    r.sp (stair M W a c I P m f ⊔ stair M W a c I P m q) =
      r.sp (stair M W a c I P m f) ⊔ r.sp (stair M W a c I P m q) := by
  rw [← stair_sup, stair_sp r ha hp e (p.sup pq),
    stair_sp r ha hp e p, stair_sp r ha hp e pq, ← iSup_sup_eq]
  exact iSup_congr fun j =>
    Monotone.map_sup (f := fun h => r.sp (tile M W a c I P h (hi a j)))
      (fun _ _ le => r.mono (tile_base le_rfl le)) ..


/-- Rank does not depend on mark or width. -/
lemma low_rank_eq (ha : Pos a) (hp : Over F P) (hq : Over F Q)
    (e : Fits W F I h) (ev : Fits V F I h) (p : Drop a h f) :
    rk (low M W a c I P f) = rk (low M V a c I Q f) := by
  have key (P : Mark g) (hp : Over F P) (W : Width g) (e : Fits W F I h) :
      ∀ᶠ Z in broad g, rk (low M W a c I P f) = rk (low M Z a c I zeroMark f) := by
    have h' := actual_over hp c
    filter_upwards [(safe_T h' ha).tall W] with Z ht
    rw [← (carry_T e ht).low p]
    exact (((split_T h').sharp e.loaded ht).mono (low_rect p)).rk_push
  obtain ⟨_,e₁,e₂⟩ := ((key P hp W e).and (key Q hq V ev)).exists
  exact e₁.trans e₂.symm

/-! ## Common lower sets -/

def coneFn (k : Vec g) (h : ℝ) (y : Vec g) := h - k ⬝ᵥ y

lemma drop_cone {k : Vec g} (hk : 0 ≤ k) : Drop a h (coneFn k h) where
  anti _ _ le := by
    apply sub_le_sub le_rfl
    exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (le i) (hk i))
  cap d := sub_le_self _ (d.dot hk)

lemma Drop.mono (p : Drop a h f) {t} (le : h ≤ t) : Drop a t f :=
  ⟨p.anti, fun d => (p.cap d).trans le⟩

open Classical in
def boxFn (b : Vec g) (h : ℝ) (y : Vec g) := if y ≤ b then h else min h 0

lemma drop_box {b : Vec g} : Drop a h (boxFn b h) where
  anti _ _ le := by
    unfold boxFn
    split
    · rw [ite_eq_left (le.trans ‹_›)]
    · split
      · exact min_le_left ..
      · exact le_rfl
  cap _ := by unfold boxFn; split; exact le_rfl; exact min_le_left ..

lemma low_box (hp : Over F P) (e : Fits W F I h) {b} (hb : b ≤ a) :
    low M W a c I P (boxFn b h) = tile M W a c I P h b := by
  apply le_antisymm
  · refine low_le.mpr fun y _ t ht le => ?_
    unfold boxFn at le
    split at le
    · exact (tile_base le_rfl le.le).trans (tile_mono hp e ‹_› hb)
    · exact ((lt_min_iff.mp le).2.not_ge ht.le).elim
  · by_cases d : Pos b
    · exact tile_closed hp e ⟨d,hb⟩ (by simp [boxFn])
    · rw [tile_empty d]; exact bot_le

lemma tile_inf (ha : Pos a) (hp : Over F P) (e : Fits W F I h)
    {b d} (hb : b ≤ a) (hd : d ≤ a) :
    tile M W a c I P h b ⊓ tile M W a c I P h d = tile M W a c I P h (b ⊓ d) := by
  rw [← low_box hp e hb, ← low_box hp e hd,
    ← low_inf ha hp e drop_box drop_box,
    ← low_box hp e (inf_le_left.trans hb)]
  refine congrArg _ (funext fun y => ?_)
  by_cases e₁ : y ≤ b <;> by_cases e₂ : y ≤ d <;> simp [boxFn,e₁,e₂]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck
