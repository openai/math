module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.ScallopsBank
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Shore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.ScallopsBuoy

/-!
# Reading D footprints across scales

Static part of short-chord footprint geometry in a D year. Render
the aperture/height margin scores, pass to approximate inequalities,
study release and drift. See ADS `dann`, coverage.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Vintage.Bank

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc

-- Common parameters within this implementation of Scallops.

set_option linter.unusedSectionVars false

open T.Glide DSL Set Signals Scallop

variable [Request] [Design] [Forecast] [Widget] [Zoom]
  [Locate] [ArcTheory]
  {v : Vintage}

open scoped Shore

variable (b : v.Bank) {k : Row} {s : Bool} {x y z : K}

def gap (k : Row) (s : Bool) :=
  if s then (b.comb k).hull v.ann else (b.comb k).gap

def chart : Scallop.Chart K :=
  ⟨v.ann,v.dial,bend v.ann,apGap v.ann,b.gap⟩

open Viewfinder

def image : Sounding := fun s j => see v.ann (fun p => b.chart.panel s j p.1 p.2)

/-! ## Invariance -/

structure Flip (y z : K) : Prop where
  bend : bend v.ann y = bend v.ann z
  ap : apGap v.ann y = apGap v.ann z
  comb (k : Row) : (b.comb k).gap y = (b.comb k).gap z

include b

theorem posts : Posts v.ann := (b.grid .low).posts

theorem turn (y) {t} (h : Turn t) : b.Flip (y + v.ann.a*t) y :=
  ⟨(Locate.bend_ok b.fresh.regular).turn _ h,b.posts.turn _ h,fun _ => (b.grid _).turn _ h⟩

theorem rev (y) : b.Flip (-y) y :=
  ⟨(Locate.bend_ok b.fresh.regular).rev _,b.posts.rev _,fun _ => (b.grid _).rev _⟩

namespace Flip

variable {b} (h : b.Flip y z)
include h

theorem air : b.chart.air k y = b.chart.air k z := by
  unfold Chart.air
  rw [show b.chart.doorGap y = b.chart.doorGap z from h.ap]

theorem height {g} : b.chart.height k x y g = b.chart.height k x z g := by
  unfold Chart.height Chart.κ
  rw [show b.chart.curvature y = b.chart.curvature z from h.bend]

theorem gap : b.chart.gap k s y = b.chart.gap k s z := by
  change b.gap k s y = b.gap k s z
  cases s
  · exact h.comb k
  · simp only [Bank.gap, ite_true, Comb.hull,h.ap]

theorem score : b.chart.score s k x y = b.chart.score s k x z := by
  unfold Chart.score Chart.top
  rw [h.air,h.height,h.gap]

theorem panel {j} : b.chart.panel s j x y = b.chart.panel s j x z := by
  simp only [Chart.panel,h.score]

end Flip

theorem seam (s j) : Seam v.ann (fun p => b.chart.panel s j p.1 p.2) :=
  fun _ _ _ h => (b.turn _ h).panel

theorem orient : b.chart.a.orient = -1 ∨ b.chart.a.orient = 1 := by
  change v.ann.orient = _ ∨ v.ann.orient = _
  rw [b.fresh.orient]
  split
  · left; rfl
  · right; rfl

theorem present :
    k.Present v.ann ↔ ¬(k = .lip ∧ 0 ≤ b.chart.a.orient) := by
  change (k = .lip → b.chart.a.orient = -1) ↔ _
  rcases b.orient with h|h <;> rw [h] <;> norm_num

omit b in
theorem unit_eq : (Scallop.unit : K) = fuzz := one_div _

theorem κ_range (y) : b.chart.κ y ∈ Icc 0.499 0.501 := by
  dsimp only [Chart.κ,clamp]
  exact ⟨le_max_left .., max_le (by norm_num) (min_le_left ..)⟩

theorem κ_pos (y) : 0 < b.chart.κ y := lt_of_lt_of_le (by norm_num) (b.κ_range y).1

theorem height (k x y g) :
    b.chart.height k x y g =
    max (-0.25) (x / v.span k) + b.chart.κ y * (g / v.len k)^2 := rfl

theorem depth_le (k x y g) : x / v.span k ≤ b.chart.height k x y g :=
  (le_max_right ..).trans (le_add_of_nonneg_right
    (mul_nonneg (b.κ_pos _).le (sq_nonneg _)))

/-! ## Score maxima -/

variable {j : ℤ}

theorem le_panel (h : k.tier ≤ j) :
    b.chart.score s k x y ≤ b.chart.panel s j x y :=
  Finset.le_sup'_of_le _ (Finset.mem_univ k) (by rw [ite_eq_left h])

theorem panel_case (s j x y) :
    b.chart.panel s j x y = -20 ∨
    ∃ k : Row, k.tier ≤ j ∧ b.chart.panel s j x y = b.chart.score s k x y := by
  generalize h : b.chart.panel s j x y = r
  unfold Chart.panel at h
  obtain ⟨k,_,h⟩ := (show ∃ k ∈ Finset.univ, r = if k.tier ≤ j then b.chart.score s k x y else -20
    by rw [← h]; exact Finset.exists_mem_eq_sup' _ _)
  split at h
  · exact Or.inr ⟨k,‹_›,h⟩
  · exact Or.inl h

theorem score_range : b.chart.score s k x y ∈ Icc (-20) 20 := by
  unfold Chart.score
  split
  · exact ⟨le_rfl,by norm_num⟩
  · exact ⟨le_max_left ..,max_le (by norm_num) (min_le_left ..)⟩

theorem panel_range : b.chart.panel s j x y ∈ Icc (-20) 20 := by
  rcases b.panel_case s j x y with h | ⟨_,_,h⟩
  · rw [h]
    exact ⟨le_rfl,by norm_num⟩
  · rw [h]
    exact b.score_range

theorem panel_mono {i : ℤ} (h : ∀ k : Row, k.tier ≤ i → k.tier ≤ j) :
    b.chart.panel s i x y ≤ b.chart.panel s j x y := by
  rcases b.panel_case s i x y with e | ⟨k,d,e⟩
  · rw [e]
    exact b.panel_range.1
  · rw [e]
    exact b.le_panel (h k d)

theorem panel_bottom (h : j < 0) : b.chart.panel s j x y = -20 := by
  rcases b.panel_case s j x y with e | ⟨k,d,_⟩
  · exact e
  · exact (h.not_ge (k.tier_range.1.trans d)).elim

theorem extent : b.chart.panel s j x y ≠ -20 → |x| ≤ 1.5*v.span .high := by
  rcases b.panel_case s j x y with e | ⟨k,d,e⟩
  · exact fun h => (h e).elim
  rw [e,Chart.score]
  split
  · exact fun h => (h rfl).elim
  intro g
  have h := lt_of_le_of_ne (le_max_left ..) (Ne.symm g)
  have h1 := (lt_min_iff.mp (lt_min_iff.mp ((lt_max_iff.mp h).resolve_left
    (lt_irrefl _))).2)
  have h2 := (lt_min_iff.mp h1.1).1
  rw [heightScore,unit_eq,lt_div_iff₀ fuzz_pos] at h2
  have low : -v.span .low ≤ x := by
    have q : -20 < 100*(x/v.span .low + 0.75) := h1.2
    kshore (units := [v.span_pos .low]) [q]
  have upper : x ≤ 1.5*v.span k := by
    kshore (units := [v.span_pos k]) [h2,fuzz_small,b.depth_le k x y (b.chart.gap k s y)]
  exact abs_le.mpr ⟨(neg_le_neg (((b.fresh.seq.diam_bounds .low).2).trans
    (le_mul_of_one_le_left (v.span_pos .high).le (by norm_num)))).trans low,
    upper.trans (mul_le_mul_of_nonneg_left (b.fresh.seq.diam_bounds k).2 (by norm_num))⟩

/-! ## Reading -/

open Ultra

omit b in
private theorem sci {m : ℕ} {s : Bool} {e : ℕ} :
    Reads (OfScientific.ofScientific m s e : K) (OfScientific.ofScientific m s e) := by
  have h := Reads.real (OfScientific.ofScientific m s e)
  rwa [← Rat.cast_ofScientific, map_ratCast, Rat.cast_ofScientific, Rat.cast_ofScientific] at h

omit b in
private theorem read_sup {ι : Type} (f : ι → K) (r : Hy (ι → ℝ)) (h : ∀ i, Reads (f i) (r i))
    (t : Finset ι) (ht : t.Nonempty) : Reads (t.sup' ht f) (t.sup' ht r) := by
  induction ht using Finset.Nonempty.cons_induction with
  | singleton i => simpa only [Finset.sup'_singleton] using h i
  | cons i t _ ht ih =>
    simp only [Finset.sup'_cons ht]
    exact (h i).max ih

structure Raw (r : Hy (Scallop.Chart ℝ)) : Prop where
  ann : v.ann.Link r.a
  dial : v.dial.Renders r.d
  curvature : Models b.chart.curvature r.curvature
  ap : b.chart.a.orient = -1 → Models b.chart.doorGap r.doorGap
  gaps (k : Row) : k.Present v.ann → ∀ s, Models (b.chart.gap k s) (r.gap k s)

namespace Raw

variable {b} {r : Hy (Scallop.Chart ℝ)} (p : b.Raw r)
include p

private theorem span (k) : Reads (v.span k) (k.diam r.d) := by
  cases k with
  | lip => exact .mul (.ofNat _) p.dial.a
  | low => exact .mul sci (p.dial.δ.pow _)
  | out => exact p.dial.δ.pow _
  | high => exact .mul (.div (.natCast _) (.ofNat 2) (by norm_num)) p.dial.W

private theorem edge (k : Row) :
    Reads (v.dial.edge v.ann (k.rung+10)) (r.d.edge r.a (k.rung+10)) := by
  have h : Reads (k.rung : K) k.rung := by cases k <;> exact .ofNat _
  exact ((p.ann.a.mul p.ann.door).div (.ofNat 2) (by norm_num)).sub
    ((h.add (.ofNat _)).mul p.dial.Δ)

private theorem negative : Ev (b.chart.a.orient < 0 ↔ r.a.orient < 0) := by
  have h : Reads b.chart.a.orient r.a.orient := p.ann.orient
  rcases b.orient with g|g
  · have q : b.chart.a.orient < 0 := g.trans_lt (by norm_num)
    exact (h.ev_lt .zero q).mono fun f => iff_of_true q f
  · have q : 0 < b.chart.a.orient := lt_of_lt_of_eq (by norm_num) g.symm
    exact (h.ev_pos q).mono fun f => iff_of_false q.not_gt f.not_gt

variable {i j' : Hy ℝ}

private theorem air (hy : Reads y j') : Reads (b.chart.air k y) (r.air k j') := by
  unfold Chart.air
  split
  next g =>
    refine Reads.congr ?_ (p.negative.mono fun e => (ite_eq_left (e.mp g)).symm)
    split
    next h => exact Reads.ofNat 20
    next h =>
      have ap := p.ap (b.orient.resolve_right (fun he => by rw [he] at g; norm_num at g))
      exact ((Reads.ofNat 10).mul (((p.edge k).sub (ap (mem_univ _) hy)).div
        p.dial.Δ v.slip.dial_Δ_pos.ne'))
  next g => exact (Reads.ofNat 20).congr (p.negative.mono fun e => (ite_eq_right (e.not.mp g)).symm)

private theorem height (hx : Reads x i) (hy : Reads y j') (g : k.Present v.ann) :
    Reads (heightScore (b.chart.height k x y (b.chart.gap k s y)))
      (heightScore (r.height k i j' (r.gap k s j'))) := by
  have u : Reads (Scallop.unit : K) Scallop.unit :=
    .div .one ((Reads.ofNat 2).pow _) (ne_of_gt (pow_pos (by norm_num) _))
  unfold heightScore
  refine Reads.div (.sub .one ?_) u (unit_eq.symm ▸ fuzz_pos.ne')
  exact .add (.max (.neg sci) (hx.div (p.span k) (v.span_pos k).ne'))
    (.mul (.max sci (.min sci (p.curvature (mem_univ _) hy)))
      (((p.gaps k g s (mem_univ _) hy).div (p.span k).sqrt (v.len_pos k).ne').pow _))

private theorem score (hx : Reads x i) (hy : Reads y j') :
    Reads (b.chart.score s k x y) (r.score s k i j') := by
  have h : Ev ((k = .lip ∧ 0 ≤ b.chart.a.orient) ↔ (k = .lip ∧ 0 ≤ r.a.orient)) :=
    p.negative.mono fun g => by simp only [← not_lt,g]
  unfold Chart.score
  split
  next g => exact (Reads.ofNat 20).neg.congr (h.mono fun e => (ite_eq_left (e.mp g)).symm)
  next g =>
    refine Reads.congr ?_ (h.mono fun e => (ite_eq_right (e.not.mp g)).symm)
    have f := (Reads.ofNat 100).mul ((hx.div (p.span .low) (v.span_pos .low).ne').add
      (show Reads (0.75:K) 0.75 from sci))
    exact .max (.neg (.ofNat _)) (.min (.ofNat _)
      (.min (.min (p.height hx hy (b.present.mpr g)) (p.air hy)) f))

private theorem panel (hx : Reads x i) (hy : Reads y j') :
    Reads (b.chart.panel s j x y) (r.panel s j i j') := by
  unfold Chart.panel
  apply read_sup
  intro k
  by_cases h : k.tier ≤ j
  · simp only [ite_eq_left h]; exact p.score hx hy
  · simp only [ite_eq_right h]; exact (Reads.ofNat 20).neg

end Raw

theorem scope (h : |x| ≤ 2*v.span .high) : High v.slip.annulusFee x := by
  have hp := b.fresh.valid .high
  refine (allowance (v.slip.diam_price .high).price
    (show |x| ≤ 10000*v.span .high by kshore [h])).high ?_
  change (v.pattern .high).cost < 2 * (v.pattern .high).fee
  linarith only [hp.cost_pos,hp.bend_cost,hp.room_fee]

private theorem Raw.model {r} (p : b.Raw r) :
    Models (b.image s j) (Scallop.read r.a r.d (r.panel s j) (-20)) := by
  intro X _ i h
  dsimp only [Scallop.read]
  have read : Reads (v.ann.level X) (r.a.level i) :=
    p.ann.a.mul ((p.ann.pitch (mem_univ _) h).sub p.ann.pdag)
  have span := (Reads.ofNat 2).mul (p.span .high)
  by_cases k : Ev (|r.a.level i| ≤ 2*r.d.Hdiam)
  · refine Reads.congr ?_ (k.mono fun e => (ite_eq_left e).symm)
    have tube := (safe_high b.fresh.regular (b.scope (read.abs.le span k))).tube b.fresh.regular
    obtain ⟨q,hq,pos,g⟩ := p.ann.reads_anyRaw b.fresh.regular.toRegular tube h
    have s' : Sight v.ann X (v.ann.a*q 3) := ⟨q,hq,pos,rfl⟩
    unfold image
    rw [(b.seam _ _).eval b.fresh.regular s']
    exact p.panel read (p.ann.a.mul (g.apply _))
  · have gt := ev_not.mpr k
    have a : 2*v.span .high ≤ |v.ann.level X| :=
      span.le read.abs (gt.mono fun e => le_of_not_ge e)
    have off : b.image s j X = -20 := by
      by_contra no
      kshore [b.extent no,a,v.span_pos .high]
    rw [off]
    exact (Reads.ofNat 20).neg.congr (gt.mono fun e => (ite_eq_right e).symm)

private theorem rendered :
    Flags.Renders ⟨b.image false,b.image true⟩ (Widget.flags v.hallRaw v.yearRaw) := by
  obtain ⟨a,u,c,d,g,he,ha,hu,hc,hd,hg⟩ := b.printed
  let r : Hy (Scallop.Chart ℝ) := ⟨a,u,c,d,g⟩
  have raw : b.Raw r := ⟨ha,hu,hc,hd,hg⟩
  have k : Ev (Widget.flags v.hallRaw v.yearRaw = r.flags) :=
    he.mono fun h => h.trans (print_eq ..)
  exact
    { through := fun j _ h _ g =>
        (Raw.model b raw (s:=false) (j:=j) h g).congr
          (k.mono fun e => congrArg (fun f : Flags ℝ => f.through j _) e.symm)
      envelope := fun j _ h _ g =>
        (Raw.model b raw (s:=true) (j:=j) h g).congr
          (k.mono fun e => congrArg (fun f : Flags ℝ => f.envelope j _) e.symm) }

private theorem flags_eq : v.flags = ⟨b.image false,b.image true⟩ :=
  Widget.flagsK_eq b.rendered

theorem flags_renders : v.flags.Renders (Widget.flags v.hallRaw v.yearRaw) := by
  rw [b.flags_eq]
  exact b.rendered

theorem lifts (s j) : Lifts (v.sound s j) := by
  cases s
  · exact ⟨_,b.flags_renders.through j⟩
  · exact ⟨_,b.flags_renders.envelope j⟩

theorem sound_eq : v.sound = b.image := by
  unfold Vintage.sound
  rw [b.flags_eq]
  funext s
  cases s <;> rfl

theorem read {X} (h : Sight v.ann X y) :
    v.sound s j X = b.chart.panel s j (v.ann.level X) y := by
  rw [b.sound_eq]
  exact (b.seam _ _).eval b.fresh.regular h

/-! ## Envelope thickness -/

def toll : K := 1 / 2^4080

omit b in
theorem toll_pos : 0 < toll := one_div_pos.mpr (pow_pos (by norm_num) _)

omit b in
theorem toll_fine : K.real fineness ^ 2 ≤ toll * fuzz := by
  unfold toll fineness fuzz
  rw [map_inv₀,map_pow,map_ofNat,inv_pow,← pow_mul, one_div, ← mul_inv, ← pow_add]
  exact inv_anti₀ (pow_pos (by norm_num) _) (pow_le_pow_right₀ (by norm_num) (by decide))

def Inside (k : Row) (y : K) : Prop :=
  b.gap k true y = 0

theorem inside {y} (h : b.Inside k y) : b.gap k false y ≤ (b.comb k).v / 2 :=
  (b.grid k).inside h

theorem outside {y} (h : ¬b.Inside k y) : b.gap k false y = b.gap k true y :=
  (b.grid k).outside h

theorem gap_pos (s k y) : 0 ≤ b.gap k s y := by
  have f := (b.grid k).nonneg y
  cases s
  · exact f
  · by_cases h : b.Inside k y
    · exact le_of_eq h.symm
    · rw [← b.outside h]
      exact f

theorem hull_le : b.gap k true y ≤ b.gap k false y := by
  by_cases h : b.Inside k y
  · exact le_trans (le_of_eq h) (b.gap_pos ..)
  · exact (b.outside h).symm.le

abbrev roof (s k x y) := b.chart.height k x y (b.gap k s y)

theorem roof_fee (k x y) :
    b.roof true k x y ≤ b.roof false k x y ∧
    b.roof false k x y ≤ b.roof true k x y + toll*fuzz := by
  unfold roof
  by_cases h : b.Inside k y
  · have g : b.gap k false y/v.len k ∈ Icc 0 (K.real fineness) := by
      kshore (units := [v.len_pos k]) [(b.grid k).v_bounds.2, b.inside h, b.gap_pos false k y]
    rw [height,height,show b.gap k true y = 0 from h,zero_div,zero_pow (by decide),mul_zero,add_zero]
    exact ⟨le_add_of_nonneg_right (mul_nonneg (b.κ_pos y).le (sq_nonneg _)),
      add_le_add le_rfl (le_trans
        (mul_le_of_le_one_left (sq_nonneg _) ((b.κ_range y).2.trans (by norm_num)))
        ((pow_le_pow_left₀ g.1 g.2 _).trans toll_fine))⟩
  · rw [b.outside h]
    exact ⟨le_rfl,le_add_of_nonneg_right (mul_pos toll_pos fuzz_pos).le⟩

theorem score_fee (k x y) :
    b.chart.score false k x y ≤ b.chart.score true k x y ∧
    b.chart.score true k x y ≤ b.chart.score false k x y + toll := by
  obtain ⟨g,h⟩ := b.roof_fee k x y
  unfold Chart.score
  split
  · exact ⟨le_rfl,le_add_of_nonneg_right toll_pos.le⟩
  unfold clip Chart.top heightScore
  rw [unit_eq]
  constructor
  · exact max_le_max le_rfl (min_le_min le_rfl (min_le_min
      (min_le_min (div_le_div_of_nonneg_right (sub_le_sub_left g 1) fuzz_pos.le)
        le_rfl) le_rfl))
  · have u : (1-b.roof true k x y)/fuzz ≤ (1-b.roof false k x y)/fuzz + toll := by
      rw [div_le_iff₀ fuzz_pos,add_mul,div_mul_cancel₀ _ fuzz_pos.ne']
      kshore [h]
    have p (z : K) := le_add_of_nonneg_right (a:=z) toll_pos.le
    simp only [← max_add_add_right,← min_add_add_right]
    exact max_le_max (p _) (min_le_min (p _) (min_le_min (min_le_min u (p _)) (p _)))

theorem panel_fee :
    b.chart.panel false j x y ≤ b.chart.panel true j x y ∧
    b.chart.panel true j x y ≤ b.chart.panel false j x y + toll := by
  constructor
  · rcases b.panel_case false j x y with h|⟨k,g,h⟩
    · rw [h]; exact b.panel_range.1
    · rw [h]; exact (b.score_fee ..).1.trans (b.le_panel g)
  · rcases b.panel_case true j x y with h|⟨k,g,h⟩
    · rw [h]; exact b.panel_range.1.trans (le_add_of_nonneg_right toll_pos.le)
    · rw [h]; exact (b.score_fee ..).2.trans (add_le_add (b.le_panel g) le_rfl)

/-! ## Testing a score -/

variable {t : ℝ} {X X' : Vec K}

def limit (t : ℝ) : K := 1 - K.real t * fuzz

omit b in
theorem limit_range (ht : t ∈ Icc (-10) 10) :
    limit t ∈ Icc 0.99999 1.00001 := by
  unfold limit
  kshore [ht*fuzz_pos,fuzz_small]

omit b in
theorem height_iff : AtLeast (heightScore x) t ↔ Lap 1 x (limit t) := by
  have h : 0 < ((2:ℝ)^10240)⁻¹ := inv_pos.mpr (pow_pos (by norm_num) _)
  rw [heightScore,limit,unit_eq,AtLeast.lap_iff,Lap.le_sub_iff,add_comm x,← Lap.le_sub_iff]
  constructor
  · intro k
    have j := k.mul_real h
    rwa [fuzz_real, div_mul_cancel₀ _ fuzz_pos.ne'] at j
  · intro k
    have j := k.mul_real (inv_pos.mpr h)
    rwa [map_inv₀,fuzz_real,mul_inv_cancel_right₀ fuzz_pos.ne',← div_eq_mul_inv] at j

/-- Local test at pocket coordinates. -/
structure Test (s : Bool) (k : Row) (t : ℝ) (x y : K) : Prop where
  margin : t ∈ Icc (-10) 10
  present : k.Present v.ann
  roof : Lap 1 (b.roof s k x y) (limit t)
  air : AtLeast (b.chart.air k y) t
  floor : AtLeast (100 * (x / v.span .low + 0.75)) t

theorem test_iff (ht : t ∈ Icc (-10) 10) :
    AtLeast (b.chart.score s k x y) t ↔ b.Test s k t x y := by
  have n : ¬ AtLeast (-20) t := by kshore [ht]
  unfold Chart.score
  split
  next h => exact iff_of_false n (fun g => b.present.mp g.present h)
  next h =>
    rw [clip, AtLeast.max_iff, or_iff_right n, AtLeast.min_iff,
      and_iff_right (by kshore [ht]), AtLeast.min_iff, Chart.top, AtLeast.min_iff, height_iff]
    exact ⟨fun g => ⟨ht,b.present.mpr h,g.1.1,g.1.2,g.2⟩,fun g => ⟨⟨g.roof,g.air⟩,g.floor⟩⟩

def Takes (s : Bool) (k : Row) (t : ℝ) (X : Vec K) : Prop :=
  ∃ y, Sight v.ann X y ∧ b.Test s k t (v.ann.level X) y

theorem split (ht : t ∈ Icc (-10) 10) (reach : Reached v.sound s j t X) :
    ∃ k : Row, k.tier ≤ j ∧ b.Takes s k t X := by
  rw [Reached,b.sound_eq,image,see] at reach
  have ne : b.chart.panel s j (v.ann.level X) (az v.ann X) ≠ -20 := by kshore [reach,ht]
  rcases (b.panel_case ..).resolve_left ne with ⟨k,g,e⟩
  rw [e] at reach
  refine ⟨k,g,_,sight_high b.fresh.regular ?_,(b.test_iff ht).mp reach⟩
  exact b.scope (by kshore [b.extent ne])

variable {b}

theorem Test.score (p : b.Test s k t x y) : AtLeast (b.chart.score s k x y) t :=
  (b.test_iff p.margin).mpr p

theorem Takes.test (p : b.Takes s k t X) (h : Sight v.ann X y) :
    b.Test s k t (v.ann.level X) y := by
  obtain ⟨_,g,r⟩ := p
  obtain ⟨_,a,e⟩ := sight_turn b.fresh.regular g h
  rw [← b.test_iff r.margin,← e,(b.turn _ a).score]
  exact r.score

theorem Takes.reach (p : b.Takes s k t X) (g : k.tier ≤ j) :
    Reached v.sound s j t X := by
  obtain ⟨_,h,r⟩ := p
  rw [Reached,b.read h]
  exact r.score.mono (b.le_panel g)

namespace Test

variable (p : b.Test s k t x y)
include p

theorem lower : -0.86*v.span .low ≤ x := by
  kshore (units := [v.span_pos .low]) [p.margin,p.floor]

theorem depth : Lap 1 (x/v.span k) (limit t) :=
  (.trans (.of_le (b.depth_le ..)) p.roof)

theorem upper : x ≤ 1.001*v.span k := by
  kshore (units := [v.span_pos k]) [p.depth, limit_range p.margin]

end Test

variable (b)

theorem floor_ready (ht : t ∈ Icc (-10) 10) (h : -0.64*v.span .low ≤ x) :
    AtLeast (100*(x/v.span .low + 0.75)) t := by
  kshore (units := [v.span_pos .low]) [ht,h]

/-! ## Aperture and gaps -/

theorem gap_limit {g} (h : b.chart.height k x y g ≤ 1.001) : |g| ≤ 2*v.len k := by
  rw [height] at h
  kshore (units := [v.len_pos k])
    [h,le_max_left (-0.25) (x/v.span k),(b.κ_range y).1 * sq_nonneg (g/v.len k),
     sq_nonneg (g/v.len k - 2), sq_nonneg (g/v.len k + 2)]

variable {b}

theorem Test.gap (p : b.Test s k t x y) :
    b.gap k s y ≤ 2*v.len k :=
  (le_abs_self _).trans (b.gap_limit (x:=x) (y:=y)
    (show b.roof s k x y ≤ _ by kshore [p.roof,limit_range p.margin]))

variable (b)

theorem gap_le_core (s) : b.gap k s y ≤ b.gap k false y := by
  cases s
  · exact le_rfl
  · exact b.hull_le

theorem hull_le_gap (s) : b.gap k true y ≤ b.gap k s y := by
  cases s
  · exact b.hull_le
  · exact le_rfl

theorem gap_eq {y} (h : ¬ b.Inside k y) (s) : b.gap k s y = b.gap k true y := by
  cases s
  · exact b.outside h
  · rfl

theorem small (h : b.Inside k y) (s) : b.gap k s y ≤ 1e-30*v.len k :=
  (b.gap_le_core s).trans
    (by kshore (units := [v.len_pos k]) [b.inside h,fine_limit,(b.grid k).v_bounds.2])

theorem ap_near {k : Row} (h : b.gap k false y ≤ 10*v.len k) :
    v.dial.Ap v.ann k.rung y := by
  obtain ⟨z,g,e⟩ := (b.grid k).nearest y
  have d : |y-z| ≤ 10*v.len k := e.ge.trans h
  have hp := b.fresh.valid k
  exact hp.ap_nudge ((b.grid k).ap g) (hp.allowanceℓ
    (d.trans (mul_le_mul_of_nonneg_right (by norm_num) (v.len_pos k).le)))

variable {b}
theorem Test.core (p : b.Test s k t x y) : b.gap k false y ≤ 2*v.len k := by
  by_cases h : b.Inside k y
  · kshore [b.small h false,b.gap_pos false k y]
  · rw [b.outside h]
    exact (b.hull_le_gap s).trans p.gap

theorem Test.ap (p : b.Test s k t x y) : v.dial.Ap v.ann k.rung y :=
  b.ap_near (by kshore [p.core,v.len_pos k])

variable (b)

theorem ap_iff {a} :
    v.dial.Ap v.ann a y ↔ v.ann.orient = 1 ∨
    Lap v.dial.Δ (apGap v.ann y) (v.dial.edge v.ann a) := by
  rw [Lap.unit_iff v.slip.dial_Δ_pos.le,b.posts.ap]

private theorem air_alt (k y) :
    b.chart.air k y =
    if (v.ann.orient = 1 ∨ k = .lip) then 20
    else 10*((v.dial.edge v.ann (k.rung+10) - apGap v.ann y) / v.dial.Δ) := by
  unfold Chart.air
  rw [show v.ann.orient = b.chart.a.orient from rfl]
  rcases b.orient with h|h <;> rw [h]
  · norm_num; rfl
  · norm_num

theorem breathe (h : v.dial.Ap v.ann (k.rung+12) y) :
    15 ≤ b.chart.air k y ∧ b.Inside k y := by
  refine ⟨?_, (b.grid k).inner
    (h.mono v.slip.dial_Δ_pos.le (by kshore))⟩
  rw [air_alt]
  split
  · norm_num
  next g =>
    have e := (b.ap_iff.mp h).resolve_left fun a => g (.inl a)
    unfold Dial.edge at *
    kshore (units := [show 0 < v.dial.Δ from v.slip.dial_Δ_pos]) [e]

theorem deep (h : v.dial.Ap v.ann (k.rung+30) y) : 20 ≤ b.chart.air k y := by
  rw [air_alt]
  split
  · exact le_rfl
  next g =>
    have e := (b.ap_iff.mp h).resolve_left fun a => g (.inl a)
    unfold Dial.edge at *
    kshore (units := [show 0 < v.dial.Δ from v.slip.dial_Δ_pos]) [e]

theorem inner (n : k ≠ .lip) (h : -20 ≤ b.chart.air k y) : b.Inside k y := by
  apply (b.grid k).inner
  refine b.ap_iff.mpr ?_
  by_cases e : v.ann.orient = 1
  · exact .inl e
  right
  rw [air_alt, ite_eq_right (not_or.mpr ⟨e,n⟩)] at h
  unfold Dial.edge at *
  kshore (units := [show 0 < v.dial.Δ from v.slip.dial_Δ_pos]) [h]

theorem air_lip (y) : b.chart.air .lip y = 20 := by rw [air_alt,ite_eq_left (.inr rfl)]

theorem len_Δ (k) : v.len k ≤ v.dial.Δ := by
  have h := b.fresh.valid k
  have g : LapEq v.dial.Δ (v.len k) 0 :=
    LapEq.of_high (by rw [sub_zero]; exact h.length.price.high h.room_fee) h.Δ.low
  kshore (units := [show 0 < v.dial.Δ from v.slip.dial_Δ_pos]) [g]

theorem air_slope (d : Lap v.dial.Δ (apGap v.ann z) (apGap v.ann y)) :
    Lap 1 (b.chart.air k y) (b.chart.air k z) := by
  rw [air_alt,air_alt]
  split
  · exact Lap.rfl
  · kshore (units := [show 0 < v.dial.Δ from v.slip.dial_Δ_pos]) [d]

theorem air_motion {r : Row} (d : |z-y| ≤ 100*v.len r) :
    LapEq 1 (b.chart.air k y) (b.chart.air k z) := by
  have h := b.fresh.valid r
  have g : LapEq v.dial.Δ z y :=
    LapEq.of_high ((h.allowanceℓ
      (d.trans (mul_le_mul_of_nonneg_right (by norm_num) (v.len_pos r).le))).high h.room_fee) h.Δ.low
  have e : LapEq v.dial.Δ (apGap v.ann z) (apGap v.ann y) := by kshore [b.posts.lip z y,g]
  exact LapEq.pair.mpr ⟨b.air_slope e.le,b.air_slope e.symm.le⟩

/-! ## Roof perturbation -/

theorem height_mono {g f} (h : |g| ≤ |f|) :
    b.chart.height k x y g ≤ b.chart.height k x y f := by
  rw [height,height,div_pow,div_pow]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (sq_le_sq.mpr h) (sq_nonneg _)) (b.κ_pos _).le)

theorem κ_motion (d : |z-y| ≤ 100*v.len k) :
    LapEq 1 (b.chart.κ z) (b.chart.κ y) := by
  have h := b.fresh.valid k
  have d' := h.bend_lap (h.allowanceℓ
    (d.trans (mul_le_mul_of_nonneg_right (by norm_num) (v.len_pos k).le)))
  exact LapEq.pair.mpr ⟨d'.le.min_left.max_left,d'.symm.le.min_left.max_left⟩

/-- Dent for a gap, normalized to launch height units. -/
def delta (k y g) := b.chart.κ y * (g/v.len k)^2

theorem small_delta {g} (h : |g| ≤ 1e-20*v.len k) : b.delta k y g ≤ 1e-30 := by
  have e : (g/v.len k)^2 ≤ 1e-40 := by
    kshore (units := [v.len_pos k]) [abs_le.mp h * abs_le.mp h]
  unfold delta
  kshore [e * b.κ_pos y,b.κ_range y]

theorem delta_inside (h : b.Inside k y) (s) :
    b.delta k y (b.gap k s y) ≤ 1e-30 :=
  b.small_delta (by kshore [b.small h s,b.gap_pos s k y])

theorem delta_slope {g f w}
    (d : |z-y| ≤ 100*v.len k)
    (s : 0 ≤ w) (e : Lap (v.len k) |g| (|f|+w))
    (hg : |g| ≤ 10*v.len k) (hf : |f| ≤ 10*v.len k) :
    Lap 1 (b.delta k z g) (b.delta k y f + 20 * w/v.len k) := by
  have u : Lap 1 ((g/v.len k)^2) ((f/v.len k)^2 + 20 * w/v.len k) := by
    rw [div_pow,div_pow,← sq_abs g,← sq_abs f]
    have t : |g| + |f| ∈ Icc 0 (20*v.len k) :=
      ⟨add_nonneg (abs_nonneg _) (abs_nonneg _),by kshore [hg,hf]⟩
    generalize |g| = a, |f| = c at *
    kshore (units := [v.len_pos k]) [e * t.1,t.2 * s,t]
  have j : (f/v.len k)^2 ∈ Icc 0 100 :=
    ⟨sq_nonneg _,by kshore (units := [v.len_pos k]) [abs_le.mp hf * abs_le.mp hf]⟩
  have a : b.chart.κ z ∈ Icc 0 1 := by kshore [b.κ_range z]
  have t : 0 ≤ 20 * w/v.len k := by kshore (units := [v.len_pos k]) [s]
  unfold delta
  kshore [a,t * a.2,u * a.1,(b.κ_motion d).le * j.1,j]

theorem delta_fall {g f}
    (d : |z-y| ≤ 100*v.len k)
    (e : Lap (v.len k) |g| |f|) (hf : |f| ≤ 5*v.len k) :
    Lap 1 (b.delta k z g) (b.delta k y f) := by
  have h : |g| ≤ 10*v.len k := by kshore (units := [v.len_pos k]) [e,hf]
  simpa only [mul_zero,zero_div,add_zero] using
    b.delta_slope d le_rfl (by rwa [add_zero]) h (hf.trans
      (mul_le_mul_of_nonneg_right (by norm_num) (v.len_pos k).le))

private theorem hull_slope (d : Lap (v.len k) (apGap v.ann z) (apGap v.ann y)) :
    Lap (v.len k) (b.gap k true z) (b.gap k true y) := by
  simp only [gap, ite_true, Comb.hull]; split
  · exact Lap.rfl
  · exact (d.sub Lap.rfl).max_left

theorem gap_slope (k s y z) :
    b.gap k s z ≤ b.gap k s y + |z-y| := by
  cases s
  · exact (sub_le_iff_le_add'.mp (abs_le.mp ((b.grid k).lip z y)).2)
  simp only [gap, ite_true, Comb.hull]; split
  · kshore
  · exact max_le (add_nonneg (le_max_left ..) (abs_nonneg _)) (by
      kshore [b.posts.lip z y, le_max_right (0 : K) (apGap v.ann y - (b.comb k).radius)])

variable {x' : K}

theorem height_fall {g f}
    (d : |z-y| ≤ 100*v.len k) (e : Lap (v.len k) |g| |f|) (hf : |f| ≤ 5*v.len k)
    (m : Lap (v.span k) x' x) :
    Lap 1 (b.chart.height k x' z g) (b.chart.height k x y f) :=
  ((Lap.ratio_iff (v.span_pos k)).mp m).max_left.add (b.delta_fall d e hf)

theorem safe (inward : b.Inside k y) (s) (a : x ≤ 0.999*v.span k) : b.roof s k x y ≤ 0.9999 := by
  have d : max (-0.25) (x/v.span k) ≤ 0.999 :=
    max_le (by norm_num) ((div_le_iff₀ (v.span_pos k)).mpr a)
  exact (add_le_add d (b.delta_inside inward s)).trans (by norm_num)

theorem acquire (inward : b.Inside k y) (ht : t ∈ Icc (-10) 10)
    (r : k.Present v.ann)
    (a : x ≤ 0.999*v.span k) (l : -0.64*v.span .low ≤ x)
    (f : AtLeast (b.chart.air k y) t) (s) :
    b.Test s k t x y :=
  ⟨ht,r, .of_le ((b.safe inward s a).trans
    ((by norm_num : (0.9999 : K) ≤ 0.99999).trans (limit_range ht).1)),
   f,b.floor_ready ht l⟩

theorem acquire_ap (h : v.dial.Ap v.ann (k.rung+12) y)
    (ht : t ∈ Icc (-10) 10) (r : k.Present v.ann)
    (a : x ≤ 0.999*v.span k) (l : -0.64*v.span .low ≤ x) (s) :
    b.Test s k t x y :=
  b.acquire (b.breathe h).2 ht r a l (by kshore [ht,(b.breathe h).1]) s

/-! ## Drift -/

private theorem easing (e : Easing v.ann (v.len k) y z) :
    Lap (v.len k) (apGap v.ann z + |z-y|) (apGap v.ann y) := by
  obtain ⟨i,u,t,r,d⟩ := e
  have f : Post v.ann _ := ⟨i,u,t,rfl⟩
  rw [b.posts.near (y:=y) f (by kshore [r])]
  exact .trans (.of_le (add_le_add (b.posts.le z f) le_rfl))
    (by rcases d with h|h <;> kshore [h])

private theorem slide_limit
    (e : Lap (v.len k) (apGap v.ann z + |z-y|) (apGap v.ann y))
    (shelf : b.gap k true y ≤ 2*v.len k)
    (out : ¬ b.Inside k z) :
    |z-y| ≤ 100*v.len k := by
  unfold Inside at out
  simp only [gap, ite_true, Comb.hull] at shelf out
  split at out
  · exact False.elim (out rfl)
  next h =>
    rw [ite_eq_right h] at shelf
    have p : 0 ≤ apGap v.ann z - (b.comb k).radius :=
      le_of_not_gt fun a => out (max_eq_left a.le)
    kshore (units := [v.len_pos k]) [p,e,(le_max_right ..).trans shelf]

variable {b}

namespace Test

variable (p : b.Test s k t x y)
include p

private theorem drift_inner (down : Lap (v.span k) x' x)
    (l : -0.64*v.span .low ≤ x')
    (mode : s = true ∨ x ≤ 0.9*v.span k)
    (f : AtLeast (b.chart.air k z) t) (inward : b.Inside k z) :
    b.Test s k t x' z := by
  rcases mode with rfl|low
  · refine ⟨p.margin,p.present,?_,f,b.floor_ready p.margin l⟩
    unfold Bank.roof
    rw [b.height,show b.gap k true z = 0 from inward,zero_div,
      zero_pow (by decide),mul_zero,add_zero]
    have r := limit_range p.margin
    rcases le_total (-0.25) (x'/v.span k) with g|g
    · rw [max_eq_right g]
      exact ((Lap.ratio_iff (v.span_pos k)).mp down).trans p.depth
    · rw [max_eq_left g]
      kshore [r]
  · exact b.acquire inward p.margin p.present
      (by kshore (units := [v.span_pos k]) [down,low]) l f _

theorem drift_ap (down : Lap (v.span k) x' x)
    (l : -0.64*v.span .low ≤ x')
    (mode : s = true ∨ x ≤ 0.9*v.span k)
    (h : v.dial.Ap v.ann (k.rung+12) z) :
    b.Test s k t x' z :=
  p.drift_inner down l mode (by kshore [(b.breathe h).1,p.margin]) (b.breathe h).2

theorem drift (down : Lap (v.span k) x' x)
    (l : -0.64*v.span .low ≤ x')
    (mode : s = true ∨ x ≤ 0.9*v.span k)
    (d : Easing v.ann (v.len k) y z) :
    b.Test s k t x' z := by
  have g := b.easing d
  have e : Lap (v.len k) (apGap v.ann z) (apGap v.ann y) := by kshore [g]
  have f : AtLeast (b.chart.air k z) t :=
    p.air.trans (b.air_slope (by kshore [e,b.len_Δ k,v.len_pos k]))
  by_cases h : b.Inside k z
  · exact p.drift_inner down l mode f h
  refine ⟨p.margin,p.present,(b.height_fall (g:=b.gap k s z)
    (b.slide_limit g ((b.hull_le_gap s).trans p.gap) h)
    ?_ ?_ down).trans p.roof, f,b.floor_ready p.margin l⟩
  · rw [abs_of_nonneg (b.gap_pos ..),abs_of_nonneg (b.gap_pos ..),b.gap_eq h]
    exact (b.hull_slope e).trans (.of_le (b.hull_le_gap s))
  · kshore [p.gap,b.gap_pos s k y]

theorem persists (d : LapEq (v.len k) y z) (down : Lap (v.span k) x' x)
    (l : -0.64*v.span .low ≤ x' ∨ Lap (v.span .low) x x') :
    b.Test s k t x' z := by
  have g : |z-y| ≤ 100*v.len k := by kshore (units := [v.len_pos k]) [d]
  refine ⟨p.margin,p.present,(b.height_fall g ?_ ?_ down).trans p.roof,
    p.air.trans (b.air_motion g).le, ?_⟩
  · rw [abs_of_nonneg (b.gap_pos ..),abs_of_nonneg (b.gap_pos ..)]
    kshore [d,b.gap_slope k s y z]
  · kshore [p.gap,b.gap_pos s k y]
  · kshore (units := [v.span_pos .low]) [p.margin,l,p.floor]

theorem nudge (l : 0 ≤ x')
    (d : Lap (v.span k) x' (x - 100*v.len k*|z-y|)) :
    b.Test s k t x' z := by
  have m : |z-y| ≤ v.len k := by
    kshore (units := [v.len_pos k,v.span_sq k]) [p.upper,d,l]
  have g : |z-y| ≤ 100*v.len k := by kshore [m]
  refine ⟨p.margin,p.present,Lap.trans ?_ p.roof,p.air.trans (b.air_motion g).le,
    b.floor_ready p.margin (by kshore [l,v.span_pos .low])⟩
  have e : |b.gap k s z| ≤ |b.gap k s y| + |z-y| := by
    rw [abs_of_nonneg (b.gap_pos ..),abs_of_nonneg (b.gap_pos ..)]
    exact b.gap_slope ..
  have hf : |b.gap k s y| ≤ 2*v.len k := by rw [abs_of_nonneg (b.gap_pos ..)]; exact p.gap
  have q := b.delta_slope g (abs_nonneg _) (.of_le e)
    (by kshore [m,hf,e]) (by kshore [hf])
  change Lap _ (max _ (x'/v.span k) + b.delta k z _) (max _ (x/v.span k) + b.delta k y _)
  rw [max_eq_right (show (-0.25) ≤ x'/v.span k by kshore (units := [v.span_pos k]) [l])]
  kshore (units := [v.len_pos k,v.span_sq k]) [q,d,le_max_right (-0.25) (x/v.span k)]

end Test

theorem Takes.beach (p : b.Takes s k t X) (h : k.tier ≤ j) :
    Beach v.ann v.dial v.sound s j t X k := by
  obtain ⟨y,g,q⟩ := id p
  exact
    { tier := h
      present := q.present
      lower := q.lower
      upper := q.upper
      admit := g.admit q.ap
      persists a e d down l :=
        Takes.reach (b:=b) ⟨_,e,(p.test a).persists d down l⟩ h
      drift mode l down h' := by
        apply Takes.reach (b:=b) _ h
        rcases h' with a | ⟨_,_,a,e,d⟩
        · obtain ⟨_,e,d⟩ := Sight.exists_of_admit a
          exact ⟨_,e,q.drift_ap down l mode d⟩
        · exact ⟨_,e,(p.test a).drift down l mode d⟩
      nudge a e l d :=
        Takes.reach (b:=b) ⟨_,e,(p.test a).nudge l d⟩ h }

variable (b)

theorem spans (k) : v.span .lip ≤ v.span k ∧ v.span k ≤ v.span .high :=
  b.fresh.seq.diam_bounds k

theorem lengths (k) : v.len .lip ≤ v.len k ∧ v.len k ≤ v.len .high := by
  have go {i j} (h : v.span i ≤ v.span j) : v.len i ≤ v.len j :=
    le_of_sq_le_sq (by rwa [← v.span_sq,← v.span_sq]) (v.len_pos j).le
  exact ⟨go (b.spans k).1,go (b.spans k).2⟩

private theorem wisp (h : Wisp v.ann v.dial X X') : Surf v.ann v.dial v.sound X X' := by
  have size {x} (a : LapEq (v.span .lip) x 0) :
      -0.3*v.span .low ≤ x ∧ x < 0.9*v.span .high := by
    kshore (units := [v.span_pos .lip]) [a,b.spans .low]
  have ceiling : 0.9*v.span .high ≤ 1.01*v.span .high := by kshore [v.span_pos .high]
  obtain ⟨y,z,g,e,d⟩ := h.angle
  have l : |z-y| ≤ 10*v.len .high := by
    change LapEq (v.len .lip) y z at d
    kshore (units := [v.len_pos .lip]) [d,b.lengths .lip]
  exact
    { start := ⟨(size h.start).1,(size h.start).2.le.trans ceiling⟩
      stop := ⟨(size h.stop).1,(size h.stop).2.le.trans ceiling⟩
      angle := ⟨y,z,g,e,l⟩
      cart a := ((not_or.mpr ⟨(size h.start).2.not_ge,(size h.stop).2.not_ge⟩) a).elim
      carry ht r := by
        obtain ⟨k,i,p⟩ := b.split ht r
        apply (p.beach i).persists g e
        · exact d.mono
            (show |v.len .lip| ≤ |v.len k| by kshore [b.lengths k,v.len_pos .lip])
        · exact (h.stop.trans h.start.symm).le.mono
            (show |v.span .lip| ≤ |v.span k| by kshore [b.spans k,v.span_pos .lip])
        · exact .inr ((h.start.trans h.stop.symm).le.mono
            (show |v.span .lip| ≤ |v.span .low| by kshore [b.spans .low,v.span_pos .lip]))
      edge _ _ a := .inl (a.trans (h.start.trans h.stop.symm).le) }

theorem foam : Foam v.ann v.dial v.sound where
  lifts := b.lifts
  time s j := by rw [b.sound_eq]; exact (b.seam _ _).time b.fresh.regular
  rot s j := by rw [b.sound_eq]; exact (b.seam _ _).rot b.fresh.regular
  rev _ s j := by
    rw [b.sound_eq]
    exact (b.seam _ _).rev b.fresh.regular (fun _ _ => (b.rev _).panel)
  range _ _ _ := by rw [b.sound_eq]; exact b.panel_range
  mono _ {_ _} h _ := by rw [b.sound_eq]; exact b.panel_mono (fun _ k => k.trans h)
  bottom _ {_} h _ := by rw [b.sound_eq]; exact b.panel_bottom h
  top _ {_} h := by
    rw [b.sound_eq]
    funext X
    exact le_antisymm (b.panel_mono (fun k _ => k.tier_range.2))
      (b.panel_mono (fun _ k => k.trans h))
  sub _ _ := by rw [b.sound_eq]; exact b.panel_fee.1
  fee _ _ := by rw [b.sound_eq]; exact b.panel_fee.2
  split ht r := by
    obtain ⟨_,i,p⟩ := b.split ht r
    exact ⟨_,p.beach i⟩
  acquire {k _ _ _} h i ht l a ap s := by
    obtain ⟨_,g,e⟩ := Sight.exists_of_admit ap
    exact Takes.reach ⟨_,g,b.acquire_ap e ht h
      (a.trans (mul_le_mul_of_nonneg_right (by norm_num) (v.span_pos k).le)) l s⟩ i
  wisp := b.wisp

theorem rich : RichFoam v.ann v.dial v.sound where
  rich {k j X} h i l a ap := by
    obtain ⟨y,g,e⟩ := Sight.exists_of_admit ap
    rw [b.read g]
    apply le_antisymm b.panel_range.2
    refine le_trans ?_ (b.le_panel i)
    rw [Chart.score,ite_eq_right (b.present.mp h)]
    refine le_max_of_le_right (le_min le_rfl (le_min (le_min ?_ (b.deep e)) ?_))
    · have inn := (b.breathe (e.mono v.slip.dial_Δ_pos.le (by kshore) :
        v.dial.Ap v.ann (k.rung+12) y)).2
      change _ ≤ heightScore (b.roof false k (v.ann.level X) y)
      have low := b.safe inn false (a.trans (mul_le_mul_of_nonneg_right
        (by norm_num) (v.span_pos k).le))
      rw [heightScore,unit_eq,le_div_iff₀ fuzz_pos]
      kshore [low,fuzz_small]
    · change -0.2*v.span .low ≤ _ at l
      change (20 : K) ≤ 100*(v.ann.level X/v.span .low + 0.75)
      kshore (units := [v.span_pos .low]) [l]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Vintage.Bank
