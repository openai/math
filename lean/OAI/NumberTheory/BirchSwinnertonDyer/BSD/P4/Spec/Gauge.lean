module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.BanTower
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.RankApproxBan
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.TowerCut
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det.API
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Growth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Algebra
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.P3DepthGeom

/-!
# Changing depth gauges

## Determinants

If a matrix has depth decay in two different gauges, its log determinant
(after emission + identity) in the two gauges agrees — assuming a
polynomial rank bound (thus emissions are nuclear).

Idea: approximate the second gauge by clipping it between two shifts of the
first. The approximants agree with the first gauge up to bounded difference;
this makes emitted operators conjugate by an isomorphism. Moreover, on any
entry either the first or second gauge gives the worse scaling. So the
approximants enjoy uniform depth decay. This gives convergence in nuclear
mass as more and more of the second gauge is seen correctly. Upper
semicontinuity gives the result.

## Smoothing

Square-root → linear gauge on any pivot with appropriate propagation
and delay gives a run-up (thus also a bicartesian square in any
additive realization). This is used for a homotopy equivalence.
Idea: split the pivot into a triangular-doubling part (invertible in
both gauges by locally finite series) plus a part that smooths from linear
to square-root.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec

open _root_.CategoryTheory CategoryTheory Depth P3 Vol Det _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Filter Topology

namespace Gauge

variable {P : Probe} [P.Saturated] {X : DSeq (Ban ℂ P)}

/-- The polynomial prefix rank assumption. -/
abbrev Light (X : DSeq (Ban ℂ P)) :=
  PolyRank Ban.rank (fun _ : Unit => 0) (fun _ => X)

variable {p q : X.ι → ℝ} {F : Mat X X}

lemma pivot (hX : Light X) (hp : PDecays F p p) :
    Pivot (𝟙 _ + F.emit p p) := by
  obtain ⟨_,_,hp⟩ := hp
  obtain ⟨u,hu⟩ := (hp.strong_emit_base Ban.shrinkRank_id_le hX (.const ..)).soft.bound
  rw [Pivot, add_sub_cancel_left]
  exact ⟨u, by simpa using hu ()⟩

/-! ## Changes by a bounded amount -/

lemma move {a : ℝ} (h : ∀ x, p x - a ≤ q x) : ∃ g, Emits (Mat.id X) p q g := by
  refine ⟨Real.exp a • (Mat.id X).emit (fun x => p x - a) q, Emits.id_of q fun x => ?_⟩
  rw [Linear.smul_comp, (emits_inc h).id_proj, DSeq.rProj, smul_smul,
    ← Real.exp_add, add_sub_cancel]
  rfl

lemma bounded_change (hX : Light X) (hp : PDecays F p p) (hq : PDecays F q q)
    {a : ℝ} (h : ∀ x, p x - a ≤ q x) (k : ∀ x, q x - a ≤ p x) :
    D (𝟙 _ + F.emit p p) = D (𝟙 _ + F.emit q q) := by
  obtain ⟨f,hf⟩ := move h
  obtain ⟨g,hg⟩ := move k
  let e : X.tower ≅ X.tower :=
    ⟨f, g, (hf.comp hg).unique_of_eq Emits.id (Mat.comp_id _),
      (hg.comp hf).unique_of_eq Emits.id (Mat.comp_id _)⟩
  rw [← D_conjugate (pivot hX hp) e, Preadditive.add_comp, Preadditive.comp_add,
    Category.id_comp, Iso.inv_hom_id]
  have hh : e.inv ≫ F.emit p p ≫ e.hom = F.emit q q :=
    (hg.comp (hp.emits.comp hf)).unique_of_eq hq.emits (by rw [Mat.id_comp, Mat.comp_id])
  rw [hh]

/-! ## Clipping -/

omit [P.Saturated] in
lemma exists_clip (p q : X.ι → ℝ) (s : ℝ) :
    ∃ g : X.ι → ℝ,
      (∃ a, (∀ x, p x - a ≤ g x) ∧ ∀ x, g x - a ≤ p x) ∧
      (∀ x, |(X.d x : ℝ)| < s → g x = q x) ∧
      (∀ x y, g x - g y ≤ p x - p y ∨ g x - g y ≤ q x - q y) := by
  obtain ⟨a,ha⟩ := ((X.finite_short s).image fun x => |p x - q x|).bddAbove
  refine ⟨fun x => max (p x - |a|) (min (q x) (p x + |a|)),
    ⟨|a|,fun x => le_max_left .., fun x => sub_le_iff_le_add.mpr ?_⟩,
    fun x hx => ?_, fun x y => ?_⟩
  · exact max_le (by linarith [abs_nonneg a]) (min_le_right ..)
  · obtain ⟨hl,hu⟩ := abs_le.mp ((ha ⟨x,hx,rfl⟩).trans (le_abs_self _))
    dsimp only
    rw [min_eq_left (by linarith), max_eq_right (by linarith)]
  · rw [← le_max_iff]
    let d := max (p x - p y) (q x - q y)
    have hp : p x - p y ≤ d := le_max_left ..
    have hq : q x - q y ≤ d := le_max_right ..
    rw [sub_le_iff_le_add, add_max, add_min]
    exact max_le_max (by linarith only [hp]) (min_le_min (by linarith only [hq]) (by linarith only [hp]))

abbrev Uniform (F : Mat X X) (g : ℝ → X.ι → ℝ) (c : ℝ) :=
  PDecay (fun _ => 0) (fun _ => F) g g (fun _ => c) (fun _ => 0)

lemma uniform (hp : PDecays F p p) (hq : PDecays F q q)
    (g : ℝ → X.ι → ℝ)
    (h : ∀ s x y, g s x - g s y ≤ p x - p y ∨ g s x - g s y ≤ q x - q y) :
    ∃ c, Uniform F g c ∧ Uniform F (fun _ => q) c := by
  obtain ⟨a,_,hp⟩ := hp
  obtain ⟨b,_,hq⟩ := hq
  have hr := hp.rate.min hq.rate
  have hp' := (hp.weaken hr (fun _ => min_le_left ..)).reindex (fun _ : ℝ => ())
  have hq' := (hq.weaken hr (fun _ => min_le_right ..)).reindex (fun _ : ℝ => ())
  refine ⟨min a b, ⟨hp'.source,hp'.target,hp'.rate,?_⟩,hq'⟩
  apply WSys.Good.glue (fun e => g e.i e.x - g e.i e.y ≤ p e.x - p e.y)
  · refine (hp'.entries.reindex Subtype.val).of_le fun e => ?_
    linarith only [e.property]
  · refine (hq'.entries.reindex Subtype.val).of_le fun e => ?_
    linarith only [(h ..).resolve_left e.property]

/-! ## Improved decay on tails -/

def tail (F : Mat X X) (s : ℝ) : Mat X X :=
  Mat.of fun y x => if |(X.d x : ℝ)| < s ∧ |(X.d y : ℝ)| < s then 0 else F y x

lemma decayTail {g : ℝ → X.ι → ℝ} {c} (h : Uniform F g c) :
    PDecay (fun _ => 0) (tail F) g g (fun _ => c/2) (fun s => -(c/2 * √s)) := by
  have hc := h.rate.pos 0
  refine ⟨h.source,h.target,.const _ (by positivity),?_⟩
  apply WSys.Good.glue (fun e => |(e.dx : ℝ)| < e.i ∧ |(e.dy : ℝ)| < e.i)
  · exact WSys.Good.zero.congr (fun e => (_root_.ite_eq_left e.property).symm)
  · refine ((h.entries.reindex Subtype.val).of_le ?_).congr (fun e => (_root_.ite_eq_right e.property).symm)
    rintro ⟨e,he⟩
    have hx : √(e.i) ≤ √|(e.dx : ℝ)| + √|(e.dy : ℝ)| := by
      rcases not_and_or.mp he with h'|h'
      · exact (Real.sqrt_le_sqrt (not_lt.mp h')).trans (le_add_of_nonneg_right (by positivity))
      · exact (Real.sqrt_le_sqrt (not_lt.mp h')).trans (le_add_of_nonneg_left (by positivity))
    linarith only [mul_le_mul_of_nonneg_left hx hc.le]

lemma sub_tail {s : ℝ} (hp : PDecays F p p) (hq : PDecays F q q)
    (ht : PDecays (tail F s) p p) (hu : PDecays (tail F s) q q)
    (h : ∀ x, |(X.d x : ℝ)| < s → p x = q x) :
    F.emit p p - F.emit q q = (tail F s).emit p p - (tail F s).emit q q := by
  rw [sub_eq_sub_iff_sub_eq_sub]
  rw [← (hp.emits.sub ht.emits).emit_eq, ← (hq.emits.sub hu.emits).emit_eq]
  refine (hp.sub ht).emit_sum.unique ((hq.sub hu).emit_sum.congr_fun ?_)
  rintro ⟨x,y⟩
  by_cases e : |(X.d x : ℝ)| < s ∧ |(X.d y : ℝ)| < s
  · simp only [DSeq.rProj, DSeq.rIn, h x e.1, h y e.2]
  · simp [tail,e]

lemma strong {g : ℝ → X.ι → ℝ} {c} (hX : Light X) (hg : Uniform F g c)
    (hq : Uniform F (fun _ => q) c) (h : ∀ s x, |(X.d x : ℝ)| < s → g s x = q x) :
    Strong (fun _ => 0) (fun s => -(c/2 * √s)) (fun _ => X.depthDeck 0)
      (fun s => (𝟙 _ + F.emit (g s) (g s)) - (𝟙 _ + F.emit q q)) := by
  have hg' := decayTail hg
  have hq' := decayTail hq
  have hX' := hX.reindex (fun _ : ℝ => ())
  refine ((hg'.strong_emit_base Ban.shrinkRank_id_le hX' (.const ..)).sub
    (hq'.strong_emit_base Ban.shrinkRank_id_le hX' (.const ..))).congr fun s => ?_
  rw [add_sub_add_left_eq_sub]
  exact (sub_tail (hg.decays s) (hq.decays s) (hg'.decays s) (hq'.decays s) (h s)).symm

/-! ## Convergence in nuclear mass and comparison -/

lemma mass {f : ℝ → (X.tower ⟶ X.tower)} {w : ℝ → ℝ}
    (hf : Strong (fun _ => 0) w (fun _ => X.depthDeck 0) f) (hw : Tendsto w atTop atBot) :
    Tendsto (fun s => massCost (f s) 0) atTop (𝓝 0) := by
  apply tendsto_massCost_zero
  · obtain ⟨d,hd⟩ := hf.soft.bound
    refine ⟨d,?_⟩
    filter_upwards [hw.eventually (eventually_le_atBot 0)] with s hs
    rw [abs_zero] at hd
    intro t ht
    specialize hd s t ht
    rw [zero_add] at hd
    exact (ocost_mono _ (by linarith only [hs])).trans hd
  · obtain ⟨d,hd⟩ := weight_iff.mp hf.weight
    have he : Tendsto (fun r => ENNReal.ofReal (Real.exp (-r))) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal Real.tendsto_exp_neg_atTop_nhds_zero
    intro t
    apply ENNReal.tendsto_nhds_zero.mpr
    intro ε hε
    obtain ⟨r,hr,he⟩ := ((eventually_ge_atTop 1).and (ENNReal.tendsto_nhds_zero.mp he ε hε)).exists
    rw [abs_zero] at hd
    filter_upwards [hw.eventually (eventually_le_atBot (t - d (0+r)))] with s hs
    exact (ocost_mono _ (le_sub_iff_add_le.mp hs)).trans ((hd s r hr).trans he)

lemma le (hX : Light X) (hp : PDecays F p p) (hq : PDecays F q q) :
    D (𝟙 _ + F.emit p p) ≤ D (𝟙 _ + F.emit q q) := by
  choose g hb he hg using exists_clip p q
  obtain ⟨c,hg',hq'⟩ := uniform hp hq g hg
  have hc := hg'.rate.pos 0
  have hm := mass (strong hX hg' hq' he)
    (tendsto_neg_atTop_atBot.comp (Real.tendsto_sqrt_atTop.const_mul_atTop (by positivity)))
  by_contra! h
  obtain ⟨s,hs⟩ := (D_usc (pivot hX hq)
    (Eventually.of_forall fun s => pivot hX (hg'.decays s)) hm h).exists
  obtain ⟨_,h₁,h₂⟩ := hb s
  exact (not_lt_of_ge (bounded_change hX hp (hg'.decays s) h₁ h₂).le) hs

theorem eq (hX : Light X) (hp : PDecays F p p) (hq : PDecays F q q) :
    D (𝟙 _ + F.emit p p) = D (𝟙 _ + F.emit q q) :=
  le_antisymm (le hX hp hq) (le hX hq hp)

end Gauge


namespace SD

open CategoryTheory.Limits

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C] [HasTower C]
  [Linear ℝ C] [TowerCost C] [CostLinear ℝ C]
  {X Y Z : EntCat C}

abbrev Radius (X : EntCat C) := X.ι → ℝ
abbrev sq (X : EntCat C) (v : Speed) : Radius X := X.seq.level v
abbrev sd (X : EntCat C) (s : ℝ) : Radius X := fun x => s * X.d x

def Play (f : X ⟶ Y) (p : Radius X) (q : Radius Y) (g : stage X ⟶ stage Y) :=
  Emits f.mat p q g.series

namespace Play

variable {p : Radius X} {q : Radius Y} {r : Radius Z}
    {f f' : X ⟶ Y} {g g' : stage X ⟶ stage Y}

section
omit [TowerCost C] [CostLinear ℝ C]

lemma emits (h : Play f p q g) : Emits f.mat p q g.series := h

lemma eq (h : Play f p q g) (k : Play f' p q g') (e : f = f') : g = g' := by
  subst f'
  exact Entire.ext (h.emits.unique k.emits)

lemma id : Play (𝟙 X) p p (𝟙 _) := Emits.id

lemma zero : Play (0 : X ⟶ Y) p q 0 := Emits.zero

lemma add (h : Play f p q g) (k : Play f' p q g') :
    Play (f+f') p q (g+g') :=
  h.emits.add k.emits

lemma sub (h : Play f p q g) (k : Play f' p q g') :
    Play (f-f') p q (g-g') :=
  h.emits.sub k.emits

end

omit [CostLinear ℝ C] in
lemma comp {f' : Y ⟶ Z} {g' : stage Y ⟶ stage Z} (h : Play f p q g) (k : Play f' q r g') :
    Play (f ≫ f') p r (g ≫ g') :=
  h.emits.comp k.emits


lemma exists_of (h : EDecays f.mat p q) : ∃ g, Play f p q g :=
  ⟨h.operator,h.emits⟩

lemma move {q : Radius X} {a : ℝ} (h : ∀ x, p x - a ≤ q x) : ∃ g, Play (𝟙 X) p q g := by
  refine ⟨Real.exp a • widen X h, Emits.id_of q (fun x => ?_)⟩
  change (Real.exp a • (widen X h).series) ≫ _ = _
  rw [Linear.smul_comp, (emits_widen h).id_proj, DSeq.rProj, smul_smul,
    ← Real.exp_add, add_sub_cancel]
  rfl

end Play

lemma moves (hx : X.seq.toShape.Nonneg) (v : Speed) {s : ℝ} (hs : 0 < s) :
    ∃ g, Play (𝟙 X) (sq X v) (sd X s) g := by
  refine Play.move (a := (v:ℝ)^2 / (4*s)) fun x => ?_
  rw [sq, hx.level, sd, sub_le_comm, le_div_iff₀ (by positivity)]
  have hx' : 0 ≤ (X.d x : ℝ) := by exact_mod_cast hx x
  linarith only [sq_nonneg ((v:ℝ) - (2*s)*√(X.d x : ℝ)),
    congrArg ((2*s)^2 * ·) (Real.sq_sqrt hx')]

/-! ## Comparing pivots. -/

section algebra
omit [CostLinear ℝ C]

variable {p q : Radius X} {f : X ⟶ X}
  {f₁ f₂ g : stage X ⟶ stage X}

/-- Entire smoothing run-up for a pivot. Split as an isomorphism
plus a perturbation that plays from q to p; take the inverse
(played on either side) for the run-up sum. -/
lemma runup_of_split (h₁ : Play f p p f₁) (h₂ : Play f q q f₂)
    (hg : Play (𝟙 X) p q g) (e : X ≅ X)
    (i₁ : ∃ u, Play e.inv p p u) (i₂ : ∃ u, Play e.inv q q u)
    (b : ∃ u, Play (e.hom - f) q p u) :
    Nonempty (Paired.Runup f₁ f₂ g) := by
  obtain ⟨u,hu⟩ := i₁
  obtain ⟨v,hv⟩ := i₂
  obtain ⟨k,hk⟩ := b
  exact ⟨{
    comm := (h₁.comp hg).eq (hg.comp h₂) (by simp)
    j := u
    k := v
    slide := (hu.comp hg).eq (hg.comp hv) (by simp)
    head := k ≫ u
    echo := v ≫ k
    head_left := (hg.comp (hk.comp hu)).eq (Play.id.sub (h₁.comp hu)) (by simp)
    head_right := ((hk.comp hu).comp hg).eq (Play.id.sub (h₂.comp hv)) (by simp)
    echo_left := (hg.comp (hv.comp hk)).eq (Play.id.sub (hu.comp h₁)) (by simp)
    echo_right := ((hv.comp hk).comp hg).eq (Play.id.sub (hv.comp h₂)) (by simp)
  }⟩

end algebra

/-! ## Obtaining depth decay in linear gauges -/

lemma root_le {x : ℤ} (hx : 0 ≤ x) : √|(x : ℝ)| ≤ x := by
  rcases eq_or_lt_of_le hx with rfl | hx
  · simp
  · rw [abs_of_nonneg (by positivity)]
    have hx' : 1 ≤ (x : ℝ) := by exact_mod_cast hx
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity,by nlinarith⟩

structure Good (s : ℝ) (l : Label) : Prop where
  a : 5 ≤ l.a
  pos : 0 < s
  budget : 2*s*max l.K 1 ≤ 1

namespace Good

variable {l : Label} {s : ℝ}

lemma bound (h : Good s l) {x y : ℤ} (hy : 0 ≤ y) :
    l.phi x y ≤ -(2*s*x) + s*y/3 := by
  have ha := h.a
  have hs := h.pos
  have hk : 2*s*l.K ≤ 1 :=
    (mul_le_mul_of_nonneg_left (le_max_left ..) (by positivity)).trans h.budget
  have h : Real.exp (-l.a) ≤ 1/6 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith only [ha,Real.add_one_le_exp l.a])
  have he : 2*s*(x - Real.exp (-l.a)*y) ≤ -l.phi x y := by
    rw [Label.phi, Label.s_of_nonneg l (by positivity), neg_neg, le_div_iff₀ l.pos,
      mul_right_comm]
    let z := (x : ℝ) - Real.exp (-l.a)*y
    exact (mul_le_mul_of_nonneg_left (le_max_left z 0) (mul_nonneg (by positivity) l.pos.le)).trans
      (mul_le_of_le_one_left (le_max_right ..) hk)
  have hy' : 0 ≤ (y : ℝ) := by positivity
  linarith only [he, mul_le_mul_of_nonneg_left h (mul_nonneg hs.le hy')]
lemma numeric (h : Good s l) {t} (ht : s/2 ≤ t) {x y : ℤ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 + l.phi x y ≤ 0 - s/8 * (√|(x : ℝ)| + √|(y : ℝ)|) - s*x + t*y := by
  have hx' : 0 ≤ (x : ℝ) := by positivity
  have hy' : 0 ≤ (y : ℝ) := by positivity
  have hs := h.pos.le
  linarith only [h.bound (x := x) hy, mul_nonneg hs hx', mul_nonneg hs hy',
    mul_le_mul_of_nonneg_left (root_le hx) hs,
    mul_le_mul_of_nonneg_left (root_le hy) hs,
    mul_le_mul_of_nonneg_right ht hy']

lemma smooth (h : Good s l) (v : Speed) {x y : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : ¬ (1 ≤ x ∧ 2*x ≤ y)) :
    0 + l.phi x y ≤
      0 - min (s/3) (v:ℝ) * (√|(x:ℝ)| + √|(y:ℝ)|) - s*x + v.atDepth y := by
  have hs := h.pos.le
  have hp : l.phi x y ≤ -(4*s*x/3) := by
    rcases eq_or_lt_of_le hx with e | e
    · subst x; simpa using l.phi_nonpos 0 y
    · have he : (y : ℝ) ≤ 2*x := by exact_mod_cast (show y ≤ 2*x by omega)
      linarith only [h.bound (x := x) hy, mul_le_mul_of_nonneg_left he hs]
  rw [Speed.atDepth_nonneg _ (by positivity), abs_of_nonneg (show 0 ≤ (y:ℝ) by positivity)]
  have h₁ := mul_le_mul (min_le_left (s/3) (v:ℝ)) (root_le hx) (by positivity) (by positivity)
  have h₂ := mul_le_mul_of_nonneg_right (min_le_right (s/3) (v:ℝ)) (Real.sqrt_nonneg (y:ℝ))
  linarith only [h₁,h₂,hp]

lemma basic_mul (h : Good s l) : Good s (Label.basic * l) :=
  ⟨by simpa using h.a, h.pos, by simpa [max_comm 1 l.K] using h.budget⟩

omit [Linear ℝ C] [HasTower C] [TowerCost C] [CostLinear ℝ C]

lemma linear (h : Good s l) {t} (ht : s/2 ≤ t)
    (hx : X.seq.toShape.Nonneg) (hy : Y.seq.toShape.Nonneg)
    {F : Mat X.seq Y.seq} (hf : EBound l F) :
    EDecays F (sd X s) (sd Y t) :=
  ⟨s / 8, (), hf.source, hf.target, .const _ (div_pos h.pos (by norm_num)),
    hf.entries.of_le (fun e => h.numeric ht (hx e.x) (hy e.y))⟩

lemma both (h : Good s l) (v : Speed)
    (hx : X.seq.toShape.Nonneg) {F : Mat X.seq X.seq} (hf : EBound l F) :
    EDecays F (sq X v) (sq X v) ∧ EDecays F (sd X s) (sd X s) :=
  ⟨hf.decays hx hx (mul_lt_of_lt_one_right v.pos
      (Real.exp_lt_one_iff.mpr (by linarith only [h.a]))),
    h.linear (half_le_self h.pos.le) hx hx hf⟩

lemma smooths (h : Good s l) (v : Speed)
    (hx : X.seq.toShape.Nonneg) {F : Mat X.seq X.seq} (hf : EBound l F)
    (hb : ∀ y x, 1 ≤ X.d x ∧ 2*X.d x ≤ X.d y → F y x = 0) :
    EDecays F (sd X s) (sq X v) := by
  refine ⟨min (s/3) (v:ℝ), (), hf.source, hf.target,
    .const _ (lt_min (div_pos h.pos (by norm_num)) v.pos), ?_⟩
  apply WSys.Good.glue (fun e => 1 ≤ X.d e.x ∧ 2*X.d e.x ≤ X.d e.y)
  · exact WSys.Good.zero.congr fun e => (hb _ _ e.property).symm
  · exact (hf.entries.reindex Subtype.val).of_le fun e => h.smooth v (hx _) (hx _) e.property

end Good

lemma Play.exists_of_delta {p : Radius X} {f : X ⟶ X}
    (h : EDecays (f - 𝟙 _).mat p p) :
    ∃ g, Play f p p g := by
  obtain ⟨_,k⟩ := Play.exists_of h
  exact ⟨_, sub_add_cancel f (𝟙 X) ▸ k.add Play.id⟩

omit [Linear ℝ C] [HasTower C] [TowerCost C] [CostLinear ℝ C] in
/-- The doubling part of the pivot perturbation. -/
lemma exists_triangular {l : Label} {f : X ⟶ X} (hf : EBound l f.mat) :
    ∃ d : X ⟶ X, EBound l d.mat ∧
      (∀ y x, d.mat y x ≠ 0 → 1 ≤ X.d x ∧ 2*X.d x ≤ X.d y) ∧
      (∀ y x, 1 ≤ X.d x ∧ 2*X.d x ≤ X.d y → d.mat y x = f.mat y x) := by
  let F : Mat X.seq X.seq :=
    Mat.of fun y x => if 1 ≤ X.d x ∧ 2*X.d x ≤ X.d y then f.mat y x else 0
  have hF : EBound l F :=
    hf.mask (by
      intro _ y x
      simp only [F]
      split
      · exact Or.inl rfl
      · exact Or.inr rfl)
  exact ⟨⟨F,hF.isPropagator⟩,hF,
    fun y x h => Classical.byContradiction fun h' => h (_root_.ite_eq_right h'),
    fun y x h => _root_.ite_eq_left h⟩

/-- Square-root → linear run-up on a pivot. -/
theorem runup {l : Label} {f : X ⟶ X} {v : Speed} {s : ℝ}
    {f₁ f₂ g : stage X ⟶ stage X}
    (hx : X.seq.toShape.Nonneg) (h : Good s l)
    (hf : EBound l (f - 𝟙 _).mat)
    (h₁ : Play f (sq X v) (sq X v) f₁) (h₂ : Play f (sd X s) (sd X s) f₂)
    (hg : Play (𝟙 X) (sq X v) (sd X s) g) :
    Nonempty (Paired.Runup f₁ f₂ g) := by
  obtain ⟨d,hd,rises,hfd⟩ := exists_triangular hf
  have hm : EBound l (-d).mat := hd.neg
  have hdouble y x (hk : (-d).mat y x ≠ 0) : 1 ≤ X.d x ∧ 2*X.d x ≤ X.d y :=
    rises y x (neg_ne_zero.mp hk)
  have hr := Mat.raises_of_double _ hdouble
  have hG := hm.geom_double hdouble
  let e := MatSystem.geomIso (-d) hr hG.isPropagator
  have he : e.hom - 𝟙 _ = d := by change _ - -d - _ = d; abel
  have hi : EBound (Label.basic * l) (e.inv - 𝟙 _).mat := by
    have he_inv : e.inv - 𝟙 _ = e.inv ≫ (-d) := by
      rw [← he, neg_sub, Preadditive.comp_sub, Category.comp_id, Iso.inv_hom_id]
    rw [he_inv]
    exact hG.comp hm
  obtain ⟨a,b⟩ := h.basic_mul.both v hx hi
  refine runup_of_split h₁ h₂ hg e
    (Play.exists_of_delta a) (Play.exists_of_delta b) (Play.exists_of ?_)
  rw [show e.hom - f = d - (f - 𝟙 _) by rw [← he]; abel]
  exact h.smooths v hx (hd.sub hf) (fun y x k => sub_eq_zero.mpr (hfd y x k))

end SD

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec
