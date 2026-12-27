module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fold.FoldPair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fold.Strict
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.BanTower
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Center
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Level
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.RankApproxBan
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.RapidDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.TowerCut
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Rapid.RapidRank

/-!
# Lane matrix estimate

Propagation plus strict delay and thinness of the output lanes implies
the estimates needed after realization (`LaneStrong`).

Also the API (`Folds`) combining realization and parity folding in
the static category.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory BSD.P4.Fold BSD.P3.Vol BSD.Bound

variable {P : BSD.Probe} [P.Saturated] {𝕜 : Type} [RCLike 𝕜] {ι : Type*}

namespace BSD.Depth

theorem ThinLanes.offset {C : Type*} {r} {X : ℤ → DSeq C}
    (hx : ThinLanes r X) (k : Offset) : ThinLanes r (fun n => X (k.l n)) := by
  obtain ⟨z,hz⟩ := k.translation
  simp_rw [hz]
  exact hx.shift z

noncomputable def depthPile {Y : ℤ → DSeq (Ban 𝕜 P)} (hy : ThinLanes Ban.rank Y) :
    DeckPile (fun n => (Y n).tower) where
  deck n := (Y n).depthDeck n
  light := hy.small.light Ban.shrinkRank_id_le
  stop n _ h := (Y n).tCut_nonpos (sub_nonpos.mpr h)

theorem DecayWt.laneStrong (k : Offset)
    {X : ℤ × ι → DSeq (Ban 𝕜 P)} {Y : ℤ → DSeq (Ban 𝕜 P)}
    {F : ∀ i, Mat (X i) (Y (k.l i.1))}
    {p : ∀ i, (X i).ι → ℝ} {q : ∀ i : ℤ × ι, (Y (k.l i.1)).ι → ℝ}
    {c v : ℤ × ι → ℝ} {u w : ι → ℝ}
    (h : PDecay v F p q c (fun i => w i.2))
    (hy : ThinLanes Ban.rank Y)
    (hv : Poly (fun i : ℤ × ι => |u i.2| + |(i.1 : ℝ)|) v)
    (hc : Poly v (fun i => (c i)⁻¹)) :
    LaneStrong u w (depthPile hy) k (fun i => (F i).emit (p i) (q i)) := by
  have e (n : ℤ) : (n : ℝ) = (k.l n : ℝ) - (k.l 0 : ℝ) := by rw [k.l_eq n]; simp
  have ht : ThinSeq Ban.rank (fun i : ℤ × ι => u i.2) (fun i => k.l i.1)
      (fun i => Y (k.l i.1)) :=
    (hy.reindex (fun i : ℤ × ι => k.l i.1)).mono (.const ..) (by growth_bound)
  refine (h.strong_emit_two Ban.shrinkRank_id_le ht (hv.mono ?_) hc).of_le_add
    (Poly.const _ (2 * |(k.l 0 : ℝ)|)) ?_
  · apply Poly.add
    · growth_bound
    · apply Poly.abs
      refine Poly.congr ?_ (fun i => (e i.1).symm)
      growth_bound
  · intro i
    rw [e i.1]
    linarith only [abs_sub (k.l i.1 : ℝ) (k.l 0)]

theorem DecayWt.laneEntire (k : Offset)
    {X Y : ℤ → DSeq (Formal (Ban 𝕜 P))} {F : ∀ n, Mat (X n) (Y (k.l n))}
    {p : ∀ n, (X n).ι → ℝ} {q : ∀ n, (Y (k.l n)).ι → ℝ} {c : ℤ → ℝ}
    {f : ∀ n, Entire.of (X n).base.tower ⟶ Entire.of (Y (k.l n)).base.tower}
    (h : EDecay (fun n : ℤ => ↑n) F p q c (fun _ => 0))
    (hy : ThinLanes Ban.rank (fun n => (Y n).base))
    (hc : Poly (fun n : ℤ => ↑n) (fun n => (c n)⁻¹))
    (hf : ∀ n, Emits (F n) (p n) (q n) (f n).series) :
    LaneEntire (Y := fun n => Entire.of (Y n).base.tower) (depthPile hy) k f := by
  intro b
  have H := (h.ereindex (fun i : ℤ × ℕ => i.1)).coeff b Prod.snd
  simp only [zero_sub] at H
  refine (H.laneStrong k (Y := fun n => (Y n).base) (w := fun j : ℕ => -(b*j))
    (u := fun j : ℕ => ell j) hy ?_ (hc.comp Prod.fst)).congr fun i => ?_
  · growth_bound
  · exact ((hf i.1).coeff i.2).emit_eq

theorem Speed.diag_gap (s : Speed) {a : ℝ} (ha : 0 < a) :
    s * Real.exp (-a/2) < (s:ℝ) :=
  mul_lt_of_lt_one_right s.pos (Real.exp_lt_one_iff.mpr (by linarith))

end BSD.Depth

namespace BSD.P4.Fold

open BSD.Depth

section
variable {C : Type*} [Category C] [Preadditive C] [CostCat C] {a : ℝ} {u : ι → ℝ}

theorem Runs.delayed {X Y : ι → EntCat C} (f : ∀ i, X i ⟶ Y i)
    (h : Runs u a (fun i => (f i).mat)) (i : ι) :
    Delayed a (f i) :=
  let ⟨_,r,h⟩ := h
  ⟨_,_,r.delay i,h.ebound i⟩

theorem Runs.decay {X Y : ι → DSeq (Formal C)} {F : ∀ i, Mat (X i) (Y i)}
    (h : Runs u a F)
    (hx : ∀ n, (X n).toShape.Nonneg) (hy : ∀ n, (Y n).toShape.Nonneg)
    (ha : 0 < a) (s : Speed) :
    EDecay u F (fun i => (X i).level s) (fun i => (Y i).level s)
      (fun _ => s.margin s a) (fun _ => 0) :=
  let ⟨_,r,h⟩ := h
  h.decay_margin hx hy r.budget r.delay (s.diag_gap ha)

end

theorem East.laneStrong (k : Offset)
    {X Y : ℤ → DSeq (Formal (Ban ℂ P))} {F : ∀ n, Mat (X n) (Y (k.l n))}
    {f : ∀ n, Entire.of (X n).base.tower ⟶ Entire.of (Y (k.l n)).base.tower}
    {s : Speed} (h : East (fun n : ℤ => ↑n) F)
    (hx : ∀ n, (X n).toShape.Nonneg) (hy : ∀ n, (Y n).toShape.Nonneg)
    (hnt : ThinLanes Ban.rank (fun n => (Y n).base))
    (hf : ∀ n, Emits (F n) ((X n).level s) ((Y (k.l n)).level s) (f n).series) :
    ∃ b > 0, LaneStrong (fun z : ℂ => ell ‖z‖) (Course b) (depthPile hnt) k
      (fun i => (Entire.eval i.2).map (f i.1)) := by
  obtain ⟨a,b,ha,hb,_,r,h⟩ := h
  have H := h.decay_margin (fun _ => hx _) (fun _ => hy _) r.budget r.delay (s.diag_gap ha)
  refine ⟨b,hb,(H.laneStrong k (Y := fun n => (Y n).base)
    (u := fun z : ℂ => ell ‖z‖) (w := Course b) hnt ?_ (.const _ _)).congr fun i => ?_⟩
  · growth_bound
  · exact ((hf i.1).eval (f i.1).isEntire i.2).emit_eq

end BSD.P4.Fold

namespace BSD.P3.Vol

/-! ## Rapid approximability -/

open BSD.P3.Dyad

open Filter in
theorem tight_of_weight_zero {C : Type*} [Category C] [Preadditive C] [CostCat C]
    {X Y : ι → C} {f : ∀ i, X i ⟶ Y i}
    (h : Weight (fun _ => 0) (fun _ => 0) f) : Tight f := by
  rw [tight_iff]
  obtain ⟨p,hp⟩ := weight_iff.mp h
  intro ε hε
  have H := ENNReal.tendsto_ofReal Real.tendsto_exp_neg_atTop_nhds_zero
  rw [ENNReal.ofReal_zero] at H
  obtain ⟨t,ht,hεt⟩ := ((eventually_ge_atTop 1).and (H.eventually (gt_mem_nhds hε))).exists
  exact ⟨_,fun i => (hp i t ht).trans hεt.le⟩

theorem Strong.rapid {X Y : ι → Ban 𝕜 P} {f : ∀ i, X i ⟶ Y i} {D : ∀ i, RankDeck (Y i)}
    (h : Strong (fun _ => 0) (fun _ => 0) D f) : Rapid f := by
  obtain ⟨p,_,hp⟩ := h.approximate
  refine Rapid.of_approx (tight_of_weight_zero h.weight) p ENNReal.one_ne_top fun i t ht => ?_
  obtain ⟨g,hg,hfg,_⟩ := hp i t (by linarith)
  exact ⟨g,by simpa using hg,(ocost_mono _ (by linarith)).trans hfg⟩

theorem Strong.fast {X Y : ι → Ban 𝕜 P} {f : ∀ i, X i ⟶ Y i} {D : ∀ i, RankDeck (Y i)}
    {u w : ι → ℝ} (h : Strong u w D f) (i : ι) : Fast (f i) := by
  apply Strong.rapid
  exact ((h.reindex fun _ => i).mono (.const _ _)).of_le_add
    (Poly.const _ (w i)) (fun _ => by simp)

theorem StrongEntire.rapid {X Y : Ban 𝕜 P} {f : Series X Y} {D : RankDeck Y}
    (h : StrongEntire D f) (r : ℝ) :
    Rapid (fun z : {z : 𝕜 // ‖z‖ ≤ r} => Formal.eval f z.val) :=
  (h.eval (fun z => z.property)).rapid

end BSD.P3.Vol

namespace BSD.P4.Fold

/-! ## Realizing static lane operators -/

noncomputable section
open BSD.Depth

theorem Offset.ext {k l : Offset} (h : k.l 0 = l.l 0) : k = l := by
  have hl : k.l = l.l := funext fun n => by rw [k.l_eq n,l.l_eq n,h]
  have hp : k.p = l.p := funext fun n => by rw [k.p_eq n,l.p_eq n,h]
  cases k; cases l; cases hl; cases hp; rfl

variable (X Y Z : ℤ → PropCat (Ban 𝕜 P)) (s t u : Speed) (k l : Offset)

/-- Stack levels and lanes. -/
abbrev stacked : ZMod 2 → Ban 𝕜 P := parity (fun n => (X n).seq.tower)

/-- Thinness of static lanes. -/
abbrev Sparse : Prop := ThinLanes Ban.rank (fun n => (X n).seq)

/-- The realization relation. -/
def Folds (F : ∀ n, X n ⟶ Y (k.l n)) (g : ∀ i, stacked X i ⟶ stacked Y (k.p i)) : Prop :=
  ∃ f, (∀ n, Emits (F n).mat ((X n).seq.level s) ((Y (k.l n)).seq.level t) (f n)) ∧
    Rolls k f g

/-- The folded realization (outside the realization relation this has
arbitrary fallback behavior). -/
def folded (F : ∀ n, X n ⟶ Y (k.l n)) : ∀ i, stacked X i ⟶ stacked Y (k.p i) :=
  roll k (fun n => (F n).mat.emit ((X n).seq.level s) ((Y (k.l n)).seq.level t))

abbrev Foldable (F : ∀ n, X n ⟶ Y (k.l n)) : Prop :=
  Folds X Y s t k F (folded X Y s t k F)

namespace Folds

theorem zero : Folds X Y s t k (fun _ => 0) (fun _ => 0) :=
  ⟨_,fun _ => .zero,.zero ..⟩

theorem id : Folds X X s s .id (fun _ => 𝟙 _) (fun _ => 𝟙 _) :=
  ⟨_,fun _ => .id,.id _⟩

variable {X Y Z s t u k l}
  {F G : ∀ n, X n ⟶ Y (k.l n)}
  {g g' : ∀ i, stacked X i ⟶ stacked Y (k.p i)}

theorem congr (h : Folds X Y s t k F g)
    (hF : ∀ n, F n = G n) (hg : ∀ i, g i = g' i) : Folds X Y s t k G g' := by
  rw [← funext hF,← funext hg]
  exact h

theorem rolls (h : Folds X Y s t k F g) :
    Rolls k (fun n => (F n).mat.emit ((X n).seq.level s) ((Y (k.l n)).seq.level t)) g := by
  obtain ⟨_,hf,h⟩ := h
  exact h.congr (fun n => (hf n).emit_eq.symm) (fun _ => rfl)

theorem folded_eq (h : Folds X Y s t k F g) : folded X Y s t k F = g :=
  h.rolls.roll_eq

theorem foldable (h : Folds X Y s t k F g) : Foldable X Y s t k F := by
  rw [Foldable,h.folded_eq]
  exact h

theorem transfer (h : Folds X Y s t k F g) (h' : Folds X Y s t k G g')
    (e : ∀ n, F n = G n) (i) : g i = g' i := by
  rw [← h.folded_eq,funext e,h'.folded_eq]

theorem add (h : Folds X Y s t k F g) (h' : Folds X Y s t k G g') :
    Folds X Y s t k (fun n => F n + G n) (fun i => g i + g' i) :=
  let ⟨_,hf,h⟩ := h; let ⟨_,hf',h'⟩ := h'
  ⟨_,fun n => (hf n).add (hf' n),h.add h'⟩

theorem neg (h : Folds X Y s t k F g) :
    Folds X Y s t k (fun n => -F n) (fun i => -g i) :=
  let ⟨_,hf,h⟩ := h
  ⟨_,fun n => (hf n).neg,h.neg⟩

theorem sub (h : Folds X Y s t k F g) (h' : Folds X Y s t k G g') :
    Folds X Y s t k (fun n => F n - G n) (fun i => g i - g' i) :=
  let ⟨_,hf,h⟩ := h; let ⟨_,hf',h'⟩ := h'
  ⟨_,fun n => (hf n).sub (hf' n),h.sub h'⟩

theorem smul (h : Folds X Y s t k F g) (c : 𝕜) :
    Folds X Y s t k (fun n => c • F n) (fun i => c • g i) :=
  let ⟨_,hf,h⟩ := h
  ⟨_,fun n => (hf n).smul c,h.smul c⟩

theorem cast (h : Folds X Y s t k F g) (e : k = l) :
    Folds X Y s t l
      (fun n => F n ≫ eqToHom (by rw [e]))
      (fun i => g i ≫ eqToHom (by rw [e])) := by
  subst l
  simpa

theorem comp (h : Folds X Y s t k F g)
    {M : ∀ n, Y n ⟶ Z (l.l n)} {r : ∀ i, stacked Y i ⟶ stacked Z (l.p i)}
    (h' : Folds Y Z t u l M r) :
    Folds X Z s u (k.trans l) (fun n => F n ≫ M _) (fun i => g i ≫ r _) :=
  let ⟨_,hf,h⟩ := h; let ⟨_,hf',h'⟩ := h'
  ⟨_,fun n => (hf n).comp (hf' _),h.comp h'⟩

theorem pow {F : ∀ n, End (X n)} {g : ∀ i, End (stacked X i)}
    (h : Folds X X s s .id F g) (m : ℕ) :
    Folds X X s s .id (fun n => (F n ^ m).asHom) (fun i => (g i ^ m).asHom) := by
  induction m with
  | zero => exact id ..
  | succ m ih =>
    simp_rw [pow_succ]
    exact h.comp ih

end Folds

theorem foldable_of_ocost_zero (F : ∀ n, X n ⟶ Y (k.l n))
    {f : ∀ n, (X n).seq.tower ⟶ (Y (k.l n)).seq.tower} {a : ℝ}
    (hf : ∀ n, Emits (F n).mat ((X n).seq.level s) ((Y (k.l n)).seq.level t) (f n))
    (hocost : ∀ n, ocost (f n) a = 0) : Foldable X Y s t k F :=
  Folds.foldable ⟨f,hf,canRoll_of_ocost_zero hocost⟩

open BSD.P3.Dyad

variable {X Y s t k}

/-- Family estimate after folding. -/
theorem strong_folded {u w : ι → ℝ} {v c : ℤ × ι → ℝ}
    (F : ι → ∀ n, X n ⟶ Y (k.l n))
    (h : PDecay v (fun j => (F j.2 j.1).mat)
      (fun j => (X j.1).seq.level s) (fun j => (Y (k.l j.1)).seq.level t)
      c (fun j => w j.2))
    (hy : Sparse Y)
    (hv : Poly (fun j : ℤ × ι => |u j.2| + |(j.1 : ℝ)|) v)
    (hc : Poly v (fun j => (c j)⁻¹)) :
    (∀ a, Foldable X Y s t k (F a)) ∧
    ∀ i, Strong u w (fun _ => (depthPile hy).folded (k.p i)) (fun a => folded X Y s t k (F a) i) := by
  have hl := h.laneStrong k (w := w) (Y := fun n => (Y n).seq) hy hv hc
  let f (a : ι) (n : ℤ) :=
    (F a n).mat.emit ((X n).seq.level s) ((Y (k.l n)).seq.level t)
  refine ⟨fun a => ⟨f a, fun n => h.emits (n,a), ?_⟩,
    LaneStrong.strong_roll (X := fun n => (X n).seq.tower) (k := k)
      (D := depthPile hy)
      f hl⟩
  exact LaneStrong.canRoll (X := fun n => (X n).seq.tower) (k := k)
      (D := depthPile hy)
    f hl a

theorem fast_folded {c : ℤ → ℝ} (F : ∀ n, X n ⟶ Y (k.l n))
    (h : PDecay (fun n : ℤ => ↑n) (fun n => (F n).mat)
      (fun n => (X n).seq.level s) (fun n => (Y (k.l n)).seq.level t) c (fun _ => 0))
    (hy : Sparse Y)
    (hc : Poly (fun n : ℤ => ↑n) (fun n => (c n)⁻¹)) :
    Foldable X Y s t k F ∧ ∀ i, Fast (folded X Y s t k F i) := by
  obtain ⟨hf,hs⟩ := strong_folded (X := X) (Y := Y) (k := k)
    (u := fun _ => 0) (w := fun _ => 0)
    (fun _ : Unit => F) (h.preindex Prod.fst) hy (by growth_bound) (hc.comp Prod.fst)
  exact ⟨hf (), fun i => (hs i).rapid⟩

end
end BSD.P4.Fold

end OAI.NumberTheory.BirchSwinnertonDyer
