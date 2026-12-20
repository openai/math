module
public import OAI.NumberTheory.BSD.RADCOM.C06.Split.Theory
public import OAI.NumberTheory.BSD.RADCOM.C06.Split.Stages
public import OAI.NumberTheory.BSD.RADCOM.C06.Split.Return.Signature
import OAI.NumberTheory.BSD.RADCOM.C06.Split.Transport
import OAI.NumberTheory.BSD.RADCOM.C06.Split.Integral
import OAI.NumberTheory.BSD.RADCOM.C06.Split.Neutral
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor
public import OAI.NumberTheory.BSD.RADCOM.C06.Split.Game
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Tensor
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawTopology
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawConv

/-!
# Closing splitting

* Base: a base duel via normalization of both shores.
* Back: given a kept witness shore, return to a unary split.
* Gen: assembly at generic fiber.
* Splitting: passage through νη.
-/

noncomputable section

/-! ## Base -/

namespace OAI.NumberTheory.BSD.RADCOM.Split
open Sheet Coh Filter OAI.NumberTheory.HeckeWeil.AR MeasureTheory TopologicalSpace
open scoped Topology

variable {W : Coh}

private lemma shift [W.Here] (t : ℝ) : ∃ P, W.Semi P t ∧ W.r P = 1 := by
  let v := W.place none
  have b (s) := (v.isLine s).bundle
  have r (s) : W.r (v.line s) = 1 := by rw [← W.rk_eta, (v.isLine _).eta, Ob.rk_one]
  have d (s) : W.d (v.line s) = s := by simp [v, Place.d_line]
  have n : W.Neutral (v.line t * v.line (-t)) := by
    rw [← v.add, add_neg_cancel, v.zero]
    exact W.neutral_one
  refine ⟨v.line t, ⟨b _, by rw [d, r, mul_one], fun hx => ?_⟩, r t⟩
  have h := n.semi.le (hx.mul (b _).reg_full)
  rw [hx.deg_mul_full (b _), d, r] at h
  linarith

private lemma shiftScale [W.Here] [W.Scaled] {r : ℝ} (hr : 0 < r) (t : ℝ) :
    ∃ P, W.Semi P t ∧ W.r P = r := by
  obtain ⟨P, s, a⟩ := shift (W := W) t
  obtain ⟨Q, _, _, n, -, b, -⟩ := Scaled.exists_scale (W := W) r hr
  exact ⟨P*Q, add_zero t ▸ s.mul n.semi, by rw [W.r_mul, a, one_mul, b]⟩

private structure Thin (σ : SLaw) (δ : ℝ) : Prop where
  mass : σ.mass = 1
  lower : σ.Lower 0
  upper : σ.Upper δ

private lemma thin [W.Here] [W.Scaled] {A : W.C.Ob} (ha : W.Bundle A) (pa : 0 < W.r A)
    {δ : ℝ} (h : Narrow (W.slope A) δ) :
    ∃ P, W.Bundle P ∧ Thin (W.slope (P*A)) δ := by
  obtain ⟨t, l, u⟩ := h
  obtain ⟨P, s, e⟩ := shiftScale (W := W) (inv_pos.mpr pa) (-t)
  refine ⟨P, s.bundle, ?_, ?_, ?_⟩
  · rw [(s.bundle.mul ha).slope_mass, W.r_mul, e, inv_mul_cancel₀ pa.ne']
  · rw [W.slope_mul s.bundle ha, ← neg_add_cancel t]
    exact s.lower.mul l
  · rw [W.slope_mul s.bundle ha, ← neg_add_cancel_left t δ]
    exact s.upper.mul u

private lemma tendsto_thin {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    {σ : ℕ → SLaw} (h : ∀ n, Thin (σ n) (δ n)) : Tendsto σ atTop (𝓝 1) := by
  refine SLaw.tendsto_dirac ((tendsto_const_nhds (x := 1)).congr fun n => (h n).mass.symm) ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδ
    (fun n => (σ n).dev_nonneg 0) fun n => ?_
  have u := (h n).upper.moment
  rw [(h n).mass] at u
  linarith only [u, (h n).lower.put, (σ n).call_add_put 0, (σ n).put_eq 0]

variable [W.Here] [W.Scaled]
  {G : Type} [MeasurableSpace G] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [MetrizableSpace G] [BorelSpace G]
  {o : Root W G}

private lemma base (r : o.Play) (lim : Compactness W) (ho : o.Valid) : ∃ d : Duel o, d.Base := by
  have mass {d : Duel o} (h : d.Valid) : o.game.mass d = W.r d.l.B * W.r d.r.B :=
    (r.regular.mass h).trans (congrArg₂ _ h.left.bundle.slope_mass h.right.bundle.slope_mass)
  refine Exists.imp (fun d ⟨h, a, b, c⟩ => ⟨h, a, b, c⟩)
    (r.regular.exists_max ⟨o.initial, ho.initial, ?_⟩ ?_)
  · rw [mass ho.initial]
    exact mul_pos ho.pos ho.pos
  intro δ _ hδ w hw mw l r'
  have get (n) : ∃ d : Duel o, d.Valid ∧ Thin (o.game.left d) (δ n) ∧
      Thin (o.game.right d) (δ n) ∧ o.game.prob d = o.game.prob (w n) := by
    have h : (w n).Valid := hw n
    have m := mw n
    rw [mass h] at m
    obtain ⟨P, p, a⟩ := thin h.left.bundle (pos_of_mul_pos_left m (W.r_nonneg _)) (l n)
    obtain ⟨Q, q, b⟩ := thin h.right.bundle (pos_of_mul_pos_right m (W.r_nonneg _)) (r' n)
    obtain ⟨g, e⟩ := r.pad h p q
    refine ⟨_, g, a, b, ((o.game.matches_prob _).smul _ e).prob ?_⟩
    rw [r.regular.mass g]
    exact mul_pos (a.mass.symm ▸ zero_lt_one) (b.mass.symm ▸ zero_lt_one)
  choose d v a b e using get
  obtain ⟨x, y, lx, rx, f, z, sm, t⟩ := lim.duel d v (tendsto_thin hδ a) (tendsto_thin hδ b)
  exact ⟨x, y, lx, rx, f, z, sm, t.congr e⟩

public theorem baseTheory [CompactTheory] [GameTheory] : BaseTheory where
  base h := base (GameTheory.play h) (CompactTheory.compact _) h

end OAI.NumberTheory.BSD.RADCOM.Split

/-! ## Back, Gen, Splitting -/

namespace OAI.NumberTheory.BSD.RADCOM.Split
open Sheet Ob Cut Arr Coh Label OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh}

namespace Retention

variable [W.Metric]
    {P B : W.C.Ob} {R : Retention B}

lemma Good.rank (h : R.Good) : W.r B = 1 := by
  rw [← h.anchor.slope_mass, h.slope, SLaw.mass_one]

lemma Good.neutral (h : R.Good) : W.Neutral B := by
  rw [Neutral, h.anchor.semi_iff, h.slope]
  simp [SLaw.lower_iff, SLaw.upper_iff]

/-- Return a label on kept events along `f`. -/
lemma Back.label {f} (k : R.Back P f) (h : R.Good) {X Y : W.G.Ob} {α : Type}
    [MeasurableSpace α] (L : Label X.End α) (hx : X = gen P * gen B) (hy : Y = gen P)
    (keep : ∀ E, R.Keep P (L.cut E)) :
    ∃ M : Label Y.End α, ∀ E, MeasurableSet E → M.cut E = f (L.cut E) := by
  subst X Y
  have d : CutData (gen P) L.law (fun E => f (L.cut E)) := {
    top := by
      apply eq_of_len (k.reg (keep _)).le
      rw [k.length (keep _), cut_univ, full_mul, Cut.len_mul le_rfl le_rfl]
      change _ ≤ _ * W.r B
      rw [h.rank, mul_one]
    union := fun h1 h2 => by rw [cut_union _ h1 h2, k.sup (keep _) (keep _)]
    size := fun hE => by rw [k.length (keep _), len_cut, len_proj _ hE] }
  exact ⟨d.label, fun _ hE => d.cut_label hE⟩

lemma Good.closed_clear (h : R.Good) (hp : W.Bundle P) :
    IsClosed {x | R.Keep P x ∧ W.Clear (P*B) x} := by
  have g := ((h.closed hp).preimage (continuous_id.prodMk (continuous_const (y := (0:ℝ))))).inter
    (W.isClosed_clear (P*B))
  refine Eq.mp (congrArg IsClosed ?_) g
  ext x
  exact ⟨fun r => ⟨r.1.1, r.2⟩, fun r => ⟨⟨r.1, r.2.eq.ge⟩, r.2⟩⟩

end Retention

variable [W.Strict] [W.Metric] [W.TensorCompat]

lemma solved_of_kept (ret : ReturnsRetained W) {G : Type} [MeasurableSpace G] [Group G]
    [MeasurableMul₂ G] [MeasurableInv G] {o : Root W G} {s : Shore o}
    (hs : s.Valid) (hk : s.Kept) : o.Solved := by
  obtain ⟨R, h, u⟩ := hk
  have a := hs.root.neutral
  have aa := a.mul a
  have z := hs.root.integral
  obtain ⟨f, g, hf, hg, old, cyl, left⟩ := ret R h a.bundle a.bundle o.Z.cut z.reg

  -- Return the witness.
  obtain ⟨M, e⟩ := hf.label h s.U rfl rfl u
  have hm : M.IntegralOn o.A := by
    refine .of_clear_measurable rfl fun E hE => ?_
    rw [e E hE]
    exact ⟨hf.reg (u E), a, (hf.deg (u E)).trans
      (hs.integral.clear (a.mul h.neutral) E).eq⟩
  refine ⟨M.inv, hm.map measurable_inv, ?_⟩
  suffices p : IsProd o.Z (M.tensorLeft (gen o.A)) (M.tensorRight (gen o.A)) by
    unfold Splits Label.inv
    rw [← map_tensorLeft _ _ measurable_inv, ← map_tensorRight _ _ measurable_inv]
    exact p.inv_right.inv_left

  -- Keep the joint, using closure.
  obtain ⟨J, jl, jr, jm⟩ := hs.triangle
  have jr' := (Same.of_eq jr).trans (rehost_same _ (by wt))
  have m : ∀ E, R.Keep (o.A*o.A) (J.cut E) ∧ W.Clear (o.A*o.A*s.B) (J.cut E) := by
    refine J.cut_induction_prod _ (h.closed_clear aa.bundle)
      (fun _ _ i j => ⟨h.sup i.1 j.1, i.2.sup j.2⟩)
      (fun _ _ i j => ⟨h.inf i.1 j.1, i.2.inf j.2⟩) ?_ ?_
    · intro E
      rw [jl]
      refine ⟨?_, (z.tensorRight h.anchor).clear (aa.mul h.neutral) E⟩
      rw [cut_tensorRight]
      exact h.old (z.reg E)
    · intro E
      rw [jr'.cut_eq]
      constructor
      · rw [cut_tensorLeft]
        exact h.left a.bundle (u E)
      · rw [mul_assoc o.A]
        exact (hs.integral.tensorLeft a.bundle).clear (a.mul (a.mul h.neutral)) E

  -- Return the joint, reading the identities on cylinders.
  obtain ⟨K, k⟩ := hg.label h J (by wt) (gen_mul _ _).symm (fun E => (m E).1)
  refine ⟨K, ext_cut fun E hE => ?_, ext_cut fun E hE => ?_, ext_cut fun E hE => ?_⟩
  · rw [cut_fst _ hE, k _ (measurable_fst hE), ← cut_fst _ hE, jl, cut_tensorRight, old]
  · rw [cut_snd _ hE, k _ (measurable_snd hE), ← cut_snd _ hE, jr'.cut_eq, cut_tensorLeft,
      cut_tensorLeft, left rfl _ (u E), e E hE]
  · rw [cut_map _ measurable_mul hE, k _ (measurable_mul hE), ← cut_map _ measurable_mul hE,
      jm, cut_insertFactor, ← cyl_eq (s.U.cut_le_full _), cut_tensorRight, e E hE]
    exact cyl _ (u E)

public theorem backTheory : BackTheory where
  split ret _ _ _ _ _ _ _ _ _ _ := solved_of_kept ret

public theorem genTheory [BackTheory] [CompactTheory] [BaseTheory] [KeepTheory]
    [RetentionTheory] : GenTheory where
  splitGen W _ _ _ _ _ :=
    have ret : ReturnsRetained W := RetentionTheory.returnsRetained W
    { descent := DescProof.quantDesc (CompactTheory.compact W).desc
        (DescProof.exactDesc ret KeepTheory.copy)
      split := fun ho => by
        obtain ⟨d, h⟩ := BaseTheory.base ho
        exact BackTheory.split ret h.left (KeepTheory.events h) }

open TopologicalSpace

lemma SplitGen.splits (genesis : SplitGen W)
    {G : Type} [MeasurableSpace G] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MetrizableSpace G] [BorelSpace G]
    {X : W.N.Ob} (hx : 0 < X.rk) (L : Label (X * X).End G) (hL : L.IsCocycle) :
    ∃ U, L.Splits U := by
  have d := W.νη.dom_all X
  let o : Root W G := ⟨X.widen, (W.νη.label L).rehost _⟩
  have h : (W.νη.link (X*X)).MapsLabel L o.Z :=
    (W.νη.link_mapsLabel (W.νη.dom_mul d d) L).congr (.refl _) (rehost_same _
      (W.νη.ob_mul d d)).symm
  have i := h.integralOn_νη
  rw [W.νη.link_mul d d] at h
  have r : 0 < W.r o.A := (W.r_widen X).symm ▸ hx
  obtain ⟨M, e, p⟩ := genesis.split (o := o) ⟨W.neutral_widen X, r, i,
    h.isCocycle (W.νη.src_link d) (W.νη.tgt_link d) hL⟩
  obtain ⟨U, k⟩ := e.liftLabel_νη (P := X)
  let := metrizableSpaceMetric G
  have : PolishSpace G := inferInstance
  exact ⟨U, (h.splits_iff k).mp p⟩

lemma SplitGen.splitting (h : SplitGen W) : Splitting W.N where
  splits := h.splits
  descent {X A u} hu := by
    obtain ⟨z, hz, q⟩ := h.descent.descend (W.neutral_widen X) (W.neutral_widen A) (W.clear_νη hu)
    obtain ⟨v, hv, rfl⟩ := (W.clear_iff_νη X z).mp hz
    refine ⟨v, hv, ?_⟩
    have c : W.νη.cut u ≤ (gen X.widen * gen A.widen).full :=
      (W.clear_νη hu).split_le_mul
    rw [cost, gcyl, cyl_eq c] at q
    rwₒ [← W.νη.dist_cut _ hu, ← W.r_widen,
      ← W.νη.dist_cut _ (mul_le_full hu (le_refl A.full)), W.νη.cut_mapT,
      W.νη.cut_mul, W.νη.cut_mul, W.νη.cut_fullT, W.νη.arr_mulT, W.νη.arr_swapT, W.νη.arr_idT]
    exact q

public theorem splittingTheory [GenTheory] : SplittingTheory where
  splitting W _ _ _ _ _ := (GenTheory.splitGen W).splitting

end OAI.NumberTheory.BSD.RADCOM.Split
