module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Chime.Discord
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Lane
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Prelude


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

open _root_.CategoryTheory CategoryTheory BSD.SharedCat BSD.P3.Radial Filter
open scoped Classical

variable {C : Type*} [Category* C] [Abelian C] [Length C] {X : C}
variable {I : Type} [Fintype I]

namespace Chime

/-- Failure of interpolation at opposite ends of a slot. -/
structure Cross (N : Net I X) (q : Quartet I) (d e M : ℝ) where
  u : Series I X
  v : Series I X
  bdd_u : N.Bdd u
  bdd_v : N.Bdd v
  ne : u ≠ 0
  same : N.Same q.iz 1 u v
  high : ∀ᶠ t in N.supp u, t q.i ∈ Set.Ico 3 M
  narrow : ∀ᶠ t in N.supp u, t q.z ∈ Set.Ico 0 e
  short : ∀ᶠ t in N.supp v, t q.i ∈ Set.Ico 0 d


/-! ## Pass the strip defect through grade -/
section

variable {N : Net I X}

/-- The zone-to-zone test has a rank defect. -/
def Fails (N : Net I X) (s t : Zone I) (f : Term I) : Prop :=
  ∃ u : Series I X, u ≠ 0 ∧ (∀ᶠ v in N.supp u, v ∈ s) ∧
    (∀ᶠ v in N.supp ((N.eval f).act u), v ∉ t)

variable {s t : Zone I}

private lemma rank_finite {a : ℝ} (hs : s.Bdd) (ht : t ≤ (high total a)ᶜ)
    (m : LM I (End X)) :
    let w := N.cut t * m * N.cut s
    ∀ᶠ S in atTop, RankEq w.act (w.boxRank S S) := by
  intro w
  choose b _ hb using (show s.Bdd from hs)
  obtain ⟨n, hn⟩ := above_output (N.cut t * m) (address N.c b)
  have out (u) : ∀ᶠ v in N.supp (w.act u), v ∈ cone (start N.c n) ⊓ (high total a)ᶜ := by
    unfold w
    rw [LM.act_mul]
    simp only [Zone.mem_inf, mem_cone]
    refine Eventually.and ?_ ?_
    · exact N.above_iff.mp (hn _ (N.above_of_lower
        ((N.supp_cut s u).mono fun v hv i => (hb i v hv).1)))
    · rw [LM.act_mul]
      exact (N.supp_cut ..).mono fun _ hv => ht hv
  obtain ⟨T, hT⟩ := cells_finset N.pos hs
  obtain ⟨R, hR⟩ := cells_finset N.pos (bdd_cone (start N.c n) a)
  filter_upwards [eventually_ge_atTop T, eventually_ge_atTop R] with S hTS hRS
  have r : w * LM.crop S = w := by
    unfold w
    rw [mul_assoc, N.cut_crop (fun i hi => hTS (hT hi))]
  have l : LM.crop S * w = w := by
    apply LM.act_ext
    intro u
    rw [LM.act_mul]
    ext i
    rw [LM.act_crop]
    split
    · rfl
    · rename_i hiS; exact (by_contra fun hi => hiS (hRS (hR (N.support_subset (out u) hi)))).symm
  simpa only [mul_assoc, r, l] using w.rankEq_box S S

lemma fails_iff {a : ℝ} (hs : s.Bdd) (ht : t ≤ (high total a)ᶜ)
    (N : Net I X) (f : Term I) :
    ∀ᶠ S in atTop, Fails N s t f ↔
      (N.eval (Term.cut t * f * Term.cut s)).boxRank S S < N.density * vol s := by
  let w := N.cut t * N.eval f * N.cut s
  have ker : (N.cut s).act.ker ≤ w.act.ker := by
    intro u hu
    unfold w
    rw [LinearMap.mem_ker, LM.act_mul, LinearMap.mem_ker.mp hu, map_zero]
  simp only [map_mul, Net.eval_cut]
  filter_upwards [rank_finite (N := N) hs ht (N.eval f)] with S hr
  have rk := N.rank_cut hs
  constructor
  · rintro ⟨u, hn, hu, hf⟩
    by_contra! h
    have eq := rk.ker_eq hr ker h
    have : u ∈ w.act.ker := by
      unfold w
      rw [LinearMap.mem_ker, LM.act_mul, N.zone.mp hu, LM.act_mul, N.outside.mp hf]
    exact hn ((N.zone.mp hu).symm.trans (LinearMap.mem_ker.mp (eq.ge this)))
  · intro h
    have : ¬ w.act.ker ≤ (N.cut s).act.ker :=
      fun h' => h.not_ge (hr.ge_of_ker_le rk h')
    obtain ⟨u, hu, hnu⟩ := SetLike.not_le_iff_exists.mp this
    refine ⟨_, LinearMap.mem_ker.not.mp hnu, N.supp_cut s u, N.outside.mpr ?_⟩
    rw [← LM.act_mul, ← LM.act_mul]
    exact hu

variable {q : Quartet I} {p : Score q}

/-- Below-roof test for escape from trimmed band. -/
def escaped (p : Score q) : Zone I :=
  (high total (roof I))ᶜ ⊓ (slab (ax q.i) 0 p.d)ᶜ

def Defect (N : Net I X) (p : Score q) : Prop :=
  Fails N p.D (escaped p) (.wr q.iz 1 0)

lemma Solution.rank_loss {s : Tune N p} (w : Solution s) : Defect N p := by
  refine ⟨w.d, w.defect, w.hd, ?_⟩
  rw [Net.eval_wr]
  filter_upwards [w.match_below] with v hv
  simp only [escaped, Zone.mem_inf, Zone.mem_compl, mem_slab]
  exact fun h => hv.elim h.1 h.2

lemma crossed (g : N.Graded) (h : Defect N p) :
    Nonempty (Cross N q p.d p.e (roof I - p.K)) := by
  obtain ⟨u, hn, hu, hf⟩ := h
  rw [Net.eval_wr] at hf
  have b : N.Bdd u := ⟨_, p.tail_bdd _ _ _ _, hu⟩
  refine ⟨u, _, b, (g q.iz 1 0).bdd b, hn, (N.same_wr ..).symm,
    hu.mono (fun _ => p.shift_D), ?_, ?_⟩
  · rw [← show p.side q.z = p.e by simp [Score.side]]
    exact hu.mono (fun _ hv => (p.mem_tail.mp hv).2.2 _ ⟨q.ne_iz.symm, q.ne_kz.symm⟩)
  · have low := (g q.iz 1 0).low (hu.mono (fun _ hv => (p.mem_tail.mp hv).1.2))
    filter_upwards [low, hf] with _ hl hh
    by_contra hn'
    simp only [escaped, Zone.mem_inf, Zone.mem_compl, mem_slab] at hh
    exact hh ⟨hl.not_ge, hn'⟩

variable {C' : Type*} [Category* C'] [Abelian C'] [Length C'] {Y : C'} {N' : Net I Y}

lemma through_grade
    (density : N'.density = N.density)
    (rank : ∀ (t : Term I) S, (N'.eval t).boxRank S S ≤ (N.eval t).boxRank S S)
    (h : Defect N p) : Defect N' p := by
  have hs : p.D.Bdd := p.tail_bdd _ _ _ _
  have ht : escaped p ≤ (high total (roof I))ᶜ := inf_le_left
  let f := Term.wr q.iz 1 0
  obtain ⟨S, hS, hS'⟩ := ((fails_iff hs ht N f).and (fails_iff hs ht N' f)).exists
  refine hS'.mpr ((rank _ _).trans_lt ?_)
  rw [density]
  exact hS.mp h

end

/-! ## From crossed bands to tiny square pairs -/

section
variable {N : Net I X} {q : Quartet I} {d e M : ℝ}

private lemma conserve (g : N.Graded) (r a) (e : Edge I) :
    N.Level (N.wr e r a) e.pair :=
  (g e r a).of_diff (N.pair_diff e (fun _ h => N.spec h r a))

private lemma slice {x y : Series I X} {edge : Edge I} {r}
    (hx : N.Bdd x) (hy : N.Bdd y)
    (hne : x ≠ 0) (h : N.Same edge r x y)
    {f} (hf : N.Level (N.wr edge r 0) f) (he : 0 < e) :
    ∃ (a : ℝ) (x' y' : Series I X),
      N.Bdd x' ∧ N.Bdd y' ∧ x' ≠ 0 ∧ N.Same edge r x' y' ∧
      (∀ᶠ t in N.supp x', f t ∈ Set.Ico a (a+e)) ∧
      (∀ᶠ t in N.supp y', f t ∈ Set.Ico a (a+e)) ∧
      N.supp x' ≤ N.supp x ∧ N.supp y' ≤ N.supp y := by
  obtain ⟨band, rfl, k⟩ := N.exists_narrow (hx.tight f) he hne
  exact ⟨band.lo, _, _, hx.cut _, hy.cut _, k, h.map (hf.cut_slab _ _),
    N.cut_band band f x, N.cut_band band f y, N.supp_cut_le _ _, N.supp_cut_le _ _⟩

/-- Result of pivot. -/
private lemma pivot (g : N.Graded) (c : Cross N q d e M)
    (he : 0 < e) (hed : e ≤ d) (hd : d ≤ 1) :
    ∃ (a : ℝ) (x y : Series I X),
      N.Bdd x ∧ N.Bdd y ∧ x ≠ 0 ∧ N.Same q.jz (1-d) x y ∧
      (∀ᶠ t in N.supp x, t q.z ∈ Set.Ico 0 e ∧
        t q.j ∈ Set.Ico (a+2) (a+M+1)) ∧
      (∀ᶠ t in N.supp y, t q.j ∈ Set.Ico a (a+e)) := by
  obtain ⟨a, u, v, bu, bv, nu, same, wju, wjv, lu, lv⟩ :=
    slice c.bdd_u c.bdd_v c.ne c.same
      (N.spec (k := q.j) ⟨q.ne_ij.symm, q.ne_jz⟩ 1 0) he
  refine ⟨a, _, v, (g q.ij d 0).bdd bu, bv, ?_, ?_, ?_, wjv⟩
  · intro eq
    have h := (N.same_wr q.ij d 0 u).symm.rev
    rw [eq] at h
    refine nu (h.eq_zero (a := a) (wju.mono fun _ hw => ⟨hw.1, ?_⟩))
    exact hw.2.trans_le (by gcongr)
  · have fixed : (N.wr q.ij d 0).act v = v :=
      Net.fix_wr (by rw [zero_add]; exact c.short.filter_mono lv)
    exact (fixed ▸
      ((N.transport q.through_iz (show d+(1-d) ≤ 1 by linarith)).pivot same 0))
  · have total : ∀ᶠ t in N.supp u, q.ij.pair t ∈ Set.Ico (3+a) (M+(a+e)) :=
      ((c.high.filter_mono lu).and wju).mono (fun _ h =>
        ⟨add_le_add h.1.1 h.2.1, add_lt_add h.1.2 h.2.2⟩)
    refine ((N.spec (e := q.ij) (k := q.z) ⟨q.ne_iz.symm, q.ne_jz.symm⟩ d 0).slab
      (c.narrow.filter_mono lu)).and ?_
    filter_upwards [(conserve g _ _ _).slab total, N.out q.ij d 0 u] with t ht hi
    change t q.i + t q.j ∈ _ at ht
    change t q.i ∈ _ at hi
    constructor <;> linarith [ht.1, ht.2, hi.1, hi.2]

def Pair (N : Net I X) (e : Edge I) (r s ε : ℝ) : Prop :=
  ∃ (a b : ℝ) (x y : Series I X),
    N.Bdd x ∧ N.Bdd y ∧ x ≠ 0 ∧ y ≠ 0 ∧ N.Same e r x y ∧
    (∀ᶠ t in N.supp x, t e.i ∈ Set.Ico a (a+ε) ∧ t e.j ∈ Set.Ico b (b+ε)) ∧
    (∀ᶠ t in N.supp y, t e.i ∈ Set.Ico (a+s) (a+s+ε) ∧
      t e.j ∈ Set.Ico (b-s) (b-s+ε))

private lemma almost (g : N.Graded) (c : Cross N q d e M)
    (he : 0 < e) (hed : e ≤ d) (her : e ≤ 1-d) :
    ∃ t ∈ Set.Icc 1 (M+2), ∀ (s ε : ℝ),
      dist t s + e < ε / 2 → Pair N q.jz (1-d) s ε := by
  obtain ⟨a, x, y, bx, by', nx, same, hx, hy⟩ := pivot g c he hed (by linarith)
  obtain ⟨b, x', y', bx, by', nx, same, tx, ty, sx, sy⟩ :=
    slice bx by' nx same (conserve g _ _ _) he
  replace hx := hx.filter_mono sx
  replace hy := hy.filter_mono sy
  have ny : y' ≠ 0 := by
    rintro eq
    replace same := same.rev
    rw [eq] at same
    refine nx (same.eq_zero (a := 0) ?_)
    rw [zero_add]
    exact hx.mono (fun _ h => ⟨h.1.1, h.1.2.trans_le her⟩)
  change ∀ᶠ t in N.supp x', t q.j + t q.z ∈ _ at tx
  change ∀ᶠ t in N.supp y', t q.j + t q.z ∈ _ at ty
  refine ⟨b-a, ?_, ?_⟩
  · have := N.neBot nx
    obtain ⟨_, ⟨h₁, h₂⟩, ⟨h₃, h₄⟩, h₅, h₆⟩ := (tx.and hx).exists
    constructor <;> linarith
  · intro s ε near
    rw [Real.dist_eq, ← lt_sub_iff_add_lt, abs_lt] at near
    have small : e < ε / 2 := by linarith
    refine ⟨a-ε/2, b-a-ε/2, y', x', by', bx, ny, nx, same.symm, ?_, ?_⟩
    · filter_upwards [ty, hy] with t ht hj
      constructor <;> constructor <;> linarith [ht.1, ht.2, hj.1, hj.2]
    · filter_upwards [tx, hx] with t ht hz
      constructor <;> constructor <;> linarith [ht.1, ht.2, hz.1.1, hz.1.2]

lemma chorus (g : N.Graded) (hd : d ∈ Set.Ioo (0 : ℝ) 1)
    (h : ∀ e ∈ Set.Ioc (0 : ℝ) 1, Nonempty (Cross N q d e M)) :
    ∃ s > (0 : ℝ), ∀ ε > 0, Pair N q.jz (1-d) s ε := by
  obtain ⟨a, -, ha, lim⟩ := exists_seq_strictAnti_tendsto' (lt_min hd.1 (sub_pos.mpr hd.2))
  have h₁ (n) := (ha n).2.le.trans (min_le_left ..)
  have h₂ (n) := (ha n).2.le.trans (min_le_right ..)
  choose t ht kt using fun n =>
    almost g (h _ ⟨(ha n).1, (h₁ n).trans hd.2.le⟩).some (ha n).1 (h₁ n) (h₂ n)
  obtain ⟨s, hs, f, hf, lim'⟩ := isCompact_Icc.tendsto_subseq ht
  refine ⟨s, zero_lt_one.trans_le hs.1, fun ε he => ?_⟩
  obtain ⟨n, hn⟩ := (((lim'.dist (tendsto_const_nhds (x := s))).add
    (lim.comp hf.tendsto_atTop)).eventually
      (gt_mem_nhds (show dist s s + 0 < ε / 2 by simpa))).exists
  exact kt (f n) _ _ hn

end

/-! ## Conclusion -/

variable {C' : Type*} [Category* C'] [Abelian C'] [Length C'] {Y : C'}
variable {N : Net I X} {N' : Net I Y} {q : Quartet I}

lemma separated
    (hc : N.Chimes q) (hX : 0 < len X) (density : N'.density = N.density)
    (g : N'.Graded)
    (rank : ∀ (t : Term I) S, (N'.eval t).boxRank S S ≤ (N.eval t).boxRank S S) :
    ∃ r > (0 : ℝ), ∃ s > (0 : ℝ), ∀ ε > 0, Pair N' q.jz r s ε := by
  obtain ⟨d, hd, K, h⟩ := scores N hc
  refine ⟨_, sub_pos.mpr hd.2, chorus (M := roof I - K) g hd fun e he => ?_⟩
  obtain ⟨p, rfl, rfl, rfl, ⟨s⟩⟩ := h e he
  obtain ⟨w⟩ := solution hX s
  exact crossed g (through_grade density rank w.rank_loss)

theorem via_pairs
    (hc : N.Chimes q) (hX : 0 < len X)
    (len_eq : len Y = len X) (scale : N'.c = N.c)
    (graded : N'.Graded)
    (rank : ∀ (t : Term I) S, (N'.eval t).boxRank S S ≤ (N.eval t).boxRank S S) :
    ∃ (e : Edge (Fin 4)) (r s : ℝ), N'.Coincidence (e.map q) r s := by
  have density : N'.density = N.density := by
    rw [Geometry.density, Geometry.density, len_eq, scale]
  obtain ⟨r, hr, s, hs, p⟩ := separated hc hX density graded rank
  refine ⟨⟨1, 3, by decide⟩, r, s, hr, hs, fun ε he => ?_⟩
  obtain ⟨a, b, x, y, -, -, hx, -, k⟩ := p ε he
  exact ⟨a, b, x, y, hx, k⟩

end Chime

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
