module

public import OAI.NumberTheory.BSD.C07.Pair.One.Transfer
public import OAI.NumberTheory.BSD.C07.Pair.One.Restrict
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Directness and length

* Get transfer in general by adding estimates on tiny
  age intervals.
* Fill a diagonal by triangle pieces from good labels.
  This gives its length, even after omitting one label.
* Hence get exact tangent lower bounds at all labels.
* Repeat transfer without exception set: exact directness.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C07

open HeckeWeil.AR Set Filter

universe u

variable {G : Type*} {L : Type u} [RankLat L]

namespace PairOne

section

/-- Add redundancy estimates on successive intervals. -/
theorem redundancy_step {lo hi : L} [Fact (lo ≤ hi)]
    (s : Finset G) (x : G → L) (y : G → Icc lo hi)
    (hy : ∀ i, (y i : L) = lo ⊔ hi ⊓ x i) :
    redundancy s (fun i => hi ⊓ x i) ≤
      redundancy s (fun i => lo ⊓ x i) + redundancy s y := by
  have hull : s.sup (fun i => lo ⊓ x i) ≤ lo ⊓ s.sup (fun i => hi ⊓ x i) :=
    le_inf (Finset.sup_le fun _ _ => inf_le_left)
      (Finset.sup_mono_fun fun _ _ => inf_le_inf Fact.out le_rfl)
  have hl i : len (y i) = len (hi ⊓ x i) - len (lo ⊓ x i) := by
    rw [ShaFiniteness.len_Icc, hy, sup_comm, ← gap_eq_sup, gap_eq, inf_comm _ lo, ← inf_assoc,
      inf_of_le_left (Fact.out : lo ≤ hi)]
  unfold redundancy
  simp_rw [hl]
  rw [Finset.sum_sub_distrib, ShaFiniteness.len_Icc, coe_finset_sup_Icc s y _ hy,
    sup_comm, ← gap_eq_sup, gap_eq, inf_comm _ lo]
  cash only [len_mono hull]

private def Through (p : Coupling L G) (F : Filter G) (h : ℝ) (z : L) : Prop :=
  ∃ good, Frequent F good ∧
    ∀ {J : ℕ} {s : Finset G} {b c : G → ℝ},
      Admissible.{u} p.v.width p.h.width J s b c →
      (∀ i ∈ s, i ∈ good (b i)) →
      redundancy s (fun i => z ⊓ cuts p.v p.h b c i) ≤
        len z * (h / p.v.width * fee p.v.width J s.card)

variable [Infinite G] {p : Coupling L G} {F : Filter G} {h : ℝ}

private theorem through_step {lo hi : L} [Fact (lo ≤ hi)]
    (hc : p.v.Comm p.h) {hl : p.Stable lo} {hh : p.Stable hi}
    (ih : Through p F h lo) (ht : TestBound (p.interval hl hh) F h) :
    Through p F h hi := by
  obtain ⟨a,ha,ih⟩ := ih
  obtain ⟨a',ha',ht⟩ := ht
  refine ⟨fun b => a b ∩ a' b, ⟨fun b => inter_mem (ha.large b) (ha'.large b),
    fun i => ⟨ha.zero i, ha'.zero i⟩⟩, ?_⟩
  intro J s b c he hg
  let q := p.interval hl hh
  apply (redundancy_step _ _ (cuts q.v q.h b c)
    (fun _ => p.coe_interval_rect _ _ hc ..)).trans
  apply (add_le_add (ih he fun i hi => (hg i hi).1) (ht he fun i hi => (hg i hi).2)).trans
  rw [ShaFiniteness.total_Icc, sub_mul]
  exact (add_sub_cancel ..).le

end

def Transfer (p : Coupling L G) (F : Filter G) : Prop :=
  ∀ h : ℝ, 0 < h → 2 * h ≤ min p.v.width 1 → TestBound p F h

theorem transfer [Infinite G] {ν : ℝ} {S : DiagSystem.{u} G ν} {F : Filter G}
    (hc : ∀ T : DiagSystem.{u} G ν, T.Control ν F) (hf : cofinite ≤ F)
    {p : Coupling L G} {a : Age L} (hp : S.valid p a) :
    Transfer p F := by
  intro h hh hh'
  suffices Through p F h (a.boxlet a.height) by
    simpa only [Through, TestBound, a.boxlet_height, top_inf_eq, len_top]
  apply short_steps (P := fun t => Through p F h (a.boxlet t)) a.pos.le
    (div_pos (pow_pos hh 2) S.pos)
  · refine ⟨fun _ => univ, ⟨fun _ => univ_mem, fun _ => trivial⟩, ?_⟩
    intro _ _ _ _ _ _
    simp [redundancy]
  · intro x y hx hxy hy ht ih
    let I : AgeSpan := ⟨x,y,hx,hxy⟩
    exact through_step (lo := I.lo a) (hi := I.hi a) (S.fits hp).vh ih
      (tiny (hc _) hf (S.restrict_valid I hp hy) hh hh' ((le_div_iff₀' S.pos).mp ht))

/-- Anchor capacity. -/
structure Room (A C d : ℝ) : Prop where
  pos : 0 < C
  nonneg : 0 ≤ d
  lt : d < A

structure Plan (A C d : ℝ) (g : G) (s : Finset G) (b c : G → ℝ) : Prop
    extends Room A C d where
  fresh : g ∉ s
  fst : ∀ i ∈ s, 0 ≤ b i
  snd : ∀ i ∈ s, 0 ≤ c i
  pair : ∀ i ∈ s, b i + c i ≤ harm (A - d) C
  sum : ∑ i ∈ s, b i ≤ A - d + C

variable {A C d : ℝ} {s : Finset G} {b c : G → ℝ} {g : G} {p : Coupling L G}

theorem Room.diff (h : Room A C d) : 0 < A - d := sub_pos.mpr h.lt

theorem Room.left (h : Room A C d) : harm (A - d) C < A :=
  (harm_lt_left h.diff h.pos).trans_le (sub_le_self _ h.nonneg)

theorem Room.right (h : Room A C d) : harm (A - d) C ≤ C :=
  harm_le_right h.diff h.pos

def Enough (A C d : ℝ) (J : ℕ) : Prop :=
  1 ≤ (J : ℝ) ∧ max d (harm (A - d) C) ≤ A - A / J

theorem Room.enough (h : Room A C d) : ∃ J, Enough A C d J := by
  obtain ⟨J,hJ⟩ := exists_nat_gt (max 1 (A / (A - max d (harm (A - d) C))))
  use J
  constructor <;> cash only [hJ,h.left,h.lt]

theorem Plan.fst_bound (h : Plan A C d g s b c) {i : G} (hi : i ∈ s) :
    b i ≤ harm (A - d) C :=
  (le_add_of_nonneg_right (h.snd i hi)).trans (h.pair i hi)

theorem Plan.snd_bound (h : Plan A C d g s b c) {i : G} (hi : i ∈ s) :
    c i ≤ C :=
  (le_add_of_nonneg_left (h.fst i hi)).trans ((h.pair i hi).trans h.right)

theorem Plan.wider (h : Plan A C d g s b c) {A' : ℝ} (hw : A ≤ A') :
    Plan A' C d g s b c where
  pos := h.pos
  nonneg := h.nonneg
  lt := h.lt.trans_le hw
  fresh := h.fresh
  fst := h.fst
  snd := h.snd
  pair i hi := (h.pair i hi).trans (harm_mono h.diff h.pos (by gcongr) le_rfl)
  sum := h.sum.trans (by gcongr)

theorem sum_cuts [Infinite G] (h : Plan p.v.width p.h.width d g s b c)
    (hc : p.v.Comm p.h) :
    ∑ i ∈ s, len (cuts p.v p.h b c i) =
      total L * (∑ i ∈ s, b i * c i) / (p.v.width * p.h.width) := by
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [len_cuts hc ⟨h.fst i hi,(h.fst_bound hi).trans h.left.le⟩
    ⟨h.snd i hi,h.snd_bound hi⟩, mul_assoc, div_mul_div_comm, ← mul_div_assoc]

section

variable [DecidableEq G]

theorem cuts_update (p : Coupling L G) (b c : G → ℝ) (g : G) (d : ℝ) :
    cuts p.v p.h (Function.update b g d) (Function.update c g p.h.width) =
      Function.update (cuts p.v p.h b c) g (p.v.pkt g d) := by
  funext i
  by_cases hi : i = g
  · subst i; simp [cuts]
  · simp [cuts, hi]

theorem redundancy_insert_update (hg : g ∉ s) (x : G → L) (z : L) :
    redundancy (insert g s) (Function.update x g z) =
      (∑ i ∈ s, len (x i)) - gap (s.sup x) z := by
  have h (i) (hi : i ∈ s) : Function.update x g z i = x i :=
    Function.update_of_ne (by rintro rfl; contradiction) ..
  rw [redundancy, Finset.sum_insert hg, Finset.sup_insert, Function.update_self,
    Finset.sum_congr rfl (fun i hi => congrArg len (h i hi)),
    Finset.sup_congr rfl h, gap_eq_sup, sup_comm]
  ring

theorem Plan.admissible [Infinite G] {J : ℕ} (h : Plan A C d g s b c)
    (hj : Enough A C d J) :
    Admissible.{u} A C J (insert g s) (Function.update b g d) (Function.update c g C) where
  one_le := hj.1
  fst i hi := by
    by_cases he : i = g
    · rw [he, Function.update_self]
      exact ⟨h.nonneg,(le_max_left ..).trans hj.2⟩
    rw [Function.update_of_ne he]
    have hi := (Finset.mem_insert.mp hi).resolve_left he
    exact ⟨h.fst i hi, (h.fst_bound hi).trans ((le_max_right ..).trans hj.2)⟩
  snd i hi := by
    by_cases he : i = g
    · rw [he, Function.update_self]; exact ⟨h.pos.le,le_rfl⟩
    rw [Function.update_of_ne he]
    have hi := (Finset.mem_insert.mp hi).resolve_left he
    exact ⟨h.snd i hi,h.snd_bound hi⟩
  direct {L} _ p hw hh hc hd := by
    subst C
    have h := h.wider hw
    have e := hd s b c g h.fresh d h.nonneg h.lt h.fst h.snd h.pair h.sum
    simp only [top_inf_eq, gap_of_ge bot_le, len_top, len_bot, sub_zero] at e
    rw [cuts_update p, redundancy_insert_update h.fresh, sum_cuts h hc, gap_eq_sup, sup_comm]
    rw [show cuts p.v p.h b c = fun i => p.rect i (b i) (c i) from rfl, e,
      p.v.len_pkt_of_mem g ⟨h.nonneg,h.lt.le⟩, len_top]
    field_simp [p.h.pos.ne', p.v.pos.ne']
    ring

end

variable [Infinite G] {F : Filter G}

open scoped Topology

/-- If tests can be chosen on good labels with defect at least r, then r ≤ 0.
Fix number of rectangles and width d of anchor; the rest of the choices
can be made *after* learning which labels are good at which depths. -/
theorem Transfer.defect_le (H : Transfer p F) (hd : Room p.v.width p.h.width d)
    (g : G) (n : ℕ) (r : ℝ)
    (ht : ∀ good, Frequent F good →
      ∃ s b c, ∃ x : G → L, Plan p.v.width p.h.width d g s b c ∧ s.card = n ∧
        g ∈ good d ∧ (∀ i ∈ s, i ∈ good (b i)) ∧
        (∀ i ∈ s, x i ≤ p.rect i (b i) (c i)) ∧
        r ≤ (∑ i ∈ s, len (x i)) - gap (s.sup x) (p.v.pkt g d)) :
    r ≤ 0 := by
  classical
  obtain ⟨J,hJ⟩ := hd.enough
  let cost h := total L * (h / p.v.width * fee p.v.width J (n+1))
  rw [← show cost 0 = 0 by simp [cost]]
  have hc : Continuous cost := by unfold cost; fun_prop
  apply ge_of_tendsto ((hc.tendsto 0).mono_left nhdsWithin_le_nhds : Tendsto cost (𝓝[>] 0) _)
  have hv : 0 < min p.v.width 1 / 2 := half_pos (lt_min p.v.pos zero_lt_one)
  refine mem_of_superset (Ioc_mem_nhdsGT hv) (fun h hh => ?_)
  obtain ⟨good,hg,hm⟩ := H h hh.1 ((le_div_iff₀' (by norm_num)).mp hh.2)
  obtain ⟨s,b,c,x,hp,rfl,hgd,hs,hx,hr⟩ := ht good hg
  have hm := hm (hp.admissible hJ) (by
    intro i hi
    by_cases he : i = g
    · rwa [he, Function.update_self]
    rw [Function.update_of_ne he]
    exact hs i ((Finset.mem_insert.mp hi).resolve_left he))
  rw [cuts_update p, Finset.card_insert_of_notMem hp.fresh] at hm
  apply hr.trans
  apply le_trans _ hm
  rw [← redundancy_insert_update hp.fresh]
  apply redundancy_mono
  intro i hi
  by_cases he : i = g
  · rw [he, Function.update_self, Function.update_self]
  rw [Function.update_of_ne he, Function.update_of_ne he]
  exact hx i ((Finset.mem_insert.mp hi).resolve_left he)

omit [Infinite G] in
theorem Frequent.all {good : ℝ → Set G} (h : Frequent ⊤ good) (j : G) (b : ℝ) : j ∈ good b :=
  (eventually_top.mp (h.large b)) j

theorem Transfer.direct (H : Transfer p ⊤)
    (hp : Plan p.v.width p.h.width d g s b c)
    {x : G → L} (hx : ∀ i ∈ s, x i ≤ p.rect i (b i) (c i)) :
    gap (s.sup x) (p.v.pkt g d) = ∑ i ∈ s, len (x i) :=
  ((gap_le_len ..).trans (len_sum ..)).antisymm (sub_nonpos.mp
    (H.defect_le hp.toRoom g s.card _ fun _ hg =>
      ⟨s,b,c,x,hp,rfl,hg.all ..,fun _ _ => hg.all ..,hx,le_rfl⟩))

variable {a : Age L} {cap l e : ℝ}

/-- Fill a diagonal, even omitting a label and working modulo
that label's vertical packet of depth d. By transfer it's enough
to fill it by pieces from rectangles on good labels. We use
wing-pieces (triangular in age × horizontal depth). -/
theorem Transfer.fill (H : Transfer p F) (hf : cofinite ≤ F) (hp : p.Fits a)
    (hd : Room p.v.width p.h.width d) (g : G) (hg : d = 0 ∨ F = ⊤)
    (hl : 0 < l) (hc : cap ∈ Icc 0 a.height)
    (he : e ≤ harm (p.v.width - d) p.h.width) :
    p.density a * (p.v.width - d + p.h.width) * primitive l e cap ≤
      gap (p.omitting a cap l e g) (p.v.pkt g d) := by
  let W := p.v.width - d + p.h.width
  let D := harm (p.v.width - d) p.h.width
  have hcont : Continuous (fun b => p.density a * W * primitive l (e - b) cap) := by
    unfold primitive; fun_prop
  have hb : Tendsto (fun n : ℕ => W / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  rw [show primitive l e cap = primitive l (e - 0) cap by rw [sub_zero]]
  apply le_of_tendsto ((hcont.tendsto 0).comp hb)
  have hd₀ : 0 < D := harm_pos hd.diff hd.pos
  filter_upwards [eventually_gt_atTop 0, hb.eventually (ge_mem_nhds hd₀)] with n hn hb
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let b := W / n
  change b ≤ D at hb
  change p.density a * W * primitive l (e - b) cap ≤ _
  have hb₀ : 0 ≤ b := div_nonneg (add_pos hd.diff hd.pos).le hn'.le
  have hc₁ : e - b ≤ p.h.width := (sub_le_self _ hb₀).trans (he.trans hd.right)
  apply sub_nonpos.mp
  apply H.defect_le hd g n
  intro good h
  obtain ⟨s, hs, hsc⟩ := fresh (inter_mem (hf (h.large b))
    (show ({g} : Set G)ᶜ ∈ cofinite from mem_cofinite.mpr (by simp))) n
  let x (i : G) := p.v.pkt i b ⊓ p.wing a cap l (e - b) i
  refine ⟨s, fun _ => b, fun _ => D - b, x, ?_, hsc, ?_, fun i hi => (hs i hi).1, ?_, ?_⟩
  · refine ⟨hd, fun hi => (hs g hi).2 rfl, fun _ _ => hb₀, fun _ _ => sub_nonneg.mpr hb,
      fun _ _ => (add_sub_cancel ..).le, ?_⟩
    rw [Finset.sum_const, hsc, nsmul_eq_mul]
    exact (mul_div_cancel₀ _ hn'.ne').le
  · rcases hg with h0|rfl
    · rw [h0]; exact h.zero _
    · exact h.all ..
  · intro i _
    exact inf_le_inf le_rfl (iSup₂_le fun u hu => inf_le_right.trans
      (p.h.mono i ((sub_le_self _ (mul_nonneg hl.le hu.1)).trans (sub_le_sub he le_rfl))))
  · refine sub_le_sub ?_ (gap_mono_left (Finset.sup_le fun i hi => ?_) _)
    · have hx i : len (x i) = p.density a * b * primitive l (e - b) cap := by
        unfold x
        rw [inf_comm, (hp.wing_stable i).len_inf_pkt, hp.len_wing hl hc hc₁, max_eq_left hb₀,
          min_eq_right ((div_le_one p.v.pos).mpr (hb.trans hd.left.le))]
        field_simp [p.v.pos.ne']
      simp_rw [hx]
      rw [Finset.sum_const, hsc, nsmul_eq_mul, ← mul_assoc (n : ℝ),
        mul_left_comm _ (p.density a) b, mul_div_cancel₀ _ hn'.ne']
    · exact (hp.v_wing_le_tri i hb₀).trans (Coupling.tri_le_omitting (hs i hi).2)

end PairOne

variable {ν cap l e : ℝ} {p : Coupling L G} {a : Age L}

namespace Coupling

/-- Increase the age price; compare cap-increments. -/
theorem diag_increment (hl : ν ≤ l) {x y : ℝ} (hxy : x ≤ y) :
    len (p.diag a y l e) - len (p.diag a x l e) ≤
      len (p.diag a y ν (e - (l - ν) * x)) - len (p.diag a x ν (e - (l - ν) * x)) := by
  rw [← gap_of_ge (diag_mono hxy le_rfl), ← gap_of_ge (diag_mono hxy le_rfl)]
  calc
    _ ≤ gap (p.diag a y ν (e - (l - ν) * x)) (p.diag a x l e) := by
      rw [← gap_sup (p.diag a y ν _)]
      refine gap_mono_left (diag_le fun g u hu hy _ hb _ hc he => ?_) _
      rcases le_total u x with h|h
      · exact (p.rect_le_diag a g hu h hb hc he).trans le_sup_right
      · exact le_trans (p.rect_le_diag a g hu hy hb hc (by cash only [he,h,hl])) le_sup_left
    _ ≤ _ :=
      gap_anti_right _ (diag_le fun g _ hu hx _ hb _ hc he =>
        p.rect_le_diag a g hu hx hb hc (by cash only [he,hx,hl]))

end Coupling

namespace DiagSystem

open PairOne Coupling

variable [Infinite G] (S : DiagSystem.{u} G ν)

theorem lower_omitting (hp : S.valid p a) (hl : 0 < l)
    (hc : cap ∈ Icc 0 a.height) (he : e ≤ harm p.v.width p.h.width)
    (g : G) :
    p.density a * (p.v.width + p.h.width) * primitive l e cap ≤
      len (p.omitting a cap l e g) := by
  have H := transfer control_cofinite le_rfl hp
  simpa only [p.v.pkt_zero, gap_of_ge bot_le, len_bot, sub_zero] using
    H.fill le_rfl (S.fits hp) (d := 0) ⟨p.h.pos,le_rfl,p.v.pos⟩ g (Or.inl rfl) hl hc
      (e := e) (by rwa [sub_zero])

theorem lower_diag (hp : S.valid p a) (hl : 0 < l)
    (hc : cap ∈ Icc 0 a.height) (he : e ≤ harm p.v.width p.h.width) :
    p.density a * (p.v.width + p.h.width) * primitive l e cap ≤
      len (p.diag a cap l e) :=
  (S.lower_omitting hp hl hc he Classical.ofNonempty).trans (len_mono (omitting_le_diag _))

private theorem len_diag_base (hp : S.valid p a)
    (hc : cap ∈ Icc 0 a.height) (he : e ≤ harm p.v.width p.h.width) :
    len (p.diag a cap ν e) =
      p.density a * (p.v.width + p.h.width) * primitive ν e cap :=
  (S.control_cofinite.upper hp hc he).antisymm (S.lower_diag hp S.pos hc he)

theorem len_diag (hp : S.valid p a) (hl : ν ≤ l)
    (hc : cap ∈ Icc 0 a.height) (he : e ≤ harm p.v.width p.h.width) :
    len (p.diag a cap l e) =
      p.density a * (p.v.width + p.h.width) * primitive l e cap := by
  have hl' := S.pos.trans_le hl
  have hρ := mul_nonneg (p.density_nonneg a) (add_pos p.v.pos p.h.pos).le
  refine le_antisymm ?_ (S.lower_diag hp hl' hc he)
  apply upper_primitive (F := fun t => len (p.diag a t l e)) hl' hc.1 hρ
  · exact len_eq_zero.mpr (le_bot_iff.mp (diag_le_boxlet.trans a.boxlet_zero.le))
  · intro x y hx hxy hy
    apply (diag_increment hl hxy.le).trans
    have he' : e - (l - ν) * x ≤ harm p.v.width p.h.width := by cash only [he,hx,hl]
    rw [S.len_diag_base hp ⟨hx.trans hxy.le,hy.trans hc.2⟩ he',
      S.len_diag_base hp ⟨hx,hxy.le.trans (hy.trans hc.2)⟩ he',
      ← mul_sub, mul_left_comm (y - x)]
    apply mul_le_mul_of_nonneg_left _ hρ
    rw [show e - l * x = e - (l - ν) * x - ν * x by ring]
    exact (primitive_increments S.pos hxy.le).2

theorem omitting_eq (hp : S.valid p a) (hl : ν ≤ l)
    (hc : cap ∈ Icc 0 a.height) (he : e ≤ harm p.v.width p.h.width) (g : G) :
    p.omitting a cap l e g = p.diag a cap l e :=
  eq_of_len_eq (omitting_le_diag g) ((len_mono (omitting_le_diag g)).antisymm
    ((S.len_diag hp hl hc he).le.trans (S.lower_omitting hp (S.pos.trans_le hl) hc he g)))

theorem control_top (hl : ν ≤ l) : S.Control l ⊤ where
  pos := S.pos.trans_le hl
  upper hp hc he := (S.len_diag hp hl hc he).le
  loss hp hc he _ hε := Eventually.of_forall fun g => by
    rw [S.omitting_eq hp hl hc he]
    exact sub_le_self _ hε.le

theorem overlap_bound (hp : S.valid p a) (hl : ν ≤ l)
    (hc : cap ∈ Icc 0 a.height)
    {s : ℝ} (hv : s < p.v.width) (hh : s ≤ p.h.width) (he : e ≤ s) (g : G) :
    p.density a * tangent l s e cap ≤ p.overlap a cap l s e g := by
  exact le_of_forall_pos_le_add fun ε hε => sub_le_iff_le_add.mp
    (eventually_top.mp ((S.control_top hl).tangent_bound hp hc hv hh he hε) g)

theorem transfer_top (hp : S.valid p a) : Transfer p ⊤ :=
  transfer (fun T => T.control_top le_rfl) le_top hp

theorem direct (hp : S.valid p a) (s : Finset G) (b c : G → ℝ) (g : G) (hg : g ∉ s) {d : ℝ}
    (hd : 0 ≤ d) (hd' : d < p.v.width)
    (hb : ∀ i ∈ s, 0 ≤ b i) (hc : ∀ i ∈ s, 0 ≤ c i)
    (hbc : ∀ i ∈ s, b i + c i ≤ harm (p.v.width - d) p.h.width)
    (hs : ∑ i ∈ s, b i ≤ p.v.width - d + p.h.width) :
    gap (s.sup fun i => p.rect i (b i) (c i)) (p.v.pkt g d) =
      total L * (∑ i ∈ s, b i * c i) / (p.v.width * p.h.width) := by
  have h : Plan p.v.width p.h.width d g s b c := ⟨⟨p.h.pos,hd,hd'⟩,hg,hb,hc,hbc,hs⟩
  exact ((S.transfer_top hp).direct h (fun _ _ => le_rfl)).trans
    (sum_cuts h (S.fits hp).vh)

end DiagSystem

end OAI.NumberTheory.BSD.C07
