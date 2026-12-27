module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Edges.Opp.Tests
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Edges.Opp.Stage.Claims

/-!
# Pulse grids

Choose test, filler, twin, and horizontal pulse sequences. Set up
transverse tests on a single tape.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology

namespace BSD.P2.Edges.Opp

open SharedCat

/-- Central shifts. -/
def zz (t : ℝ) : TimeAxis := ⟨t,1⟩

@[simp] theorem t_zz (t : ℝ) : (zz t).t = t := rfl
@[simp] theorem R_zz (t : ℝ) : (zz t).R = Real.exp t := rfl

variable {O : H.Arith}

structure Grid where
  frac : ℕ → ℝ
  pos (n) : 0 < frac n
  bound (n) : frac n ≤ 4

namespace Grid

variable (G : Grid)

def radius (n : ℕ) : ℝ := (1 / ((n:ℝ)+1)) / 16
theorem radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity
theorem radius_le (n : ℕ) : radius n ≤ 1/16 :=
  div_le_div_of_nonneg_right ((div_le_self zero_le_one (by simp))) (by norm_num)
theorem small : Tendsto radius atTop (𝓝 0) := by
  have h := tendsto_one_div_add_atTop_nhds_zero_nat.div_const (16:ℝ)
  rwa [zero_div] at h

def r (n : ℕ) := G.frac n * radius n

lemma rpos (n : ℕ) : 0 < G.r n := mul_pos (G.pos n) (radius_pos n)

lemma rbound (n : ℕ) : G.r n ≤ 1/4 := by
  apply (mul_le_mul (G.bound n) (radius_le n) (radius_pos n).le (by norm_num)).trans
  norm_num

lemma lim : Tendsto G.r atTop (𝓝 0) := by
  have h := small.const_mul (4:ℝ)
  rw [mul_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun n => (G.rpos n).le)
    (fun n => mul_le_mul_of_nonneg_right (G.bound n) (radius_pos n).le)

def box (n : ℕ) : FreqBox where
  x := -G.r n
  y := G.r n
  h := G.r n * radius n
  xy := by linarith only [G.rpos n]
  len_le := by linarith only [G.rbound n]
  pos := mul_pos (G.rpos n) (radius_pos n)
theorem thin : ThinBox 0 G.box where
  tendsto_x := by simpa [box] using G.lim.neg
  tendsto_len := by simpa [FreqBox.len,box] using G.lim.add G.lim
  tendsto_ratio := by
    have h := small.div_const 2
    rw [zero_div] at h
    refine h.congr fun n => (eq_div_iff (G.box n).len_pos.ne').mpr ?_
    simp only [FreqBox.len,box]
    ring

variable (S : Stage O)

def seq : S.Needle 1 := ⟨G.box,G.thin⟩

theorem mass (n : ℕ) : (G.seq S).m n = (G.frac n)^2 * (2 * (radius n)^3) / S.F.degree := by
  rw [← Stage.Needle.mass, Stage.Needle.pulse, FreqBox.mu_pulse]
  simp only [seq, box, r, FreqBox.μ, FreqBox.len]
  ring

theorem test_pair (A B : Grid) (n : ℕ)
    (hc : 2*A.frac n + B.frac n ≤ G.frac n) :
    ((G.seq S).pulse n).TestPair ((A.seq S).pulse n) ((B.seq S).pulse n) := by
  have sp : 2*A.r n + B.r n ≤ G.r n := by
    unfold r
    linarith only [mul_le_mul_of_nonneg_right hc (radius_pos n).le]
  have hc : A.r n + B.r n ≤ G.r n := by linarith only [sp,A.rpos n]
  simp only [Stage.Needle.pulse, seq, TimeType.one_g, map_one]
  intro x y hx hy
  have hx := (FreqBox.pulse_ne_iff ..).mp hx.ne'
  have hy := (FreqBox.pulse_ne_iff ..).mp hy.ne'
  rw [FreqBox.pulse_apply, _root_.ite_eq_left hx, FreqBox.pulse_apply, _root_.ite_eq_left hy,
    FreqBox.pulse_apply, _root_.ite_eq_left]
  all_goals simp only [box, Set.mem_Ioo] at hx hy ⊢
  · have h : x.R ≤ 2 * y.R := by
      rw [TimeType.R, TimeType.R, ← div_le_iff₀ (Real.exp_pos _), ← Real.exp_sub,
        ← Real.le_log_iff_exp_le (by norm_num : (0:ℝ) < 2)]
      linarith only [hx.1.2,hy.1.1,hc,G.rbound n,FreqBox.log_two]
    have : 0 < y.R := y.R_pos
    have : 0 < A.r n := A.rpos n
    have : 0 < radius n := radius_pos n
    linear_combination A.r n * radius n * h + y.R * radius n * sp
  · rw [TimeType.mul_t,TimeType.inv_t]
    exact ⟨⟨by linarith only [hx.1.2,hy.1.1,hc], by linarith only [hx.1.1,hy.1.2,hc]⟩,
      by simp [hx.2,hy.2]⟩

def test : Grid where
  frac n := 1 - radius n
  pos n := by linarith only [radius_le n]
  bound n := by linarith only [radius_pos n]

def twin : Grid where
  frac n := 4 * test.frac n
  pos n := mul_pos (by norm_num) (test.pos n)
  bound n := by simp only [test]; linarith only [radius_pos n]

def filler : Grid where
  frac n := radius n / 4
  pos n := div_pos (radius_pos n) (by norm_num)
  bound n := by linarith only [radius_le n]

def horizontal : Grid where
  frac _ := 1
  pos _ := one_pos
  bound _ := by norm_num
end Grid

open Grid

namespace Stage

variable (S : Stage O)

abbrev twinSeq := twin.seq S
abbrev horizSeq := horizontal.seq S
abbrev testMass := (test.seq S).m

theorem twin_mass (n : ℕ) : S.twinSeq.m n = 16 * S.testMass n := by
  unfold twinSeq testMass
  rw [mass,mass]
  simp only [twin]
  ring

theorem lim_test : S.twinSeq.m.Goes S.testMass (1/16) := by
  simpa using (S.twinSeq.m.goes_self.const_mul (1/16)).congr
    (g := S.testMass) (Eventually.of_forall fun n => by beta_reduce; rw [S.twin_mass]; ring)

theorem ratio_test : S.horizSeq.m.Goes S.testMass 1 := by
  have h := (small.const_sub 1).pow 2
  rw [sub_zero,one_pow] at h
  refine Tendsto.mono_left (h.congr fun n => ?_) ultra_le
  rw [eq_div_iff (S.horizSeq.m.pos n).ne']
  unfold horizSeq testMass
  rw [mass,mass]
  simp only [horizontal,test]
  ring
end Stage

variable {F : Level} {p q : Profile}

def far : Filter TimeAxis := comap (fun z => |z.t|) atTop

lemma far_zz : Tendsto zz atBot far := tendsto_comap_iff.mpr tendsto_abs_atBot_atTop

instance : far.NeBot := far_zz.neBot

theorem apart (hp : p.Phase F) (hq : q.Phase F) :
    ∀ᶠ z in far, p ⊓ q.right z = 0 := by
  obtain ⟨a,ha⟩ := hp.compact
  obtain ⟨b,hb⟩ := hq.compact
  have hz : Tendsto (fun z : TimeAxis => |z.t|) far atTop := tendsto_comap
  filter_upwards [hz.eventually (eventually_gt_atTop (a+b))] with z hz
  refine le_antisymm ?_ (le_inf hp.nonneg (hq.right _).nonneg)
  intro x
  change p x ⊓ q (x * z⁻¹) ≤ 0
  by_contra! h
  rw [lt_inf_iff] at h
  have hx := abs_le.mp (ha x h.1.ne')
  have hy := abs_le.mp (hb _ h.2.ne')
  rw [TimeType.mul_t,TimeType.inv_t] at hy
  exact hz.not_ge (abs_le.mpr ⟨by linarith only [hx,hy],by linarith only [hx,hy]⟩)

/-- Choose an infinite list from any frequent family; increasing
indices can be required to satisfy a relation eventual in its second
argument. -/
lemma list_seq {T : Type*} {F : Filter T} {P : T → Prop} (hp : ∃ᶠ t in F, P t)
    (R : T → T → Prop) (h : ∀ t, ∀ᶠ s in F, R t s) :
    ∃ g : ℕ → T, (∀ n, P (g n)) ∧ ∀ i j, i < j → R (g i) (g j) := by
  choose f hf using fun n (a : Fin n → T) =>
    (hp.and_eventually (eventually_all.mpr fun i => h (a i))).exists
  let g : ℕ → T := Nat.strongRec fun n u => f n fun i => u i i.isLt
  have step (n) : P (g n) ∧ ∀ i : Fin n, R (g i) (g n) := by
    have e : g n = f n (fun i => g i) := Nat.strongRec_eq ..
    rw [e]
    exact hf _ _
  exact ⟨g,fun n => (step n).1,fun i j h => (step j).2 ⟨i,h⟩⟩

namespace Stage
variable (S : Stage O) [S.Laws]

theorem slot_pack (p : ℕ → Profile) (hp : ∀ i, 0 ≤ p i)
    {t} (hm : ∀ i, (p i).mu = t)
    (apart : ∀ i j, i < j → p i ⊓ p j = 0)
    (w : ℝ) (s : Finset ℕ) :
    ∃ q : Profile, 0 ≤ q ∧ q.mu = s.card*t ∧
      (∀ j, j ∉ s → q ⊓ p j = 0) ∧
      s.sup (fun i => S.slot w (p i)) = S.slot w q := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,le_rfl,by simp,fun j _ => inf_of_le_left (hp j),by simp⟩
  | @insert i s hi ih =>
    obtain ⟨q,hq,e,d,a⟩ := ih
    refine ⟨p i ⊔ q,hq.trans le_sup_right,?_,?_,?_⟩
    · rw [sup_comm]
      simpa [hi,d i hi,e,hm,add_mul] using mu_mod q (p i)
    · intro j hj
      simp only [Finset.mem_insert,not_or] at hj
      rw [inf_sup_right,d j hj.2]
      rcases (show j ≠ i from hj.1).lt_or_gt with h|h
      · rw [inf_comm,apart _ _ h,sup_idem]
      · rw [apart _ _ h,sup_idem]
    · rw [Finset.sup_insert,a,S.slot_sup _ (hp i) hq]

theorem spans_range (p : ℕ → Profile) (hp : ∀ i, 0 ≤ p i)
    {t} (hm : ∀ i, (p i).mu = t)
    (apart : ∀ i j, i < j → p i ⊓ p j = 0)
    {w} (n : ℕ) (hn : w ≤ n*t) :
    (Finset.range n).sup (fun i => S.slot w (p i)) = ⊤ := by
  obtain ⟨q,hq,e,-,a⟩ := S.slot_pack p hp hm apart w (Finset.range n)
  rw [Finset.card_range] at e
  exact a.trans ((S.slot_top hq).mpr (hn.trans e.ge))

/-- Uniformly trim to obtain an independent spanning list. The
bands can be disjoint even for larger test profiles. -/
lemma basis (hp : p.Phase S.F) (hm : 0 < p.mu) (w : ℝ)
    (hq : q.Phase S.F) (pq : p ≤ q)
    {P : ℝ → Prop} (freq : ∃ᶠ t in atBot, P t) :
    ∃ s : Finset ℝ, (∀ t ∈ s, P t) ∧ ∃ A, s.sup A = ⊤ ∧
      (∑ t ∈ s, size (A t)) = dim (S.T w) ∧
      ∀ t, A t ≤ S.slot w (p.right (zz t)) := by
  classical
  obtain ⟨g,hg,d⟩ := list_seq freq _ fun t => (eventually_lt_atBot t).and
    (far_zz.eventually (apart (hq.right (zz t)) hq))
  have inj : StrictAnti g := fun _ _ h => (d _ _ h).1
  obtain ⟨n,hn⟩ := exists_nat_gt (max 1 (w⁺ / p.mu))
  obtain ⟨n1,b⟩ := max_lt_iff.mp hn
  have np := zero_lt_one.trans n1
  let x := w⁺ / n
  have xp : 0 ≤ x := div_nonneg (posPart_nonneg _) np.le
  let f t := (x / p.mu) • p.right (zz t)
  have hf t : 0 ≤ f t := smul_nonneg (div_nonneg xp hm.le) (hp.right _).nonneg
  have e t : (f t).mu = x := by simp [f, div_mul_cancel₀ x hm.ne']
  have weak t : f t ≤ p.right (zz t) := by
    have xa : x ≤ p.mu := (div_le_iff₀' np).mpr ((div_lt_iff₀ hm).mp b).le
    exact fun _ => mul_le_of_le_one_left (hp.nonneg _) ((div_le_one hm).mpr xa)
  have weak' t : f t ≤ q.right (zz t) := (weak t).trans fun _ => pq _
  have xn : n * x = w⁺ := mul_div_cancel₀ _ np.ne'
  refine ⟨(Finset.range n).image g, ?_, fun t => S.slot w (f t), ?_, ?_,
    fun t => S.slot_mono _ (hf t) (weak t)⟩
  · simp [hg]
  · rw [Finset.sup_image]
    exact S.spans_range _ (fun _ => hf _) (fun _ => e _)
      (fun i j h => ((inf_le_inf (weak' _) (weak' _)).trans (d _ _ h).2.le).antisymm
        (le_inf (hf _) (hf _))) _ ((le_posPart w).trans xn.ge)
  · have xw : x ≤ w⁺ := div_le_self (posPart_nonneg _) n1.le
    simp only [S.size_slot w (hf _),e,min_eq_right xw,Finset.sum_const,
      Finset.card_image_of_injective _ inj.injective, Finset.card_range,
      nsmul_eq_mul,xn,S.dim_T]

/-- Family of translated slots at a grid. -/
def atGrid (G : Grid) (w : ℝ) (n : ℕ) (t : ℝ) :=
  S.slot w (((G.seq S).pulse n).right (zz t))

abbrev testSlot := S.atGrid test

theorem spans (G : Grid) (w : ℝ) (n : ℕ) : Spans atBot (S.atGrid G w n) :=
  by
    intro P freq
    have hp := (G.seq S).phase n
    obtain ⟨s,h,A,e,-,b⟩ := S.basis hp ((G.seq S).m.pos n) w hp le_rfl freq
    exact ⟨s,h, top_unique (e.ge.trans (Finset.sup_mono_fun fun t _ => b t))⟩
variable {w c : ℝ}

theorem slot_clean (hp : 0 ≤ p) (h : c ≤ w) (hm : p.mu ≤ c) :
    S.slot w p ⊓ pre (S.rad h) ⊥ = ⊥ := by
  rw [← size_eq_zero]
  have e := dirDist_pre_bot (S.rad h) (S.slot c p)
  rw [S.pre_slot h hp, sup_dirDist_right, dirDist, S.size_slot_of_le hp (hm.trans h),
    S.size_slot_of_le hp hm, sub_eq_self] at e
  exact e

variable [S.Local]
theorem grid_rect (G A B : Grid) (w c : ℝ) (n : ℕ)
    (hc : 2*A.frac n + B.frac n ≤ G.frac n) (t : ℝ) :
    S.atGrid A w n t ⊠ S.atGrid B c n t ≤ ((G.seq S).frame w c).d n := by
  apply (((S.shift_slot (zz t) w ((A.seq S).phase n)).rect
    (S.shift_slot _ c ((B.seq S).phase n))).le_iff
      (S.shift_free _ ((G.seq S).free w c n))).mpr
  exact S.rect_le_tri w c (FreqBox.lsc_pulse ..) ((A.seq S).phase n).basic
    ((B.seq S).phase n).basic (G.test_pair S A B n hc)

omit [S.Local] [S.Laws] in
private lemma thinner (A B : Grid) (n : ℕ) (h : A.frac n ≤ B.frac n) :
    (A.seq S).pulse n ≤ (B.seq S).pulse n := by
  have d : A.r n ≤ B.r n := mul_le_mul_of_nonneg_right h (radius_pos n).le
  intro z
  simp only [Needle.pulse,Grid.seq,FreqBox.pulse_apply]
  split
  · rename_i h
    rw [_root_.ite_eq_left ⟨⟨(neg_le_neg d).trans_lt h.1.1,h.1.2.trans_le d⟩,h.2⟩]
    exact mul_le_mul_of_nonneg_right d (radius_pos n).le
  · split
    · exact (FreqBox.pos _).le
    · exact le_rfl

theorem fillers (w c : ℝ) : Tests.Fillers atBot (S.testSlot c) (S.horizSeq.frame w c) := by
  apply Eventually.of_forall
  intro n P h
  have d := S.thinner filler test n (by simp only [filler,test]; linarith only [radius_le n])
  obtain ⟨s,g,A,e,a,r⟩ := S.basis ((filler.seq S).phase n) ((filler.seq S).m.pos n)
    w ((test.seq S).phase n) d h.frequently
  exact ⟨s,g,A,e,a, fun t _ => (rect_mono (r t) le_rfl).trans
    (S.grid_rect horizontal filler test w c n
      (by simp only [horizontal,filler,test]; linarith only [radius_pos n]) t)⟩

theorem light_test (w : ℝ) {c : ℝ} (hc : 0 < c) (n : ℕ) :
    ∀ᶠ t in atBot, Light c (S.testSlot w n t) := by
  have hp := (test.seq S).phase n
  have hr := S.rat_slot w hp
  let x := S.slot w ((test.seq S).pulse n)
  have hs (t) : S.Shift (zz t) x (S.testSlot w n t) := S.shift_slot _ w hp
  rcases (size_nonneg x).eq_or_lt with he | he
  · apply Eventually.of_forall
    intro t
    rw [size_eq_zero.mp ((hs t).size.trans he.symm)]
    exact free_bot.light hc.le
  · have h := Real.tendsto_exp_atBot.mul_const (cost x)
    rw [zero_mul] at h
    filter_upwards [h.eventually (ge_mem_nhds (mul_pos hc he))] with t ht
    exact ⟨(hs t).rat hr, by rw [(hs t).size,(hs t).cost_eq hr,R_zz]; exact ht⟩

variable [Gigs O]

def Sync {a : ℝ} (x : Cut (S.T a)) :=
  ∀ N : S.Needle 1, (N.frame a a).Compatible (N.k a) x

theorem sync_slot (hp : p.Phase S.F) (hw : 0 < w) : S.Sync (S.slot w p) :=
  fun N => N.twin_slot hw hp

theorem test_sync (hw : 0 < w) (n : ℕ) (t : ℝ) : S.Sync (S.testSlot w n t) :=
  S.sync_slot (((test.seq S).phase n).right _) hw

theorem tests (hw : 0 < w) :
    Tests (S.twinSeq.frame w w) (S.twinSeq.k w) atBot S.testMass (S.testSlot w) where
  twin := S.twinSeq.twin hw
  small := (test.seq S).small.mono_left ultra_le
  enough := ⟨_,by norm_num,S.lim_test⟩
  spans := S.spans test w
  compat n t := S.test_sync hw n t _
  valid := by
    apply ultra_le
    filter_upwards [S.twinSeq.small.eventually (ge_mem_nhds hw)] with n hn t
    have hp := ((test.seq S).phase n).right (zz t)
    have em : (((test.seq S).pulse n).right (zz t)).mu = S.testMass n :=
      Profile.mu_right ..
    have hm := em.le.trans (show S.testMass n ≤ S.twinSeq.m n by
      rw [S.twin_mass]; linarith only [S.testMass.pos n])
    have h2 := S.slot_clean hp.nonneg (min_le_right _ _) (le_min hm (hm.trans hn))
    exact ⟨(S.size_slot_of_le hp.nonneg (hm.trans hn)).trans em, h2,
      S.grid_rect twin test test w w n (by simp only [twin]; linarith only [test.pos n]) t⟩

theorem transverse_slot {x : Cut (S.T w)} (hx : S.Sync x) (hc : 0 < c) (hc' : c ≤ cod x)
    (cb : c < w)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Profile, p.Phase S.F ∧ p.mu = c ∧ size (x ⊓ S.slot w p) < ε := by
  have hw := hc.trans cb
  let a := dim (S.T w) - c
  have ha : size x ≤ a := le_sub_comm.mp hc'
  have ha' : a ≤ cod (⊥ : Cut (S.T w)) :=
    (sub_le_self _ hc.le).trans cod_bot.ge
  let P y := ∃ p : Profile, p.Phase S.F ∧ y = S.slot w p
  have fl : Flexible atBot (S.testSlot w) P := by
    refine ⟨Eventually.of_forall fun n => Eventually.of_forall fun t => ?_⟩
    rintro _ ⟨p,hp,rfl⟩ _
    have h := ((test.seq S).phase n).right (zz t)
    exact ⟨_,h.sup hp,(S.slot_sup w h.nonneg hp.nonneg).symm⟩
  have T := S.tests hw
  obtain ⟨k,-,hk,-,hcod,h⟩ := T.enlarge ((size_nonneg x).trans ha) ha' T.twin.bot
    fl ⟨0,.zero,(S.slot_zero w).symm⟩
    (fun _ : Unit => x) (fun _ => hx _) (half_pos hε)
  specialize h ()
  rw [dirDist_bot,min_eq_right ha, dirDist] at h
  have hopen : IsOpen {y | size (x ⊓ y) + c - size y < ε} :=
    isOpen_lt (((continuous_size.comp (continuous_const.inf continuous_id)).add
      continuous_const).sub continuous_size) continuous_const
  have hk' : size (x ⊓ k) + c - size k < ε := by
    linarith only [sub_right_inj.mp hcod, h, hε]
  obtain ⟨y,hy,⟨p,hp,rfl⟩,b⟩ := mem_closure_iff.mp hk _ hopen hk'
  have hc' := (sub_le_sub_iff_left _).mp b
  rw [S.size_slot _ hp.nonneg,posPart_of_nonneg hw.le,min_le_iff] at hc'
  have pc := hc'.resolve_left cb.not_ge
  have hn := ((test.seq S).phase 0)
  let m := (test.seq S).m 0
  have pos : 0 < m := (test.seq S).m.pos 0
  have r := hn.smul (div_nonneg (sub_nonneg.mpr pc) pos.le)
  obtain ⟨t,d⟩ := (apart hp r).exists
  have q := r.right t
  let g := (((c-p.mu)/m) • (test.seq S).pulse 0).right t
  have v := mu_mod p g
  unfold g at v
  rw [d,Profile.mu_zero,add_zero,Profile.mu_right,Profile.mu_smul,
    Needle.mass, div_mul_cancel₀ _ pos.ne',add_sub_cancel] at v
  change (p ⊔ g).mu = c at v
  refine ⟨_, hp.sup q, v, ?_⟩
  apply lt_of_le_of_lt _ hy
  have s := size_sub_le_dirDist (x ⊓ S.slot w (p ⊔ g)) (x ⊓ S.slot w p) |>.trans
    (dirDist_inf_left_le ..)
  rw [dirDist_of_ge (S.slot_mono w hp.nonneg le_sup_left),
    S.size_slot_of_le (hp.nonneg.trans le_sup_left) (v.le.trans cb.le),v] at s
  linarith only [s]

end Stage
end BSD.P2.Edges.Opp

end OAI.NumberTheory.BirchSwinnertonDyer
