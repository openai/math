module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Song
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum.API
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.Gaussian.TensorFun


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops

open Spectrum Compression Filter

section
variable (K : Type) [Fintype K]

/-- A polylog budget (also clipped to n). -/
def allowance (n : ℕ) := min (param K (N n) ^ 31) n

lemma allowance_le : allowance K ≤ id := fun _ => min_le_right ..

lemma scale_top : Tendsto N atTop atTop :=
  tendsto_atTop_mono (fun n => Nat.le_self_pow (by decide : 200 ≠ 0) n) tendsto_id

lemma allowance_full :
    ∀ᶠ n in atTop, allowance K n = param K (N n) ^ 31 := by
  filter_upwards [scale_top.eventually (param_small K (31*200) zero_lt_one)] with n hn
  rw [one_mul, pow_mul] at hn
  have le : (param K (N n)^31)^200 ≤ n^200 := by
    change _ ≤ N n
    exact_mod_cast hn
  exact min_eq_left (le_of_pow_le_pow_left₀ (by decide) (Nat.zero_le _) le)

lemma allowance_large (b : ℕ) :
    ∀ᶠ n in atTop, b * gauge K (N n) ≤ allowance K n := by
  filter_upwards [allowance_full K,
    ((param_top K).comp scale_top).eventually_ge_atTop b] with n e hn
  rw [e,pow_succ']
  exact Nat.mul_le_mul_right _ hn

lemma allowance_room (c d : ℕ) :
    ∀ᶠ n in atTop, c + d * gauge K (N n) + c ≤ allowance K n ∧
      gauge K (N n) ≤ allowance K n := by
  filter_upwards [allowance_large K (c+d+c), allowance_large K 1] with n h h'
  rw [add_mul,add_mul] at h
  have hg : 1 ≤ gauge K (N n) :=
    Nat.one_le_pow _ _ (le_trans (by decide) (param_big ..))
  have : c ≤ c * gauge K (N n) := Nat.le_mul_of_pos_right c hg
  exact ⟨(Nat.add_le_add (Nat.add_le_add this le_rfl) this).trans h, by simpa using h'⟩

end

lemma window_small (c : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, (c : ℝ) / N n ≤ δ := by
  obtain ⟨m,h⟩ := exists_nat_gt ((c:ℝ) / δ)
  filter_upwards [scale_top.eventually_ge_atTop m,
    scale_top.eventually (eventually_gt_atTop 0)] with n hn pos
  rw [div_le_iff₀ (by positivity),mul_comm δ,← div_le_iff₀ hδ]
  exact h.le.trans (Nat.cast_le.mpr hn)

lemma headroom {m c k b a : ℕ} (h : c + k*b + c ≤ a) :
    c*m + k * (m*b) ≤ a*m ∧ c*m + k * (m*b) + c*m^2 ≤ a*m^2 := by
  rw [mul_comm m b,← mul_assoc,← add_mul]
  refine ⟨Nat.mul_le_mul_right _ (le_trans (Nat.le_add_right ..) h),?_⟩
  apply le_trans _ (Nat.mul_le_mul_right _ h)
  rw [add_mul (c + k*b)]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)) le_rfl

open _root_.CategoryTheory CategoryTheory SharedCat

variable {I K : Type} [Fintype I] [Fintype K] {P : K → Pencil} {z : Ribbon}
variable {C : Type} [SmallCategory C] [Abelian C] [LengthInf C] [Linear ℚ C]
  {m : Medium C}

namespace Master
variable (s : Master z I K m) (a : Atlas C) {N : ℕ}

abbrev core (N) := a.part (s.origin N)

omit [Linear ℚ C] in
lemma core_length :
    len (s.core a N) = (1 / (N:ℝ)) ^ Fintype.card (Coord I K) := by
  rw [core,a.part_len,← s.board_size,Company.origin,s.board.size_W]
  simp [Box.volOn,s.board_density]

def cast (hN : 0 < N) : s.A →ₐ[ℚ] Laurent (Coord I K) (End (s.core a N)) :=
  (through (a.bring _).toRingEquiv.toRingHom).toRatAlgHom.comp (s.stride hN).rep

lemma cast_step (hN : 0 < N) (j) :
    s.cast a hN ((s.strideStep hN).z j) = Laurent.z j := by
  change through _ ((s.stride hN).rep ((s.stride hN).zt j)) = _
  rw [Company.Stride.rep_zt,Laurent.z,through_single,map_one]
  rfl

lemma cast_support {hN : 0 < N} {k x} (h : (s.g hN).Has x (window N k)) :
    (s.cast a hN x).SupportLE k := by
  intro j hj
  apply (loc_le_window hN).mp
  apply h
  rw [Finsupp.mem_support_iff] at *
  intro e
  apply hj
  change (through _ ((s.stride hN).rep x)).coeff j = 0
  rw [through_coeff,e,map_zero]

end Master

namespace Song

variable {s : Recital P z I m} (g : Song s)

/-- Bill with enough slack at mesh scale n. -/
structure Quote (S : Finset g.pre.score.Letter) (E : Finset g.pre.score.EqIdx)
    (B n : ℕ) (δ : ℝ) where
  c : ℕ
  fits : c ≤ B
  bound (l) : l ∈ S → g.pre.score.shift l + Box.ball 1 ≤ Box.ball B
  pos : 0 < N n
  tol : 0 < δ
  close : (c:ℝ) / N n ≤ δ
  room : c + Fintype.card I * gauge K (N n) + c ≤ allowance K n
  limit : gauge K (N n) ≤ allowance K n
  q : g.Bill S E c (N n) pos (min 1 δ)

lemma quote (S : Finset g.pre.score.Letter) (E : Finset g.pre.score.EqIdx) :
    ∃ B, ∀ δ, 0 < δ → ∀ᶠ n in atTop, Nonempty (g.Quote S E B n δ) := by
  obtain ⟨c,h⟩ := g.bill S E
  choose size big using fun l => Box.exists_le_ball (g.pre.score.shift l + Box.ball 1)
  refine ⟨max c (S.sup size),fun δ ht => ?_⟩
  filter_upwards [scale_top.eventually (eventually_gt_atTop 0),
    window_small c ht, allowance_room K c (Fintype.card I),
    scale_top.eventually (h _ (lt_min one_pos ht))] with n hn small room b

  obtain ⟨q⟩ := b hn
  refine ⟨⟨c,le_max_left ..,fun l hl => ?_,hn,ht,small,room.1,room.2,q⟩⟩
  exact (big l).trans (Box.ball_mono (by positivity)
    (Nat.cast_le.mpr ((Finset.le_sup hl).trans (le_max_right ..))))

namespace Quote

variable {g}
variable {S : Finset g.pre.score.Letter} {E : Finset g.pre.score.EqIdx} {B n : ℕ} {δ : ℝ}
variable (r : g.Quote S E B n δ) (a : Atlas C)

lemma wide : r.c ≤ allowance K n :=
  (Nat.le_add_left ..).trans r.room

def values : g.pre.score.Poly →ₐ[ℚ] Laurent (Coord I K) (End (s.core a (N n))) :=
  (s.cast a r.pos).comp (MvPolynomial.aeval (g.value (N n) r.q.answer))

def eval : Poly (Coord I K) r.q.G →ₐ[ℚ] Laurent (Coord I K) (End (s.core a (N n))) :=
  (s.cast a r.pos).comp (r.q.D.eval (s.strideStep r.pos))

def full : g.pre.score.Letter → Poly (Coord I K) r.q.G :=
  Sum.elim r.q.formula (fun _ => 0)


open MvPolynomial (X)

lemma value (l) :
    r.values a (X l) = s.cast a r.pos (g.value (N n) r.q.answer l) := by
  simp [values]

lemma support (l) (hl : l ∈ S) :
    (r.values a (X l)).SupportLE (B * N n) := by
  rw [value]
  apply Master.cast_support
  rw [window_mul r.pos]
  apply (s.g r.pos).mono _ (r.bound l hl)
  rcases l with l | ⟨i,v⟩
  · apply (s.g r.pos).mono (s.g_add_window r.pos (g.book.bounds r.pos l))
    refine add_le_add le_rfl (Box.ball_mono (by positivity) ?_)
    rw [div_le_one (Nat.cast_pos.mpr r.pos)]
    exact Nat.cast_le.mpr r.pos
  · apply (s.g r.pos).mono (r.q.power i v hl).1
    exact add_le_add le_rfl (Box.ball_mono (le_min zero_le_one r.tol.le) (min_le_left ..))

lemma now (l) (hl : .inl l ∈ S) :
    r.eval a (r.q.formula l) = r.values a (X (.inl l)) ∧
    (r.q.formula l).DegreeLE (allowance K n) ∧
    (r.q.formula l).Motion (N n) (.ofBox (g.book.P.shift l)) δ ∧
    (l ∈ g.book.score.soft → (r.q.formula l).LinearLE r.q.D.basic 0) := by
  obtain ⟨e,h,b⟩ := r.q.direct l hl
  rw [value]
  exact ⟨congrArg (s.cast a r.pos) e,h.degree (Nat.cast_le.mpr r.wide),
    (h.shift_one r.pos r.tol.le (add_le_add le_rfl
      (Box.ball_mono (by positivity) r.close))).motion r.tol.le,b⟩

lemma power (l) (hl : l ∈ S) (hs : l ∈ g.pre.soft) :
    ∃ (k : ℕ) (p : Poly (Coord I K) r.q.G), 1 ≤ k ∧ k ≤ n^(200*10) ∧ k ∈ dyadic ∧
      r.eval a p = r.values a (X l) ^ k ∧
      p.DegreeLE (allowance K n * k) ∧
      p.Motion (N n * k) (.ofBox (g.pre.shift l)) δ ∧
      p.LinearLE r.q.D.basic 0 := by
  have eq : N n ^ 10 = n ^ (200*10) := pow_mul n 200 10 |>.symm
  rw [← eq]
  rcases l with l | ⟨i,v⟩
  · obtain ⟨e,d,h,b⟩ := r.now a l hl
    refine ⟨1,r.q.formula l,le_rfl,Nat.one_le_pow _ _ r.pos,⟨0,pow_zero _⟩,?_⟩
    rw [pow_one,mul_one,mul_one]
    exact ⟨e,d,h,b hs⟩
  · obtain ⟨_,k,hk,le,p,e,h⟩ := r.q.power i v hl
    have lo : 1 ≤ k := by obtain ⟨_,rfl⟩ := hk; exact Nat.one_le_pow _ _ (by decide)
    refine ⟨k,p,lo,le,hk,?_,h.degree ?_,?_,h.linear⟩
    · rw [value,← map_pow]
      exact congrArg (s.cast a r.pos) e
    · exact_mod_cast show k * gauge K (N n) ≤ allowance K n * k from
        (mul_comm ..).trans_le (Nat.mul_le_mul_right _ r.limit)
    · exact (h.shift r.pos r.tol.le (nsmul_le_nsmul_right
        (add_le_add le_rfl (Box.ball_mono (le_min zero_le_one r.tol.le)
          (min_le_right ..))) k)).motion r.tol.le

lemma cert (e) (he : .inl e ∈ E) :
    MvPolynomial.aeval r.full (g.pre.score.rel (.inl e)) ∈
      Poly.cert (r.eval a) r.q.D.basic (allowance K n) (B * N n) := by
  have h := Poly.cert_mono r.wide (Nat.mul_le_mul_right _ r.fits)
    (Dictionary.thin_le_cert _ _ _ (r.q.cert e he))
  change MvPolynomial.aeval _ (MvPolynomial.rename g.pre.old _) ∈ _
  rw [MvPolynomial.aeval_rename]
  refine Submodule.span_mono ?_ h
  rintro _ ⟨M,L,rfl,d,b,hz⟩
  exact ⟨M,L,rfl,d,b,⟨(congrArg (s.cast a r.pos) hz.vanishes).trans (map_zero _),
    hz.deg,hz.supp,hz.linear⟩⟩

def mesh : Mesh g.pre.score.shifts S E B (200*10) δ n (allowance K n) dyadic
    (End (s.core a (N n))) where
  G := r.q.G
  basic := r.q.D.basic
  card := r.q.count.trans (headroom r.room).2
  card_basic := r.q.count_basic.trans (headroom r.room).1
  eval := r.eval a
  eval_z j := by simp [eval,s.cast_step]
  eval_supp x := by
    simp only [eval,AlgHom.comp_apply,Dictionary.eval_X]
    exact s.cast_support a ((r.q.local_gen x).mono (window_mono (max_le r.wide r.limit)))
  val := r.values a
  val_supp := r.support a
  commute _ _ _ := (Commute.all ..).map (s.cast a r.pos)
  direct := Set.range g.pre.old
  power := g.pre.soft
  cover := by
    rintro (l|v) _
    · exact .inl ⟨l,rfl⟩
    · exact .inr trivial
  formula := r.full
  direct_ok := by
    rintro _ hl ⟨l,rfl⟩
    exact r.now a l hl
  power_ok := r.power a
  rel := by
    rintro (e|e) he
    · exact .inr ⟨fun _ hl =>
        let ⟨l,_,h⟩ := Finset.mem_map.mp hl
        ⟨l,h⟩, r.cert a e he⟩
    · exact .inl ⟨fun _ hl => (g.pre.used hl).1,
        (congrArg (s.cast a r.pos) (g.relations _ r.pos _)).trans (map_zero _)⟩

def performance (ω : Gauss.TensorFun (Coord I K) a.T) :
    Realization g.pre.score.shifts S E B (200*10) δ n (allowance K n) dyadic where
  C := a.T
  ω := ω.toArrayFun
  F := s.core a (N n)
  pos := by
    rw [ω.size_eq,rk_id,s.core_length]
    have := r.pos
    positivity
  mesh := r.mesh a

end Quote

theorem realizes [Nonempty I] (a : Atlas C) :
    Realizes.{0,0} g.pre.score.shifts (allowance K) dyadic := by
  obtain ⟨ω⟩ := a.gaussian.exists_tensorFun (Coord I K)
  intro S E _
  obtain ⟨B,q⟩ := g.quote S E
  refine ⟨B,200*10,fun δ hδ => (q _ hδ).frequently.mono ?_⟩
  rintro n ⟨r⟩
  exact ⟨r.performance a ω⟩

end Song

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops
