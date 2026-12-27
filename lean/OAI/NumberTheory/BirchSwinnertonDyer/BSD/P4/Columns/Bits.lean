module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns.Game
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.IntRectRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RankAPI

/-!
# Bit decomposition of sector weight

Here is the crucial estimate needed at the archimedean output of a
score. Each leg contributes with coefficients the differences of grid
labels. Fix the choice of initial table (s). We get a sum in tones of
the form

    A_good B_weight C - A_good_weight ∙ B_all C
      = - A_good (A_weight - B_weight) C.

Thus in the middle factor we analyze grid labels unrestricted on the
two tables. We express them through binary digits. The grid coupling
theorem applies to their rth digits, bounding rank by a geometrically
decreasing factor, times a controlled factor.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns

open _root_.CategoryTheory CategoryTheory Common P2 P3 Interp

def parity (n : ℕ) : Bool := decide (n % 2 = 1)

def digit (n k : ℕ) : ℤ := (parity (n / 2^k)).toNat

lemma digit_step (n : ℕ) : digit n 0 + 2 * ((n/2 : ℕ) : ℤ) = n := by
  simp only [digit,parity,pow_zero,Nat.div_one]
  by_cases h : n % 2 = 1 <;> simp [h] <;> omega

lemma digit_succ (n k : ℕ) : digit n (k+1) = digit (n/2) k := by
  rw [digit,digit,Nat.div_div_eq_div_mul,pow_succ']


lemma digit_sum {n m : ℕ} (h : n < m) :
    ∑ k ∈ Finset.range m, 2^k * digit n k = n := by
  have hm := h.trans Nat.lt_two_pow_self
  clear h
  induction m generalizing n with
  | zero =>
    have : n = 0 := by simpa using hm
    simp [this]
  | succ m ih =>
    rw [Finset.sum_range_succ',pow_zero,one_mul]
    simp_rw [digit_succ,pow_succ' (2:ℤ),mul_assoc]
    rw [← Finset.mul_sum,ih (by rwa [Nat.div_lt_iff_lt_mul (by decide), ← pow_succ]),
      add_comm, digit_step]

variable {Y : GS ℚ} {a : Shape}

namespace Leg

variable (L : Leg Y) (r : Round)
  (R : Realization) [R.World] (x : ℝ)

/-- Being a mask locally (so uniformly cheap, no matter the sets). -/
def Mask (e : Entry) (a : Tone (R.sWire x) arch) : Prop :=
  ∀ y, ∃ S, a y = R.mask x (L.player r R x).slot (L.table r e) S

lemma mask_paid {e a} (h : L.Mask r R x e a) : Paid (L.fee r) a := by
  intro y
  obtain ⟨S,hS⟩ := h y
  rw [hS]
  exact (R.mask_admits x _ (L.player r R x).fit (L.B.admissible _ _ r.pos e) S).atFee _

def lead (s : Bool) : Tone (R.sWire x) arch :=
  fixed arch (R.mask x (L.player r R x).slot (L.table r (.first s))
    ((L.arena r).eligible s))

def coda (s) := fixed arch ((L.player r R x).c s)

lemma lead_mask (s) : L.Mask r R x (.first s) (L.lead r R x s) := fun _ => ⟨_,rfl⟩
lemma coda_mask (s) : L.Mask r R x .middle (L.coda r R x s) := fun _ => ⟨_,rfl⟩

variable (M : OneMotive Y a) (b : M.shape)

/-- One coordinate on grid labels, or zero on a boundary coordinate. -/
def get (z : Y.bettiShape → ℕ) : ℕ := Sum.elim z (fun _ => 0) b

lemma get_div (z : Y.bettiShape → ℕ) (q : ℕ) :
    get M b (fun i => z i / q) = get M b z / q := by
  cases b
  · rfl
  · exact (Nat.zero_div _).symm

lemma get_grid (z) : gridVec M z b = get M b z := by
  cases b <;> rfl

variable [Y.IsSemiAV]

def hit {e} (k : ℕ) (i : L.Index r e) : Local arch Bool :=
  (localize (L.arc.label L.G i)).map fun z => parity (get M b z / 2^k)

lemma hit_sum {e} (i : L.Index r e) (y) :
    ∑ k ∈ Finset.range r.n, 2^k * ((L.hit r M b k i y).toNat : ℤ) =
      L.arc.index M L.G i (sector y) b := by
  rw [Arc.index_apply,get_grid]
  refine digit_sum ?_
  cases b
  · exact L.arc.label_lt ..
  · exact r.n.pos

def layer (e : Entry) (k : ℕ) : Tone (R.sWire x) arch :=
  (LocallyConstant.unflip (L.hit r M b k (e := e))).map fun f =>
    R.mask x (L.player r R x).slot (L.table r e) {i | f i}

lemma layer_mask (e k) : L.Mask r R x e (L.layer r R x M b e k) := fun _ => ⟨_,rfl⟩

def diff (s k) := L.layer r R x M b (.first s) k - L.layer r R x M b .last k

lemma layer_paid (e k) : Paid (L.fee r) (L.layer r R x M b e k) :=
  L.mask_paid _ _ _ (L.layer_mask r R x M b _ _)

lemma diff_paid (s k) : Paid (L.fee r) (L.diff r R x M b s k) :=
  (L.layer_paid r R x M b _ _).sub (L.layer_paid r R x M b _ _)

def album (s) := ∑ k ∈ Finset.range r.n, (2^k : ℕ) • L.diff r R x M b s k

lemma album_paid (s) : Paid (L.fee r) (L.album r R x M b s) :=
  .sum fun _ _ => (L.diff_paid r R x M b _ _).nsmul _

lemma stanza (s k y) :
    (L.lead r R x s * (-L.diff r R x M b s k) * L.coda r R x s) y =
      ∑ i : L.Good r s, ∑ j,
        (((L.hit r M b k j y).toNat : ℤ) - (L.hit r M b k i.val y).toNat) •
          L.op r R x ⟨s,i,j⟩ := by
  rw [diff,neg_sub]
  exact ((L.player r R x).bit_diff s (fun i => L.hit r M b k i y)
    (fun j => L.hit r M b k j y)).symm

lemma verse (s y) :
    (L.lead r R x s * (-L.album r R x M b s) * L.coda r R x s) y =
      ∑ i : L.Good r s, ∑ j,
        L.shade r M ⟨s,i,j⟩ (sector y) b • L.op r R x ⟨s,i,j⟩ := by
  rw [album, ← Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul, loc_sum]
  simp only [← smul_neg, mul_smul_comm, smul_mul_assoc, LocallyConstant.smul_apply,
    stanza, Finset.smul_sum, ← smul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_smul]
  simp only [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_sub]
  rw [Finset.sum_sub_distrib,hit_sum,hit_sum]
  rfl

def tune := ∑ s, L.lead r R x s * (-L.album r R x M b s) * L.coda r R x s

lemma tune_value (y) :
    L.tune r R x M b y = ∑ l, L.shade r M l (sector y) b • L.op r R x l := by
  rw [tune,loc_sum,Fintype.sum_sigma]
  simp_rw [verse,Fintype.sum_prod_type]

lemma neg_paid (s) : Paid (L.fee r) (-L.album r R x M b s) := by
  simpa using Paid.sub .zero (L.album_paid r R x M b s)

omit [Y.IsSemiAV] in
lemma lead_paid (s) : Paid (L.fee r) (L.lead r R x s) :=
  L.mask_paid _ _ _ (L.lead_mask r R x s)

omit [Y.IsSemiAV] in
lemma coda_paid (s) : Paid (L.fee r) (L.coda r R x s) :=
  L.mask_paid _ _ _ (L.coda_mask r R x s)

lemma term_paid (s) : Paid (L.price r)
    (L.lead r R x s * (-L.album r R x M b s) * L.coda r R x s) :=
  ((L.lead_paid _ _ _ _).mul (L.neg_paid r R x M b s)).mul (L.coda_paid _ _ _ _)

lemma tune_paid : Paid (L.price r) (L.tune r R x M b) :=
  Paid.sum fun _ _ => L.term_paid r R x M b _

def rate := (2:ℝ)^(-(1/8:ℝ))

lemma rate_pos : 0 < rate := by unfold rate; positivity

lemma rate_lt_one : rate < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)

lemma rate_pow (k : ℕ) : (((2^k : ℕ) : ℝ))^(-(1/8:ℝ)) = rate ^ k := by
  rw [Nat.cast_pow, Nat.cast_ofNat, rate, ← Real.rpow_natCast_mul (by norm_num),
    mul_comm, Real.rpow_mul_natCast (by norm_num)]

def couple (s) := L.arc.coupling L.G s

lemma couple_nonneg (s) : 0 ≤ L.couple s :=
  zero_le_one.trans (L.arc.coupling_spec L.G s).one_le

def loss (s) (D : ℝ) := L.couple s * (1 + D/r.w)

lemma loss_nonneg (s) {D : ℝ} (hD : 0 ≤ D) : 0 ≤ L.loss r s D := by
  have : (0:ℝ) ≤ r.w := by exact_mod_cast r.pos.le
  exact mul_nonneg (L.couple_nonneg _) (by positivity)

lemma loss_mono (s) : Monotone (L.loss r s) :=
  fun _ _ h => mul_le_mul_of_nonneg_left
    (add_le_add_right (div_le_div_of_nonneg_right h (by exact_mod_cast r.pos.le)) _)
    (L.couple_nonneg _)

lemma coupled (s : Bool) (k : ℕ) (y : PlaceOver arch)
    {d c D : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c) (hD : d + c ≤ D) :
    (L.table r (.first s)).Coupled (L.table r .last) y.val.abs
      {i | L.hit r M b k i y} {j | L.hit r M b k j y} d c
      (L.loss r s D * rate^k) := by
  let t := {z | parity (get M b z)}
  have he (e) : {i : L.Index r e | L.hit r M b k i y} =
      {i | (fun a => L.arc.label L.G i (sector y) a / 2^k) ∈ t} := by
    ext i
    simp only [t,_root_.Set.mem_ofPred_eq,get_div]
    rfl
  rw [he,he]
  refine (L.arc.coupling_spec L.G s).coupled r.pos hd hc (sector y) _ (here_sector y)
    (by positivity) t ?_
  rw [rate_pow]
  exact mul_le_mul_of_nonneg_right (L.loss_mono r s hD) (pow_nonneg rate_pos.le _)

variable {S T : Pane arch}

lemma rank_diff (s : Bool) (k : ℕ) (hm : S.CanMove (L.fee r) T)
    {D : ℝ} (hd : 0 ≤ D)
    (h : ∀ y : PlaceOver arch, S.depth y.lab + L.fee r y.lab ≤ D) :
    R.rankA.raw (S.transport T (L.diff r R x M b s k)).raw ≤
      (L.loss r s D * D / R.b) * rate^k := by
  have ha := (L.arena r).admA s
  have hb := (L.arena r).admB
  let η := L.loss r s D * rate^k
  have hn : 0 ≤ η := mul_nonneg (L.loss_nonneg r s hd) (pow_nonneg rate_pos.le _)
  let E := (η * D) • Pole.atBase arch
  have he : 0 ≤ E := smul_nonneg (mul_nonneg hn hd) (Pole.atBase_nonneg _)
  refine (R.mask_coupled x _ (L.player r R x).fit ha hb hm he ?_).2.trans ?_
  · intro y _
    refine ⟨_,_,η,rfl,L.coupled r M b s k y (S.depth_nonneg _) (hb.nonneg _) (h y),?_⟩
    dsimp only [E]
    rw [Pole.smul_apply,y.atBase_lab,mul_one]
    exact mul_le_mul_of_nonneg_left (h y) hn
  · dsimp only [E,η]
    rw [Pole.width_smul,Pole.width_atBase,mul_one]
    exact le_of_eq (by ring)

lemma album_transport (s) (hm : S.CanMove (L.fee r) T) :
    S.transport T (L.album r R x M b s) =
      ∑ k ∈ Finset.range r.n, (2^k : ℕ) • S.transport T (L.diff r R x M b s k) := by
  have ha k := (L.diff_paid r R x M b s k).allows hm
  rw [album, Pane.transport_sum (R.binary_sWire x) hm.sub (fun k _ => (ha k).nsmul _)]
  exact Finset.sum_congr rfl (fun k _ => Pane.transport_nsmul (R.binary_sWire x) (ha k) _)

/-- The whole tune transported: three factors, each moving one fee step. -/
lemma tune_transport (hm : S.CanMove (L.price r) T) :
    S.transport T (L.tune r R x M b) =
      let S' := translate S (L.fee r)
      let S'' := translate S' (L.fee r)
      ∑ s, S.transport S' (L.coda r R x s) ≫
        (-S'.transport S'' (L.album r R x M b s)) ≫ S''.transport T (L.lead r R x s) := by
  have hm' := canMove_after hm
  have hm'' := canMove_after hm'
  have h := R.binary_sWire x
  rw [tune, Pane.transport_sum h hm.sub (fun s _ => (L.term_paid r R x M b s).allows hm)]
  refine Finset.sum_congr rfl fun s _ => ?_
  have ha := (L.lead_paid r R x s)
  have hb := (L.neg_paid r R x M b s)
  rw [Pane.transport_mul h ((ha.mul hb).allows hm')
      ((L.coda_paid r R x s).allows (canMove_translate ..)),
    Pane.transport_mul h (ha.allows hm'') (hb.allows (canMove_translate ..)),
    Pane.transport_neg h ((L.album_paid r R x M b s).allows (canMove_translate ..))]

end Leg

namespace Game

variable {M : OneMotive Y a} {v : Place ℚ} {s t u : ℝ} [Y.IsSemiAV]
variable (G : Game M v s t u) (R : Realization) [R.World] (x : ℝ)

def introNote (b : M.shape) : Local arch ℤ :=
  localize (G.A.origin.base.map fun c => c b)

abbrev tune (b) (i) := (G.A.leg i).tune G.r R x M b

lemma tone_eq (b) :
    (G.score R x).mix ((G.score R x).melody b) =
      scalar _ (G.introNote b) + G.A.m • ∑ i, G.tune R x b i := by
  rw [Score.mix_def]
  refine LocallyConstant.ext fun y => ?_
  simp only [loc_sum, scalar_mul, LocallyConstant.add_apply, LocallyConstant.smul_apply, tune,
    Leg.tune_value]
  rw [scalar_apply, ← zsmul_one]
  exact G.A.weight_color G.r R x (sector y) b

lemma song {S T : Pane arch} (b) (hm : S.CanMove (G.A.price G.r) T) :
    S.transport T ((G.score R x).mix ((G.score R x).melody b)) =
      (emit (R.binary_sWire x) S (G.introNote b) ≫ S.move T (R.sWire x)) +
        G.A.m • ∑ i, S.transport T (G.tune R x b i) := by
  have ha i : S.Allows T (G.tune R x b i) :=
    ((G.A.leg i).tune_paid _ _ _ _ _).allows (hm.mono (G.A.le_price G.r i))
  have hs : S.Allows T (∑ i, G.tune R x b i) := .sum hm.sub (fun i _ => ha i)
  have hz := hm.mono (G.A.nonneg G.r)
  have h := R.binary_sWire x
  rw [tone_eq, Pane.transport_add h ((Columns.Paid.scalar _).allows hz) (hs.nsmul _),
    emit_move h hz, Pane.transport_nsmul h hs, Pane.transport_sum h hm.sub (fun i _ => ha i)]

end Game
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns
