module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Edges

/-! Thermal probe prices of binary GHZ switches. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open Flat H H.Row _root_.Filter Filter Topology
open scoped Classical


open scoped _root_.Matrix
open Long
section
variable {I J L A K : Type} {lam : ℝ}

theorem Rack.Pass.diagonal [DecidableEq I] {R : Rack I} (p : Base) {v : I → ℂ}
    (h : ∀ i j, R.same p i j → v i = v j) (hb : ∀ i, ‖v i‖ ≤ 1) :
    R.Pass R (Matrix.diagonal v) 1 := by
  obtain ⟨w,hw,e,g⟩ := Rack.local_score p v 0 h
  let u := Ker.id R.box ℂ
  let k : Ker R.box R.box ℂ := ⟨fun a b => u.val a b * w b,
    u.sep.mul hw.sep.snd⟩
  have m : k.matrix = Matrix.diagonal w := by
    ext b a
    simp [k,u,Ker.id,Ker.delta_val, Ker.matrix, Matrix.diagonal_apply, eq_comm (a:=a)]
  refine ⟨k,?_,?_⟩
  · rw [m,lifts_iff]
    constructor
    · simp [Matrix.diagonal_apply,e]
    · intro i a ha
      simp [Matrix.diagonal_apply] at ha
      exact ⟨_,ha.1⟩
  · rw [m,Matrix.opNorm_diagonal_le _ zero_le_one]
    intro a
    rcases g a with h|⟨i,hi⟩
    · simp [h]
    · rw [← hi]; exact hb i

theorem Price.add_plot (P : Price Base lam) {R : Rack I} {s : Finset Base} (h : R.On s)
    (x y) :
    P (R.plot (x+y)) ≤ lseTwo (P.slope s) (P (R.plot x)) (P (R.plot y)) := by
  rw [Rack.plot,Rack.pack_add]
  exact P.add_le_lse h _ _

namespace Cap

def cat (X : Matrix A I K) (Y : Matrix A J K) : Matrix A (I ⊕ J) K :=
  Matrix.of fun a => Sum.elim (X a) (Y a)

def pile (X : Matrix I A K) (Y : Matrix J A K) : Matrix (I ⊕ J) A K :=
  Matrix.of (Sum.elim X Y)

@[simp] theorem cat_l (X : Matrix A I K) (Y : Matrix A J K) (a i) :
    cat X Y a (.inl i) = X a i := rfl
@[simp] theorem cat_r (X : Matrix A I K) (Y : Matrix A J K) (a j) :
    cat X Y a (.inr j) = Y a j := rfl

@[simp] theorem pile_l (X : Matrix I A K) (Y : Matrix J A K) (i a) :
    pile X Y (.inl i) a = X i a := rfl
@[simp] theorem pile_r (X : Matrix I A K) (Y : Matrix J A K) (j a) :
    pile X Y (.inr j) a = Y j a := rfl

theorem cat_add [Add K] (X X' : Matrix A I K) (Y Y' : Matrix A J K) :
    cat X Y + cat X' Y' = cat (X+X') (Y+Y') := by
  ext _ (_|_) <;> rfl

theorem cat_smul [Mul K] (X : Matrix A I K) (Y : Matrix A J K) (z : K) :
    z • cat X Y = cat (z • X) (z • Y) := by
  ext _ (_|_) <;> rfl

theorem cat_mul [Fintype I] [Fintype J] [Semiring K]
    (X : Matrix A I K) (Y : Matrix A J K) (Z : Matrix I L K) (W : Matrix J L K) :
    cat X Y * pile Z W = X * Z + Y * W := by
  ext; simp [Matrix.mul_apply]

def coin (lam t : ℝ) : ℂ := Real.exp (t/lam)

theorem coin_ne (lam t) : coin lam t ≠ 0 := by simp [coin]
@[simp] theorem coin_zero (lam) : coin lam 0 = 1 := by simp [coin]
theorem coin_add (lam s t) : coin lam (s+t) = coin lam s * coin lam t := by
  simp [coin,add_div,Real.exp_add]
@[simp] theorem norm_coin (lam t) : ‖coin lam t‖ = Real.exp (t/lam) := by
  rw [coin, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
theorem fee_coin (hp : 0 < lam) (t) : fee lam ‖coin lam t‖ = ↑t := by
  rw [norm_coin,fee_of_pos _ (Real.exp_pos _),Real.log_exp,mul_div_cancel₀ _ hp.ne']

end Cap
open Cap

namespace Long.Full

theorem smul [Fintype I] {X : Matrix A I ℂ} (h : Full X) {z : ℂ} (hz : z ≠ 0) :
    Full (z • X) := by
  obtain ⟨Y,e⟩ := h
  exact ⟨z⁻¹ • Y,by rw [Matrix.smul_mul,Matrix.mul_smul,e,smul_inv_smul₀ hz]⟩

theorem catLeft [Fintype I] [Fintype J] {X : Matrix A I ℂ} (h : Full X)
    (Y : Matrix A J ℂ) : Full (cat X Y) := by
  obtain ⟨Z,e⟩ := h
  exact ⟨pile Z 0,by rw [cat_mul, e, Matrix.mul_zero, add_zero]⟩

end Long.Full

namespace Price

variable (P : Price Base lam) [Fintype A] (R : Rack I) (S : Rack J)
variable (X : Matrix A I ℂ) (Y : Matrix A J ℂ)

theorem cat_left (p) :
    P ((R.sum S).tensor (cat X 0) p) = P (R.tensor X p) := by
  rw [Rack.tensor_eq_plot,Rack.tensor_eq_plot]
  refine P.recode (fun i => (i.1,.inl i.2)) ⟨fun _ _ _ => by simp, fun _ => rfl,?_⟩
  rintro ⟨a,i|j⟩ h
  · exact ⟨(a,i),rfl⟩
  · exact (h rfl).elim

theorem cat_right (p) :
    P ((R.sum S).tensor (cat 0 Y) p) = P (S.tensor Y p) := by
  rw [Rack.tensor_eq_plot,Rack.tensor_eq_plot]
  refine P.recode (fun i => (i.1,.inr i.2)) ⟨fun _ _ _ => by simp, fun _ => rfl,?_⟩
  rintro ⟨a,i|j⟩ h
  · exact (h rfl).elim
  · exact ⟨(a,j),rfl⟩

theorem cat_upper (p) :
    P ((R.sum S).tensor (cat X Y) p) ≤ lseTwo (P.slope (insert p (R.tags S)))
      (P (R.tensor X p)) (P (S.tensor Y p)) := by
  rw [show cat X Y = cat X 0 + cat 0 Y by rw [cat_add,add_zero,zero_add],
    ← P.cat_left R S X,← P.cat_right R S Y]
  simp only [Rack.tensor_eq_plot]
  exact P.add_plot ((Rack.leg_on _ (by simp)).prod
    ((R.sumOn S).mono (Finset.subset_insert ..))) _ _

end Price
namespace Cap

/-- A column operation by contractions. -/
def Gets [Fintype I] (R : Rack I) (X Y : Matrix A I ℂ) : Prop :=
  ∃ m, R.Pass R m 1 ∧ X = Y * m

theorem Gets.le [Fintype I] [Finite A] {R : Rack I} {X Y : Matrix A I ℂ}
    (h : Gets R X Y) (P : Price Base lam) (p) :
    P (R.tensor X p) ≤ P (R.tensor Y p) := by
  obtain ⟨m,hm,rfl⟩ := h
  rw [Rack.tensor_scene,Rack.tensor_scene]
  simpa using P.right_pass (.leg p A) hm Y

theorem Gets.cat [Fintype I] [Fintype J] (R : Rack I) (S : Rack J)
    (X : Matrix A I ℂ) (Y : Matrix A J ℂ)
    {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    Gets (R.sum S) (cat (x • X) (y • Y)) (cat X Y) := by
  refine ⟨Matrix.diagonal (Sum.elim (fun _ => x) (fun _ => y)),.diagonal 0 ?_ ?_,?_⟩
  · rintro (_|_) (_|_) h <;> first | rfl | simp at h
  · rintro (_|_)
    exacts [hx,hy]
  · ext a (i|j) <;> simp [mul_comm]

variable [Fintype A] [Nonempty A] [Fintype I]

theorem stamp (P : Price Base lam) (y s) (R : Rack I)
    {X : Matrix A I ℂ} (hx : Full X) :
    P (R.tensor X (coord s y)) =
      ↑(P.probe true y R X s + tariff lam s * Real.log (Nat.card A)) := by
  rw [show coord s y = hub true s y from rfl, P.probe_eq _ _ _ hx,
    fee_of_pos _ (by exact_mod_cast Nat.card_pos),add_comm,WithBot.coe_add]

theorem Gets.short {R : Rack I} {X Y : Matrix A I ℂ}
    (h : Gets R X Y) (P : Price Base lam) (hx : Full X) (hy : Full Y) (y s) :
    P.probe true y R X s ≤ P.probe true y R Y s := by
  have := h.le P (coord s y)
  rw [stamp _ _ _ _ hx,stamp _ _ _ _ hy,WithBot.coe_le_coe] at this
  linarith

theorem boost (P : Price Base lam) (y s) (R : Rack I)
    {X : Matrix A I ℂ} (hx : Full X) (c) :
    P.probe true y R (coin lam c • X) s =
      P.probe true y R X s + c := by
  have e := stamp P y s R (hx.smul (coin_ne lam c))
  rw [Rack.tensor_smul,P.apply_smul,fee_coin P.pos,stamp _ _ _ _ hx,
    ← WithBot.coe_add,WithBot.coe_eq_coe] at e
  linarith

end Cap

end
open Cap
namespace Fan
variable {lam : ℝ}

variable (F G : Fan) (A : Type) [Fintype A]

def bundle (lam : ℝ) := (F.rack A lam).sum (G.rack A lam)

variable [DecidableEq A]

def wand (lam c : ℝ) : Matrix A A ℂ :=
  coin lam (c + F.center lam (Nat.card A)) • 1

def both (lam a b : ℝ) : Matrix A (A ⊕ A) ℂ :=
  cat (F.wand A lam a) (G.wand A lam b)

def first (lam a : ℝ) : Matrix A (A ⊕ A) ℂ :=
  cat (F.wand A lam a) 0

theorem full_wand (lam c) : Full (F.wand A lam c) :=
  .smul .one (coin_ne _ _)

theorem full_both (lam a b) : Full (F.both G A lam a b) :=
  .catLeft (F.full_wand ..) _

theorem full_first (lam a) : Full (F.first A lam a) :=
  .catLeft (F.full_wand ..) _

omit [Fintype A] in
theorem wand_add (lam c t) :
    F.wand A lam (c+t) = coin lam t • F.wand A lam c := by
  unfold wand
  rw [add_comm c t,add_assoc,coin_add,smul_smul]

omit [Fintype A] in
theorem both_add (lam a b t) :
    F.both G A lam (a+t) (b+t) = coin lam t • F.both G A lam a b := by
  rw [both,both,wand_add,wand_add,cat_smul]

theorem first_gets (lam a b) :
    Gets (F.bundle G A lam) (F.first A lam a) (F.both G A lam a b) := by
  simpa [first,both,bundle] using Gets.cat (F.rack A lam) (G.rack A lam) (F.wand A lam a)
    (G.wand A lam b) (x:=1) (y:=0) (by simp) (by simp)

theorem both_gets (hp : 0 < lam) {a b c d} (ha : a ≤ c) (hb : b ≤ d) :
    Gets (F.bundle G A lam) (F.both G A lam a b) (F.both G A lam c d) := by
  rw [show a = c + (a-c) by ring, show b = d + (b-d) by ring, both, wand_add,wand_add]
  apply Gets.cat <;> rw [norm_coin,Real.exp_le_one_iff,div_le_iff₀ hp] <;> linarith

/-- Short normalized switch cost. Probe temperature x. -/
def short (P : Price Base lam) (x s a b : ℝ) :=
  P.probe true (lam*x) (F.bundle G A lam) (F.both G A lam a b) s

def long (P : Price Base lam) (a b : ℝ) :=
  P.long true (F.bundle G A lam) (F.both G A lam a b)

theorem short_antitone (P : Price Base lam) (x a b) {s t} (h : s ≤ t) :
    F.short G A P x t a b ≤ F.short G A P x s a b :=
  P.probe_antitone _ _ _ _ h

variable {P : Price Base lam}

theorem short_limit (hp : P.Sharp) (x a b) :
    Tendsto (fun s => F.short G A P x s a b) atTop (𝓝 (F.long G A P a b)) :=
  hp.tendsto_probe _ _ _ (F.full_both ..)

theorem long_le (hp : P.Sharp) (x s a b) :
    F.long G A P a b ≤ F.short G A P x s a b :=
  hp.long_le _ _ _ (F.full_both ..) s

variable [Nonempty A]

theorem short_mono (P : Price Base lam) (x s) {a b c d} (ha : a ≤ c) (hb : b ≤ d) :
    F.short G A P x s a b ≤ F.short G A P x s c d :=
  (F.both_gets G A P.pos ha hb).short P (F.full_both ..) (F.full_both ..) _ _

theorem short_add (P : Price Base lam) (x s a b t) :
    F.short G A P x s (a+t) (b+t) = F.short G A P x s a b + t := by
  rw [short,both_add, boost _ _ _ _ (F.full_both ..)]
  rfl

variable (hp : P.Sharp)
include hp

theorem long_mono {a b c d} (ha : a ≤ c) (hb : b ≤ d) :
    F.long G A P a b ≤ F.long G A P c d :=
  le_of_tendsto_of_tendsto' (F.short_limit G A hp 0 a b) (F.short_limit G A hp 0 c d)
    (fun _ => F.short_mono G A P _ _ ha hb)

theorem long_add (a b t) :
    F.long G A P (a+t) (b+t) = F.long G A P a b + t :=
  tendsto_nhds_unique_of_eventuallyEq (F.short_limit G A hp 0 _ _)
    ((F.short_limit G A hp 0 a b).add_const t)
    (Eventually.of_forall (fun _ => F.short_add ..))

theorem wand_price (x s a) :
    P ((F.rack A lam).tensor (F.wand A lam a) (coord s (lam*x))) =
      ↑(F.quote (wire x) s lam (Nat.card A) + a +
        tariff lam s * Real.log (Nat.card A)) := by
  rw [wand,Rack.tensor_smul,P.apply_smul,fee_coin P.pos,
    (F.broadcast A lam).warm, ← WithBot.coe_add]
  have h := F.warm_quote hp s x (Nat.card A)
  unfold point at h
  congr 1; linarith

theorem wand_short (x s a) :
    P.probe true (lam*x) (F.rack A lam) (F.wand A lam a) s =
      F.quote (wire x) s lam (Nat.card A) + a := by
  have e := F.wand_price A hp x s a
  rwa [stamp _ _ _ _ (F.full_wand ..), WithBot.coe_eq_coe, add_left_inj] at e

theorem wand_long (a) :
    P.long true (F.rack A lam) (F.wand A lam a) = a := by
  refine tendsto_nhds_unique (hp.tendsto_probe _ (lam*0) _ (F.full_wand ..)) ?_
  simp_rw [show P.probe true (lam*0) (F.rack A lam) (F.wand A lam a) =
    fun s => F.quote (wire 0) s lam (Nat.card A) + a from funext fun _ => F.wand_short A hp ..]
  simpa using (F.quote_long (wire 0) lam (Nat.card A)).add_const a

theorem first_short (x s a) :
    P.probe true (lam*x) (F.bundle G A lam) (F.first A lam a) s =
      F.quote (wire x) s lam (Nat.card A) + a := by
  rw [← F.wand_short A hp,Price.probe,Price.probe,bundle,first,Price.real,
    P.cat_left]
  rfl

theorem first_long (a) :
    P.long true (F.bundle G A lam) (F.first A lam a) = a := by
  convert F.wand_long A hp a using 1
  unfold Price.long Price.probe
  simp only [bundle,first,Price.real,P.cat_left]

theorem short_left (x s a b) :
    F.quote (wire x) s lam (Nat.card A) + a ≤ F.short G A P x s a b := by
  rw [← F.first_short G A hp]
  exact (F.first_gets G A lam a b).short P (F.full_first ..) (F.full_both ..) _ _

omit hp [Nonempty A] in
theorem short_comm (P : Price Base lam) (x s a b) :
    F.short G A P x s a b = G.short F A P x s b a := by
  have e (p) :
      P ((F.bundle G A lam).tensor (F.both G A lam a b) p) =
        P ((G.bundle F A lam).tensor (G.both F A lam b a) p) := by
    rw [Rack.tensor_eq_plot,Rack.tensor_eq_plot]
    refine P.recode (fun z => (z.1,z.2.swap)) ⟨?_,?_,?_⟩
    · rintro _ ⟨_,_|_⟩ ⟨_,_|_⟩ <;> simp [bundle,Rack.tags,Finset.union_comm]
    · rintro ⟨_,_|_⟩ <;> rfl
    · exact fun z _ => ⟨(z.1,z.2.swap),by simp⟩
  simp only [short,Price.probe,Price.real,e]

omit [Nonempty A] in
theorem long_comm (a b) :
    F.long G A P a b = G.long F A P b a :=
  tendsto_nhds_unique_of_eventuallyEq (F.short_limit G A hp 0 _ _)
    (G.short_limit F A hp 0 _ _) (Eventually.of_forall (fun _ => F.short_comm ..))

theorem short_right (x s a b) :
    G.quote (wire x) s lam (Nat.card A) + b ≤ F.short G A P x s a b :=
  (G.short_left F A hp x s b a).trans_eq (G.short_comm ..)

theorem long_left (a b) : a ≤ F.long G A P a b := by
  have := le_of_tendsto_of_tendsto'
    ((F.quote_long (wire 0) lam (Nat.card A)).add_const a)
    (F.short_limit G A hp 0 a b)
    (fun s => F.short_left G A hp 0 s a b)
  simpa using this

theorem long_right (a b) : b ≤ F.long G A P a b :=
  (G.long_left F A hp b a).trans_eq (G.long_comm F A hp ..)

theorem short_upper (x s a b) :
    ↑(F.short G A P x s a b) ≤ lseTwo (P.slope
        (insert (point s lam x) ((F.rack A lam).tags (G.rack A lam))))
      (F.quote (wire x) s lam (Nat.card A) + a : ℝ)
      (G.quote (wire x) s lam (Nat.card A) + b : ℝ) := by
  have e := P.cat_upper (F.rack A lam) (G.rack A lam)
    (F.wand A lam a) (G.wand A lam b) (coord s (lam*x))
  rw [← both,stamp _ _ _ _ (F.full_both ..),
    F.wand_price A hp,G.wand_price A hp,WithBot.coe_add,
    WithBot.coe_add,WithBot.coe_add (G.quote _ _ _ _ + b),lseTwo_add,
    WithBot.add_le_add_iff_right (WithBot.coe_ne_bot)] at e
  exact e

end Fan
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
