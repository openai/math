module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Glide.Charge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Price

/-!
# Provision of arithmetic approximations

Sufficient criterion for a geometric primitive (given for all rays)
to admit an arithmetic matrix at claimed cost.
After relabeling registers on each ray, it suffices that:

* There is sparse support.
* Each entry comes from just a single endpoint primitive at an
  endpoint served by the lab; an integer multiplier is allowed.

We then use the vault, entry by entry. Crucially, the endpoint,
knob etc. defining the entry are independent of ray.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Lab
open Cal Glide H.Row Filter _root_.Topology Topology Common.TruncPath

variable {B : Latch} {t : Tip B.U} {a : Arc t.base B.one}
    {b : Batch B t a} {T : Tile} (W : Lab b T)
open Sample Real

abbrev Flags (A : Slot) := W.Ray → Reindex A A

variable {A E D : Slot} (j : ℕ)

/-- Approximation by an arithmetic matrix, after registering with flags
(from arithmetic labels to geometric). -/
@[expose] def Provision (c : ℝ) (p : W.Flags A) (q : W.Flags E)
    (X : W.Ray → Op A E) : Prop :=
  ∃ G : Mat A E Poly, Affordable spine W.K G (c * W.ink j) ∧
    ∀ r : W.Ray, r.Snap j c (p r) (q r) G (X r)

section
variable {W j} {c d : ℝ} {p : W.Flags A} {q : W.Flags E} {s : W.Flags D}
  {X : W.Ray → Op A E} {Y : W.Ray → Op E D}

lemma Provision.mm (h : W.Provision j c p q X) (k : W.Provision j d q s Y) :
    W.Provision j (c+d) p s (fun r => X r ◆ Y r) := by
  obtain ⟨_,ha,h⟩ := h
  obtain ⟨_,ka,k⟩ := k
  exact ⟨_, by rw [add_mul]; exact ha.mm ka, fun r => (h r).mm (k r)⟩

end

/-- Entry criterion; can contribute only when `allowed`. -/
@[expose] def Piece (P : Pier B t) (i : ℕ) (allowed : Prop) (f : W.Ray → ℂ) : Prop :=
  (∀ r, f r = 0) ∨ allowed ∧ ∃ s ∈ W.S.knobs, ∃ k ≤ 2 * T.q j i,
    ∃ m : ℤ, |(m:ℝ)| ≤ 2 ^ (2 * T.q j i) ∧
      ∀ r, f r = m * W.S.tap (r.sit P i) (W.S.tune (r.toll P) s) k

/-! ## Single-entry stamp and cost -/

private def stamp (i) :=
  ((2:ℝ) * T.q j i) • spike + billAt W.α W.β (W.N i) (2 * T.q j i)

private lemma stamp_nonneg (i) : 0 ≤ W.stamp j i :=
  add_nonneg (smul_nonneg (by positivity) spike_nonneg)
    (billAt_nonneg W.α_nonneg W.paid _ _)

private def stampCost := 2 * T.d j + (W.s + 4 * T.d j) * fee W.α

private lemma cost_le : W.stampCost j ≤ 6 * W.ink j := by
  unfold stampCost ink
  nlinarith [W.fee_one, W.pos, T.d_pos j]

private lemma stamp_limit :
    Tendsto (fun i => spine.lam i * fee (W.stamp j i)) spine.u (𝓝 (W.stampCost j)) := by
  have hn := W.tendsto_lam_N
  have hq := T.tendsto_lam_q j
  have hb : Tendsto (fun i => spine.lam i * fee W.β) spine.u (𝓝 0) := by
    simpa using spine.tendsto.mul_const (fee W.β)
  rw [← zero_add (W.stampCost j)]
  refine (hb.add ((hq.const_mul 2).add
    ((hn.add (hq.const_mul 4)).mul_const (fee W.α)))).congr (fun i => ?_)
  simp [stamp,billAt]
  ring

private def disc (i) := exp (fee (W.stamp j i) - W.L * W.N i)

private lemma disc_rate : Rate (W.disc j) (W.stampCost j - W.gain) := by
  apply Rate.exp
  refine ((W.stamp_limit j).sub (W.tendsto_lam_N.const_mul W.L)).congr (fun _ => ?_)
  ring

private structure Issued (i : ℕ) (allowed : Prop) (f : W.Ray → ℂ) (p : Poly) : Prop where
  price : Deposit W.K (W.stamp j i) p
  err (r : W.Ray) : ‖ev r.g.1 (r.z i) p - f r‖ ≤ W.disc j i
  zero : ¬allowed → p = 0 ∧ ∀ r, f r = 0

variable {W j} {P : Pier B t}

private lemma issue (h : W.Serves P) {i : ℕ} {ok : Prop} {f} (hf : W.Piece j P i ok f) :
    ∃ p, W.Issued j i ok f p := by
  rcases hf with hf | ⟨ha,s,hs,k,hk,m,hm,hf⟩
  · exact ⟨0, .mk .zero (fun _ => by simpa [hf] using (W.disc_rate j).nn i)
      (fun _ => ⟨rfl,hf⟩)⟩
  have h2 : |(m:ℝ)| ≤ exp (2 * T.q j i) := by
    refine hm.trans ((pow_le_pow_left₀ (by norm_num) (show 2 ≤ exp 1 by
      linarith [add_one_le_exp 1]) _).trans ?_)
    simp [← exp_nat_mul]
  have hv := h.safe s hs
  have le := billAt_index (b:=W.β) W.α_nonneg (W.N i) hk
  refine ⟨_,.mk (((hv.price _ _).mono le).int_mul m h2) (fun r => ?_)
    (fun e => (e ha).elim)⟩
  rw [map_mul,map_intCast,hf,← mul_sub,norm_mul,Complex.norm_intCast]
  refine (mul_le_mul h2 (hv.error _ _ _ (r.plane i) r.g (h.still _ r.mem) r.n)
    (norm_nonneg _) (exp_pos _).le).trans ?_
  rw [← exp_add,disc,exp_le_exp,← add_sub_assoc]
  refine sub_le_sub_right (le_trans ?_ (far_le (W.stamp_nonneg j i))) _
  rw [stamp,Finsupp.add_apply,Finsupp.smul_apply,spike_inf,smul_eq_mul,mul_one]
  exact add_le_add_right (le _) _

/-! ## Whole-matrix estimates -/

variable {Z : Slot} {ρ : Castline W.S Z} {M N : ℕ → ℕ}
  {X : W.Ray → Op (Cage Z M) (Cage Z N)}
  {G : Mat (Cage Z M) (Cage Z N) Poly}

private lemma overhead (W : Lab b T) (j) :
    ∀ᶠ i in spine.u, ∃ c : ℝ, 0 ≤ c ∧
      spine.lam i * (c + fee (W.stamp j i)) ≤ 8 * W.ink j ∧
      2 * T.q j i * Fintype.card W.S.G ≤ exp c := by
  have hr : Rate (fun i => (2:ℝ) * T.q j i * Fintype.card W.S.G) 0 :=
    ((Rate.const (by norm_num)).free (.q T j)).free (.const (by positivity))
  have hi := W.ink_pos j
  have hc : W.stampCost j < 7 * W.ink j := by linarith [W.cost_le j]
  filter_upwards [(W.stamp_limit j).eventually_le_const hc,hr.pays _ hi] with i hl he
  exact ⟨_,div_nonneg hi.le (spine.pos i).le,by
    rw [mul_add,mul_div_cancel₀ _ (spine.pos i).ne']; linarith, he⟩

private lemma price (hm : Fits T j M) (hn : Fits T j N)
    (h : ∀ i x y, W.Issued j i (Kin (ρ i) x.2 y.2) (fun r => X r i x y) (G i x y)) :
    Affordable spine W.K G (8 * W.ink j) := by
  filter_upwards [W.overhead j] with i hi
  obtain ⟨c,hc,hlo,hhi⟩ := hi
  refine ⟨fun x y n => (h i x y).price.mem n,extra c + W.stamp j i,?_,?_⟩
  · refine ⟨add_nonneg (extra_nonneg hc) (W.stamp_nonneg j i),
      fun v g x y n => ?_, fun g z hz => ?_⟩
    · rw [Finsupp.add_apply,extra_finite,zero_add]
      exact (h i x y).price.fin v g n
    rw [Finsupp.add_apply,extra_arch,exp_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hhi (exp_pos _).le)
    have hs : Sparse (ρ i) ((G i).map (ev g z)) := by
      intro x y he
      rw [Matrix.map_apply, ((h i x y).zero he).1, map_zero]
    exact hs.op (hm i) (hn i) (exp_pos _).le (fun x y => (h i x y).price.arch g z hz)
  rw [bill_add,bill_extra]
  rwa [fee_eq] at hlo

private lemma accurate (hm : Fits T j M) (hn : Fits T j N)
    (h : ∀ i x y, W.Issued j i (Kin (ρ i) x.2 y.2) (fun r => X r i x y) (G i x y)) (r : W.Ray) :
    spine.Cost (eval G r.g.1 r.z - X r) (8 * W.wear j - W.gain) := by
  refine (sparse_cost ρ hm hn (W.disc_rate j) ?_).mono
    (by linarith [W.cost_le j,W.ink_wear j,W.wear_pos j])
  refine Eventually.of_forall fun i => ⟨?_,fun x y => (h i x y).err r⟩
  intro x y he
  obtain ⟨hg,hx⟩ := (h i x y).zero he
  rw [Mat.sub_apply, Matrix.sub_apply, hx, sub_zero, eval,Matrix.map_apply,hg,map_zero]

lemma provision (ρ : Castline W.S Z) {p : W.Flags (Cage Z M)} {q : W.Flags (Cage Z N)}
    (hp : W.Serves P) (hm : Fits T j M) (hn : Fits T j N)
    (hx : ∀ r, spine.Cost (X r) (8 * W.air j))
    (h : ∀ i x y, W.Piece j P i (Kin (ρ i) x.2 y.2)
      (fun r => X r i (p r i x) (q r i y))) :
    W.Provision j 8 p q X := by
  let Y r := (p r).symm.mat ℂ ◆ X r ◆ (q r).mat ℂ
  have hy i x y : ∃ g, W.Issued j i (Kin (ρ i) x.2 y.2) (fun r => Y r i x y) g := by
    apply issue hp
    simpa [Y] using h i x y
  choose g hg using hy
  let G := fun i => Matrix.of (g i)
  refine ⟨G,price (X:=Y) hm hn hg,
    fun r => ⟨?_,accurate (X:=Y) (G:=G) hm hn hg r⟩⟩
  exact ((Place.Cost.perm _).mm ((hx r).mm (Place.Cost.perm _))).mono
    (by linarith [W.air_wear j])

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Lab
