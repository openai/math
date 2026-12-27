module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Mesh
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Estimates
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Fiber


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time

open P2 Real

structure Envelope (p : Seam) (H S : ℝ) : Prop where
  thickness : ∀ z, exp z.t * p z ≤ H
  nonneg : 0 ≤ H
  span : ∃ a b, a ≤ b ∧ b-a ≤ S ∧ p.times ⊆ Set.Icc a b

/-- Agreement across prime contacts (testing all colors indiscriminately). -/
def Wrap {α : Sort*} (p : Seam) (l : Nat.Primes) (φ : ℝ → α) : Prop :=
  ∀ x ∈ p.times, ∀ y ∈ p.times, ∀ k : ℤ, y-x = k * log l.val → φ x = φ y

def Paid {α : Sort*} (p : Seam) (N : ℝ) (w : Place ℚ →₀ ℝ) (φ : ℝ → α) : Prop :=
  0 ≤ w ∧ ∃ H S, Envelope p H S ∧
    H * (10000 + N + 3*S) ≤ w (.infinite ()) ∧
    ∀ l : Nat.Primes, Wrap p l φ ∨ H * (2*S) ≤ w (.finite l)

/-- Payment valid for every printing. -/
abbrev Fare (p : Seam) (N : ℝ) (w : Place ℚ →₀ ℝ) : Prop :=
  Paid p N w id

variable {p q : Seam} {H S : ℝ}

namespace Envelope

lemma width (h : Envelope p H S) : 0 ≤ S := by
  obtain ⟨_,_,l,k,_⟩ := h.span
  exact (sub_nonneg.mpr l).trans k

lemma difference (h : Envelope p H S) {x y} (hx : x ∈ p.times) (hy : y ∈ p.times) :
    y-x ≤ S := by
  obtain ⟨_,_,_,k,m⟩ := h.span
  exact (sub_le_sub (m hy).2 (m hx).1).trans k

lemma shrink (h : Envelope p H S) (le : q ≤ p) : Envelope q H S := by
  obtain ⟨_,_,l,k,m⟩ := h.span
  exact ⟨fun z => (mul_le_mul_of_nonneg_left (le z) (exp_nonneg _)).trans (h.thickness z),
    h.nonneg,_,_,l,k,(Seam.times_mono le).trans m⟩

end Envelope

variable {α β : Sort*} {φ : ℝ → α} {ψ : ℝ → β} {l : Nat.Primes} {N : ℝ} {w : Place ℚ →₀ ℝ}

namespace Wrap

lemma factor (h : Wrap p l φ)
    (e : ∀ x ∈ p.times, ∀ y ∈ p.times, φ x = φ y → ψ x = ψ y) :
    Wrap p l ψ :=
  fun x hx y hy k d => e x hx y hy (h x hx y hy k d)

lemma shrink (h : Wrap p l φ) (le : q ≤ p) : Wrap q l φ :=
  fun x hx y hy => h x (Seam.times_mono le hx) y (Seam.times_mono le hy)

lemma of_pos
    (h : ∀ x ∈ p.times, ∀ y ∈ p.times, ∀ k : ℤ, 0 < k →
      y-x = k * log l.val → φ x = φ y) : Wrap p l φ := by
  intro x hx y hy k d
  rcases lt_trichotomy k 0 with n|rfl|n
  · exact (h y hy x hx (-k) (neg_pos.mpr n) (by push_cast; linarith)).symm
  · have : y = x := sub_eq_zero.mp (by simpa using d)
    rw [this]
  · exact h x hx y hy k n d

lemma of_short
    (h : ∀ x ∈ p.times, ∀ y ∈ p.times, y-x < log l.val) : Wrap p l φ := by
  refine of_pos (fun x hx y hy k hk e => ?_)
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have pos : 0 < log l.val := by simpa using h x hx x hx
  exact False.elim ((h x hx y hy).not_ge (by rw [e]; exact le_mul_of_one_le_left pos.le k1))

lemma of_span (h : Envelope p H S) (lt : S < log l.val) : Wrap p l φ :=
  of_short fun _ hx _ hy => (h.difference hx hy).trans_lt lt

end Wrap

namespace Paid

lemma nonneg (h : Paid p N w φ) : 0 ≤ w := h.1

lemma uniform_nonneg (h : Paid p N w φ) : 0 ≤ Pole.uniform w := by
  rw [← Pole.uniform_zero]
  exact Pole.uniform_le.mpr h.nonneg

lemma shrink (h : Paid p N w φ) (le : q ≤ p) : Paid q N w φ :=
  let ⟨nw,_,_,m,a,f⟩ := h
  ⟨nw,_,_,m.shrink le,a,fun l => (f l).imp_left fun k => k.shrink le⟩

lemma factor (h : Paid p N w φ)
    (e : ∀ x ∈ p.times, ∀ y ∈ p.times, φ x = φ y → ψ x = ψ y) :
    Paid p N w ψ :=
  let ⟨nw,_,_,m,a,f⟩ := h
  ⟨nw,_,_,m,a,fun l => (f l).imp_left fun k => k.factor e⟩

lemma more (h : Paid p N w φ) {w'} (le : w ≤ w') : Paid p N w' φ :=
  let ⟨nw,_,_,m,a,f⟩ := h
  ⟨nw.trans le,_,_,m,a.trans (le _),fun l => (f l).imp_right fun k => k.trans (le _)⟩

lemma mono (h : Paid p N w φ) {n} (le : n ≤ N) : Paid p n w φ :=
  let ⟨nw,_,_,m,a,f⟩ := h
  ⟨nw,_,_,m,(mul_le_mul_of_nonneg_left (by linarith) m.nonneg).trans a, f⟩

end Paid

lemma Fare.any (h : Fare p N w) (φ : ℝ → α) : Paid p N w φ :=
  h.factor fun _ _ _ _ e => congrArg φ e

lemma Fare.of_span (nw : 0 ≤ w) (e : Envelope p H S)
    (a : H * (10000 + N + 3*S) ≤ w (.infinite ()))
    (f : ∀ l : Nat.Primes, log l.val ≤ S → H * (2*S) ≤ w (.finite l)) :
    Fare p N w := by
  refine ⟨nw,_,_,e,a,fun l => ?_⟩
  rcases le_or_gt (log l.val) S with h|h
  · exact Or.inr (f l h)
  · exact Or.inl (.of_span e h)

/-! ### Guard estimate -/

open P2.Guard Rx
variable {g : Ticks} {r : ℝ} {v : Seam}

private lemma log_bound {s : ℝ} (hs : 0 ≤ s) (n : |r| + g.loss ≤ N) :
    log (1 + 2*s / g.d r) ≤ 10000 + N + 2*s := by
  have pos := g.d_pos r
  have h : 1 ≤ (g.d r)⁻¹ := (one_le_inv₀ pos).mpr (by linarith [g.d_le_const r])
  have m : (1 : ℝ) + 2*s / g.d r ≤ (1 + 2*s) * (g.d r)⁻¹ := by
    rw [div_eq_mul_inv, add_mul, one_mul]
    gcongr
  refine (Real.log_le_log (by positivity) m).trans ?_
  rw [Real.log_mul (by positivity) (by positivity), g.log_inv_d]
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10000),
    Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 2*s)]

variable {F : Level} {s : Set ℤ}

private lemma down_mem {x : F.Time} (m : 0 < p.down F x) :
    x.t ∈ p.times :=
  Seam.mem_times (z := F.liftTime x) m

private lemma cut_inf (h : GapOK g r p v) (s : Set ℤ) :
    (h.part s).toProfile ⊓ (h.part sᶜ).toProfile = 0 := by
  apply le_antisymm _ (le_inf (h.part_nonneg _) (h.part_nonneg _))
  intro z
  rw [Profile.inf_apply, Profile.zero_apply, GapOK.part_apply, GapOK.part_apply]
  by_cases m : g.bin z.t ∈ s <;> simp [m]

private lemma sum_envelope (h : GapOK g r p v) (e : Envelope p H S) (s : Set ℤ) :
    Envelope (h.part s + h.part sᶜ) H S :=
  e.shrink (by rw [h.parts_eq]; exact sub_le_self _ h.nonneg)

private lemma cut_fin (h : GapOK g r p v) (e : Envelope p H S) (s : Set ℤ)
    (z : FPlace F) (hz : period z ≤ S) :
    cost F (.finite z) (ofSeam (h.part s)) (ofSeam (h.part sᶜ)) ≤
      ENNReal.ofReal (H * (2*S)) := by
  have hp : 0 < period z := log_pos (by exact_mod_cast z.p.2.one_lt)
  let m := ⌊S / period z⌋₊ + 1
  have hi : S < m * period z := by
    rw [← div_lt_iff₀ hp]; simpa [m] using Nat.lt_floor_add_one (S / period z)
  have lo : m * period z ≤ 2*S := by
    have := (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg e.width hp.le))
    dsimp [m]; push_cast; linarith
  have d := sum_envelope h e s
  refine (cost_fin_upper (m := m) (cut_inf h s) (U:=0) le_rfl e.nonneg
    d.thickness
    (fun _ _ x y => (d.difference (Seam.mem_times x) (Seam.mem_times y)).trans_lt hi)
    ?_).trans ?_
  · intro x y a b e
    have xs := h.bin_mem (down_mem a)
    exact (h.bin_mem (down_mem b) (e ▸ xs)).elim
  · rw [add_zero,mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left lo e.nonneg)

private lemma cut_wrap (h : GapOK g r p v) (z : FPlace F)
    (wrap : Wrap p z.p (fun t => g.bin t ∈ s)) :
    cost F (.finite z) (ofSeam (h.part s)) (ofSeam (h.part sᶜ)) = 0 := by
  apply cost_fin_zero
  rintro x y a b ⟨k,m,_⟩
  have n : y.t-x.t = k * log z.p.val := by simpa [period,sub_eq_add_neg,add_comm] using m
  exact h.bin_mem (down_mem b)
    ((wrap _ (h.part_times (down_mem a)) _ (h.part_times (down_mem b)) _ n).mp
      (h.bin_mem (down_mem a)))

private lemma cut_arch (h : GapOK g r p v) (e : Envelope p H S) (s : Set ℤ)
    (n : |r| + g.loss ≤ N) (z : IPlace F) :
    cost F (.infinite z) (ofSeam (h.part s)) (ofSeam (h.part sᶜ)) ≤
      ENNReal.ofReal (H * (10000 + N + 3*S)) := by
  have d := sum_envelope h e s
  obtain ⟨a,b,l,k,m⟩ := d.span
  refine (cost_arch_gap l (g.d_pos r) (h.part_nonneg s) (h.part_nonneg sᶜ)
    e.nonneg (fun _ m' => m (Seam.mem_times m')) d.thickness
    (fun _ _ x y _ => h.dist (Seam.mem_times x) (Seam.mem_times y))).trans ?_
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ e.nonneg)
  linarith [log_bound (sub_nonneg.mpr l) n]

lemma Paid.guards (pay : Paid p N w (fun t => g.bin t ∈ s))
    (n : |r| + g.loss ≤ N) (h : GapOK g r p v) :
    Guards (ofSeam (h.part s)) (ofSeam (h.part sᶜ)) (Pole.uniform w) := by
  obtain ⟨F,l⟩ := p.level
  refine ⟨F,pay.uniform_nonneg,Pole.isPin_uniform _,
    ⟨h.part_level _ l,Pole.AtLevel.zero _,Pole.AtLevel.zero _⟩,
    ⟨h.part_level _ l,Pole.AtLevel.zero _,Pole.AtLevel.zero _⟩,Pole.atLevel_uniform ..,
    fun z => ?_⟩
  obtain ⟨_,H,S,e,a,f⟩ := pay
  rw [Pole.down_uniform]
  cases z with
  | infinite z => exact (cut_arch h e s n z).trans (ENNReal.ofReal_le_ofReal a)
  | finite z =>
    rcases f z.p with wr|k
    · rw [cut_wrap h z wr]; exact bot_le
    rcases le_or_gt (period z) S with hz|hz
    · rw [Place.below,z.below_rat]
      exact (cut_fin h e s z hz).trans (ENNReal.ofReal_le_ofReal k)
    · rw [cut_wrap h z (.of_span e hz)]; exact bot_le

/-- Many-color tile reading a paid prescription; each value test
uses the same payment. -/
lemma Paid.read (pay : Paid p N w φ) (prt : Printed g p φ) (hc : p.Compact) (r : ℝ) :
    ∃ a : Tile, a.g = g ∧ a.r = r ∧ ∃ read : a.Cell → α,
      (∀ x y, x-y ∈ p.times → a.cell x y ∈ a.bright → read (a.cell x y) = φ (x-y)) ∧
      ∀ b : α, ∃ s, a.Flash p s {c | c ∈ a.bright ∧ read c = b} ∧
        Paid p N w (fun t => a.g.bin t ∈ s) := by
  obtain ⟨a,rfl,hr,read,e⟩ := prt.read hc r
  refine ⟨a,rfl,hr,read,e,fun b => ?_⟩
  obtain ⟨s,k⟩ := prt.bins b
  refine ⟨s,fun x y m hx => ?_, pay.factor (fun x mx y my eq => ?_)⟩
  · simp [hx, e _ _ m hx, k _ m]
  · rw [k _ mx,k _ my,eq]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time
