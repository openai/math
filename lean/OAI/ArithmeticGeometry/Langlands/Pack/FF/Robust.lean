module

public import OAI.ArithmeticGeometry.Langlands.Pack.Peak
public import OAI.ArithmeticGeometry.Langlands.Pack.World
public import OAI.ArithmeticGeometry.Langlands.Pack.FF.Tape

/-!
# Height robustness in a function-field world

The peak is unbounded because of power compression. By rank
propagation, tall heights are seen frequently on the prime band.
-/

@[expose] public section
noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Pack.FF
open Filter Sim

variable {K k E : Type} [NontriviallyNormedField K] [Field k] [Field E]
    [CharZero E] [Algebra k E] [Algebra (RatFunc k) E] [IsScalarTower k (RatFunc k) E]
    {b : PhaseBase K} {s : Seq K} {t : Seq E}

omit [IsScalarTower k (RatFunc k) E] in
theorem paired (h : World b s k t) : Paired k b s (fun p ↦ t p 1) := by
  obtain ⟨R,g,p⟩ := h.sim
  exact ⟨R,g,fun q ↦ p q 1 Nat.zero_lt_one⟩

namespace Atlas

variable (a : Atlas k E)

def B (t : Seq E) := peak (fun p j ↦ (a.H (t p j) : ℝ))

omit [CharZero E] [Algebra k E] [IsScalarTower k (RatFunc k) E] in
theorem le_B {p j T} (hj : InRange T p j) : (a.H (t p j) : ℝ) ≤ a.B t T :=
  le_peak (fun p j ↦ a.H (t p j)) hj

theorem high [CharZero k] (h : World b s k t) (m : ℕ) :
    ∃ p j, 0 < j ∧ m < a.H (t p j) := by
  by_contra! low
  obtain ⟨p,j,jp,hit⟩ := h.hit
  let r := m + a.tableDepth
  let G n := (a.filtration (n*r)).restrictScalars ℚ
  have mem {x n} : x ∈ G n ↔ a.Light x (n*r) := a.mem_filtration
  have mono : Monotone G :=
    fun _ _ le _ hx ↦ mem.mpr (fun i ↦ ((mem.mp hx) i).trans
      (Nat.mul_le_mul_right _ le))
  have one : 1 ∈ G 0 := by rw [mem,zero_mul]; exact a.one_light
  have inc l (lp : 0 < l) n x (hx : x ∈ G n) : t p l * x ∈ G (n+1) := by
    rw [mem,show (n+1)*r = m+n*r+a.tableDepth by unfold r; ring]
    exact a.mul_light (a.light (low p l lp)) (mem.mp hx)
  obtain ⟨d,hd⟩ := h.compress p G mono one inc
  have q := (mem.mp (hd j jp (d*r+1))) a.base
  rw [hit,← map_pow,a.coord_axis,
    show RatFunc.X = poly (k := k) Polynomial.X from rfl,
    ← map_pow,pole_poly,Polynomial.natDegree_X_pow] at q
  omega

theorem diverge [CharZero k] (h : World b s k t) : Tendsto (a.B t) atTop atTop := by
  apply tendsto_atTop.mpr
  intro x
  obtain ⟨m,hm⟩ := exists_nat_gt x
  obtain ⟨p,j,jp,tall⟩ := a.high h m
  filter_upwards [eventually_ge_atTop (tau p j)] with T ht
  exact (hm.le.trans (Nat.cast_le.mpr tall.le)).trans (a.le_B ⟨jp,ht⟩)

omit [CharZero E] in
theorem send {T δ : ℝ} (move : RankMove k t T δ (1 / (2*a.dim)))
    (p) (j) (hj : InRange T p j) (tall : 0 < a.H (t p j))
    (exc) (low : mass exc ≤ δ*T) :
    ∃ q ∈ source T, q ∉ exc ∧
      δ*a.H (t p j) < (1+a.dim)*a.H (t q 1) + a.overhead := by
  by_contra! no
  let n := a.H (t p j)
  have : Nonempty (Fin n) := ⟨⟨0,tall⟩⟩
  let w := a.slots (monomials k n)
  have cmp := move p j hj w a.first
    (a.plus_ind (monomials_ind _) tall monomials_deg _ le_rfl) exc low
  rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,← dim] at cmp
  have cheap (q) (hq : q ∈ source T) (good : q ∉ exc) :
      price k (plus w id (t q 1)) ≤ (1+δ)*(a.dim*n) := by
    apply (a.price_plus w _ (fun z d ↦ a.slot_zone (monomials_deg z.2).le _ d)).trans
    rw [mul_left_comm (1+δ) a.dim]
    apply mul_le_mul_of_nonneg_left _ a.dim_pos.le
    linarith only [show _ ≤ δ*n from no q hq good]
  have f := cmp cheap
  rw [one_div,← div_eq_inv_mul,le_div_iff₀ (mul_pos (by norm_num) a.dim_pos)] at f
  have np : (0:ℝ) < n := Nat.cast_pos.mpr tall
  nlinarith [a.dim_pos]

/-- Robust band heights, positive density. -/
theorem robust [CharZero k] (h : World b s k t) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ᶠ T in atTop, ∀ exc, mass exc ≤ δ*T →
      ∃ q ∈ source T, q ∉ exc ∧ a.B t T ≤ C * a.H (t q 1) := by
  have d := a.dim_pos
  obtain ⟨δ,dp,g⟩ := h.rank (1/(2*a.dim)) (by positivity)
  refine ⟨δ,2*(1+a.dim)/δ,dp,by positivity,?_⟩
  have big := a.diverge h
  filter_upwards [g,big.eventually (eventually_gt_atTop 1),
    big.eventually (eventually_ge_atTop (2*a.overhead/δ))] with T move bp rich
  intro exc low
  obtain ⟨p,j,hj,eq⟩ := peak_max _ bp
  change (a.H (t p j) : ℝ) = a.B t T at eq
  have tall : 0 < a.H (t p j) := Nat.cast_pos.mp (eq.symm ▸ (one_pos.trans bp))
  obtain ⟨q,qm,qg,tall⟩ := a.send move p j hj tall exc low
  rw [eq] at tall
  refine ⟨q,qm,qg,?_⟩
  rw [div_mul_eq_mul_div,le_div_iff₀ dp]
  linarith only [tall,(div_le_iff₀ dp).mp rich]

theorem doubles [CharZero k] (h : World b s k t) : Doubles (a.B t) := by
  obtain ⟨δ,C,dp,cp,g⟩ := a.robust h
  refine ⟨peak_mono _,peak_one _,C,cp,?_⟩
  filter_upwards [g,eventually_ge_atTop 0] with T good tp
  obtain ⟨q,qm,_,le⟩ := good ∅ (by rw [mass_empty]; positivity)
  exact le.trans (mul_le_mul_of_nonneg_left (a.le_B (source_range qm)) cp.le)

end Atlas
end OAI.ArithmeticGeometry.Langlands.Pack.FF
