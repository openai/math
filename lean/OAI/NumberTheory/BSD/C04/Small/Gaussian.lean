module

public import OAI.NumberTheory.BSD.AG.Deck.Field
public import OAI.NumberTheory.BSD.C04.Small.Reduction
public import OAI.NumberTheory.ShaFiniteness.Green.Base
import OAI.NumberTheory.ShaFiniteness.Green.Height

/-!
## Adelic small bases for Gaussian subspaces

Given measurements = an embedding of our space (with Gaussian-field
structure) into coordinates, well-conditioned for metrics at all
worlds, use the lattice cut out by integrality of measurement coordinates.
A primitive pivot argument gives the finite inverse bound with no further
loss. Then the archimedean bounds follow from the reduction lemma if there
is small-cost adelic spanning.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.GaussianBasis

open RankCircuits RankCircuits.EC ShaFiniteness Module Real ArcReduce

/-! ### Gaussian integers -/


def ints : Subring ℂ where
  carrier := {z | z ∈ gaussField ∧
    ∀ (p : Nat.Primes) (e : ℂ ≃+* Cp p), (World.fin e).v z ≤ 1}
  zero_mem' := ⟨zero_mem _, by simp⟩
  one_mem' := ⟨one_mem _, by simp⟩
  add_mem' hx hy := ⟨add_mem hx.1 hy.1, fun p e => by mist only [hx.2 p e, hy.2 p e]⟩
  neg_mem' hx := ⟨neg_mem hx.1, fun p e => by mist only [hx.2 p e]⟩
  mul_mem' hx hy := ⟨mul_mem hx.1 hy.1, fun p e => by mist only [hx.2 p e, hy.2 p e]⟩

lemma arch_rep (g : AutC) :
    ∃ σ : AutC, Fixes σ gaussField ∧ ∀ z, ‖g z‖ = ‖σ z‖ := by
  have h : (g Complex.I)^2 = Complex.I^2 := by rw [← map_pow, Complex.I_sq]; simp
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with e|e
  · exact ⟨g, fixes_adjoin.mpr (by simpa), fun _ => rfl⟩
  · refine ⟨g.trans Complex.conjAe.toRingEquiv, fixes_adjoin.mpr ?_, fun z => (Complex.norm_conj _).symm⟩
    simp [e]

lemma arch_same (g : AutC) {z : ℂ} (hz : z ∈ ints) : ‖g z‖ = ‖z‖ := by
  obtain ⟨σ,h,e⟩ := arch_rep g
  rw [e, h z hz.1]

lemma mem_alg {z : ℂ} (hz : z ∈ ints) : z ∈ alg :=
  gaussField_le_iff.mpr Kalg.I_mem hz.1

lemma int_lower {z : ℂ} (hz : z ∈ ints) (hne : z ≠ 0) : 1 ≤ ‖z‖ := by
  have h (w : World) : log (w.v z) ≤ winf (log ‖z‖) w := by
    cases w with
    | inf g => exact (congrArg log (arch_same g hz)).le
    | @fin p e => exact log_nonpos ((World.fin e).v.nonneg _) (hz.2 p e)
  have hs := asum_mono (WFinite.log_v (mem_alg hz)) (WFinite.winf _) h
  rw [asum_log_v (mem_alg hz), asum_winf] at hs
  exact (log_nonneg_iff (norm_pos_iff.mpr hne)).mp hs

lemma round_gauss (z : ℂ) : ∃ c ∈ ints, ‖z - c‖ ≤ 3/4 := by
  have hi : Complex.I ∈ ints :=
    ⟨I_mem_gaussField, fun p e => by
      refine le_of_sq_le_sq ?_ zero_le_one
      rw [← map_pow, Complex.I_sq]
      simp⟩
  refine ⟨round z.re + round z.im * Complex.I,
    add_mem (intCast_mem ..) (mul_mem (intCast_mem ..) hi), ?_⟩
  refine le_of_sq_le_sq ?_ (by norm_num)
  rw [Complex.sq_norm]
  simp [Complex.normSq_apply]
  have h (x : ℝ) : (x - round x)^2 ≤ (1/2 : ℝ)^2 := sq_le_sq' (abs_le.mp (abs_sub_round x)).1 (abs_le.mp (abs_sub_round x)).2
  linarith only [h z.re, h z.im]

attribute [-instance]
  IntermediateField.instSMulSubtypeMem
  IntermediateField.instMulActionSubtypeMem
  IntermediateField.instDistribMulActionSubtypeMem
  IntermediateField.instSMulWithZeroSubtypeMem
  IntermediateField.instMulActionWithZeroSubtypeMem
  IntermediateField.instModuleSubtypeMem
  IntermediateField.instAlgebraSubtypeMem

/-! ### Measurement package -/

variable {X ι : Type} [AddCommGroup X] [Module Kalg X]

public structure Comparison (N : World → X → ℝ) (d : X → Prop)
    (E : Geo) (M : ι → X →ₗ[Kalg] Kalg) (m : ℝ) : Prop where
  zero : d 0
  add {x y} : d x → d y → d (x+y)
  smul (a : Kalg) (x) : (a : ℂ) ∈ gaussField → d x → d (a • x)
  nonneg (w x) : 0 ≤ N w x
  separate (x) : (∀ i, M i x = 0) → x = 0
  gauss (x) : d x → ∀ i, (M i x : ℂ) ∈ gaussField
  bound (w : World) (x i) : w.v (M i x) ≤ exp m * N w x
  good {p : Nat.Primes} (hp : E.Good p) (e : ℂ ≃+* Cp p) (x i) :
    (World.fin e).v (M i x) ≤ N (.fin e) x
  finite {p : Nat.Primes} (e : ℂ ≃+* Cp p) (x) :
    (∀ i, (World.fin e).v (M i x) ≤ 1) → N (.fin e) x ≤ 1
  arch (g) (x B) : 0 ≤ B → (∀ i, (World.inf g).v (M i x) ≤ B) →
    N (.inf g) x ≤ exp m * B

variable {N : World → X → ℝ} {d : X → Prop} {E : Geo}
  {M : ι → X →ₗ[Kalg] Kalg} {m : ℝ}

namespace Comparison

variable (h : Comparison N d E M m)

def lattice (h : Comparison N d E M m) : AddSubgroup X where
  carrier := {x | d x ∧ ∀ i, (M i x : ℂ) ∈ ints}
  zero_mem' := ⟨h.zero, by simp⟩
  add_mem' hx hy := ⟨h.add hx.1 hy.1, fun i => by simpa using add_mem (hx.2 i) (hy.2 i)⟩
  neg_mem' {x} hx := ⟨by simpa using h.smul (-1) x (by simp) hx.1,
    fun i => by simpa using neg_mem (hx.2 i)⟩

lemma lattice_smul (a : Kalg) (ha : (a : ℂ) ∈ ints) (x) (hx : x ∈ h.lattice) :
    a • x ∈ h.lattice :=
  ⟨h.smul a x ha.1 hx.1, fun i => by simpa using mul_mem ha (hx.2 i)⟩

include h in
lemma witness (x) (hx : x ≠ 0) : ∃ i, (M i x : ℂ) ≠ 0 := by
  by_contra! ne
  exact hx (h.separate x fun i => Subtype.ext (ne i))

lemma lower (x) (hx : x ∈ h.lattice) (hne : x ≠ 0)
    (B) (hb : ∀ i, ‖(M i x : ℂ)‖ ≤ B) :
    1 ≤ B := by
  obtain ⟨i,hi⟩ := h.witness x hne
  exact (int_lower (hx.2 i) hi).trans (hb i)

/-! ### Pivots -/

section Finite

variable {p : Nat.Primes} (e : ℂ ≃+* Cp p) (B : ℝ)

local notation "v" => World.v (World.fin e)

def Row (L : X →ₗ[Kalg] Kalg) : Prop :=
  (∀ x ∈ h.lattice, (L x : ℂ) ∈ ints) ∧
  ∀ x, (∀ i, v (M i x) ≤ B) → v (L x) ≤ B

lemma measure_row (i) : h.Row e B (M i) :=
  ⟨fun _ hx => hx.2 i, fun _ hx => hx i⟩

lemma row_sub {L G} (hl : h.Row e B L) (hg : h.Row e B G) :
    h.Row e B (L-G) := by
  refine ⟨fun x hx => by simpa using sub_mem (hl.1 x hx) (hg.1 x hx), fun x hx => ?_⟩
  change v ((L x : ℂ) - G x) ≤ B
  mist only [hl.2 x hx, hg.2 x hx]

lemma row_smul {L} (hl : h.Row e B L) (a : Kalg) (ha : (a : ℂ) ∈ ints) :
    h.Row e B (a • L) := by
  refine ⟨fun x hx => by simpa using mul_mem ha (hl.1 x hx), fun x hx => ?_⟩
  rw [LinearMap.smul_apply, smul_eq_mul, IntermediateField.coe_mul]
  mist only [ha.2 p e, hl.2 x hx]

lemma row_min (x) (hx : x ∈ h.lattice) (hne : x ≠ 0) :
    ∃ L, h.Row e B L ∧ (L x : ℂ) ≠ 0 ∧
      ∀ G, h.Row e B G → ‖(G x : ℂ)‖ ≤ 3/4 * ‖(L x : ℂ)‖ → (G x : ℂ) = 0 := by
  obtain ⟨i,hi⟩ := h.witness x hne
  let s := {r | ∃ L, h.Row e B L ∧ (L x : ℂ) ≠ 0 ∧ ‖(L x : ℂ)‖ = r}
  have low (r) (hr : r ∈ s) : 1 ≤ r := by
    obtain ⟨L,hL,ne,rfl⟩ := hr
    exact int_lower (hL.1 x hx) ne
  have ne : s.Nonempty := ⟨_, M i, h.measure_row e B i, hi, rfl⟩
  have bound := le_csInf ne low
  obtain ⟨_,⟨L,hL,hn,rfl⟩,lt⟩ := exists_lt_of_csInf_lt ne
    (show sInf s < 4/3 * sInf s by linarith only [bound])
  refine ⟨L,hL,hn,fun G hg le => ?_⟩
  by_contra bad
  have hlow : sInf s ≤ ‖(G x : ℂ)‖ :=
    csInf_le ⟨_,low⟩ ⟨G,hg,bad,rfl⟩
  linarith only [lt,le,hlow]

lemma pivot (x) (hx : x ∈ h.lattice) (f : X →ₗ[Kalg] Kalg)
    (hf : ∀ y ∈ h.lattice, (f y : ℂ) ∈ ints) (unit : f x = 1) :
    ∃ G, h.Row e B G ∧ G x = 1 := by
  obtain ⟨L,hL,nz,minimal⟩ := h.row_min e B x hx
    (by rintro rfl; simp at unit)
  let a := (L x)⁻¹
  have lat : a • x ∈ h.lattice := by
    refine ⟨h.smul a x (inv_mem (hL.1 x hx).1) hx.1, fun i => ?_⟩
    let r := (M i x : ℂ) / L x
    obtain ⟨c,hc,bound⟩ := round_gauss r
    let c' : Kalg := ⟨c, mem_alg hc⟩
    let G := M i - c' • L
    have hG := h.row_sub e B (h.measure_row e B i) (h.row_smul e B hL c' hc)
    have eq : (G x : ℂ) = (r - c) * L x := by
      rw [sub_mul, show r * L x = M i x from div_mul_cancel₀ _ nz]
      rfl
    have zero := minimal G hG (by
      rw [eq,norm_mul]
      exact mul_le_mul_of_nonneg_right bound (norm_nonneg _))
    rw [eq, mul_eq_zero_iff_right nz, sub_eq_zero] at zero
    simpa [a, ← zero, r, div_eq_inv_mul] using hc
  have ha := hf _ lat
  rw [map_smul, unit, smul_eq_mul, mul_one] at ha
  exact ⟨a • L, h.row_smul e B hL a ha, Subtype.ext (inv_mul_cancel₀ nz)⟩

lemma finite_inverse {κ : Type} [Fintype κ] (b : Basis κ Kalg X)
    (hb : ∀ i, b i ∈ h.lattice)
    (hc : ∀ y ∈ h.lattice, ∀ i, (b.repr y i : ℂ) ∈ ints)
    (x) (hx : ∀ i, v (M i x) ≤ B) (i) :
    v (b.repr x i) ≤ B := by
  classical
  have aux (s : Finset κ) :
      ∃ P : End Kalg X, (∀ j, P (b j) ∈ h.lattice) ∧
        (∀ j ∈ s, P (b j) = 0) ∧
        (∀ k ∉ s, ∀ y, b.repr (P y) k = b.repr y k) ∧
        (∀ r, v (M r (P x)) ≤ B) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨LinearMap.id, hb, by simp, fun _ _ _ => rfl, hx⟩
    | @insert j s hj ih =>
      obtain ⟨P,lat,kill,proj,bd⟩ := ih
      obtain ⟨G,hG,one⟩ := h.pivot e B _ (lat j) (b.coord j) (fun y hy => hc y hy j)
        (by simp [proj j hj])
      let Q := P - (G.comp P).smulRight (P (b j))
      have eq (y) : Q y = P y - G (P y) • P (b j) := rfl
      refine ⟨Q, ?_, ?_, ?_, ?_⟩
      · exact fun k => sub_mem (lat k)
          (h.lattice_smul _ (hG.1 _ (lat k)) _ (lat j))
      · rw [Finset.forall_mem_insert]
        exact ⟨by simp [eq,one], fun k hk => by simp [eq, kill k hk]⟩
      · intro k hk y
        simp at hk
        simp [eq, proj k hk.2, Ne.symm hk.1]
      · intro r
        rw [eq, map_sub, map_smul, smul_eq_mul]
        change v ((M r (P x) : ℂ) - G (P x) * M r (P (b j))) ≤ B
        mist only [bd r, hG.2 (P x) bd, ((lat j).2 r).2 p e]
  obtain ⟨P,lat,kill,proj,bd⟩ := aux (Finset.univ.erase i)
  obtain ⟨G,hG,one⟩ := h.pivot e B _ (lat i) (b.coord i) (fun y hy => hc y hy i)
    (by simp [proj i (by simp)])
  have dual : b.coord i = G.comp P := by
    apply b.ext
    intro j
    by_cases ji : j = i
    · simp [ji,one]
    · simp [kill j (by simpa), ji]
  change v (b.coord i x) ≤ B
  rw [dual]
  exact hG.2 (P x) bd

end Finite

/-! ### Changing the archimedean world -/

lemma arch_transport {κ : Type} [Fintype κ] (b : Basis κ Kalg X)
    (hb : ∀ i, b i ∈ h.lattice)
    (g : AutC) (x : X) :
    ∃ y : X,
      (∀ i, ‖(b.repr y i : ℂ)‖ = (World.inf g).v (b.repr x i)) ∧
      ∀ r, ‖(M r y : ℂ)‖ = (World.inf g).v (M r x) := by
  obtain ⟨σ,hσ,e⟩ := arch_rep g
  let c i : Kalg :=
    ⟨σ (b.repr x i), (map_mem_alg σ).mpr (b.repr x i).property⟩
  refine ⟨∑ i, c i • b i, fun i => ?_, fun r => ?_⟩
  · rw [b.repr_sum_self]
    exact (e _).symm
  · refine Eq.trans ?_ (e (M r x)).symm
    conv_rhs => rw [← b.sum_repr x]
    have fix (i) := hσ _ ((hb i).2 r).1
    simp [c, fix, -Basis.sum_repr]

end Comparison

/-! ### Clearing small losses at a fixed finite set -/

lemma clear_lemm (E : Geo) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 ≤ r → ∃ a : ℕ, 0 < a ∧
      a ≤ exp (C * (r + 1)) ∧
      ∀ (p : Nat.Primes), ¬ E.Good p → ∀ e : ℂ ≃+* Cp p,
        (World.fin e).v a * exp r ≤ 1 := by
  have h : {p | ¬ E.Good p}.Finite := cofinite_good E
  let d := ∏ p ∈ h.toFinset, p.val ^ 2
  have hd : 0 < d := Finset.prod_pos (fun p _ => pow_pos p.prop.pos _)
  refine ⟨log d, log_natCast_nonneg _, fun r hr => ⟨d^⌈r⌉₊, pow_pos hd _, ?_, ?_⟩⟩
  · rw [Nat.cast_pow, ← log_le_iff_le_exp (by positivity), log_pow, mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one hr).le (log_natCast_nonneg _)
  · intro p hp e
    have rate : (World.fin e).v d * exp 1 ≤ 1 := by
      obtain ⟨k,hk⟩ : p.val ^ 2 ∣ d := Finset.dvd_prod_of_mem _ (h.mem_toFinset.mpr hp)
      rw [hk, Nat.cast_mul, Nat.cast_pow, map_mul, map_pow, World.v_p]
      mist only [show (2:ℝ) ≤ p.val by exact_mod_cast p.prop.two_le, exp_one_lt_d9]
    rw [Nat.cast_pow, map_pow]
    refine le_trans ?_ (pow_le_one₀ (mul_nonneg ((World.fin e).v.nonneg _) (exp_pos _).le) rate
      (n := ⌈r⌉₊))
    rw [mul_pow, ← exp_nat_mul, mul_one]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (Nat.le_ceil _))
      (pow_nonneg ((World.fin e).v.nonneg _) _)

def size (E : Geo) (m s : ℝ) :=
  (clear_lemm E).choose * (m + 1) + (m + s)

lemma size_nonneg {s : ℝ} (hm : 0 ≤ m) (hs : 0 ≤ s) : 0 ≤ size E m s := by
  have := (clear_lemm E).choose_spec.1
  unfold size
  positivity

public def cost (E : Geo) (m s : ℝ) (D : ℕ) :=
  m + (log (loss D) + size E m s)

public lemma cost_slow (E : Geo) {f g : ℕ → ℝ} (hf : Slow f) (hg : Slow g)
    {c : ℕ} (hc : 0 < c) (k : ℕ) :
    Slow (fun n => cost E (f n) (g n) (c * n^k)) :=
  hf.add ((Slow.log_loss hc k).add
    ((Slow.mul (clear_lemm E).choose_spec.1 (hf.add (Slow.const zero_le_one))).add (hf.add hg)))

@[expose] public def SmallSpan (N : World → X → ℝ) (d : X → Prop) (s : ℝ) : Prop :=
  Submodule.span Kalg {x | d x ∧
    (∀ (p : Nat.Primes) (e : ℂ ≃+* Cp p), N (.fin e) x ≤ 1) ∧ N (.inf 1) x ≤ exp s} = ⊤

lemma span_lattice (h : Comparison N d E M m) (hm : 0 ≤ m)
    {s : ℝ} (hs : SmallSpan N d s) :
    Submodule.span Kalg {x | x ∈ h.lattice ∧ ∀ i, ‖(M i x : ℂ)‖ ≤ exp (size E m s)} = ⊤ := by
  obtain ⟨a,ha,bound,fin⟩ := (clear_lemm E).choose_spec.2 m hm
  apply top_unique
  unfold SmallSpan at hs
  rw [← hs]
  apply Submodule.span_le.mpr
  rintro x ⟨hx,hf,hi⟩
  have cast : ((a : Kalg) : ℂ) = a := by simp
  have d' := h.smul a x (by simp) hx
  rw [← inv_smul_smul₀ (show (a : Kalg) ≠ 0 by exact_mod_cast ha.ne') x]
  apply Submodule.smul_mem
  refine Submodule.subset_span ⟨⟨d',fun i => ⟨h.gauss _ d' i, fun p e => ?_⟩⟩, ?_⟩
  · rw [map_smul, smul_eq_mul, IntermediateField.coe_mul, cast, map_mul]
    by_cases hp : E.Good p
    · exact (mul_le_of_le_one_left ((World.fin e).v.nonneg _) (Mist.Ultra.nat ..)).trans ((h.good hp e x i).trans (hf _ _))
    · refine le_trans ?_ (fin p hp e)
      exact mul_le_mul_of_nonneg_left ((h.bound _ x i).trans
        (mul_le_of_le_one_right (exp_pos _).le (hf _ _))) ((World.fin e).v.nonneg _)
  · intro i
    rw [map_smul, smul_eq_mul, IntermediateField.coe_mul, cast,
      norm_mul, Complex.norm_natCast, size, exp_add, exp_add m]
    exact mul_le_mul bound ((h.bound (.inf 1) x i).trans
      (mul_le_mul_of_nonneg_left hi (exp_pos _).le)) (norm_nonneg _) (exp_pos _).le

/-! ### Basis theorem -/

public theorem Comparison.basis [Fintype ι] (h : Comparison N d E M m) (hm : 0 ≤ m)
    {s : ℝ} (hs : 0 ≤ s) (sp : SmallSpan N d s)
    {D : ℕ} (hd : 0 < D) (card : Fintype.card ι ≤ D) :
    ∃ b : Basis (Fin (finrank Kalg X)) Kalg X,
      (∀ i, d (b i)) ∧
      (∀ (p : Nat.Primes) (e : ℂ ≃+* Cp p) i, N (.fin e) (b i) ≤ 1) ∧
      (∀ g i, N (.inf g) (b i) ≤ exp (cost E m s D)) ∧
      (∀ (w : World) x i, w.v (b.repr x i) ≤ exp (cost E m s D) * N w x) ∧
      ∀ (p : Nat.Primes), E.Good p → ∀ (e : ℂ ≃+* Cp p) x i,
        (World.fin e).v (b.repr x i) ≤ N (.fin e) x := by
  let φ := alg.val.toRingHom
  let L (i : ι) : X →ₛₗ[φ] ℂ :=
    { toFun := fun x => M i x
      map_add' := by intro; intros; simp
      map_smul' := by intro; intros; rw [map_smul]; rfl }
  have height : 1 ≤ exp (size E m s) := one_le_exp (size_nonneg hm hs)
  obtain ⟨b,hb,hc,u,l⟩ := ArcReduce.basis φ L h.lattice ints ⊤
    (fun z _ => round_gauss z)
    (fun c hc => ⟨⟨c,mem_alg hc⟩,rfl⟩)
    h.lattice_smul (by intros; trivial) h.lower height
    (span_lattice h hm sp) hd card rfl
  have hl := loss_one hd
  have eq : exp (cost E m s D) = exp m * (loss D * exp (size E m s)) := by
    rw [cost, exp_add, exp_add, exp_log (zero_lt_one.trans_le hl)]
  refine ⟨b, fun i => (hb i).1, ?_, ?_, ?_, ?_⟩
  · exact fun p e i => h.finite e _ (fun j => ((hb i).2 j).2 p e)
  · intro g i
    rw [eq]
    exact h.arch _ _ _ (mul_nonneg (zero_le_one.trans hl) (exp_pos _).le)
      (fun j => (arch_same g ((hb i).2 j)).trans_le (u i j))
  · intro w x i
    have rate : loss D * (exp m * N w x) ≤ exp (cost E m s D) * N w x := by
      rw [eq, ← mul_assoc, mul_comm _ (exp m)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_right (zero_le_one.trans hl) height) (exp_pos _).le) (h.nonneg _ _)
    have nn := mul_nonneg (exp_pos m).le (h.nonneg w x)
    apply le_trans _ rate
    cases w with
    | @fin p e =>
      exact (h.finite_inverse e _ b hb hc x (h.bound _ x) i).trans
        (le_mul_of_one_le_left nn hl)
    | inf g =>
      obtain ⟨y,r,t⟩ := h.arch_transport b hb g x
      rw [← r]
      exact l y _ nn (fun j => (t j).trans_le (h.bound _ x j)) i
  · exact fun _ hp e x i => h.finite_inverse e _ b hb hc x (h.good hp e x) i

end OAI.NumberTheory.BSD.GaussianBasis
