module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Hol.BridgeGrowth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Keys
public import OAI.NumberTheory.BirchSwinnertonDyer.CoeffBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchSector.Place
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.RadicalArith
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sector
import OAI.NumberTheory.BirchSwinnertonDyer.Tag
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchSector.Level

/-!
# Roll — Proxy geometry specification

A roll contains a patch localization, integral labels and holomorphic
tests on a four-table bridge. We also hold onto its technical estimates
(cell-coupling by patch bits, movement of the tests, size).
It feeds both the archimedean criterion for a good row and the construction
of Galois proxies.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

namespace BSD.P4.Proxy
open CategoryTheory P2 Hol
open scoped _root_.Matrix

/-- Range of high moduli. n accuracy parameter. -/
def window (n : ℕ) (m : ℕ+) : Prop :=
  (2 : ℝ) ≤ (m : ℕ) ∧ Real.log (m : ℕ) ≤ D n

def dyad (n : ℕ) : ℕ+ := 2^(n^2)
def slack (n : ℕ) := ((D n)^3)⁻¹

def action (B : Coeff) (ℓ : Nat.Primes) (e : ℕ) (γ : ArchSector) :
    Matrix B.ι B.ι (ZMod (ℓ.val ^ e)) :=
  (B.act ℓ γ.gal).map (PadicInt.toZModPow e)

variable {B : Coeff}

structure Panel (L : Bridge) (σ : Bool) (B : Coeff) where
  lam : L.E σ → L.J → B.ι → ℤ
  tag : Log.Shape
  Z : Finset ℂ

variable {L : Bridge} {σ : Bool} {M : Log.Shape}

structure Panel.Fits (P : Panel L σ B) (n H : ℕ) : Prop where
  card : P.Z.card ≤ N n ^ H
  small (z) : z ∈ P.Z → ‖z‖ ≤ ((D n)^4)⁻¹

structure Face (P : Panel L σ B) (M : Log.Shape) where
  tagA : L.I σ → P.tag
  tagB : L.J → P.tag
  label : L.E σ → L.J → B.ι → ℤ
  init : L.E σ → M → ℤ
  final : L.J → Matrix B.ι M ℤ
  toLong : P.tag → Matrix M M ℤ
  toShort : P.tag → Matrix M M ℤ
  fA : L.I σ → Matrix M M ℂ
  fB : L.J → Matrix M M ℂ
  read : L.J → M → ℂ

namespace Face

variable {P : Panel L σ B}


structure Fine (v : Face P M) (n : ℕ) (m : ℕ+) (H : ℕ) (r : B.ι → ℂ) : Prop where
  undo (t) : v.toShort t * v.toLong t = 1
  factor (i j) : v.label i j =
    (v.final j * v.toShort (v.tagB j) * v.toLong (v.tagA i.val)) *ᵥ v.init i
  kill (i : L.E σ) : v.fA i.val *ᵥ (fun u => (v.init i u : ℂ)) = 0
  read (j) : r ᵥ* ((v.final j).castInt ℂ) = v.read j ᵥ* v.fB j
  short_init (i u) : |(v.init i u : ℝ)| ≤ D n ^ H
  short_final (j u u') : |(v.final j u u' : ℝ)| ≤ D n ^ H
  short_read (j u) : ‖v.read j u‖ ≤ D n ^ H
  deck_long (t u u') : |(v.toLong t u u' : ℝ)| ≤ ((m:ℕ):ℝ) ^ H
  deck_short (t u u') : |(v.toShort t u u' : ℝ)| ≤ ((m:ℕ):ℝ) ^ H
  memA (i u u') : v.fA i u u' ∈ P.Z
  memB (j u u') : v.fB j u u' ∈ P.Z

/-- Allow a shorter scale n₀ for the marker leap while n sets the label depth. -/
structure Matches (v : Face P M) (n₀ n : ℕ) (m : ℕ+) (H : ℕ) (r : B.ι → ℂ)
    (γ : ArchSector) : Prop extends v.Fine n m H r where
  gal (i j) (ℓ : Nat.Primes) (e : ℕ) (he : ℓ.val ^ e ∣ (m : ℕ)) :
    (fun u => (v.label i j u : ZMod (ℓ.val ^ e))) =
      action B ℓ e γ *ᵥ (fun u => P.lam i j u)
  coupled (s : Set P.tag) :
    (L.A σ).CoupledOver L.B γ.emb.toRingHom
      (v.tagA ⁻¹' s) (v.tagB ⁻¹' s) (duration n) 1 (slack n)
  moving (u u') :
    (L.A σ).Slides L.B γ.emb.toRingHom
      (fun i => v.fA i u u') (fun j => v.fB j u u')
      (N n₀) (duration n₀) (slack n₀)

end Face

structure Charged (L : Bridge) (n : ℕ) : Prop where
  width : L.fee.width ≤ slack n
  arch (x : AbsPlace) (hx : x.base = .infinite ratInf) :
    L.fee (.inl x) ≤ slack n

structure Roll (B : Coeff) (M : Log.Shape) where
  L : Bridge
  panel (σ : Bool) : Panel L σ B
  face (σ : Bool) : Sec (Face (panel σ) M)

structure Roll.Valid (U : Roll B M) (n₀ n : ℕ) (m : ℕ+) (H : ℕ) (r : B.ι → ℂ) :
    Prop extends Charged U.L n where
  fits (σ : Bool) : (U.panel σ).Fits n H
  meets (σ : Bool) (γ : ArchSector) : (U.face σ γ).Matches n₀ n m H r γ

lemma slack_pos (n) : 0 < slack n := inv_pos.mpr (pow_pos (D_pos n) _)

lemma slack_le (n) : slack n ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_D n))

abbrev lifts {B C : Coeff} (p : B ⟶ C) (v : C.ι → ℤ) : Set (B.ι → ℤ) :=
  {x | p.matrix *ᵥ x = v}

/-- Uniform supply of rolls for one test row, with labels in a given set,
and in the dyadic specialization even congruent modulo two to a given vector. -/
def Prints (B : Coeff) (s : Set (B.ι → ℤ)) (r : B.ι → ℂ)
    (v : B.ι → ℤ) : Prop :=
  ∃ (M : Log.Shape) (H : ℕ) (F : Finset (Place ℚ)) (L : ℕ),
    ∀ᶠ n₀ in Filter.atTop, ∀ n ≥ n₀, ∀ m : ℕ+, window n m → D n ^ L ≤ m.val →
      ∃ U : Roll B M, U.Valid n₀ n m H r ∧
        (∀ σ i j, (U.panel σ).lam i j ∈ s) ∧
        (m = dyad n → U.L.fee ≤ slack n • gate F ∧
          ∀ σ i j u, (U.panel σ).lam i j u ≡ v u [ZMOD 2])

end BSD.P4.Proxy

end

/-!
# Stipple — Stippling

Given a fixed panel, one can address each archimedean sector separately:
`Face.Matches` is locally constant on sectors, as predicate even on
all possible faces at once.
-/

noncomputable section

namespace BSD.P4.Proxy
open CategoryTheory Hol Masks P2 Filter
open scoped _root_.Matrix Topology

public lemma action_lc (B : Coeff) (ℓ : Nat.Primes) (e : ℕ) :
    IsLocallyConstant (action B ℓ e) := by
  refine (IsLocallyConstant.iff_continuous _).mpr ?_
  exact ((B.continuous_act ℓ).comp continuous_subtype_val).matrix_map
    (PadicInt.continuous_toZModPow _)

private lemma all_action (B : Coeff) (m : ℕ+) (γ : ArchSector) :
    ∀ᶠ δ in 𝓝 γ, ∀ (ℓ : Nat.Primes) (e : ℕ), ℓ.val ^ e ∣ (m : ℕ) →
      action B ℓ e δ = action B ℓ e γ := by
  let I := {ℓ : Nat.Primes // ℓ.val ≤ m}
  have : Finite I := Finite.of_injective
    (fun x : I => (⟨x.val.val, Nat.lt_succ_of_le x.2⟩ : Fin (m+1)))
    (fun x y h => Subtype.ext (Subtype.ext (congrArg Fin.val h)))
  have h : ∀ᶠ δ in 𝓝 γ, ∀ (ℓ : I) (e : Fin m), action B ℓ e δ = action B ℓ e γ :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => (action_lc B _ _).eventually_eq γ
  filter_upwards [h] with δ hδ ℓ e he
  by_cases e0 : e = 0
  · subst e
    have : Subsingleton (ZMod (ℓ.val^0)) := by rw [pow_zero]; infer_instance
    exact Subsingleton.elim _ _
  have hb := Nat.le_of_dvd m.2 he
  have hl : ℓ.val ≤ m := (Nat.le_self_pow e0 _).trans hb
  have lt : e < m := lt_of_lt_of_le (Nat.lt_pow_self ℓ.2.one_lt) hb
  exact hδ ⟨ℓ,hl⟩ ⟨e,lt⟩

variable {L : Bridge} {σ : Bool}

private def Stable {ι : Type} (T : Table L.P L.w ι) (δ γ : ArchSector) : Prop :=
  ∀ (i : ι) (k : ℕ), JetZero L.P L.w δ.emb.toRingHom k (T.pt i) =
    JetZero L.P L.w γ.emb.toRingHom k (T.pt i)

private theorem stable {ι : Type} [Finite ι] (T : Table L.P L.w ι) (γ : ArchSector) :
    ∀ᶠ δ in 𝓝 γ, Stable T δ γ := by
  have := L.geom.radical.isArith
  refine eventually_all.mpr fun i => ?_
  obtain ⟨F,hF⟩ := Pencil.IsArith.goodPoint (T.pt i)
  filter_upwards [(ArchSector.lc_restr F).eventually_eq γ] with δ h k
  have ht (a b : ℕ) : (L.P.taylor (T.pt i) a b).map δ.emb.toRingHom =
      (L.P.taylor (T.pt i) a b).map γ.emb.toRingHom := by
    ext u v
    exact DFunLike.congr_fun h ⟨_, hF.term v.val u.val⟩
  funext _ _
  unfold JetZero
  rw [ht]


variable {B : Coeff} {P : Panel L σ B} {M : Log.Shape}
variable {n₀ n : ℕ} {m : ℕ+} {H : ℕ} {r : B.ι → ℂ}

open Face

private theorem transfer {δ γ : ArchSector}
    (a : Stable (L.A σ) δ γ) (b : Stable L.B δ γ)
    (g : ∀ (ℓ : Nat.Primes) (e : ℕ), ℓ.val ^ e ∣ (m : ℕ) → action B ℓ e δ = action B ℓ e γ)
    {v : Face P M}
    (h : v.Matches n₀ n m H r γ) :
    v.Matches n₀ n m H r δ := by
  unfold Stable at a b
  refine ⟨h.toFine, ?_, ?_, ?_⟩
  · intro i j ℓ e he; rw [g ℓ e he]; exact h.gal i j ℓ e he
  · intro s
    unfold Table.CoupledOver Table.Suppressed Table.SmallJet
    simp only [a, b]
    exact h.coupled s
  · intro u u' Q e J α z U s τ hm i j hi hj
    exact (h.moving u u' hm i j hi hj).congr (fun i k => (a i k).symm)
      (fun j k => (b j k).symm)

public theorem lc_matches :
    IsLocallyConstant (fun γ (v : Face P M) => v.Matches n₀ n m H r γ) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun γ => ?_
  filter_upwards [stable (L.A σ) γ, stable L.B γ, all_action B m γ]
    with δ a b g
  funext v
  exact propext ⟨transfer (fun i k => (a i k).symm)
    (fun i k => (b i k).symm) (fun i j h => (g i j h).symm), transfer a b g⟩

end BSD.P4.Proxy

end

/-!
# Scales — Small toolkit for comparing powers of the proxy scale

The scoped `roll_size` tactic solves goals `∀ᶠ n, f n ≤ g n` where f and g
are built using field operations (except subtraction) on positive constants
and the scales D and N (as reals); f should have strictly smaller degree.
Unfold scales expressions and push casts first.
-/

@[expose] public noncomputable section

namespace BSD.P4.Proxy
open Filter Hol Topology

def Size (f : ℕ → ℝ) (d : ℤ) : Prop :=
  ∃ a > 0, Tendsto (fun n => f n / D n ^ d) atTop (𝓝 a)

namespace Size

variable {f g : ℕ → ℝ} {d e : ℤ}

lemma const {x : ℝ} (hx : 0 < x) : Size (fun _ => x) 0 :=
  ⟨x,hx,by simp⟩

lemma D_one : Size D 1 := by
  refine ⟨1, one_pos, ?_⟩
  simp [div_self (D_pos _).ne']

lemma N_one : Size (fun n => (N n : ℝ)) 1 := by
  refine ⟨1, one_pos, ?_⟩
  simp only [zpow_one]
  exact tendsto_nat_ceil_div_atTop.comp tendsto_D

lemma mul (hf : Size f d) (hg : Size g e) : Size (fun n => f n * g n) (d + e) := by
  obtain ⟨a,ha,h⟩ := hf
  obtain ⟨b,hb,k⟩ := hg
  refine ⟨a*b,mul_pos ha hb,(h.mul k).congr' (Eventually.of_forall fun n => ?_)⟩
  dsimp
  rw [zpow_add₀ (D_pos _).ne', mul_div_mul_comm]

lemma pow (hf : Size f d) (k : ℕ) : Size (fun n => f n ^ k) (d*k) := by
  obtain ⟨a,ha,h⟩ := hf
  refine ⟨a^k,pow_pos ha _,(h.pow k).congr' (Eventually.of_forall fun n => ?_)⟩
  dsimp
  rw [zpow_mul, zpow_natCast, div_pow]

lemma inv (hf : Size f d) : Size (fun n => (f n)⁻¹) (-d) := by
  obtain ⟨a,ha,h⟩ := hf
  refine ⟨a⁻¹, inv_pos.mpr ha, ?_⟩
  simpa [div_eq_mul_inv,mul_comm] using h.inv₀ ha.ne'

lemma div (hf : Size f d) (hg : Size g e) : Size (fun n => f n / g n) (d-e) := by
  simpa [sub_eq_add_neg,div_eq_mul_inv] using hf.mul hg.inv

lemma decay (hf : Size f d) (h : d < e) :
    Tendsto (fun n => f n / D n ^ e) atTop (𝓝 0) := by
  obtain ⟨a,ha,k⟩ := hf
  rw [← mul_zero a]
  refine (k.mul ((tendsto_zpow_atTop_zero (sub_neg.mpr h)).comp tendsto_D)).congr
    fun n => ?_
  simp only [Function.comp_apply, zpow_sub₀ (D_pos _).ne']
  rw [← mul_div_assoc, div_mul_cancel₀ _ (zpow_ne_zero _ (D_pos _).ne')]

lemma lt (hf : Size f d) (hg : Size g e) (h : d < e) :
    ∀ᶠ n in atTop, f n < g n := by
  obtain ⟨a,ha,k⟩ := hg
  filter_upwards [(hf.decay h).eventually_lt k ha] with n hn
  exact (div_lt_div_iff_of_pos_right (zpow_pos (D_pos n) e)).mp hn

lemma le (hf : Size f d) (hg : Size g e) (h : d < e) :
    ∀ᶠ n in atTop, f n ≤ g n :=
  (hf.lt hg h).mono fun _ h => h.le

lemma add_le (hf : Size f d) (hg : Size g e) (h : d ≤ e) :
    Size (fun n => f n + g n) e := by
  have u : ∃ a : ℝ, 0 ≤ a ∧ Tendsto (fun n => f n / D n ^ e) atTop (𝓝 a) := by
    rcases h.eq_or_lt with rfl|h
    · obtain ⟨a,ha,k⟩ := hf
      exact ⟨a,ha.le,k⟩
    · exact ⟨0,le_rfl,hf.decay h⟩
  obtain ⟨a,ha,k⟩ := u
  obtain ⟨b,hb,l⟩ := hg
  refine ⟨a+b, add_pos_of_nonneg_of_pos ha hb, ?_⟩
  simpa only [add_div] using k.add l

lemma add (hf : Size f d) (hg : Size g e) : Size (fun n => f n + g n) (max d e) := by
  rcases le_total d e with h|h
  · rw [max_eq_right h]
    exact hf.add_le hg h
  · rw [max_eq_left h]
    simpa [add_comm] using hg.add_le hf h

end Size

scoped macro "roll_size" : tactic => `(tactic|
  (focus
   with_reducible_and_instances
     repeat' first
       | apply Size.lt
       | apply Size.le
       | apply Size.D_one
       | apply Size.N_one
       | apply Size.const
       | apply Size.mul
       | apply Size.add
       | apply Size.div
       | apply Size.inv
       | apply Size.pow
   all_goals first | positivity | decide))

@[simp] lemma dyad_val (n) : (dyad n).val = 2^(n^2) := rfl

lemma dyad_window : ∀ᶠ n in atTop, window n (dyad n) := by
  filter_upwards [pow_le_D (Real.log 2) 2, eventually_ge_atTop 1] with n hn hn1
  refine ⟨by exact_mod_cast le_self_pow₀ (by decide : 1 ≤ 2) (by positivity : n^2 ≠ 0), ?_⟩
  rw [dyad_val, Nat.cast_pow, Real.log_pow, Nat.cast_pow, Nat.cast_ofNat, mul_comm]
  exact hn

lemma log2 : (1:ℝ)/2 ≤ Real.log 2 := by
  convert Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2) using 1; norm_num

lemma dyad_vs_sqrt :
    ∀ᶠ n : ℕ in atTop, Real.exp (Real.sqrt n) ≤ (dyad n).val := by
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hb : (2:ℝ) ≤ n := by exact_mod_cast hn
  rw [← Real.le_log_iff_exp_le (by positivity), dyad_val, Nat.cast_pow, Real.log_pow,
    Nat.cast_pow, Nat.cast_ofNat]
  calc
    _ ≤ (n:ℝ) := Real.sqrt_le_left (by positivity) |>.mpr (by nlinarith)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left log2 (sq_nonneg (n:ℝ))]

lemma dyad_bound (C : ℝ) (k : ℕ) : ∀ᶠ n in atTop, C * D n ^ k ≤ (dyad n).val := by
  filter_upwards [D_pow_le_exp_sqrt C k, dyad_vs_sqrt] with _ h k using h.trans k

lemma Size.below_power {f : ℕ → ℝ} {d} (hf : Size f d) :
    ∃ k : ℕ, ∀ᶠ n in atTop, f n < D n ^ k := by
  obtain ⟨k,h⟩ := exists_nat_gt d
  exact ⟨k,hf.lt (Size.D_one.pow k) (by simpa using h)⟩

end BSD.P4.Proxy

end
end OAI.NumberTheory.BirchSwinnertonDyer
