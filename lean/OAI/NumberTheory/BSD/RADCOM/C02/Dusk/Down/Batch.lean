module
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Down.Raise
import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Repeat

/-!
# Packing box copies

Repeat the transaction on N independent symbols. Integral coordinate
residues modulo p^q for each, plus more precise residues for a radix
aggregate, determine the tuple. Therefore we need only one gross
k-digit upgrade in addition to N discounted q-digit upgrades.
-/

set_option autoImplicit false
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Dusk.Down

open Filter MeasureTheory OAI.NumberTheory.RankCircuits Spectrum Momentum Topology
open scoped RealInnerProductSpace

open OAI.NumberTheory.HeckeWeil NumberField Height

lemma radix_bound {B : ℤ} (pos : 0 < B) {N : ℕ} (u : Fin N → ℤ) (b : ∀ i, |u i| < B) :
    let r := ∑ i : Fin N, B ^ i.val * u i
    |r| < B^N ∧ (r = 0 → ∀ i, u i = 0) := by
  induction N with
  | zero => simp
  | succ N ih =>
    let s := ∑ i : Fin N, B ^ i.val * u i.succ
    obtain ⟨bs,h⟩ := ih (fun i => u i.succ) (fun i => b _)
    have e : ∑ i : Fin (N+1), B ^ i.val * u i = u 0 + B*s := by
      rw [Fin.sum_univ_succ]
      simp [s,Finset.mul_sum,pow_succ',mul_assoc]
    rw [e,pow_succ']
    change |s| < _ at bs
    have bu := abs_lt.mp (b 0)
    refine ⟨?_, fun he => ?_⟩
    · have lo : -(B^N)+1 ≤ s := by have := abs_lt.mp bs; omega
      have hi : s ≤ B^N-1 := by have := abs_lt.mp bs; omega
      exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
    · have z : s = 0 := by
        by_contra k
        rcases (show s ≤ -1 ∨ s ≥ 1 by omega) with e|e <;> nlinarith
      intro i
      refine Fin.cases ?_ (h z) i
      rw [z,mul_zero,add_zero] at he
      exact he


lemma radix_zero {B P Q : ℤ} (hp : 0 < P) (hb : 0 < B) {N : ℕ}
    (large : P * B^N ≤ Q)
    (z : Fin N → ℤ) (b : ∀ i, |z i| < P * B) (lo : ∀ i, P ∣ z i)
    (hi : Q ∣ ∑ i : Fin N, B ^ i.val * z i) (i) :
    z i = 0 := by
  choose u hu using lo
  have ub (j) : |u j| < B :=
    (mul_lt_mul_iff_right₀ hp).mp (by simpa [hu,abs_mul,abs_of_pos hp] using b j)
  let s := ∑ i : Fin N, B ^ i.val * u i
  obtain ⟨bs,h⟩ := radix_bound hb u ub
  have e : ∑ i : Fin N, B ^ i.val * z i = P*s := by
    simp only [s,Finset.mul_sum,hu]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..
  rw [e] at hi
  have eq := Int.eq_zero_of_abs_lt_dvd hi (by
    rw [abs_mul,abs_of_pos hp]
    exact (mul_lt_mul_of_pos_left bs hp).trans_le large)
  rw [hu, h ((mul_eq_zero.mp eq).resolve_left hp.ne'), mul_zero]

variable {S : Scene} (F : Frame S) (p : Nat.Primes)
  {K : Type} [Field K] [NumberField K] {α : Type}
  (σ : K →+* Cp p)
  (x y : F.M) (f : α → 𝓞 K)
  (q k N B : ℕ)


def res (q : ℕ) (a : α) (j : Tile.I K) : ZMod (p.val ^ q) := Tile.coord K (f a) j

def agg : (Fin N → α) → 𝓞 K :=
  ∑ i : Fin N, (B ^ i.val) • (f ∘ (· i))

lemma agg_coord (a : Fin N → α) (j) :
    Tile.coord K (agg f N B a) j =
      ∑ i : Fin N, (B:ℤ)^i.val * Tile.coord K (f (a i)) j := by
  simp only [agg,Finset.sum_apply,Pi.smul_apply,map_sum,map_nsmul,Function.comp_apply]
  simp

variable {p q k N B}

lemma determines (hb : 0 < B) (large : p.val^q * B^N ≤ p.val^k)
    (fit : Fits (p.val^q * B) f) (a b : Fin N → α)
    (lo : (fun i => res p f q (a i)) = (fun i => res p f q (b i)))
    (hi : res p (agg f N B) k a = res p (agg f N B) k b) :
    (fun i => f (a i)) = (fun i => f (b i)) := by
  funext i
  apply (Tile.coord K).injective
  funext j
  rw [← sub_eq_zero]
  let P : ℤ := (p.val^q:ℕ)
  let Q : ℤ := (p.val^k:ℕ)
  have hp : 0 < P := by unfold P; exact_mod_cast pow_pos p.property.pos q
  have r : P * (B:ℤ)^N ≤ Q := by unfold P Q; exact_mod_cast large
  refine radix_zero hp (by exact_mod_cast hb) r
    (fun u => Tile.coord K (f (a u)) j - Tile.coord K (f (b u)) j) ?_ ?_ ?_ i
  · intro u
    unfold P
    rw [← Nat.cast_mul]
    exact abs_lt.mpr ⟨by linarith [fit (b u) (a u) j], fit ..⟩
  · exact fun u => (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp
      (congrFun (congrFun lo.symm u) j)
  · simp only [mul_sub,Finset.sum_sub_distrib]
    rw [← agg_coord, ← agg_coord]
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp (congrFun hi.symm j)


variable [Finite α] [Nonempty α] [DigitAPI] {Ω : Set F.M} (sh : Shell p Ω)

include sh in
lemma get_res [ResidueAPI] (k : ℕ) :
    stamp S p (F.site y) (res p f k) ≤ axes F p x f k (aim sh (y-x)) := by
  apply le_trans _ (axes_mono F p x f k (sh.arrow_ok (y-x)) (aim sh _).lic
    (.of_forall fun _ => (le_posPart _).trans (le_posPart _)))
  unfold axes
  rw [show stamp S p (F.site y) (res p f k) =
    ∑ j, stamp S p (F.site y) (fun a => res p f k a j) by rw [stamp_sum]]
  exact Finset.sum_le_sum fun j _ =>
    residue F sh x y (fun a => Tile.coord K (f a) j) k

lemma axes_zeroFun (k : ℕ) (g : Height F.M) :
    axes F p x (0 : α → 𝓞 K) k g = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [show entry p i (0 : α → 𝓞 K) = fun _ => 0 by ext; simp [entry]]
  exact (digitLaw F).const x 0 k g.lic

lemma agg_axes (N B k : ℕ) (g : Height F.M) :
    axes F p x (agg f N B) k g ≤ repeatBy (Fin N) (axes F p x f k g) := by
  let l := repeatBy (Fin N) (axes F p x f k g)
  let ok (z : (Fin N → α) → 𝓞 K) := axes F p x z k g ≤ l
  have zero : ok 0 := by unfold ok; rw [axes_zeroFun]; exact token_nn _
  have add (a b) (ha : ok a) (hb : ok b) : ok (a+b) :=
    (axes_add F p x a b k g.lic).trans (add_le_token ha hb)
  have src (i : Fin N) : ok (f ∘ (· i)) := by
    unfold ok l
    rw [repeatBy_apply, ← pre_axes F p _ x f k g.lic]
    exact le_token_total (fun i : Fin N => pre (fun a : Fin N → α => a i) (axes F p x f k g)) i
  have mul (i : Fin N) (n : ℕ) : ok (n • (f ∘ (· i))) := by
    induction n with
    | zero => rwa [zero_smul]
    | succ n ih => rw [succ_nsmul]; exact add _ _ ih (src i)
  exact Finset.sum_induction _ ok add zero (fun i _ => mul i _)

lemma decode [ResidueAPI] (hb : 0 < B) (large : p.val^q * B^N ≤ p.val^k)
    (fit : Fits (p.val^q * B) f) :
    repeatBy (Fin N) (stamp S p (F.site y) f) ≤
      repeatBy (Fin N) (axes F p x f q (aim sh (y-x))) +
        axes F p x (agg f N B) k (aim sh (y-x)) := by
  refine le_trans ?_ (add_le_add (OrderHomClass.monotone (repeatBy (Fin N)) (get_res F x y f sh q))
    (get_res F x y (agg f N B) sh k))
  rw [repeatBy_stamp,repeatBy_stamp]
  exact stamp_le_add _ _ _ (determines f hb large fit)


omit [Finite α] [Nonempty α] [DigitAPI] in
lemma Deal.repeatDeal {l m : Ledger S p α} {r : ℝ} (d : Deal l m r) (N : ℕ) :
    Deal (repeatBy (Fin N) l) (repeatBy (Fin N) m) (N * r) := by
  have h := OrderHomClass.monotone (repeatBy (Fin N)) d
  rwa [map_add, repeatBy_cash,Fintype.card_fin] at h

omit [Nonempty α] [DigitAPI] in
lemma Deal.cancelDeal {l m : Ledger S p α} {r : ℝ} (hn : 0 < N)
    (d : Deal (repeatBy (Fin N) l) (repeatBy (Fin N) m) (N * r)) :
    Deal l m r := by
  have : NeZero N := ⟨hn.ne'⟩
  refine (repeatBy_le_cash_iff (Fin N)).mp ?_
  rw [Fintype.card_fin]
  exact d

@[expose] public def blend (K : Type) [Field K] [NumberField K] (q k N : ℕ) : ℝ :=
  (Module.finrank ℚ K * q - q : ℝ) + Module.finrank ℚ K * (k / (N : ℝ))

public lemma batch [ResidueAPI] [BranchAPI] [PayAPI] [Witt.RowAPI] [Witt.JetRowAPI]
    [IsGalois ℚ K]
    (hb : 0 < B) (hn : 0 < N) (e : q ≤ k) (large : p.val^q * B^N ≤ p.val^k)
    (fit : Fits (p.val^q * B) f)
    (g b : Height F.M) :
    Deal (axes F p x f k g + branch F σ x f q b) (stamp S p (F.site y) f)
      (rate (blend K q k N) q (Real.log p.val) (aim sh (y-x)) g b) := by
  let h := aim sh (y-x)
  let inOne := axes F p x f k g + branch F σ x f q b
  have d := (discount F σ x f q g h b).before (x' := inOne)
    (add_le_add_left (axes_step F p x f e g.lic) _)
  have aggSrc : axes F p x (agg f N B) k g ≤ repeatBy (Fin N) inOne :=
    (agg_axes F x f N B k g).trans
      (OrderHomClass.monotone _ (le_add_of_nonneg_right (token_nn _)))
  have dd := (gross F p x (agg f N B) k g h).before aggSrc
  refine Deal.cancelDeal hn
    ((((d.repeatDeal N).pair dd).after (decode F x y f sh hb large fit)).more (le_of_eq ?_))
  have nn : 0 < (N:ℝ) := by exact_mod_cast hn
  dsimp only [h]
  unfold rate rent blend
  field_simp
  ring

end OAI.NumberTheory.BSD.RADCOM.Dusk.Down
