module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Rotor.Double
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Tuned.VanishingAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Marker

/-! Preparing a reservoir of standard marker widths by repeated crop-and-rotate. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology
namespace BSDSpec.Timepiece.Reed

namespace Rotor
open _root_.CategoryTheory CategoryTheory Limits BSD BSD.Common.Hodge BSD.SharedCat FM P3
open scoped Classical

variable {p : Nat.Primes} {M : Type} {C : Type 1} [SmallCategory C] [Abelian C] [Length C]
  {τ : Tuning} {L : Levels} {W Yw : Windows p (len : C → ℝ) L}
  {A : Stack (Cp p) M Yw} {S B : Stack (Cp p) M W} {E : Set M}

structure LocalEdit (E : Set M) (S B : Stack (Cp p) M W) : Prop where
  width (μ) (h : μ ∉ E) : B.width μ = S.width μ
  cuts (i T) (h : Clear E T) : B.cut i T = S.cut i T

lemma LocalEdit.refl : LocalEdit E S S := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

lemma LocalEdit.trans {B' : Stack (Cp p) M W} (h : LocalEdit E S B) (g : LocalEdit E B B') :
    LocalEdit E S B' :=
  ⟨fun μ he => (g.width μ he).trans (h.width μ he),
   fun i T he => (g.cuts i T he).trans (h.cuts i T he)⟩

private lemma exact_edit (hs : Tuned τ S) (hb : Tuned τ B)
    (wd : ∀ μ ∉ E, B.width μ = S.width μ)
    (h : ∀ i T, Clear E T → B.cut i T ≤ S.cut i T) :
    LocalEdit E S B := by
  refine ⟨wd, fun i T t => ?_⟩
  let j := i.atDepth (max i.D T.cost)
  have e : i ≤ j := ⟨le_refl _, le_max_left ..⟩
  have co : ∀ U ∈ ({T} : Finset _), U.cost ≤ j.dur := by
    simp [Levels.Index.dur, j, Levels.Index.atDepth]
  have a := hb.lengths j {T} co
  have b := hs.lengths j {T} co
  have be : bill τ B.width {T} = bill τ S.width {T} := by
    apply bill_congr_width
    simpa using fun μ (ht : T.balls μ ≠ .unit) => wd μ (fun he => ht (t μ he))
  rw [be, ← b] at a
  simp only [Stack.strict, Finset.inf_singleton, colen, sub_right_inj] at a
  have eq := eq_of_le_of_size_eq (h j T t) a
  rw [← (hb.cut T).onto e rfl, eq, (hs.cut T).onto e rfl]

lemma transplant (hs : Tuned τ S) (ha : Tuned τ A)
    {f g} (hf : Spoke E A S f) (hg : Spoke E A S g)
    (h : ∀ i, Pairing (f i) (g i))
    (wd : ∀ μ ∉ E, A.width μ = S.width μ)
    (wt : 2 * Yw.weight = W.weight) :
    ∃ B, Tuned τ B ∧ LocalEdit E S B ∧ B.width = A.width := by
  have twiceKer {i j} (e : j ≤ i) :
      twice (f i) (g i) (kernelSubobject (Yw.lower e)) = kernelSubobject (W.lower e) := by
    refine FM.ext_iff.mpr fun {z} => ?_
    obtain ⟨x, y, rfl⟩ := (h i).spans z
    rw [(h i).test]
    simp only [mem_kernelSubobject, map_add]
    rw [← ap_comp, hf.lower, ap_comp, ← ap_comp (g i), hg.lower, ap_comp]
    constructor
    · rintro ⟨hx, hy⟩; simp [hx, hy]
    · intro hz
      exact (h j).unique (hz.trans (by simp))
  have tail (i d) : twice (f i) (g i) (Yw.tail i d) = W.tail i d := twiceKer _
  let B : Stack (Cp p) M W :=
    ⟨A.width, A.width_pos, fun i T => twice (f i) (g i) (A.cut i T)⟩
  have push_eq {i j} (e : j ≤ i) (T) :
      push (B.cut i T) (W.lower e) = twice (f j) (g j) (push (A.cut i T) (Yw.lower e)) :=
    twice_push _ _ _ (hf.lower e) (hg.lower e)
  suffices hb : Tuned τ B from
    ⟨B, hb, exact_edit hs hb wd fun i T t => sup_le (hf.clean i T t) (hg.clean i T t), rfl⟩
  constructor
  · intro T
    constructor
    · intro i j e
      rw [push_eq]
      exact twice_mono ((ha.cut T).lower e)
    · intro i j e r
      rw [push_eq, (ha.cut T).onto e r]
    · intro i
      rw [← tail]
      exact twice_mono ((ha.cut T).through i)
  · intro i d
    simp only [B, ha.tail, tail]
  · intro i F le
    have eq : B.strict i F = twice (f i) (g i) (A.strict i F) := (h i).finite ..
    rw [show B.width = A.width from rfl, ← wt, mul_assoc 2, mul_assoc 2, ← ha.lengths i F le]
    rw [eq, colen, colen, mul_sub, W.length, Yw.length, ← wt, mul_assoc 2, mul_assoc 2]
    exact congrArg (_ - ·) ((h i).size_twice _)

section pass

def Turns (τ : Tuning) (M : Type) (W : Windows p (len : C → ℝ) L) : Prop :=
  ∀ (S : Stack (Cp p) M W) (_ : Tuned τ S) (μ ν : M) (_ : μ ≠ ν) (x : ℝ),
    S.width μ / 2 ≤ x → x ≤ S.width μ →
    ∃ B, Tuned τ B ∧ LocalEdit {μ, ν} S B ∧ B.width μ = x

lemma Turns.continue (turn : Turns τ M W) (hs : Tuned τ S)
    {μ ν : M} (ne : μ ≠ ν) (x : ℝ) (hx : 0 < x) (h : x ≤ S.width μ) :
    ∃ B, Tuned τ B ∧ LocalEdit {μ, ν} S B ∧ B.width μ = x := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (S.width μ / x) one_lt_two
  rw [div_lt_iff₀ hx] at hn
  induction n generalizing S with
  | zero => simp only [pow_zero, one_mul] at hn; exact (hn.not_ge h).elim
  | succ n ih =>
    rcases le_total (S.width μ / 2) x with le | le
    · exact turn _ hs _ _ ne x le h
    obtain ⟨B, hb, e, w⟩ := turn _ hs _ _ ne _ le_rfl (by linarith)
    rw [pow_succ] at hn
    obtain ⟨D, hd, e', w'⟩ := ih hb (le.trans w.ge) (by linarith)
    exact ⟨D, hd, e.trans e', w'⟩

private lemma iterate {X : Type*} (R : ℕ → X → X → Prop)
    (h : ∀ n x, ∃ y, R n x y) (x0 : X) :
    ∃ f : ℕ → X, f 0 = x0 ∧ ∀ n, R n (f n) (f (n+1)) := by
  choose g hg using h
  exact ⟨Nat.rec x0 g, rfl, fun n => hg n _⟩

private lemma steady {X : Type*} (f : ℕ → X)
    (h : ∀ᶠ n in atTop, f (n+1) = f n) :
    ∃ x, ∀ᶠ n in atTop, f n = x := by
  obtain ⟨N, h⟩ := eventually_atTop.1 h
  refine ⟨f N, (eventually_ge_atTop N).mono fun i hi => ?_⟩
  induction i, hi using Nat.le_induction with
  | base => rfl
  | succ i hi ih => rw [h i hi, ih]

private lemma settle (f : ℕ → Stack (Cp p) M W) (hf : ∀ n, Tuned τ (f n))
    (E : ℕ → Set M) (step : ∀ n, LocalEdit (E n) (f n) (f (n+1)))
    (late : ∀ μ, ∀ᶠ n in atTop, μ ∉ E n) :
    ∃ B : Stack (Cp p) M W, Tuned τ B ∧
      (∀ μ, ∀ᶠ n in atTop, (f n).width μ = B.width μ) ∧
      (∀ i T, ∀ᶠ n in atTop, (f n).cut i T = B.cut i T) := by
  choose w hw using fun μ => steady (fun n => (f n).width μ)
    ((late μ).mono fun n => (step n).width μ)
  choose c hc using fun T : Test (Cp p) M => steady (fun n i => (f n).cut i T) (by
    have h : ∀ᶠ n in atTop, ∀ μ ∈ {μ | T.balls μ ≠ .unit}, μ ∉ E n :=
      T.finite.eventually_all.mpr fun μ _ => late μ
    filter_upwards [h] with n hn
    funext i
    exact (step n).cuts i T (fun μ h => of_not_not fun ne => hn μ ne h))
  simp only [funext_iff] at hc
  have pos μ : 0 < w μ := by
    obtain ⟨n, e⟩ := (hw μ).exists
    rw [← e]
    exact (f n).width_pos _
  let B : Stack (Cp p) M W := ⟨w, pos, fun i T => c T i⟩
  change ∀ T, ∀ᶠ n in atTop, ∀ i, (f n).cut i T = B.cut i T at hc
  refine ⟨B, ?_, hw, fun i T => (hc T).mono fun _ h => h i⟩
  constructor
  · intro T
    obtain ⟨n, e⟩ := (hc T).exists
    have h := (hf n).cut T
    constructor
    · intro i j hij; rw [← e, ← e]; exact h.lower hij
    · intro i j hij eq; rw [← e, ← e]; exact h.onto hij eq
    · intro i; rw [← e]; exact h.through i
  · intro i d
    obtain ⟨n, e⟩ := (hc (.tail d)).exists
    rw [← e]
    exact (hf n).tail i d
  · intro i F le
    have h : ∀ᶠ n in atTop, ∀ T ∈ F, (f n).cut i T = B.cut i T ∧
        ∀ μ ∈ {μ | T.balls μ ≠ .unit}, (f n).width μ = B.width μ :=
      F.eventually_all.mpr fun T _ => ((hc T).mono (fun _ h => h i)).and
        (T.finite.eventually_all.mpr fun μ _ => hw μ)
    obtain ⟨n, h⟩ := h.exists
    have strict : (f n).strict i F = B.strict i F :=
      Finset.inf_congr rfl (fun T t => (h T t).1)
    rw [← strict, (hf n).lengths i F le, bill_congr_width τ (fun T t => (h T t).2)]

private lemma batch {w : M → ℝ} (wide : Wide w Eᶜ) (r : ℕ → ℝ) :
    ∃ b : ℕ → M, Function.Injective b ∧ (∀ n, b n ∉ E) ∧ (∀ n, r n < w (b n)) := by
  obtain ⟨μ, off, high⟩ := wide (r 0)
  obtain ⟨b, rfl, step⟩ := iterate
    (fun n a b => b ∉ E ∧ r (n+1) < w b ∧ w a < w b)
    (fun n a => by simpa using wide (max (r (n+1)) (w a))) μ
  have sm : StrictMono (w ∘ b) := strictMono_nat_of_lt_succ (fun n => (step n).2.2)
  exact ⟨b, sm.injective.of_comp, fun
      | 0 => off
      | n+1 => (step n).1, fun
      | 0 => high
      | n+1 => (step n).2.1⟩

lemma Turns.reach (turn : Turns τ M W) (hs : Tuned τ S)
    (wide : Wide S.width Eᶜ) :
    ∃ B, Tuned τ B ∧ LocalEdit Eᶜ S B ∧
      ∃ κ : Marker → M, Function.Injective κ ∧
        ∀ m, κ m ∉ E ∧ B.width (κ m) = (m.width : ℝ) := by
  let : Countable Marker := Function.Injective.countable
    (f := fun m => (m.width, m.tag)) (fun _ _ h => Marker.ext
      (Prod.mk.inj h).1 (Prod.mk.inj h).2)
  obtain ⟨a, ha⟩ := exists_surjective_nat Marker
  let x n : ℝ := (a n).width
  obtain ⟨b, hb, off, high⟩ := batch wide (fun i => x (i/2))
  let pair n : Set M := {b (2*n), b (2*n+1)}
  let Q := {B : Stack (Cp p) M W // Tuned τ B}
  let go n (q q' : Q) := LocalEdit (pair n) q.val q'.val ∧
    (x n ≤ q.val.width (b (2*n)) → q'.val.width (b (2*n)) = x n)
  have next (n q) : ∃ q', go n q q' := by
    by_cases he : x n ≤ q.val.width (b (2*n))
    · have pos : 0 < x n := by unfold x; exact_mod_cast (a n).pos
      have ne := hb.ne (Nat.ne_of_lt (Nat.lt_succ_self (2*n)))
      obtain ⟨B, hB, e, w⟩ := turn.continue q.property ne _ pos he
      exact ⟨⟨B, hB⟩, e, fun _ => w⟩
    · exact ⟨q, .refl, fun h => (he h).elim⟩
  obtain ⟨f, h0, step⟩ := iterate go next ⟨S, hs⟩
  have skip i n (ne : i/2 ≠ n) : b i ∉ pair n := by
    simp [pair, hb.eq_iff]; omega
  have late μ : ∀ᶠ n in atTop, μ ∉ pair n := by
    by_cases h : μ ∈ Set.range b
    · obtain ⟨i, rfl⟩ := h
      filter_upwards [eventually_gt_atTop (i/2)] with n hn using skip i n hn.ne
    · filter_upwards with n
      simp [pair, show ∀ i, μ ≠ b i by rintro i rfl; exact h ⟨_, rfl⟩]
  obtain ⟨B, hB, w, c⟩ := settle _ (fun n => (f n).property) pair (fun n => (step n).1) late
  have glob (n) : LocalEdit Eᶜ S (f n).val := by
    induction n with
    | zero => rw [h0]; exact .refl
    | succ n ih =>
      have sub : pair n ⊆ Eᶜ := Set.insert_subset (off _) (Set.singleton_subset_iff.mpr (off _))
      exact ih.trans ⟨fun μ h => (step n).1.width μ (fun t => h (sub t)),
        fun i T h => (step n).1.cuts i T (fun μ t => h μ (sub t))⟩
  have eq (n) : B.width (b (2*n)) = x n := by
    have pre i (hi : i ≤ n) : x n ≤ (f i).val.width (b (2*n)) := by
      induction i with
      | zero => rw [h0]; simpa using (high (2*n)).le
      | succ i ih =>
        rw [(step i).1.width _ (skip _ _ (by omega))]
        exact ih (by omega)
    obtain ⟨i, e, hi⟩ := ((w (b (2*n))).and (eventually_ge_atTop (n+1))).exists
    rw [← e]; clear e
    induction i, hi using Nat.le_induction with
    | base => exact (step n).2 (pre n le_rfl)
    | succ i hi ih => rw [(step i).1.width _ (skip _ _ (by omega)), ih]
  obtain ⟨d, hd⟩ := ha.hasRightInverse
  refine ⟨B, hB, ⟨?_, ?_⟩, fun m => b (2 * d m), ?_, fun m => ⟨off _, ?_⟩⟩
  · intro μ h
    obtain ⟨n, e⟩ := (w μ).exists
    exact e.symm.trans ((glob n).width μ h)
  · intro i T h
    obtain ⟨n, e⟩ := (c i T).exists
    exact e.symm.trans ((glob n).cuts i T h)
  · intro m m' h
    apply hd.injective
    have := hb h
    omega
  · rw [eq]
    unfold x
    rw [hd]

end pass

/-! ## Getting the turns -/

variable [Length.Complete C]
open Jump

private lemma rotate_pair (hs : Tuned τ S) {μ ν : M} (hne : μ ≠ ν)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hx' : x ≤ S.width μ) (hy' : y ≤ S.width ν)
    (eq : x*y = S.width μ/2*S.width ν) :
    ∃ B, Tuned τ B ∧ LocalEdit {μ, ν} S B ∧ B.width μ = x := by
  obtain ⟨V⟩ := hs.laws.crop ν false _ hy hy'
  have w := V.other μ hne.symm
  obtain ⟨U⟩ := V.tuned.laws.crop μ false _ hx (w.symm ▸ hx')
  let m i := U.f i ≫ V.f i
  have hm : Spoke {μ, ν} U.smaller S m := by
    constructor
    · intro i j h
      dsimp only [m]
      rw [Category.assoc, V.lower, ← Category.assoc, U.lower, Category.assoc]
    · intro i T h
      rw [Subobject.push_comp, U.foreign _ _ (h μ (by simp))]
      refine (Subobject.push_mono _ inf_le_right).trans ?_
      rw [V.foreign _ _ (h ν (by simp))]
      exact inf_le_right
  have mon i : Mono (m i) := by
    have := U.mono i
    have := V.mono i
    unfold m; infer_instance
  have im i : imageSubobject (m i) =
      reach (S.keys.op i μ false (openMove S μ x) * S.keys.op i ν false (openMove S ν y)) := by
    refine reach_rectangle ?_ ?_ (V.remote _ _ _ _ hne.symm)
    · rw [V.image, openMove_reach hs.laws.elementary]
    · have e : openMove S μ x = openMove V.smaller μ x := by
        exact congrArg (fun w => Move.freq (left w x)) w.symm
      rw [U.image, e, openMove_reach V.tuned.laws.elementary]
  obtain ⟨_, _, hf, hg, h⟩ :=
    rotate hs.laws hne (by simp) (by simp) hx hy hx' hy' eq hm mon im
  have wd (k) (off : k ∉ ({μ, ν} : Set _)) : U.smaller.width k = S.width k := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at off
    rw [U.other _ (Ne.symm off.1), V.other _ (Ne.symm off.2)]
  have wt : 2 * U.W'.weight = W.weight := by
    rw [U.weight, V.weight, w]
    have := S.width_pos μ
    have := S.width_pos ν
    field_simp
    linear_combination 2 * W.weight * eq
  obtain ⟨B, hB, edit, e⟩ := transplant hs U.tuned hf hg h wd wt
  exact ⟨B, hB, edit, e.symm ▸ U.here⟩

lemma turning : Turns τ M W := by
  intro S hs μ ν hne x hlo hhi
  have := S.width_pos μ
  have := S.width_pos ν
  have hx : 0 < x := (half_pos (S.width_pos μ)).trans_le hlo
  let y := S.width μ / 2 * S.width ν / x
  refine rotate_pair hs hne hx (show 0 < y by unfold y; positivity) hhi ?_ ?_
  · rw [show y = _ / x from rfl, div_le_iff₀ hx, mul_comm _ x]
    gcongr
  · rw [mul_comm x, show y = _ / x from rfl, div_mul_cancel₀ _ hx.ne']

theorem reserve (h : Tuned τ S) (E : Set M) (he : Wide S.width Eᶜ) :
    ∃ S' : Stack (Cp p) M W, Tuned τ S' ∧
      (∃ κ : Marker → M, Function.Injective κ ∧
        ∀ m, κ m ∉ E ∧ S'.width (κ m) = (m.width : ℝ)) ∧
      ∀ μ ∈ E, S'.width μ = S.width μ ∧ ∀ i, S'.keys.op i μ = S.keys.op i μ := by
  obtain ⟨B, hB, edit, copy⟩ := turning.reach h he
  refine ⟨B, hB, copy, fun μ hμ => ?_⟩
  have wd := edit.width μ (fun off => off hμ)
  refine ⟨wd, fun i => ?_⟩
  funext b t
  apply Stack.op_eq μ wd
  intro j ball d
  apply edit.cuts
  intro ν off
  have : ν ≠ μ := by rintro rfl; exact off hμ
  simp [oneTest, this]

end Rotor
end BSDSpec.Timepiece.Reed

end OAI.NumberTheory.BirchSwinnertonDyer
