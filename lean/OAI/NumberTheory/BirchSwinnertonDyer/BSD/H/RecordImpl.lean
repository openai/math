module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Front


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

open MeasureTheory Filter
open scoped Topology

variable {p : Nat.Primes} {ι L M D E I : Type}

lemma Reel.record_zip {K : Type} [CommMonoidWithZero K] (c : ι → Point)
    (x : L → D) (y : L → E) :
    Reel.record (K := K) c (fun i => (x i, y i)) =
      Reel.record c x * Reel.record c y := by
  funext i
  let Z : Factor Point K L := Factor.record (c i) (fun j => (x j,y j))
  let X : Factor Point K L := Factor.record (c i) x
  let Y : Factor Point K L := Factor.record (c i) y
  have hz : Z.Holds (c i) (fun j => (x j,y j)) := Factor.holds_record ..
  have hx : (X*Y).Holds (c i) x := (Factor.holds_record ..).mul _
  have hy : (X*Y).Holds (c i) y := (Factor.holds_record ..).dvd (dvd_mul_left ..)
  have ex : Z * X = Z := Factor.Holds.mul_record
    (fun _ _ h => congrArg Prod.fst (hz h))
  have ey : Z * Y = Z := Factor.Holds.mul_record
    (fun _ _ h => congrArg Prod.snd (hz h))
  calc
    Z = Z * (X * Y) := by rw [← mul_assoc, ex, ey]
    _ = X * Y := (mul_comm ..).trans (Factor.Holds.mul_record
      (fun _ _ h => Prod.ext (hx h) (hy h)))

variable [Finite L] [Nonempty L]

namespace Lens

structure Stored (l : Lens ι (CPlus p)) (F : Reel ι (CPlus p) L) (c : ι → Base)
    (x : L → ℤ) (P : Page) (s : Shell p) (h : Plane → ℝ) : Prop where
  good : l.Good F
  held : l.Holds F (locs c) x
  read (k : ℕ) : ∀ᵐ q ∂s.μ, (l.alg F c).GDepth P q k (h q) ((l.eval F c).readZ x)

namespace Stored

variable {l : Lens ι (CPlus p)} {F G : Reel ι (CPlus p) L} {c : ι → Base}
    {x y : L → ℤ} {P : Page} {s : Shell p} {h : Plane → ℝ}

lemma eq : (l.eval F c).readZ x = (l.mic F c x).font (fun n => n) := by
  rw [Zoom.mic_font, Listener.readZ_eq]

lemma pull [Finite M] [Nonempty M] {G : Reel ι (CPlus p) M}
    (hx : l.Stored F c x P s h) (g : l.Good G) (f : M → L)
    (dvd : Reel.pull f F ∣ G) :
    l.Stored G c (x ∘ f) P s h := by
  refine ⟨g,(hx.held.pull f).dvd dvd,fun k => ?_⟩
  have r := hx.good.live.refines_pull g.live hx.held (f := f)
    (.of_forall fun _ => by obtain ⟨_,rfl⟩ := dvd; exact dvd_mul_right ..)
  filter_upwards [hx.read k] with q d
  rw [eq] at d ⊢
  exact r.gDepth d

lemma mul (hx : l.Stored F c x P s h) (g : l.Good (F*G)) :
    l.Stored (F*G) c x P s h :=
  hx.pull g id (by rw [Reel.pull_id]; exact dvd_mul_right ..)

lemma add (hx : l.Stored F c x P s h) (hy : l.Stored F c y P s h) :
    l.Stored F c (x+y) P s h := by
  refine ⟨hx.good,hx.held.zip_call hy.held (· + ·), fun k => ?_⟩
  filter_upwards [hx.read k,hy.read k] with q d e
  rw [map_add]
  exact d.add e

lemma sub (hx : l.Stored F c x P s h) (hy : l.Stored F c y P s h) :
    l.Stored F c (x-y) P s h := by
  refine ⟨hx.good,hx.held.zip_call hy.held (· - ·), fun k => ?_⟩
  filter_upwards [hx.read k,hy.read k] with q d e
  rw [map_sub]
  exact d.sub e

lemma nsmul (hx : l.Stored F c x P s h) (n : ℕ) :
    l.Stored F c (n • x) P s h := by
  refine ⟨hx.good,hx.held.comp (n • ·), fun k => ?_⟩
  filter_upwards [hx.read k] with q d
  rw [map_nsmul]
  simpa only [Nat.cast_smul_eq_nsmul] using d.smul n

lemma cancel (hx : l.Stored F c (p.val • x) P s h) :
    l.Stored F c x P s h := by
  refine ⟨hx.good,hx.held.of (fun _ _ e => nsmul_right_injective p.property.ne_zero e), fun k => ?_⟩
  filter_upwards [hx.read (k+1)] with q d
  rw [map_nsmul] at d
  rw [← BandAlg.GDepth.p_mul, Nat.cast_smul_eq_nsmul]; exact d

lemma cancel_pow {m : ℕ} (hx : l.Stored F c (p.val^m • x) P s h) :
    l.Stored F c x P s h := by
  induction m with
  | zero => simpa using hx
  | succ m ih =>
    rw [pow_succ',mul_smul] at hx
    exact ih hx.cancel

lemma mono (hx : l.Stored F c x P s h) {h' : Plane → ℝ} (le : h' ≤ h) :
    l.Stored F c x P s h' :=
  ⟨hx.good,hx.held,fun k => (hx.read k).mono fun _ d => d.mono le_rfl (le _)⟩

lemma pitch_from {u : Base} (g : l.Good F)
    (held : l.Holds F (locs c) x) (held' : l.Holds F (locs (jog c u)) x) :
    l.Stored F c x P s (pitch u) := by
  refine ⟨g,held,fun k => .of_forall fun q => ?_⟩
  rw [eq, show pitch u q = 0 - pitch (-u) q by simp]
  exact (g.live.moves held' held (.of_forall fun i => by simp [jog])).gDepth .zero_bound

lemma safe (hx : l.Stored F c x P s h) (u : Base) :
    l.Good (F * Reel.record (locs (jog c u)) x) :=
  (hx.good.record_safe (v := 0) (by rw [jog_zero]; exact hx.held) u).1

def deficit (s : Shell p) (h : Plane → ℝ) (u : Base) :=
  ∫ q, (pitch u q - h q)⁺ ∂s.μ

lemma deficit_nonneg (u : Base) : 0 ≤ deficit s h u :=
  integral_nonneg fun _ => posPart_nonneg _

lemma residue_fee (hx : l.Stored F c x P s h) (hi : Integrable h s.μ)
    (u : Base) (k : ℕ) :
    l.inc F (Reel.record (locs (jog c u)) (fun i => (x i : ZMod (p.val^k)))) ≤
      k * deficit s h u := by
  let r : DRow p ℤ := ⟨k,fun n => n,by simp⟩
  have fee := Detector.fee (f := id) (Detector.int k P s u (.id ℤ) r rfl (fun _ => rfl))
    (fun _ => (continuous_pitch u).continuousOn.lowerSemicontinuousOn) hx.good hx.held
    (((s.integrable_pitch u).sub hi).pos_part.const_mul (k : ℝ))
  rw [Zoom.play_record] at fee
  rw [deficit, ← integral_const_mul]
  apply fee
  filter_upwards [hx.read k] with q d
  refine ⟨Tests.single r h, ?_, ?_⟩
  · rw [Tests.pass_single]
    rw [eq] at d
    exact d
  · rw [Tests.kernel_single, Tests.kernel_single]
    refine (r.len_ker_ker_le ..).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    change ((pitch u q)⁺ - (h q)⁺)⁺ ≤ (pitch u q - h q)⁺
    clear * -
    simp only [posPart_def]
    grind

private lemma fee_aux (hx : l.Stored F c x P s h) (hi : Integrable h s.μ)
    (u : Base) {B : ℕ} (hB : 0 < B) (small : ∀ i, x i ∈ Set.Ico 0 (B:ℤ)) (n : ℕ) :
    l.inc F (Reel.record (locs (jog c u)) x) ≤
      (Real.log B / Real.log p + (1/2:ℝ)^n) * deficit s h u := by
  induction n generalizing L B with
  | zero =>
    let k := ⌈Real.log B / Real.log p⌉₊
    have hp : (0 : ℝ) < p := by exact_mod_cast p.property.pos
    have cut : (B : ℝ) ≤ (p:ℝ)^k := by
      rw [← Real.log_le_log_iff (by positivity) (by positivity),
        Real.log_pow, ← div_le_iff₀ (Ink.logp_pos p)]
      exact Nat.le_ceil _
    have val i : x i % (p.val^k : ℕ) = x i :=
      Int.emod_eq_of_lt (small i).1 ((small i).2.trans_le (by exact_mod_cast cut))
    have iff i j : (x i : ZMod (p.val^k)) = x j ↔ x i = x j := by
      rw [ZMod.intCast_eq_intCast_iff, Int.ModEq, val, val]
    have fee := hx.residue_fee hi u k
    rw [Reel.record_congr _ iff] at fee
    rw [pow_zero]
    exact fee.trans (mul_le_mul_of_nonneg_right
      (Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg (by exact_mod_cast hB))
        (Ink.logp_pos p).le)).le (deficit_nonneg _))
  | succ n ih =>
    have pair := hx.good.prod hx.good
    have hy := (hx.pull pair.1 Prod.fst (dvd_mul_right ..)).add
      ((hx.pull pair.1 Prod.snd (dvd_mul_left ..)).nsmul B)
    let y := x ∘ Prod.fst + B • (x ∘ Prod.snd)
    have small' (i : L × L) : y i ∈ Set.Ico 0 ((B^2 : ℕ) : ℤ) := by
      obtain ⟨a1,b1⟩ := small i.1
      obtain ⟨a2,b2⟩ := small i.2
      change x i.1 + B • x i.2 ∈ _
      rw [nsmul_eq_mul, Nat.cast_pow]
      exact ⟨by positivity, by nlinarith [show x i.2 + 1 ≤ B from by omega]⟩
    have iff i j : y i = y j ↔ (x i.1, x i.2) = (x j.1, x j.2) := by
      have mod i : y i % B = x i.1 := by
        change (x i.1 + B • x i.2) % B = _
        rw [nsmul_eq_mul, Int.add_mul_emod_self_left,
          Int.emod_eq_of_lt (small _).1 (small _).2]
      constructor
      · intro e
        have t : x i.1 = x j.1 := by rw [← mod i, ← mod j, e]
        change x i.1 + B • x i.2 = x j.1 + B • x j.2 at e
        rw [t, add_right_inj] at e
        exact Prod.ext t (nsmul_right_injective hB.ne' e)
      · simp [y]; grind
    have fee := ih hy (pow_pos hB 2) small'
    have pair' := ((hx.safe u).prod (hx.safe u)).2
    rw [map_mul,map_mul, mul_mul_mul_comm, Reel.pull_record,Reel.pull_record] at pair'
    rw [Reel.record_congr _ iff, Reel.record_zip, Nat.cast_pow, Real.log_pow, Nat.cast_ofNat,
      inc, pair.2] at fee
    rw [pair'] at fee
    rw [inc, pow_succ]
    linear_combination fee/2

lemma fee (hx : l.Stored F c x P s h) (hi : Integrable h s.μ)
    (u : Base) {B : ℕ} (hB : 0 < B) (small : ∀ i, x i ∈ Set.Ico 0 (B:ℤ)) :
    l.inc F (Reel.record (locs (jog c u)) x) ≤
      Real.log B / Real.log p * deficit s h u := by
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
  rw [← add_zero (Real.log _ / _)]
  exact ge_of_tendsto ((t.const_add _).mul_const _) (.of_forall (hx.fee_aux hi u hB small))

lemma quotient_fee (hx : l.Stored F c x P s h) (hi : Integrable h s.μ)
    (u : Base) {m B : ℕ} (hB : 0 < B)
    (small : ∀ i, x i ∈ Set.Ico 0 ((p.val^m*B : ℕ) : ℤ))
    (low : l.Holds F (locs (jog c u)) (fun i => (x i : ZMod (p.val^m)))) :
    l.inc F (Reel.record (locs (jog c u)) x) ≤
      Real.log B / Real.log p * deficit s h u := by
  let y i := x i / (p.val^m : ℕ)
  let z i := x i % (p.val^m : ℕ)
  have hp : (0:ℤ) < (p.val^m : ℕ) := by exact_mod_cast pow_pos p.property.pos _
  have eq i : x i = z i + ↑(p.val^m : ℕ) * y i := (Int.emod_add_mul_ediv ..).symm
  have sub : x - z = p.val^m • y := by
    funext i; rw [Pi.sub_apply,Pi.smul_apply,nsmul_eq_mul]; linarith only [eq i]
  have rz : l.Holds F (locs (jog c u)) z :=
    low.of fun _ _ e => (ZMod.intCast_eq_intCast_iff ..).mp e
  have hz := pitch_from (P := P) (s := s) hx.good (hx.held.comp (· % (p.val^m : ℕ))) rz
  have hy : l.Stored F c y P s (h ⊓ pitch u) := by
    refine cancel_pow (m := m) ?_
    rw [← sub]
    exact (hx.mono inf_le_left).sub (hz.mono inf_le_right)
  have cut i : y i ∈ Set.Ico 0 (B:ℤ) := by
    refine ⟨Int.ediv_nonneg (small i).1 hp.le, (Int.ediv_lt_iff_lt_mul hp).mpr ?_⟩
    rw [mul_comm, ← Nat.cast_mul]
    exact (small i).2
  have gap : deficit s (h ⊓ pitch u) u = deficit s h u := by
    unfold deficit; congr 1; ext; simp [posPart_def]; clear * -; grind
  have iff i j : x i = x j ↔ (z i, y i) = (z j, y j) := by
    simp only [Prod.mk.injEq]
    exact ⟨fun e => by simp [z,y,e], fun ⟨a,b⟩ => by rw [eq i, eq j, a,b]⟩
  have fee := hy.fee (hi.inf (s.integrable_pitch u)) u hB cut
  rw [gap] at fee
  rw [Reel.record_congr _ iff,Reel.record_zip,inc, ← mul_assoc,
    press_congr (rz.mul_record.mul (EventuallyEq.refl ..))]
  exact fee

lemma tuple_fee [Fintype I] (good : l.Good F) {x : L → I → ℤ}
    (hx : ∀ j, l.Stored F c (fun i => x i j) P s h) (hi : Integrable h s.μ)
    (u : Base) {m B : ℕ} (hB : 0 < B)
    (small : ∀ i j, x i j ∈ Set.Ico 0 ((p.val^m*B : ℕ) : ℤ))
    (low : ∀ j, l.Holds F (locs (jog c u)) (fun i => (x i j : ZMod (p.val^m)))) :
    l.inc F (Reel.record (locs (jog c u)) x) ≤
      Fintype.card I * (Real.log B / Real.log p * deficit s h u) := by
  classical
  rw [Reel.record_tuple, ← Finset.card_univ]
  generalize (Finset.univ : Finset I) = t
  induction t using Finset.induction_on generalizing F with
  | empty => simp
  | insert i t n ih =>
    have g := (hx i).safe u
    have f := (hx i).quotient_fee hi u hB (fun a => small a i) (low i)
    rw [Finset.prod_insert n, inc_mul, Finset.card_insert_of_notMem n, Nat.cast_add,
      Nat.cast_one, add_comm _ (1:ℝ), add_mul, one_mul]
    exact add_le_add f (ih g (fun j => (hx j).mul g) (fun j => (low j).mul _))

end Stored
end Lens

/-! ## Box record bound with tail -/

namespace RecordImpl

open NumberField Front Lens.Stored

variable {K : Type} [Field K] [NumberField K] {a : BoxShape p K}
    {b : Module.Basis I ℤ (𝓞 K)} {r : L → 𝓞 K} {x : Stain}
variable {l : Lens ι (CPlus p)} {F : Reel ι (CPlus p) L} {c : ι → Base}

lemma residual (u : Base)
    (good : l.Good F) (held : l.Holds F (locs c) r)
    (old : l.Bounds F c r a x) (fit : x.Fit a.shell)
    {B : ℕ} (hB : 0 < B) (cube : ∀ i, InCube b (p.val^a.m*B) (r i))
    (low : l.Holds F (locs (jog c u)) (fun i => residue b (p.val^a.m) (r i))) :
    l.inc F (Reel.record (locs (jog c u)) r) ≤
      Module.finrank ℚ K * (Real.log B / Real.log p * deficit a.shell x.h u) := by
  have := Module.Finite.finite_basis b
  let := Fintype.ofFinite I
  have store j : l.Stored F c (fun i => b.equivFun (r i) j) a.page a.shell x.h := by
    refine ⟨good,held.comp (fun x => b.equivFun x j), fun k => ?_⟩
    filter_upwards [clear old held] with q d
    have t := d.full b j k
    rw [Zoom.mic_readK, Listener.coeff_readK] at t
    exact t
  have fee := tuple_fee good store fit.ih u hB (fun i j => cube i j)
    (fun j => low.comp (fun v => v j))
  rwa [Reel.record_congr _ (fun _ _ => b.equivFun.injective.eq_iff),
    ← Module.finrank_eq_card_basis b, RingOfIntegers.rank] at fee

lemma short (u : Base)
    (good : l.Good F) (held : l.Holds F (locs c) r)
    (old : l.Bounds F c r a x) (fit : x.Fit a.shell) (nn : 0 ≤ᵐ[a.shell.μ] x.h)
    {N : ℕ} (hN : a.Width N) (cube : ∀ i, InCube b N (r i)) :
    l.inc F (Reel.record (locs (jog c u)) r) ≤
      a.diff N x (.linear u) + tail a u := by
  obtain ⟨B,rfl⟩ := hN.dvd
  have hB := (Nat.mul_pos_iff_of_pos_left (pow_pos p.property.pos _)).mp hN.pos
  let z := residue b (p.val^a.m)
  let Y : Reel _ (CPlus p) L := Reel.record (locs (jog c u)) (fun i => z (r i))
  have g : l.Good (F * Y) :=
    (good.record_safe (v := 0) (by rw [jog_zero]; exact held.comp z) u).1
  have eq : Y * Reel.record (locs (jog c u)) r = Reel.record (locs (jog c u)) r := by
    rw [mul_comm]
    funext i
    exact Factor.Holds.mul_record (fun _ _ h => congrArg z (Factor.holds_record _ _ h))
  conv_lhs => rw [← eq, Lens.inc_mul]
  refine (add_le_add (low_fee b u good held old fit nn)
    (residual u g (held.mul _) (old.mul g.live) fit hB cube ((l.holds_record ..).mul_left _))).trans ?_
  rw [add_right_comm, add_le_add_iff_right]
  rw [BoxShape.diff, deficit, ← mul_assoc, ← integral_const_mul,
    ← integral_add (a.integrable_diff _ fit .linear)]
  swap; · exact (((a.shell.integrable_pitch u).sub fit.ih).pos_part).const_mul _
  have hp : (0:ℝ) < ↑(p.val^a.m : ℕ) := by exact_mod_cast pow_pos p.property.pos a.m
  apply le_of_eq; apply integral_congr_ae; apply Eventually.of_forall
  intro q
  dsimp only
  rw [Stain.linear_h, BoxShape.γ, BoxShape.γ, Nat.cast_mul,
      Real.log_mul hp.ne' (by positivity), posPart_def]
  ring

/-! ## Remove tail by short steps -/

variable {N : ℕ}

private lemma split (fit : x.Fit a.shell)
    {v : Base} (floor : pitch v ≤ᵐ[a.shell.μ] x.h) (u : Base) :
    let y := Stain.linear ((1/2:ℝ) • (v+u))
    a.diff N x y + a.diff N (x.join y) (.linear u) = a.diff N x (.linear u) := by
  intro y
  rw [a.diff_eq _ fit .linear, a.diff_eq _ (fit.join .linear) .linear,
    a.diff_eq _ fit .linear, add_comm, sub_add_sub_cancel, sub_left_inj]
  apply integral_congr_ae
  filter_upwards [floor,fit.le] with q f d
  have eq (h : ℝ) (hh : pitch v q ≤ h) :
      max (max h ((1/2)*(pitch v q + pitch u q))) (pitch u q) = max h (pitch u q) := by
    clear * - hh
    grind
  simp only [Stain.join_h, Stain.join_j, Stain.linear_h, Stain.linear_j,
    pitch_smul,pitch_add,eq _ f, eq _ (f.trans d)]

private lemma steps
    (good : l.Good F) (old : l.Bounds F c r a x) (fit : x.Fit a.shell)
    {v : Base} (held : l.Holds F (locs (jog c v)) r)
    (floor : pitch v ≤ᵐ[a.shell.μ] x.h)
    (hN : a.Width N) (cube : ∀ i, InCube b N (r i)) (u : Base) (n : ℕ) :
    l.inc F (Reel.record (locs (jog c u)) r) ≤ a.diff N x (.linear u) +
      2^n * tail a (((2:ℝ)^n)⁻¹ • (u - v)) := by
  induction n generalizing F x u v with
  | zero =>
    have nn : 0 ≤ᵐ[a.shell.μ] (x.shift (-v)).h := by
      filter_upwards [floor] with q h
      simpa using h
    have fee := short (u-v) good held (old.recenter v) (fit.shift _) nn hN cube
    rw [jog_jog, ← a.diff_shift _ _ _ v, Stain.shift_shift, neg_add_cancel,
      Stain.shift_zero, Stain.shift_linear, sub_add_cancel] at fee
    simpa
  | succ n ih =>
    let w := (1/2:ℝ) • (v+u)
    let R (v : Base) : Reel ι (CPlus p) L := Reel.record (locs (jog c v)) r
    have g := (good.record_safe held w).1
    have k : l.Holds (F * R w) (locs (jog c w)) r := (l.holds_record ..).mul_left _
    have left := ih good old fit held floor w
    have right := ih g ((old.mul g.live).join (.linear g.live k))
      (fit.join .linear) k (.of_forall fun _ => le_max_right ..) u
    have drop := ((good.record_safe held u).1.record_safe (held.mul _) w).2
    calc
      _ ≤ l.inc F (R u * R w) := by rw [Lens.inc_mul]; exact le_add_of_nonneg_right drop
      _ ≤ _ := by
        rw [mul_comm,Lens.inc_mul]
        refine (add_le_add left right).trans (le_of_eq ?_)
        rw [add_add_add_comm, split fit floor u,
          show w - v = u - w by unfold w; module,
          show u - w = (1/2:ℝ) • (u-v) by unfold w; module,
          smul_smul,pow_succ, mul_inv, one_div]
        ring

omit [NumberField K] in
private lemma vanishes (a : BoxShape p K) (u : Base) :
    Tendsto (fun n : ℕ => 2^n * tail a (((2:ℝ)^n)⁻¹ • u)) atTop (𝓝 0) := by
  have hp := Ink.logp_pos p
  let f (n : ℕ) (q : Plane) := (pitch u q - 2^n * Real.log p)⁺
  have t : Tendsto (fun n => ∫ q, f n q ∂a.shell.μ) atTop (𝓝 0) := by
    rw [← integral_zero (G := ℝ) (μ := a.shell.μ)]
    refine tendsto_integral_of_dominated_convergence _
      (fun n => (((a.shell.integrable_pitch u).sub (integrable_const _)).pos_part).1)
      (a.shell.integrable_pitch u).pos_part ?_ ?_
    · intro n; filter_upwards with q
      rw [Real.norm_of_nonneg (posPart_nonneg _)]
      exact max_le_max (sub_le_self _ (by positivity)) le_rfl
    · filter_upwards with q
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [((tendsto_pow_atTop_atTop_of_one_lt
          (by norm_num : (1:ℝ) < 2)).atTop_mul_const hp).eventually_ge_atTop (pitch u q)]
        with n hn
      exact (max_eq_right (sub_nonpos.mpr hn)).symm
  rw [← mul_zero (a.m : ℝ)]
  refine (t.const_mul _).congr (fun n => ?_)
  rw [tail,mul_left_comm ((2:ℝ)^n), ← integral_const_mul ((2:ℝ)^n)]
  congr 2; ext q
  have hn : (0:ℝ) < 2^n := by positivity
  rw [posPart_def, mul_max_of_nonneg _ _ hn.le, mul_sub, pitch_smul,
      mul_inv_cancel_left₀ hn.ne', mul_zero]
  rfl

lemma record_fee
    (good : l.Good F) (old : l.Bounds F c r a x) (fit : x.Fit a.shell)
    (hN : a.Width N) (cube : ∀ i, InCube b N (r i)) (u : Base) :
    l.inc F (Reel.record (locs (jog c u)) r) ≤ a.diff N x (.linear u) := by
  obtain ⟨v,held⟩ := old.somewhere
  have fee := steps good (old.join (.linear good.live held))
    (fit.join .linear) held (.of_forall fun _ => le_max_right ..) hN cube u
  have bnd := ge_of_tendsto ((vanishes a (u-v)).const_add _) (.of_forall fee)
  rw [add_zero] at bnd
  refine bnd.trans (integral_mono (a.integrable_diff _ (fit.join .linear) .linear)
    (a.integrable_diff _ fit .linear) ?_)
  intro q
  have := hN.gamma_nonneg
  dsimp only
  gcongr <;> exact le_max_left ..

end RecordImpl
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
