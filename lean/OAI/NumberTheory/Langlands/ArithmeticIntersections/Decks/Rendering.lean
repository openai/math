module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Connection
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Decks.Stereo
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.PortsBasic
import OAI.NumberTheory.Langlands.FiniteArrowSums

/-!
# Old decks: Rendering

Part of P1 realization:F:comparison.

Pricing layer of old decks.

`player` prices a run of (deck-in, wire, deck-out), with the wire
labeled. A deck holds a single port, with multiple input/output
legs; tags in the trial encode which leg at the corresponding site.
This is used twice: generically at two colors; and locally scaled
vertically by z (in particular at z=0).

`player_mono` is a matrix-splicing criterion for comparing these in
the full probe order. We first attach an instantaneous token at
either end, with price bound one by the size assumption. Then
compare by erasure (`snag`): exactly the matching internal tags
are kept, and the remaining entry is computed by summation. At
the end of this file we transport through a station's rendering and
the play compatibility law.
-/

@[expose] public section

noncomputable section

/-! ## Pricing on decks -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Decks

open Analysis.Langlands

open Measurements
open scoped Ac

open Directed
open Tensor (Format)
open scoped NNReal

variable {C : Ac.{0}} {A B : C}

/-- A deck of inclusion legs from a common port to the old row. -/
structure Input (A : C) where
  I : Type
  [finite : Finite I]
  P : C
  score : I → ℝ
  leg : I → Mor P A

structure Output (A : C) where
  I : Type
  [finite : Finite I]
  P : C
  score : I → ℝ
  leg : I → Mor A P

attribute [instance] Input.finite Output.finite

abbrev inOne {P : C} (f : Mor P A) : Input A :=
  ⟨Unit, _, fun _ => 0, fun _ => f⟩

abbrev outOne {P : C} (f : Mor A P) : Output A :=
  ⟨Unit, _, fun _ => 0, fun _ => f⟩

variable [Tensor C] {good : C → Prop} {S : Type} [Zero S] {L : Type}
  (s : Scene C S good) {c c' : ℝ≥0}

def Input.Splice (d d' : Input A) (c c' : ℝ≥0) : Prop :=
  ∃ u : d.I → d'.I → Mor d.P d'.P,
    (∀ i, d.leg i = ∑ᶠ k, u i k ≫ₐ d'.leg k) ∧
    ∀ i k, s.size c c' (u i k) ≤ ↑(d'.score k - d.score i)

def Output.Splice (e e' : Output A) (c c' : ℝ≥0) : Prop :=
  ∃ v : e.I → e'.I → Mor e'.P e.P,
    (∀ j, e.leg j = ∑ᶠ k, e'.leg k ≫ₐ v j k) ∧
    ∀ j k, s.size c' c (v j k) ≤ ↑(e.score j - e'.score k)

abbrev grid {I J X : Type} (x y : X) : Format X (I × J) :=
  (Format.single x).prod (.single y)

section
variable (d : Input A) (e : Output B)

abbrev player [Finite L] (g : L → Mor A B) (H : ℝ) (c : ℝ≥0) :=
  s.token (.leaf d.P (-H) c) (.leaf e.P 0 c) (grid (0, -H) (0, 0))
    (fun ij => d.score ij.1 + -e.score ij.2)
    (fun l ij => d.leg ij.1 ≫ₐ g l ≫ₐ e.leg ij.2)

theorem legal (d : Input A) (e : Output B) (g : L → Mor A B) {H : ℝ} (c : ℝ≥0)
    (hd : good d.P) (he : good e.P) (h : 0 ≤ H) :
    Legal good (.leaf d.P (-H) c) (.leaf e.P 0 c) (grid ((0:S), -H) (0, 0))
      (fun ij => d.score ij.1 + -e.score ij.2)
      (fun l ij => d.leg ij.1 ≫ₐ g l ≫ₐ e.leg ij.2) :=
  ⟨.leaf hd, .leaf he, .prod (.single _ d.score) (.single _ fun j => -e.score j),
    fun _ _ => .forward fun _ _ => neg_nonpos.mpr h⟩
end

private lemma flash {I : Type} (t : ℝ) (c c' : ℝ≥0)
    (a : good A) (b : good B) (σ : I → ℝ) (f : I → Mor A B) :
    Legal good (.leaf A t c) (.leaf B t c') (.single ((0:S), t)) σ (fun _ : L => f) :=
  ⟨.leaf a, .leaf b, .single .., fun _ _ => .forward fun _ _ => le_rfl⟩

private lemma flashCheap [Finite L] {I : Type} [Finite I] {t : ℝ}
    (a : good A) (b : good B) {σ : I → ℝ} {f : I → Mor A B}
    (hf : ∀ i, s.size c c' (f i) ≤ ↑(-σ i)) :
    s.token (.leaf A t c) (.leaf B t c') (.single (0, t)) σ (fun _ : L => f) ≤ 1 := by
  have legal' := flash (L := Unit) (S := S) t c c' a b σ f
  rw [← s.pull_token legal' (fun _ => ()), ← Probe.pull_one (fun _ : L => ())]
  apply Probe.pull_mono
  rw [Probe.le_iff_unit, Probe.price_unit_one, s.price_token legal',
    s.law.instant _ _ legal'.source legal'.target .leaf .leaf, ← wExtend_zero]
  refine wExtend_mono (ciSup_le' fun i => ?_)
  simp only [finsum_eq_sum_of_fintype, Fintype.sum_unique]
  refine (add_le_add_left (hf i) _).trans ?_
  rw [← WithBot.coe_add, neg_add_cancel, WithBot.coe_zero]

section
variable {I J M N X : Type}

private abbrev Triple (I J M N : Type) := (((I × M) × (M × N)) × (N × J))

open Classical in
private def snag : Triple I J M N → Option (I × J)
  | (((i, m), (a, b)), (n, j)) => if m = a ∧ n = b then some (i, j) else none

private lemma snag_some {i j} {m a : M} {n b : N} {ij : I × J} :
    snag (((i, m), (a, b)), (n, j)) = some ij ↔
      i = ij.1 ∧ m = a ∧ n = b ∧ j = ij.2 := by
  rcases ij with ⟨i, j⟩
  simp [snag]; tauto

private lemma snag_erasure {x y : X} {live : Triple I J M N → Prop} :
    Erasure (((Format.single x).prod (grid x y)).prod (.single y)) (grid x y)
      live snag := by
  constructor
  · rintro ⟨⟨⟨i, m⟩, ⟨a, b⟩⟩, ⟨n, j⟩⟩ _ h
    simp only [snag, ite_eq_right_iff, reduceCtorEq, imp_false] at h

    rcases not_and_or.mp h with h|h
    · refine ⟨x, fun k _ e => ite_eq_right fun hk => h ?_⟩
      exact (congrArg Prod.snd ((Format.single_eqAt ..).mp e.1.1 rfl)).trans
        (hk.1.trans ((Format.single_eqAt ..).mp e.1.2.1 rfl).symm)
    · refine ⟨y, fun k _ e => ite_eq_right fun hk => h ?_⟩
      exact (congrArg Prod.fst ((Format.single_eqAt ..).mp e.2 rfl)).trans
        (hk.2.trans ((Format.single_eqAt ..).mp e.1.2.2 rfl).symm)
  · intro k l _ _ u v hu hv z e
    obtain ⟨i, _, _, j⟩ := snag_some.mp hu
    obtain ⟨i', _, _, j'⟩ := snag_some.mp hv
    refine ⟨(Format.single_eqAt ..).mpr fun h => i.symm.trans (Eq.trans ?_ i'),
      (Format.single_eqAt ..).mpr fun h => j.symm.trans (Eq.trans ?_ j')⟩
    · exact congrArg Prod.fst ((Format.single_eqAt ..).mp e.1.1 h)
    · exact congrArg Prod.snd ((Format.single_eqAt ..).mp e.2 h)

private lemma snag_sum [Finite M] [Finite N] [AddCommMonoid X] (f : Triple I J M N → X)
    (i : I) (j : J) :
    eraseSum snag f (i, j) = ∑ᶠ m, ∑ᶠ n, f (((i, m), (m, n)), (n, j)) := by
  let Y := {k : Triple I J M N | snag k = some (i, j)}
  let φ (x : M × N) : Y :=
    ⟨(((i, x.1), x), (x.2, j)), snag_some.mpr ⟨rfl, rfl, rfl, rfl⟩⟩
  have b : Function.Bijective φ := by
    refine ⟨fun x y h => congrArg (fun k : Y => k.val.1.2) h, ?_⟩
    rintro ⟨⟨⟨⟨a, m⟩, ⟨p, q⟩⟩, ⟨n, b⟩⟩, h⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := snag_some.mp h
    exact ⟨(_, _), rfl⟩
  calc
    _ = ∑ᶠ k : Y, f k := by
      rw [finsum_set_coe_eq_finsum_mem, finsum_mem_def]
      unfold eraseSum
      refine finsum_congr fun k => ?_
      simp [Set.indicator, Y]
    _ = ∑ᶠ x, f (φ x) := (finsum_eq_of_bijective φ b fun _ => rfl).symm
    _ = _ := finsum_prod _
end

variable [Finite L]

theorem player_mono {d d' : Input A} {e e' : Output B} (g : L → Mor A B) {H : ℝ}
    (h : 0 ≤ H) (hd : good d.P) (he : good e.P) (hd' : good d'.P) (he' : good e'.P)
    (i : d.Splice s d' c c') (j : e.Splice s e' c c') :
    player s d e g H c ≤ player s d' e' g H c' := by
  rcases i with ⟨u, du, hu⟩
  rcases j with ⟨v, ev, hv⟩
  have a := flash (S := S) (L := L) (-H) c c' hd hd'
    (fun x : d.I × d'.I => d.score x.1 - d'.score x.2) (fun x => u x.1 x.2)
  have b := legal (S := S) d' e' g c' hd' he' h
  have k := flash (S := S) (L := L) 0 c' c he' he
    (fun x : e'.I × e.I => e'.score x.1 - e.score x.2) (fun x => v x.2 x.1)
  have cheap := (s.token_seq (a.seq b) k).trans (mul_le_mul'
    ((s.token_seq a b).trans (mul_le_mul'
      (flashCheap s hd hd' (by intro x; rw [neg_sub]; exact hu ..)) le_rfl))
    (flashCheap s he' he (by intro x; rw [neg_sub]; exact hv ..)))
  rw [mul_one, one_mul] at cheap
  refine le_trans ?_ cheap

  refine le_of_eq_of_le ?_ (s.token_erase ((a.seq b).seq k) snag snag_erasure
    (legal d e g c hd he h).scores ?_)
  · apply congrArg (s.token _ _ _ _)
    funext l x
    rw [snag_sum _ x.1 x.2, du, ev, Mor.finsum_seq]
    simp only [Mor.seq_finsum, Mor.seq_assoc]
  · rintro _ ⟨⟨⟨i, m⟩, ⟨p, q⟩⟩, ⟨n, j⟩⟩ _ x hf
    obtain ⟨rfl, rfl, rfl, rfl⟩ := snag_some.mp hf
    exact le_of_eq (by ring)

theorem player_one {P Q : C} (u : Mor P A) (v : Mor B Q) (g : L → Mor A B)
    {H : ℝ} (h : 0 ≤ H) (hp : good P) (hq : good Q) :
    player s (inOne u) (outOne v) g H c =
      s.arrow (.leaf P (-H) c) (.leaf Q 0 c) (fun l => u ≫ₐ g l ≫ₐ v) := by
  symm
  refine s.token_reindex (legal (inOne u) (outOne v) g c hp hq h)
    (Equiv.prodUnique Unit Unit) ?_ (by intro; simp) (fun _ _ => rfl)
  simp [grid]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Decks

/-! ## Rendering pricing comparisons -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Decks

open Arith Meters Measurements
open scoped Ac Measurements.PF.PrimeCentral

open Directed PF

section
variable {C D : Ac.{0}} {A : C}

abbrev Input.showAt (d : Input A) (F : AF C D) (r : ℝ) : Input (F A) :=
  ⟨d.I, F d.P, fun i => r * d.score i, fun i => F.map (d.leg i)⟩

abbrev Output.showAt (d : Output A) (F : AF C D) (r : ℝ) : Output (F A) :=
  ⟨d.I, F d.P, fun i => r * d.score i, fun i => F.map (d.leg i)⟩

end

private theorem grid_dil {I J N : Type} (H z : ℝ) :
    (grid (I := I) (J := J) ((0 : RayStar N), -H) (0, 0)).map (Book.dilate z) =
      grid (0, -(z*H)) (0, 0) := by
  have gen {X : Type} (x y : X) (f : X → X) :
      (grid (I := I) (J := J) x y).map f = grid (f x) (f y) := by
    refine Tensor.Format.ext fun w a b => ?_
    simp only [grid, Tensor.Format.map_eqAt, Tensor.Format.prod_eqAt, Tensor.Format.single_eqAt]
    grind
  rw [gen]
  simp [Book.dilate]

variable {B : Base} {L N : Type} [Finite L]

abbrev enter (B : Base) : AF B.R.B (arena B) :=
  (B.R.bound (B.ground)).incl

section
variable {A : B.R.Bundle}

abbrev showTrial
    (d : Input A.inB) (e : Output A.inB) (g : L → Mor A.inB A.inB)
    (r : ℝ) {H : ℝ} (hh : 0 ≤ H)
    (hd : Bundle.BoundedSlopes d.P) (he : Bundle.BoundedSlopes e.P) :
    Play B N L :=
  ⟨_, _, _, _, _, legal (d.showAt (enter B) r) (e.showAt (enter B) r)
    (fun l => (enter B).map (g l)) 0 hd he hh⟩

variable (d : Input A.inB) (e : Output A.inB) (g : L → Mor A.inB A.inB)
    (r : ℝ) {H : ℝ} (hh : 0 ≤ H)
    (hd : Bundle.BoundedSlopes d.P) (he : Bundle.BoundedSlopes e.P)

omit [Finite L] in
lemma trial_integral :
    (showTrial (N := N) d e g r hh hd he).Integral := by
  intro l ij
  change Bundle.Budget d.P e.P (((enter B).map (d.leg ij.1) ≫ₐ
    (enter B).map (g l) ≫ₐ (enter B).map (e.leg ij.2)).val) 0
  rw [← (enter B).map_seq, ← (enter B).map_seq]
  exact (Bundle.integral_map ..).budget

variable [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
    {X : Roster B N} (S : Station X)

lemma play_eq (p) (i : X.world p) (z) :
    S.play (showTrial d e g r hh hd he) z p i =
      player (X.localD p i)
        (d.showAt (B.prime p).atL (z*r)) (e.showAt (B.prime p).atL (z*r))
        (fun l => (B.prime p).atL.map (g l)) (z*H) 0 := by
  change (X.localD p i).token
    (.leaf ((B.prime p).atL d.P) (z * -H) 0) (.leaf ((B.prime p).atL e.P) (z * 0) 0)
    ((grid (0, -H) (0, 0)).map (Book.dilate z))
    (fun ij : d.I × e.I => z * (r * d.score ij.1 + -(r * e.score ij.2)))
    (fun l ij => atPlace (post B p) ((enter B).map (d.leg ij.1) ≫ₐ (enter B).map (g l) ≫ₐ
      (enter B).map (e.leg ij.2))) = _
  rw [grid_dil, mul_neg z H, mul_zero]
  simp only [mul_add, mul_neg, ← mul_assoc]
  apply congrArg ((X.localD p i).token _ _ _ _)
  funext l ij
  erw [← (enter B).map_seq, ← (enter B).map_seq]
  simp only [Input.showAt, Output.showAt, ← AF.map_seq]
  exact Arith.Rendering.showArrow_integral (B.prime p).atL (A := d.P) (B := e.P)
    (d.leg ij.1 ≫ₐ g l ≫ₐ e.leg ij.2)

structure Input.Link (d : Input A.inB) (X : Roster B N)
    (p : Nat.Primes) (t : ℝ) (u : Inlet ((B.prime p).atL A.inB)) : Prop where
  good : Bundle.BoundedSlopes u.port
  forward (i) : (d.showAt (B.prime p).atL t).Splice (X.localD p i) (inOne u.f) 0 0
  backward (i) : (inOne u.f).Splice (X.localD p i) (d.showAt (B.prime p).atL t) 0 0

structure Input.Paired (d d' : Input A.inB) (X : Roster B N) (R r : ℝ)
    (u u' : ∀ p, ℝ → Inlet ((B.prime p).atL A.inB)) : Prop where
  good : Bundle.BoundedSlopes d.P
  good' : Bundle.BoundedSlopes d'.P
  splice : (d.showAt (enter B) r).Splice X.generic (d'.showAt (enter B) r) 0 (R⁻¹).toNNReal
  link (p) {z} : 0 ≤ z → d.Link X p (z*r) (u p z)
  link' (p) {z} : 0 ≤ z → d'.Link X p (z*r) (u' p z)

structure Output.Link (d : Output A.inB) (X : Roster B N)
    (p : Nat.Primes) (t : ℝ) (u : Outlet ((B.prime p).atL A.inB)) : Prop where
  good : Bundle.BoundedSlopes u.port
  forward (i) : (d.showAt (B.prime p).atL t).Splice (X.localD p i) (outOne u.f) 0 0
  backward (i) : (outOne u.f).Splice (X.localD p i) (d.showAt (B.prime p).atL t) 0 0

structure Output.Paired (d d' : Output A.inB) (X : Roster B N) (R r : ℝ)
    (u u' : ∀ p, ℝ → Outlet ((B.prime p).atL A.inB)) : Prop where
  good : Bundle.BoundedSlopes d.P
  good' : Bundle.BoundedSlopes d'.P
  splice : (d.showAt (enter B) r).Splice X.generic (d'.showAt (enter B) r) 0 (R⁻¹).toNNReal
  link (p) {z} : 0 ≤ z → d.Link X p (z*r) (u p z)
  link' (p) {z} : 0 ≤ z → d'.Link X p (z*r) (u' p z)

theorem signal_eq {z} (hz : 0 ≤ z)
    {u : ∀ p, Inlet ((B.prime p).atL A.inB)}
    {v : ∀ p, Outlet ((B.prime p).atL A.inB)}
    (hu : ∀ p, d.Link X p (z*r) (u p))
    (hv : ∀ p, e.Link X p (z*r) (v p)) :
    S.play (showTrial d e g r hh hd he) z = signal S g u v (z*H) := by
  have hz' := mul_nonneg hz hh
  funext p i
  rw [play_eq]
  refine Eq.trans ?_ (player_one (X.localD p i) _ _ _ hz' (hu p).good (hv p).good)
  exact le_antisymm
    (player_mono _ _ hz' hd he (hu p).good (hv p).good ((hu p).forward _) ((hv p).forward _))
    (player_mono _ _ hz' (hu p).good (hv p).good hd he ((hu p).backward _) ((hv p).backward _))

variable [VerticalSystem] [Nontrivial N]

private theorem congr {B : Samples N} {M : Market B} [M.Law] {R : ℝ}
    {x y x' y' : ℝ → B.Pack L} (hr : 0 ≤ R)
    (hx : ∀ z, 0 ≤ z → x z = x' z)
    (hy : ∀ z, 0 ≤ z → y z = y' z)
    (h : M.Compatible R x y) : M.Compatible R x' y' := by
  refine ⟨h.left.congr hx, h.right.congr hy, fun E γ he hg sum => ?_⟩
  refine (h.compare E γ he hg sum).mono ?_ (fun p hp => ?_) le_rfl
  · exact Filter.Eventually.of_forall fun _ => hx _ (div_nonneg hr (Nat.cast_nonneg _))
  · exact (congrFun (hy _ (hg p hp)) p).le

variable {d e S r}

include hh in
theorem compatible (k : Speakers A) {d' : Input A.inB} {e' : Output A.inB}
    {M : Market S.samples} [M.Law] (h : HasPlayLaw S M) {R : ℝ} (hr : 0 < R)
    (u : d.Paired d' X R r k.inlet (fun p z => low (k.s.plain p z)))
    (v : e.Paired e' X R r k.outlet (fun p z => high (k.t.plain p z))) :
    M.Compatible R (k.bass S g H) (k.plain S g H) := by
  apply congr hr.le
    (fun z hz => signal_eq d e g r hh u.good v.good S hz (u.link · hz) (v.link · hz))
    (fun z hz => signal_eq d' e' g r hh u.good' v.good' S hz (u.link' · hz) (v.link' · hz))
  apply h.compatible _ _ hr (trial_integral _ _ g r hh _ _) (trial_integral _ _ g r hh _ _)

  erw [Scene.ofTrial_eq, Scene.ofTrial_eq]
  exact player_mono _ (fun l => (enter B).map (g l)) hh u.good v.good u.good' v.good'
    u.splice v.splice

end
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Decks
