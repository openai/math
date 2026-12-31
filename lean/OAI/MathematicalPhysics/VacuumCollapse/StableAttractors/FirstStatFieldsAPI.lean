module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Stat.FieldsData
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstStatPertAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Stat.Realize -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstStatNoiseAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Stat.SafeAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.HalfBilinear -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.HalfFilter -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.HalfRight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstHalfPacketAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.ClosePass -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CohBoxAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Poly.Algebra -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Statistical waves: proofs

Here we prove the specs in `FieldsData` for the statistical metric
([V] D4–5). See [V].

Results:

* `Scene.Data.hs`: coefficient estimates.
* `Scene.Data.win`: realization estimates.
* `Scene.raw`: includes polynomiality & continuity for noise selection.
* Also `highSet_card`, `Scene.high_exists` for summing high dyads.

Structure (estimates at a fixed sequence of macro points, through
`Data.win`):

* Dyadic solve machinery. A `Source` is a price along with a
  normal-form gain; to pass its Wick residual we require `PassTest`.
  `Hard` bundles a normalized price with L price; `vertex` creates
  sources by hard-hard pairing.
* A and Z prices; Wick identities; realization through Z.
* Outer pair argument for the cubic fields V and H. A second-chaos
  term that would require an unavailable mixed price is allowed a
  separate estimate.
* V: includes all single-outgoing prices, so no exception needed in
  outer pair.
* H: response field. Treat the exception by differentiated mean.
* W: fifth degree; we won't need fifth Wick coefficients.
* Stability. Polynomiality, packet, symmetry, continuity for the
  resulting fields associated with a family of scenes over macro
  points. Combined with the win result in `raw`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

open scoped Accelerate FastAdditive
attribute [local instance] StableAttractors.First.finite_mat4 -- internal

noncomputable section
set_option autoImplicit false

namespace First.Stat

open Filter Classical

variable [Run]
attribute [local instance] Run.curr

/-! ## High frequencies -/

public theorem highSet_card : N.Bd 0 (Nat.cast (R := ℝ) highSet.card) := /-impl-/ by
  intro c hc
  evt [cut_small 2 c hc] with h
  rw [Real.norm_of_nonneg (by positivity)]
  exact le_trans (by simp [highSet]) h

namespace Scene
open scoped Dominance StableAttractors.Price

/-- Reach an effective level for each dyad in the high set. -/
public theorem high_exists {k : ℋ ℕ} (hk : Ev (k ∈ highSet)) :
    ∃ i, Level k i := /-impl-/ by
  have hk : Ev (cut 0.46 ≤ k ∧ k ≤ cut 2) :=
    hk.mono fun h => ⟨(Finset.mem_Ioc.mp h).1.le, (Finset.mem_Ioc.mp h).2⟩
  obtain ⟨i, hi, _, hm⟩ := cut_interval (by price) (by price) hk
  rcases le_or_gt i 1 with h|h
  · exact ⟨i, hi, h, .inl hm⟩
  · exact ⟨1, by price, le_rfl, .inr ⟨i, h, hm⟩⟩

-- begin internal

-- For uniformity here and below, keep standing nonemptiness
-- hypotheses on parameter/index spaces (needed e.g. for Ev.forall_dep).

section Fixed

set_option linter.unusedSectionVars false

variable {J R S : ℋ Type}
  [∀ [Cur], Fintype J] [∀ [Cur], Fintype R] [∀ [Cur], Fintype S]
  [∀ [Cur], Nonempty J] [∀ [Cur], Nonempty R] [∀ [Cur], Nonempty S]
variable {P : ℋ Type} [∀ [Cur], Nonempty P]
variable {a b e e' i : ℝ} {m : Mode} {k : ℋ ℕ}

theorem Level.modt (h : Level k i) : N.Modt (DSS.level k) := by
  rcases h.cases' with hi|⟨_, _, hi⟩ <;> exact hi.bd.modt

variable {f : ℋ (P → R → S → Met)}

theorem dy (hf : Price a b m e f) (hR : Few N R) (hS : Few N S)
    (hi : N.Mag i (DSS.level k)) :
    Price i i m e (fun p r s => DSS.dyPass k (f p r s)) :=
  (hf.dyPass hR hS hi).band_mono (le_max_right ..) (min_le_right ..)

theorem dy_void (hf : Price 0 1 m e f) (hR : Few N R) (hS : Few N S)
    (hi : N.Mag i (DSS.level k)) (hi' : 1 < i) :
    Price a b m e' (fun p r s => DSS.dyPass k (f p r s)) :=
  (hf.dyPass hR hS hi).void hR hS (by price)

theorem Level.dy (l : Level k i) (hf : Price 0 1 m e f)
    (hR : Few N R) (hS : Few N S) :
    Price i i m e (fun p r s => DSS.dyPass k (f p r s)) := by
  rcases l.cases' with hi | ⟨i', hi', hi⟩
  · exact Scene.dy hf hR hS hi
  · exact dy_void hf hR hS hi hi'

-- Versions with field operations bundled.

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Price.bneg (hf : Price a b m e f) :
    Price a b m e (fun p r s => -f p r s) := hf.neg

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Price.badd {g : ℋ (P → R → S → Met)}
    (hf : Price a b m e f) (hg : Price a b m e g) :
    Price a b m e (fun p r s => f p r s + g p r s) := hf.add hg

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Price.bsub {g : ℋ (P → R → S → Met)}
    (hf : Price a b m e f) (hg : Price a b m e g) :
    Price a b m e (fun p r s => f p r s - g p r s) := hf.sub hg

/-! ## High solve and error

Solving a forcing piece (`kick`), combining over high dyads (`sweep`).
Even though stopped at the upper cut, to high accuracy only the low dyads
(`fog`) are left over.
-/

def kick [Trial] (g w : Met) (k : ℕ) : MOp :=
  solveW g w ∘ₗ DSS.dyPass k

def sweep [Trial] (g w : Met) : MOp :=
  ∑ k ∈ highSet, kick g w k

def fog [Trial] : MOp :=
  ∑ k ∈ Finset.range (cut 0.46 + 1), DSS.dyPass k

section

variable {c : ℋ Cell} {w : ℋ (P → Met)} (hc : Roll.Background c)
  (hw : Boost 0.39 radExp w) (hR : Few N R) (hS : Few N S)
include hc hw hR hS

theorem dust (hf : Price 0 1 .slice e f) :
    Price 0 1 .slice (e-1000) (fun p r s =>
      Lw c.g (w p) (sweep c.g (w p) (f p r s)) + f p r s - fog (f p r s)) := by
  have hk : Price 0 1 .slice (e-1000) (fun p r s =>
      ∑ k ∈ highSet, (Lw c.g (w p) (kick c.g (w p) k (f p r s)) + DSS.dyPass k (f p r s))) := by
    refine Price.sum highSet_card fun k hk => ?_
    obtain ⟨i, l⟩ := high_exists hk
    have hlight := Light.Q hc hw (by price [l.lo]) l.lo l.hi
    refine (((l.dy hf hR hS).pert_error hc hlight hR hS (by decide)).bneg.band_mono
      (by price [l.lo]) l.hi).congr (Ev.all ?_)
    intro; funext p r s
    simp only [kick, Lw, solveW, LinearMap.comp_apply, LinearMap.neg_apply, map_neg]
    abel
  have hm := cut_mag (by price : (0:ℝ) ≤ 2)
  have htail := hf.hiPass (t := DSS.level (cut 2)) hR hS (Ev.all (one_le_pow₀ (by norm_num))) hm
  refine (hk.badd (htail.void hR hS (by price))).congr <| array_ext fun p r s => ?_
  evt [(hf.packet p r s).sum_dyPass (cut 2), cut_mono (by price : (0.46:ℝ) ≤ 2)] with he hm
  simp only [sweep, fog, LinearMap.sum_apply, map_sum, Finset.sum_add_distrib, ← he]
  rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ hm)]
  have hs : Finset.Ico (cut 0.46+1) (cut 2+1) = highSet := by ext; simp [highSet]
  rw [hs]
  abel

end

lemma fog_price (hf : Price 0 1 m e f) (hR : Few N R) (hS : Few N S) :
    Price 0 0.46 m e (fun p r s => fog (f p r s)) := by
  simp only [fog, LinearMap.sum_apply]
  refine Price.sum (cut_range _) fun k hk => ?_
  obtain ⟨_, hi, hi', hm⟩ := cut_dy (by price : (0:ℝ) ≤ 0.46)
    (hk.mono fun h => Nat.lt_succ_iff.mp (Finset.mem_range.mp h))
  exact (dy hf hR hS hm).band_mono hi hi'

/-- Source price with possible gain for the dyadic solution. -/
structure Source (g : ℋ Met) (e : ℝ) (gain : ℝ → ℝ)
    (u : ℋ (P → R → S → Met)) : Prop where
  raw : Price 0 1 .pos e u
  ray {k : ℋ ℕ} {i : ℝ} : N.Mag i (DSS.level k) → 0 < i → i ≤ 1 →
    Price i i .pos (e - i - gain i) (fun p r s => raySolve g (DSS.dyPass k (u p r s)))

variable {g : ℋ Met} {gain : ℝ → ℝ} {c : ℋ Cell}

namespace Source

lemma plain (hf : Price 0 1 .pos e f) (hc : Roll.Background c)
    (hR : Few N R) (hS : Few N S) : Source c.g e (fun _ => 0) f :=
  ⟨hf, fun hm hi hi' =>
    ((dy hf hR hS hm).raySolve hc hR hS (by decide) hi (by price)).up (by price)⟩

variable (hf : Source c.g e gain f) (hc : Roll.Background c)
  {w : ℋ (P → Met)} (hw : Boost 0.39 radExp w)
  (hR : Few N R) (hS : Few N S) (l : Level k i)
include hf hc hw hR hS l

lemma response : Price i i .pos (e-i-gain i)
    (fun p r s => kick c.g (w p) k (f p r s)) := by
  have hl := Light.Q hc hw (by price [l.lo]) l.lo l.hi
  rcases l.cases' with hm|⟨_, hi, hm⟩
  · exact ((hf.ray hm (by price [l.lo]) l.hi).pert_of_ray hc hl hR hS (by decide) steps).neg
  exact (((dy_void (e' := e-gain i) hf.raw hR hS hm hi).pert hc hl hR hS (by decide) steps).neg).up
    (by price)

lemma L_response : Price i i .pos e
    (fun p r s => Tay.Lop c.g c.g (kick c.g (w p) k (f p r s))) := by
  have hl := Light.Q hc hw (by price [l.lo]) l.lo l.hi
  simp only [kick, solveW, LinearMap.comp_apply, LinearMap.neg_apply, map_neg]
  exact ((l.dy hf.raw hR hS).L_pert hc hl hR hS (by decide) steps).neg

end Source

/-! ## Hard-hard vertex -/

omit [Run] in
lemma I_bounds : 0.56 ≤ Iexp ∧ Iexp < 1 := by unfold Iexp; price

/-- Price at hard frequency in normalized units, with L control. -/
structure Hard (g : ℋ Met) (m : Mode) (e : ℝ) (f : ℋ (P → R → S → Met)) : Prop where
  field : Price 1 1 m (e - 1) f
  L : Price 1 1 m e (fun p r s => Tay.Lop g g (f p r s))

/-- Cost-neutral attachment of an A-price on the left. When its noise
is outgoing, gain *one* on the solved dyad (normalized); otherwise
gain its frequency exponent. -/
theorem vertex (hc : Roll.Background c) {w : ℋ (P → Met)} (hw : Boost Iexp radExp w)
    (hR : Few N R) (hS : Few N S) (hJ : Few N J)
    {u : ℋ (P → J → S → Met)} {v : ℋ (P → R → J → Met)}
    (hu : Hard c.g m (-1.5) u) (hv : Hard c.g .pos e v)
    (mode : (m = .pos ∧ gain = id) ∨ (m = .neg ∧ gain = fun _ => 1)) :
    Source c.g e gain (fun p r s => ∑ j, Qw c.g (w p) (u p j s) (v p r j)) := by
  obtain ⟨d, hr, hd⟩ : ∃ d, RawV 1 1 m .pos .pos d ∧ d ≤ 1.5 := by
    rcases mode with ⟨rfl, -⟩|⟨rfl, -⟩
    · exact ⟨_, .ppp, by price⟩
    · exact ⟨_, .npp, by price⟩
  obtain ⟨_, _⟩ := I_bounds
  have hl : TriLower 0 0 Iexp 1 1 1 1 := .inl le_rfl
  constructor
  · exact (Price.Qw hc hw hr hR hS hJ (by price) (by price) (by price) hl
      hu.field hv.field).mono le_rfl (by price) (by price)
  intro k i hm hi hi'
  obtain ⟨fee, hvtx, hgain, hfee⟩ : ∃ fee, Vertex 1 1 i m .pos .pos fee ∧ gain i ≤ 1 ∧
      fee - i ≤ 1.5 - gain i := by
    rcases mode with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, .ppp, hi', by dsimp; price⟩
    · exact ⟨_, .npp, le_rfl, by price⟩
  have hq := bilinear_gain hc hvtx hR hS hJ (by price) (by price) hi (by price)
    hm hu.field hu.L hv.field hv.L
  simp only [reduceCtorEq, ↓reduceIte] at hq
  have ht := Price.Top_boost hc hr hR hS hJ (by price) (by price) hl hw hu.field hv.field
  have ht' := ((dy ht hR hS hm).raySolve hc hR hS (by decide) hi (by price)).mul_real 3
  simp only [Qw_apply, Finset.sum_add_distrib, ← Finset.smul_sum, map_add, map_smul]
  exact (hq.up (by price)).badd (ht'.up (by unfold radExp; price))

/-- Amplification padding: insert a Kronecker wire on any set
of free indices, with index routing specified by injections. -/
theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Price.pad (hf : Price a b .pos e f)
    (I : ℋ Type) [∀ [Cur], Fintype I]
    {R' S' : ℋ Type} [∀ [Cur], Fintype R'] [∀ [Cur], Fintype S']
    [∀ [Cur], Nonempty R'] [∀ [Cur], Nonempty S']
    (r : ℋ (R' → R × I)) (s : ℋ (S' → S × I))
    (hr : ∀ [Cur], Function.Injective r) (hs : ∀ [Cur], Function.Injective s) :
    Price a b .pos e (fun p i j =>
      if (r i).2 = (s j).2 then f p (r i).1 (s j).1 else 0) :=
  (hf.amp (.inl rfl) I).reindex (Ev.all @hr) (Ev.all @hs)

/-- Promote all-in, adding a free wire in front. -/
theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Price.promote {u : ℋ (P → R → Unit → Met)}
    (hf : Price a b .pos e u) (I : ℋ Type) [∀ [Cur], Fintype I] [∀ [Cur], Nonempty I] :
    Price a b .pos e (fun p (i : I × R) j => if i.1 = j then u p i.2 () else 0) :=
  hf.pad I Prod.swap (fun j => ((), j)) (fun h => Prod.swap_injective h)
    (fun h => congrArg Prod.snd h)

lemma Hard.promote {u : ℋ (P → R → Unit → Met)} (hf : Hard g .pos e u)
    (I : ℋ Type) [∀ [Cur], Fintype I] [∀ [Cur], Nonempty I] :
    Hard g .pos e (fun p (i : I × R) j => if i.1 = j then u p i.2 () else 0) :=
  ⟨hf.field.promote I, by simpa [apply_ite] using hf.L.promote I⟩

lemma Hard.congr {f' : ℋ (P → R → S → Met)} (hf : Hard g m e f) (he : Ev (f = f')) :
    Hard g m e f' :=
  ⟨hf.field.congr he, hf.L.congr (he.mono fun he => by rw [he])⟩

lemma Hard.up (hf : Hard g m e f) (he : e ≤ e') : Hard g m e' f :=
  ⟨hf.field.up (by price), hf.L.up he⟩

lemma Hard.sum {f : ℋ (ℕ → P → R → S → Met)}
    (hf : ∀ {k : ℋ ℕ} {i}, Level k i → Hard g m e (f k)) :
    Hard g m e (fun p r s => ∑ k ∈ highSet, f k p r s) := by
  constructor
  · exact Price.sum highSet_card (fun k hk => (high_exists hk).elim fun _ l => (hf l).field)
  · simp only [map_sum]
    exact Price.sum highSet_card (fun k hk => (high_exists hk).elim fun _ l => (hf l).L)

/-! ## Passing residuals of a Wick source -/

def PassTest (e : ℝ) (gain : ℝ → ℝ) (through : ℝ) : Prop :=
  e < radExp ∧ ∀ i : ℝ, 0 < i → i ≤ through →
    e + 1.035*i < radExp ∧ e + 2.005*i - gain i < radExp

variable [Cut]

/-- Deterministic bounds after realization. -/
structure Lit (g : ℋ Met) (through : ℝ) (u : ℋ Met) : Prop where
  cheap : Cost 0 1 .slice 1 u
  residual (k : ℋ ℕ) (i : ℝ) : 0 ≤ i → i ≤ 1 → i ≤ through →
    N.Mag i (DSS.level k) → Pass g (DSS.dyPass k u)

namespace Lit
variable {u : ℋ Met}

lemma pass (hu : Lit g 1 u) : Pass g u :=
  Pass.of_dyPass hu.cheap.packet fun k i hi _ hi' => hu.residual k i hi hi' hi'

lemma swept (hu : Lit c.g 0.46 u) (hc : Roll.Background c)
    {w : ℋ Met} (hw : Cost 0 0.39 .sup radExp w) :
    Pass c.g (Lw c.g w (sweep c.g w u) + u) := by
  have h : Pass c.g (fog u) := by
    simp only [fog, LinearMap.sum_apply]
    refine Pass.sum (cut_range _) fun k hk => ?_
    obtain ⟨i, hi, hi', hm⟩ := cut_dy (by price : (0:ℝ) ≤ 0.46)
      (hk.mono fun h => Nat.lt_succ_iff.mp (Finset.mem_range.mp h))
    exact hu.residual k i hi (by price) hi' hm
  have hcost : Cost 0 1 .slice (1-1000) (Lw c.g w (sweep c.g w u) + u - fog u) :=
    dust hc (Boost.fixed (by price) Unit hw) (.const _) (.const _) hu.cheap
  have hd := Pass.direct c.g (by price) hcost.toSlab (by unfold radExp; price)
  exact (hd.add h).congr (Ev.all (sub_add_cancel ..))

end Lit

section

variable {through : ℝ} {W : ℋ ((J → ℝ) → R → ℝ)}
  (hc : Roll.Background c) (hW : WickOK N W) (hR : Few N R)
omit [∀ [Cur], Nonempty J]
include hc hW hR

/-- Passage ingredient for a (tagged family of) Wick tensor(s). We
realize in three different ways: unfiltered, dyad, dyad then ray
solution. Realization is safe uniformly in the dyad so can use this
to treat a whole range. -/
lemma safe_source (u : ℋ (ℕ → P → R → Met)) :
    ∀ᶠ (x : ℋ (J → ℝ)) in safe N J, ∀ t : ℋ ℕ, N.Modt (DSS.level t) →
      ∀ {e : ℝ} {gain : ℝ → ℝ} {through : ℝ}, PassTest e gain through →
        Source c.g e gain (fun p r (_ : Unit) => u t p r) → ∀ p : ℋ P,
          Lit c.g through (∑ r, W x r • u t p r) := by
  filter_upwards [hW.realize_dy hR u,
    hW.realize_dy₂ hR (fun t k p r => DSS.dyPass k (u t p r)),
    hW.realize_dy₂ hR (fun t k p r => raySolve c.g (DSS.dyPass k (u t p r)))]
    with x hu hd hr
  rintro t ht e gain through ⟨he, test⟩ hs p
  refine ⟨((hu t ht hs.raw p).toSlice).up (by unfold radExp at he; price), ?_⟩
  intro k i hi hi' hi'' hm
  simp only [map_sum, map_smul]
  have hd := (hd t k ht hm.bd.modt (dy hs.raw hR (.const _) hm) p).toSlice.toSlab
  rcases hi.eq_or_lt with hi0 | hi0
  · exact Pass.direct _ hi hd (by price)
  have hcost := (hr t k ht hm.bd.modt (hs.ray hm hi0 hi') p).toSlice
  obtain ⟨_, _⟩ := test i hi0 hi''
  refine Pass.of_ray hc hi0 (by unfold Uexp; price) hd
    (e' := e-i-gain i+1.5*i) ?_ (by price) (by price)
  simpa only [map_sum, map_smul]

omit hc hW hR [Cut] in
lemma zero_modt : N.Modt (DSS.level 0) := by dominance only

lemma Source.safe {u : ℋ (P → R → Met)}
    (hu : Source c.g e gain (fun p r (_ : Unit) => u p r)) (ht : PassTest e gain through) :
    ∀ᶠ (x : ℋ (J → ℝ)) in safe N J, ∀ p : ℋ P,
      Lit c.g through (∑ r, W x r • u p r) :=
  (safe_source hc hW hR (fun _ => u)).mono fun _ h => h 0 zero_modt ht hu

end

/-! ## The linear wave -/

variable {q : ℋ (Set Inlet)} {s : ℋ (Scene J)} [∀ [Cur], Nonempty ↥q]
variable {p : ℋ (↥q)} {x : ℋ (J → ℝ)}

namespace Data
variable (h : Data q s)
include h

lemma few : Few N J := h.card.modt

lemma boost : Boost Iexp radExp (fun p : ↥q => base p) := Boost.base h.feed

lemma outerBoost : Boost 0.39 radExp (fun p : ↥q => outer p) :=
  Boost.baseAt h.feed (by price) (by unfold Uexp; price)

lemma Apos : Hard s.g .pos (-1.5) (fun (p : ↥q) j (_ : Unit) => s.F.A p j) :=
  ⟨h.law.Apos.up (by price), h.law.LApos⟩

lemma Aneg : Hard s.g .neg (-1.5) (fun (p : ↥q) (_ : Unit) j => s.F.A p j) :=
  ⟨h.law.Aneg.up (by price), h.law.LAneg⟩

lemma Asup : Price 1 1 .sup (-1) (fun (p : ↥q) j (_ : Unit) => s.F.A p j) :=
  (h.law.Apos.bernPos h.few (by price)).up (by price)

/-- Attach A with a contracted index (or after padding). -/
lemma couple (hR : Few N R) {u : ℋ (↥q → R → J → Met)} (hu : Hard s.g .pos e u) :
    Source s.g e id (fun (p : ↥q) r (_ : Unit) =>
      ∑ j, Qw s.g (base p) (s.F.A p j) (u p r j)) :=
  vertex h.bg h.boost hR (.const _) h.few h.Apos hu (.inl ⟨rfl, rfl⟩)

lemma pair (hR : Few N R) {u : ℋ (↥q → R → Unit → Met)} (hu : Hard s.g .pos e u) :
    Source s.g e id (fun (p : ↥q) (i : J × R) (_ : Unit) =>
      Qw s.g (base p) (s.F.A p i.1) (u p i.2 ())) := by
  simpa [apply_ite] using h.couple (h.few.prod hR) (hu.promote J)

end Data

lemma Data.linear_pass (h : Data q s) (hx : N.Bd 0 x) {u : ℋ (J → Met)}
    (hu : ∀ j : ℋ J, Cost 1 1 .slice (-100) (u j)) :
    Pass s.g (∑ j, x j • u j) := by
  have hj (j : ℋ J) : N.Bd 0 (x j) := by
    have hd : N.g.Dom (x j) ‖x‖ :=
      Gauge.Dom.of_le (Ev.all ((norm_le_pi_norm _ _).trans (le_abs_self _)))
    dominance only [hd, hx]
  exact Pass.direct _ (by price)
    (Cost.finsetSum h.card (fun j _ => ((hu j).smul (hj j)).toSlab)) (by unfold radExp; price)

lemma Data.first (h : Data q s) :
    ∀ᶠ (x : ℋ (J → ℝ)) in safe N J, ∀ p : ℋ (↥q), WinA s x p := by
  obtain ⟨e, he, hd⟩ := h.law.small
  filter_upwards [safe_noise h.few, wick1_ok.realize h.few h.law.Apos,
    wick1_ok.realize h.few h.law.LApos, wick1_ok.realize h.few hd]
    with x hx hA hL hdiff
  intro p
  have hfreq : N.Bd 1 freq := N.val_mag.bd
  have hz : ∀ [Cur], 0 ∈ q := @h.zero
  refine ⟨((hA ⟨0, hz⟩).smul hfreq).mono (by price) le_rfl (by price),
    ?_, (hA p).up (by price), ?_, ?_⟩
  · unfold shadow A
    simp only [← smul_sub, ← Finset.sum_sub_distrib]
    exact ⟨_, by price, ((hdiff p).smul hfreq).band_mono (by price) le_rfl⟩
  · simp only [A, map_sum, map_smul]
    exact (hL p).up (by price)
  · simp only [A, map_sum, map_smul]
    exact h.linear_pass hx (h.law.eqn p)

/-! ## Quadratic packets

Both noises free (all in), and also mixed (one outgoing gives the full
gain on solved pieces, crucial for later contractions). We'll also want
an equation bound for the `zplus` part (`Lzplus`); that uses besides
the price machinery a commutator estimate with `highI`.
-/

section
omit [Cut]

def highI [Trial] : MOp := .id - lowI

lemma cutI : Ev (1 ≤ freq ^ Iexp) :=
  Ev.all (Real.one_le_rpow one_lt_freq.le (by price [I_bounds]))

lemma clip (hf : Price a b m e f) (hR : Few N R) (hS : Few N S) :
    Price (min a Iexp) (min b Iexp) m e (fun p r s => lowI (f p r s)) :=
  (hf.loPass hR hS cutI (N.pow_mag Iexp)).band_mono (min_le_left ..) le_rfl

lemma high (hf : Price a b m e f) (hR : Few N R) (hS : Few N S) :
    Price Iexp b m e (fun p r s => highI (f p r s)) :=
  (hf.hiPass hR hS cutI (N.pow_mag Iexp)).band_mono (le_max_right ..) le_rfl

lemma comm_high (hf : Price a b m e f) (hR : Few N R) (hS : Few N S)
    (hc : Roll.Background c) :
    Price Iexp b m (e+b) (fun p r s => Tay.Lop c.g c.g (highI (f p r s)) -
      highI (Tay.Lop c.g c.g (f p r s))) := by
  have h := ((high hf hR hS).Lop hc hR hS).bsub (high (hf.Lop hc hR hS) hR hS)
  refine (((hf.comm_loPass hc hR hS cutI).bneg.congr (array_ext ?_)).inter h).band_mono
    (le_max_right ..) (min_le_left ..)
  intros
  unfold highI lowI
  exact Ev.all (by intro; simp)

/-- Gain of a derivative on Z, enough for multiplying and for
uncontracted response. -/
def ZPrice (f : ℋ (ℕ → P → R → S → Met)) : Prop :=
  ∀ ⦃k : ℋ ℕ⦄ ⦃i⦄, Level k i → Price i i .pos (-1.5-i-i) (f k)

lemma high_z {f : ℋ (ℕ → P → R → S → Met)}
    (hf : ZPrice f) (hR : Few N R) (hS : Few N S) :
    Price Iexp 1 .pos (-1.5-2*Iexp)
      (fun p r s => highI (∑ k ∈ highSet, f k p r s)) := by
  simp only [map_sum]
  refine Price.sum highSet_card fun k hk => ?_
  obtain ⟨i, l⟩ := high_exists hk
  have h := high (hf l) hR hS
  rcases lt_or_ge i Iexp with hi | hi
  · exact h.void hR hS hi
  exact h.mono le_rfl l.hi (by price)

end

namespace Data
variable (h : Data q s)
include h

lemma y_free : Source s.g (-1.5) id
    (fun (p : ↥q) (j : J × J) (_ : Unit) => s.y p j.1 j.2) :=
  h.pair h.few h.Apos

/-- First noise outgoing. -/
lemma y_mixed : Source s.g (-1.5) (fun _ => 1)
    (fun (p : ↥q) j i => s.y p i j) := by
  simpa using! vertex h.bg h.boost h.few h.few (.const Unit) h.Aneg h.Apos (.inr ⟨rfl, rfl⟩)

lemma zk_free : ZPrice (fun k (p : ↥q) (j : J × J) (_ : Unit) => s.zk p k j.1 j.2) :=
  fun {_ _} l => h.y_free.response h.bg h.outerBoost (h.few.prod h.few) (.const _) l

lemma zk_mixed (l : Level k i) :
    Price i i .pos (-1.5-i-1) (fun (p : ↥q) j t => s.zk p k t j) :=
  h.y_mixed.response h.bg h.outerBoost h.few h.few l

lemma zk_mix_up : ZPrice (fun k (p : ↥q) j t => s.zk p k t j) :=
  fun {_ _} l => (h.zk_mixed l).up (by price [l.hi])

/-- HS estimate summed over dyads. -/
lemma z_slice : Price 0.46 1 .slice (-1.73)
    (fun (p : ↥q) (j : J × J) (_ : Unit) => s.z p j.1 j.2) := by
  refine Price.sum highSet_card fun k hk => ?_
  obtain ⟨i, l⟩ := high_exists hk
  exact ((h.zk_free l).bernPos (h.few.prod h.few) (by price [l.lo])).toSlice.mono
    l.lo l.hi (by price [l.lo])

lemma z_comm : Ev (∀ p i j, s.z p i j = s.z p j i) := by
  evt [h.bg.sym_verts] with sym
  intro p i j
  have he : s.y p i j = s.y p j i := by
    unfold y
    rw [Qw_apply, Qw_apply, sym.Q_comm, sym.T_right]
  simp only [z, zk, he]

lemma zplus_comm : Ev (∀ p i j, s.zplus p i j = s.zplus p j i) :=
  h.z_comm.mono fun he p i j => by unfold zplus; rw [he]

lemma zplus_free : Price Iexp 1 .pos (-1.5-2*Iexp)
    (fun (p : ↥q) (j : J × J) (_ : Unit) => s.zplus p j.1 j.2) :=
  high_z h.zk_free (h.few.prod h.few) (.const _)

lemma zplus_mixed : Price Iexp 1 .pos (-1.5-2*Iexp)
    (fun (p : ↥q) j i => s.zplus p i j) :=
  high_z h.zk_mix_up h.few h.few

lemma zplus_slice : Price Iexp 1 .slice (-1.99)
    (fun (p : ↥q) (j : J × J) (_ : Unit) => s.zplus p j.1 j.2) :=
  (h.zplus_free.bernPos (h.few.prod h.few) (by price)).toSlice.up (by unfold Iexp; price)

lemma y_tail : Price 0 1 .slice (-0.5)
    (fun (p : ↥q) (j : J × J) (_ : Unit) =>
      s.y p j.1 j.2 - s.Q (s.F.A p j.1) (s.F.A p j.2)) := by
  have hj := h.few.prod h.few
  have ht := (Price.Top_boost h.bg .ppp hj (.const _) h.few
    (by price) (by price) (.inl (le_refl 0)) h.boost h.law.Apos (h.law.Apos.promote J)).mul_real 3
  simp only [apply_ite, map_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at ht
  simp only [y, Q, Qw_apply, add_sub_cancel_left]
  exact (ht.bernPos hj (by price)).toSlice.mono le_rfl (by price [I_bounds])
    (by unfold radExp; price [I_bounds])

/-- Approximate equation above the insertion cutoff, in slice HS. -/
lemma Lzplus : Price Iexp 1 .slice (-0.5)
    (fun (p : ↥q) (j : J × J) (_ : Unit) => s.L (s.zplus p j.1 j.2) +
      highI (s.Q (s.F.A p j.1) (s.F.A p j.2))) := by
  have hj := h.few.prod h.few
  have h1 : Few N Unit := .const _
  have hy := (h.y_free.raw.bernPos hj (by price)).toSlice
  have hc := (comm_high h.z_slice hj h1 h.bg).up (e' := -0.5) (by price)
  have hd := (high (dust h.bg h.outerBoost hj h1 hy) hj h1).up (e' := -0.5) (by price)
  have hf := high (fog_price hy hj h1) hj h1
  have hu := high ((h.z_slice.Qop_boost h.bg hj h1 (by price) (.inl (le_refl 0))
    h.outerBoost).mul_real 2) hj h1
  have ht := high h.y_tail hj h1
  refine ((((hc.badd hd).badd (hf.void hj h1 (by price [I_bounds]))).bsub
    (hu.mono le_rfl (by price) (by unfold radExp; price))).bsub ht).congr <| array_ext fun p j _ =>
    Ev.all ?_
  intro
  have hz : sweep s.g (outer p) (s.y p j.1 j.2) = s.z p j.1 j.2 := by
    rw [sweep, LinearMap.sum_apply]; rfl
  have hz' : s.zplus p j.1 j.2 = highI (s.z p j.1 j.2) := rfl
  rw [hz, hz']
  simp only [Lw, L, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_sub]
  abel

end Data

/-! ## Wick identities -/

section
omit [Run] [Cut]
variable {I : Type} [Fintype I]
variable (ξ : I → ℝ)

def w1 (f : I → Met) := ∑ i, ξ i • f i
def w2 (f : I → I → Met) := ∑ i, wick2 ξ i • f i.1 i.2
def w3 (f : I → I → I → Met) := ∑ i, wick3 ξ i • f i.1 i.2.1 i.2.2
def w4 (f : I → I → I → I → Met) := ∑ i, wick4 ξ i • f i.1 i.2.1 i.2.2.1 i.2.2.2

lemma w1_add (f g : I → Met) :
    w1 ξ (fun i => f i + g i) = w1 ξ f + w1 ξ g := by
  simp only [w1, smul_add, Finset.sum_add_distrib]

lemma w2_map (L : MOp) (f : I → I → Met) :
    L (w2 ξ f) = w2 ξ (fun i j => L (f i j)) := by simp only [w2, map_sum, map_smul]

lemma w1_left (Q : Met →ₗ[ℝ] MOp) (f : I → Met) (g : Met) :
    Q (w1 ξ f) g = w1 ξ (fun i => Q (f i) g) := by
  simp [w1]

lemma wick11 (L : I → MOp) (f : I → Met) :
    w1 ξ (fun i => L i (w1 ξ f)) =
      w2 ξ (fun i j => L i (f j)) + ∑ i, L i (f i) := by
  simp only [w1, map_sum, map_smul, Finset.smul_sum, smul_smul, w2, wick2, sub_smul, ite_smul,
    one_smul, zero_smul, Finset.sum_sub_distrib, Fintype.sum_prod_type, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, sub_add_cancel]

/-- Peel off a noise, contracting against either of the next two.
Only need the case with a symmetry, so these contractions agree. -/
lemma wick12 (f : I → I → I → Met) (hs : ∀ i j k, f i j k = f i k j) :
    w1 ξ (fun i => w2 ξ (f i)) =
      w3 ξ f + w1 ξ (fun j => (2:ℝ) • ∑ i, f i i j) := by
  have h : w3 ξ f =
      w1 ξ (fun i => w2 ξ (f i)) - ∑ i, w1 ξ (f i i) - ∑ i, w1 ξ (fun j => f i j i) := by
    simp only [w1, w2, w3, Fintype.sum_prod_type, wick3, Prod.mk.eta, Finset.smul_sum, smul_smul,
      sub_smul, ite_smul, zero_smul, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hsym (i : I) : (fun j => f i j i) = f i i := funext fun _ => hs ..
  have hex : w1 ξ (fun j => ∑ i, f i i j) = ∑ i, w1 ξ (f i i) := by
    simp only [w1, Finset.smul_sum]
    exact Finset.sum_comm
  simp_rw [hsym] at h
  simp only [two_smul, w1_add, h, hex, sub_sub, sub_add_cancel]

lemma wick13 (L : I → MOp) (f : I → I → I → Met) :
    w1 ξ (fun i => L i (w3 ξ f)) =
      w4 ξ (fun i j k l => L i (f j k l)) +
      w2 ξ (fun j k => ∑ i, L i (f i j k)) +
      w2 ξ (fun j k => ∑ i, L i (f j i k)) +
      w2 ξ (fun j k => ∑ i, L i (f j k i)) := by
  have hex (g : I → I → I → Met) :
      w2 ξ (fun j k => ∑ i, g i j k) = ∑ i, w2 ξ (g i) := by
    simp only [w2, Finset.smul_sum]
    exact Finset.sum_comm
  simp_rw [hex]
  simp only [w1, w3, Fintype.sum_prod_type, map_sum, map_smul, Finset.smul_sum, smul_smul, w4, wick4,
    Prod.mk.eta, sub_smul, ite_smul, zero_smul, Finset.sum_sub_distrib, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, w2]
  abel

lemma wick_Q (Q : Met →ₗ[ℝ] MOp) (f : I → Met) :
    Q (w1 ξ f) (w1 ξ f) = w2 ξ (fun i j => Q (f i) (f j)) + ∑ i, Q (f i) (f i) := by
  rw [w1_left, wick11]

lemma three_contract (a b : I → Met) (he : ∀ i, b i = a i) :
    (2:ℝ) • (∑ i, a i) + ∑ i, b i = ∑ i, (3:ℝ) • a i := by
  rw [← Finset.smul_sum, show (3:ℝ) = 2+1 by norm_num, add_smul, one_smul, funext he]

lemma wick_T (T : Met →ₗ[ℝ] Met →ₗ[ℝ] MOp) (f : I → Met)
    (hl : ∀ a b c, T a b c = T b a c) (hr : ∀ a b c, T a b c = T a c b) :
    T (w1 ξ f) (w1 ξ f) (w1 ξ f) =
      w3 ξ (fun i j k => T (f i) (f j) (f k)) +
      w1 ξ (fun j => ∑ i, (3:ℝ) • T (f i) (f i) (f j)) := by
  have ht (g h : Met) : T (w1 ξ f) g h = w1 ξ (fun i => T (f i) g h) := by
    simp only [w1, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [ht]; simp_rw [wick_Q]
  rw [w1_add, wick12 _ _ (fun _ _ _ => by exact hr ..), add_assoc, ← w1_add]
  refine congrArg (_ + w1 ξ ·) (funext fun j => ?_)
  exact three_contract _ _ fun i => (hl ..).trans (hr ..)

variable [Trial] (v : Scene I) (z : Inlet)

lemma Z_wick : v.Z z ξ = w2 ξ (v.z z) := by
  simp only [Z, Zk, w2, Scene.z, Finset.smul_sum]
  exact Finset.sum_comm

lemma y_wick :
    Qw v.g (base z) (v.A z ξ) (v.A z ξ) =
      w2 ξ (v.y z) + ∑ i, Qw v.g (base z) (v.F.A z i) (v.F.A z i) :=
  wick_Q ξ ..

lemma Z_sweep : v.Z z ξ = sweep v.g (outer z) (w2 ξ (v.y z)) := by
  rw [Z_wick, w2_map]
  simp only [sweep, LinearMap.sum_apply]
  rfl

lemma r_wick : v.r z ξ = w2 ξ (fun i j => lowI (v.z z i j)) := by rw [r, Z_wick, w2_map]

lemma H_wick (hz : ∀ i j, v.z z i j = v.z z j i) :
    v.H z ξ = w1 ξ (fun i => v.F.B z i (v.r z ξ)) := by
  simp_rw [r_wick, w2_map]
  rw [wick12]
  · rfl
  · intro i j k; rw [hz]

lemma src_wick (hs : Tay.SymVerts v.g) (hz : ∀ i j, v.zplus z i j = v.zplus z j i) :
    v.T (v.A z ξ) (v.A z ξ) (v.A z ξ) +
    (2:ℝ) • v.Q (v.A z ξ) (v.Z z ξ - v.r z ξ) - v.M (v.A z ξ) =
    w3 ξ (v.src z) + w1 ξ (v.src1 z) := by
  have hz2 : v.Z z ξ - v.r z ξ = w2 ξ (v.zplus z) := by
    rw [Z_wick, r_wick]
    simp only [w2, zplus, smul_sub, Finset.sum_sub_distrib]
  change v.T (w1 ξ (v.F.A z)) (w1 ξ (v.F.A z)) (w1 ξ (v.F.A z)) +
    (2:ℝ) • v.Q (w1 ξ (v.F.A z)) _ - _ = _
  rw [wick_T _ _ _ hs.T_left hs.T_right, hz2, w1_left]
  simp_rw [w2_map]
  rw [wick12 _ _ (fun _ _ _ => by rw [hz])]
  simp only [src, src1, w3, w1, A, map_sum, map_smul,
    show (4:ℝ) = 2+2 by norm_num, add_smul, two_smul,
    smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  abel

lemma V_sweep :
    v.V z ξ = sweep v.g (outer z) (w3 ξ (v.src z) + w1 ξ (v.src1 z)) := by
  rw [sweep, LinearMap.sum_apply]
  simp only [V, Vk, w3, w1, map_add, map_sum, map_smul]
  rfl

end

/-! ## Realized quadratic field -/

lemma Data.quadratic (h : Data q s) :
    ∀ᶠ (x : ℋ (J → ℝ)) in safe N J, ∀ p : ℋ (↥q), WinZ s x p := by
  have ht : PassTest (-1.5) id 0.46 := by
    unfold PassTest radExp
    refine ⟨by price, fun i hi hi' => ?_⟩
    dsimp; price
  have hJ := h.few.prod h.few
  filter_upwards [h.y_free.safe h.bg wick2_ok hJ ht,
    wick2_ok.realize_dy hJ (fun k (p : ↥q) j => s.zk p k j.1 j.2)] with x hy hz
  intro p
  refine ⟨?_, ?_⟩
  · intro k i l
    exact (hz _ l.modt (h.zk_free l) p).up (by price)
  simp only [Z_sweep, y_wick]
  have hpass := ((hy p).swept h.bg (h.outerBoost.cost p)).add (h.law.mean p)
  simpa only [add_assoc] using! hpass

namespace WinZ

variable {p : ℋ Inlet} (hz : WinZ s x p)
include hz

lemma total : Cost 0.46 1 .sup (-1.73) (s.Z p x) := by
  refine Cost.sum highSet_card fun k hk => ?_
  obtain ⟨i, l⟩ := high_exists hk
  exact (hz.Z l).mono l.lo l.hi (by price [l.lo])

lemma insertCost : Cost 0.46 Iexp .sup (-1.73) (s.r p x) :=
  (clip hz.total (.const _) (.const _)).band_mono (by price [I_bounds]) (by price)

lemma insertPiece (hk : Ev (k ∈ highSet)) :
    ∃ i : ℝ, 0.46 ≤ i ∧ i ≤ Iexp ∧ Cost i i .sup (-1.5 - 0.5*i) (lowI (s.Zk p x k)) := by
  obtain ⟨i, l⟩ := high_exists hk
  exact ⟨_, by price [l.lo, I_bounds], by price,
    (clip (hz.Z l) (.const _) (.const _)).up (by price)⟩

lemma star : Cost 0.46 0.56 .sup (-1.73) (s.rStar p x) :=
  (Price.loPass hz.insertCost (.const _) (.const _)
    (Ev.all (Real.one_le_rpow one_lt_freq.le (by price))) (N.pow_mag 0.56)).band_mono
    le_rfl (min_le_right ..)

end WinZ

/-! ## The outer pair argument

Pair a cubic with the linear wave, subtract the deterministic trace. The
fourth-chaos term uses the all-in white bound for the cubic; second-chaos
terms use one-outgoing bounds, except one which may instead be supplied as
an explicit passage hypothesis (the derivative mean). We work with Qw
rather than Q to handle that exception; first show the switching error
passes.
-/

lemma cheap_pass {f : ℋ Met} (hf : Cost a b .sup e f)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (he : e ≤ -1.6) : Pass g f :=
  Pass.direct _ hb hf.toSlice.toSlab (by unfold radExp; price)

lemma Data.switch (h : Data q s) {u : ℋ Met}
    (hA : Cost 1 1 .sup (-1) (s.A p x))
    (hu : Cost 1 1 .sup (-1.73) u)
    {f : ℋ (↥q → J → Met)}
    (hf : Price 1 1 .sup (-1.73) (fun p j (_ : Unit) => f p j))
    (hp : Pass s.g (Qw s.g (base p) (s.A p x) u -
        ∑ j, Qw s.g (base p) (s.F.A p j) (f p j))) :
    Pass s.g (s.Q (s.A p x) u - ∑ j, s.Q (s.F.A p j) (f p j)) := by
  obtain ⟨_, _⟩ := I_bounds
  have hl : TriLower 0 0 Iexp 1 1 1 1 := .inl le_rfl
  have ht := ((h.boost.cost p).Top hA hu h.bg trivial
    (by price) (by price) (by price) hl).mul_real 3
  have ht' := (((Price.Top_boost h.bg (.det (m := .sup) trivial) (.const _) (.const _) h.few
    (by price) (by price) hl h.boost h.Asup (hf.swap trivial)).mul_real 3).cost p () ())
  have herr := cheap_pass (g := s.g) (ht.sub (ht'.up (by price)))
    (by price) (by price) (by unfold radExp; price)
  refine (hp.sub herr).congr (Ev.all ?_)
  intro
  simp only [Qw_apply, Finset.sum_add_distrib, ← Finset.smul_sum, Q]
  abel

/-- Mixed bound needed for all but the exceptional contraction. -/
structure Outer (g : ℋ Met)
    (C : ℋ (P → J → J → J → Met)) (L : ℋ (P → J → Met)) : Prop where
  free : Hard g .pos (-2.23) (fun p (i : J × J × J) (_ : Unit) => C p i.1 i.2.1 i.2.2)
  pair : Hard g .pos (-2.23) (fun p (i : J × J) j => C p i.1 j i.2)
  lin : Hard g .pos (-2.23) (fun p j (_ : Unit) => L p j)
  symm : Ev (∀ p i j k, C p i j k = C p i k j)

omit [Run] [Cut] in
lemma outer_test : PassTest (-2.23) id 1 := by
  unfold PassTest radExp; constructor
  · price
  intro i hi hi'
  dsimp; price

def attached [Trial] {I : Type} (v : Scene I) (p : Inlet) (i : I) : MOp :=
  Qw v.g (base p) (v.F.A p i)

theorem Data.safe_pair (h : Data q s) (f : ℋ (ℕ → ↥q → J → J → J → Met)) :
    ∀ᶠ (x : ℋ (J → ℝ)) in safe N J, ∀ t : ℋ ℕ, N.Modt (DSS.level t) →
      Hard s.g .pos (-2.23) (fun p (j : J × J) i => f t p i j.1 j.2) →
      ∀ p : ℋ (↥q), Pass s.g (w2 x (fun j k => ∑ i, s.attached p i (f t p i j k))) := by
  have hj := h.few.prod h.few
  filter_upwards [safe_source h.bg wick2_ok hj
    (fun t (p : ↥q) j => ∑ i, s.attached p i (f t p i j.1 j.2))] with x hx
  intro t ht hf p
  exact (hx t ht outer_test (h.couple hj hf) p).pass

theorem Data.safe_outer (h : Data q s)
    (C : ℋ (ℕ → ↥q → J → J → J → Met)) (L : ℋ (ℕ → ↥q → J → Met)) :
    ∀ᶠ (x : ℋ (J → ℝ)) in safe N J, ∀ t : ℋ ℕ, N.Modt (DSS.level t) →
      Outer s.g (C t) (L t) →
      ∀ p : ℋ (↥q),
        Pass s.g (w2 x (fun j k => ∑ i, s.attached p i (C t p i j k))) →
        Cost 1 1 .sup (-1) (s.A p x) →
        Cost 1 1 .sup (-1.73) (w3 x (C t p) + w1 x (L t p)) →
        Pass s.g (s.Q (s.A p x) (w3 x (C t p) + w1 x (L t p)) -
          ∑ i, s.Q (s.F.A p i) (L t p i)) := by
  have h2 := h.few.prod h.few
  have h3 := h.few.prod h2
  filter_upwards [
    safe_source h.bg wick4_ok (h.few.prod h3)
      (fun t (p : ↥q) j => s.attached p j.1 (C t p j.2.1 j.2.2.1 j.2.2.2)),
    safe_source h.bg wick2_ok h2
      (fun t (p : ↥q) j => s.attached p j.1 (L t p j.2)),
    h.safe_pair (fun t p i j k => C t p j i k),
    h.safe_pair (fun t p i j k => C t p j k i)]
    with x hc hl hpair hpair'
  intro t ht ho p hexc hA hu
  refine h.switch hA hu ((ho.lin.field.bernPos h.few (by price)).up (by price)) ?_
  have hc := (hc t ht outer_test (h.pair h3 ho.free) p).pass
  have hl := (hl t ht outer_test (h.pair h.few ho.lin) p).pass
  have hp := hpair t ht ho.pair p
  have hp' := hpair' t ht (ho.pair.congr (ho.symm.mono fun he => by
    funext p j i; rw [he])) p
  refine ((((hc.add hexc).add hp).add hp').add hl).congr (Ev.all ?_)
  intro
  rw [map_add, show s.A p x = w1 x (s.F.A p) from rfl,
    w1_left, w1_left, wick11, wick13]
  rw [add_sub_assoc, add_sub_cancel_right]
  rfl

/-! ## Remaining cubic field V

Both parts of forcing get same (raw) price by vertex accounting. For
the third chaos we price it free as well as with either first or second
label outgoing. Then (with no further gains needed) get realization and
outer pair. Later in D6, better solution estimates for first-chaos
will be shown separately.
-/

namespace Data
variable (h : Data q s)
include h

omit h [Cut] [Run] in
lemma ite_slots (p q : Prop) [Decidable p] [Decidable q] (Q : Met →ₗ[ℝ] MOp) (x y : Met) :
    Q (if p then x else 0) (if q then y else 0) =
    if q then (if p then Q x y else 0) else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

lemma src_free :
    Price 0 1 .pos (-1.5 + Dexp)
      (fun (p : ↥q) (j : J × J × J) (_ : Unit) => s.src p j.1 j.2.1 j.2.2) := by
  unfold src
  have h2 := h.few.prod h.few
  have h3 := h.few.prod h2
  refine Price.badd ?_ ?_
  · have hA := h.law.Apos
    have hw := hA.pad (J × J)
      (fun j : J × J × J => (j.2.2, (j.1, j.2.1))) (fun j => ((), j))
      (fun h => congrArg (fun x : J × J × J => (x.2.1, x.2.2, x.1)) h)
      (fun h => congrArg Prod.snd h)
    have ht := Price.Top h.bg .ppp .ppp h3 (.const _) h.few h2
      (by price) (by price) (by price) (.inl (le_refl 0)) hA (hA.promote J) hw
    simp only [max_self, ite_slots,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at ht
    exact ht.up (e' := -1.5 + Dexp) (by unfold Dexp; price)
  · have hq := (Price.Qop h.bg .ppp h3 (.const _) h.few (by price) (by price)
      (.inl (le_refl 0)) h.law.Apos (h.zplus_free.promote J)).mul_real 2
    simp only [apply_ite, map_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, max_self] at hq
    exact hq.up (by unfold Dexp Iexp; price)

lemma t_mixed : Price 0 1 .pos (-1.5 + Dexp)
    (fun (p : ↥q) (i : J × J) j => s.T (s.F.A p j) (s.F.A p i.1) (s.F.A p i.2)) := by
  have ht := Price.Top h.bg .ppp .npp (h.few.prod h.few) h.few (.const _) h.few
    (by price) (by price) (by price) (.inl (le_refl 0)) h.law.Aneg h.law.Apos
    (h.law.Apos.promote J)
  simp only [max_self, apply_ite, map_zero, Fintype.sum_unique,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at ht
  exact ht.up (e' := -1.5 + Dexp) (by unfold Dexp; price)

lemma src_first : Price 0 1 .pos (-1.5 + Dexp)
    (fun (p : ↥q) (i : J × J) j => s.src p j i.1 i.2) := by
  refine h.t_mixed.badd ?_
  have hq := (Price.Qop h.bg .npp (h.few.prod h.few) h.few (.const _)
    (by price) (by price) (.inl (le_refl 0)) h.law.Aneg h.zplus_free).mul_real 2
  simp only [Fintype.sum_unique, max_self] at hq
  exact hq.up (by unfold Dexp Iexp; price)

lemma src_second : Price 0 1 .pos (-1.5 + Dexp)
    (fun (p : ↥q) (i : J × J) j => s.src p i.1 j i.2) := by
  unfold src
  refine Price.badd (h.t_mixed.congr (array_ext ?_)) ?_
  · intro p i j
    exact h.bg.sym_verts.mono fun hs => hs.T_left ..
  have hj := h.few.prod h.few
  -- Sum over wire (j,i.1). A padded j in front; z padded i.1.
  have hq := (Price.Qop h.bg .ppp hj h.few hj
    (by price) (by price) (.inl (le_refl 0)) (h.law.Apos.promote J)
    (h.zplus_mixed.pad J Prod.swap id (fun h => Prod.swap_injective h) (fun h => h))).mul_real 2
  simp only [Fintype.sum_prod_type, id_eq, Prod.fst_swap, Prod.snd_swap, max_self] at hq
  simp only [ite_slots, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq'] at hq
  exact hq.up (by unfold Dexp Iexp; price)

lemma src_lin : Price 0 1 .pos (-1.5 + Dexp)
    (fun (p : ↥q) i (_ : Unit) => s.src1 p i) := by
  simp only [src1, Finset.sum_add_distrib, ← Finset.smul_sum]
  refine Price.bsub (Price.badd ?_ ?_) ?_
  · have ht := (Price.Top h.bg .npp .ppp h.few (.const _) h.few (.const _)
      (by price) (by price) (by price) (.inl (le_refl 0)) h.law.Apos h.law.Aneg h.law.Apos).mul_real 3
    simp only [Fintype.sum_unique, max_self] at ht
    exact ht.up (by unfold Dexp; price)
  · have hq := (Price.Qop h.bg .ppp h.few (.const _) h.few (by price) (by price)
      (.inl (le_refl 0)) h.law.Apos h.zplus_mixed).mul_real 4
    exact hq.mono le_rfl (by price) (by unfold Dexp Iexp; price)
  · obtain ⟨_, hm, hrep⟩ := h.mass
    exact (hrep.price hm h.law.Apos h.few (.const _)).mono (by price) le_rfl (by unfold Dexp; price)

lemma src3 : Source s.g (-1.5 + Dexp) (fun _ => 0)
    (fun (p : ↥q) (i : J × J × J) (_ : Unit) => s.src p i.1 i.2.1 i.2.2) :=
  .plain h.src_free h.bg (h.few.prod (h.few.prod h.few)) (.const _)

lemma src_one : Source s.g (-1.5 + Dexp) (fun _ => 0)
    (fun (p : ↥q) i (_ : Unit) => s.src1 p i) :=
  .plain h.src_lin h.bg h.few (.const _)

lemma Lvk1_slice (l : Level k i) :
    Price i i .slice Dexp
      (fun (p : ↥q) j (_ : Unit) => s.L (s.vk1 p k j)) :=
  ((h.src_one.L_response h.bg h.outerBoost h.few (.const _) l).bernPos h.few
    (by price [l.lo])).toSlice.up (by price [l.hi])

lemma vk1_void (hm : N.Mag i (DSS.level k)) (hi : 1 < i) :
    Price 1 1 .slice e (fun (p : ↥q) j (_ : Unit) => s.vk1 p k j) := by
  have hs := (h.src_lin.bernPos h.few (by price)).toSlice
  have hl := Light.Q h.bg h.outerBoost (by price) (by price) (le_refl 1)
  exact ((dy_void (e' := e) hs h.few (.const _) hm hi).pert h.bg hl
    h.few (.const _) (by decide) steps).neg.up (by price)

lemma v_hard (l : Level k 1) {f : ℋ (↥q → R → S → Met)}
    (hf : Price 0 1 .pos (-1.5 + Dexp) f) (hR : Few N R) (hS : Few N S) :
    Hard s.g .pos (-2.23) (fun (p : ↥q) i j => kick s.g (outer p) k (f p i j)) := by
  have hs := Source.plain hf h.bg hR hS
  exact ⟨(hs.response h.bg h.outerBoost hR hS l).up (by unfold Dexp; price),
    (hs.L_response h.bg h.outerBoost hR hS l).up (by unfold Dexp; price)⟩

lemma v_first (l : Level k 1) :
    Hard s.g .pos (-2.23) (fun (p : ↥q) (j : J × J) i => s.vk p k i j.1 j.2) :=
  h.v_hard l h.src_first (h.few.prod h.few) h.few

lemma v_outer (l : Level k 1) :
    Outer s.g (fun p : ↥q => s.vk p k) (fun p : ↥q => s.vk1 p k) := by
  have h2 := h.few.prod h.few
  refine ⟨h.v_hard l h.src_free (h.few.prod h2) (.const _),
    h.v_hard l h.src_second h2 h.few, h.v_hard l h.src_lin h.few (.const _), ?_⟩
  evt [h.bg.sym_verts, h.zplus_comm] with hs hz
  intro p i j k
  unfold vk src T
  rw [hz, hs.T_right]

end Data

/-- Prices of V after realization, one piece. -/
structure VCost (g : ℋ Met) (i : ℝ) (u : ℋ Met) : Prop where
  field : Cost i i .sup (-1.5 + Dexp + 0.5*i) u
  L : Cost i i .sup (-1.5 + Dexp + 1.5*i) (Tay.Lop g g u)

omit [Cut] in
lemma VCost.add {u v : ℋ Met} (hu : VCost g i u) (hv : VCost g i v) :
    VCost g i (u+v) :=
  ⟨hu.field.add hv.field, by simp only [map_add]; exact hu.L.add hv.L⟩

lemma Data.safe_V_piece (h : Data q s) (hR : Few N R)
    {W : ℋ ((J → ℝ) → R → ℝ)} (hW : WickOK N W)
    {u : ℋ (↥q → R → Met)}
    (hu : Source s.g (-1.5+Dexp) (fun _ => 0) (fun p r (_ : Unit) => u p r)) :
    ∀ᶠ (x : ℋ (J → ℝ)) in safe N J, ∀ (p : ℋ (↥q)) {k : ℋ ℕ} {i}, Level k i →
      VCost s.g i (∑ r, W x r • kick s.g (outer p) k (u p r)) := by
  let v : ℋ (ℕ → ↥q → R → Met) := fun k p r => kick s.g (outer p) k (u p r)
  filter_upwards [hW.realize_dy hR v, hW.realize_dy hR
    (fun k p r => s.L (v k p r))] with x h1 h2
  intro p k i l
  constructor
  · exact (h1 k l.modt (hu.response h.bg h.outerBoost hR (.const _) l) p).up (by price)
  · simp only [map_sum, map_smul]
    exact h2 k l.modt (hu.L_response h.bg h.outerBoost hR (.const _) l) p

lemma Data.residual (h : Data q s) :
    ∀ᶠ (x : ℋ (J → ℝ)) in safe N J, ∀ p : ℋ (↥q), WinV s x p := by
  have h3 := h.few.prod (h.few.prod h.few)
  have ht : PassTest (-1.5 + Dexp) (fun _ => 0) 0.46 := by
    unfold PassTest Dexp radExp
    exact ⟨by price, fun _ _ _ => by price⟩
  filter_upwards [h.first,
    h.safe_V_piece h3 wick3_ok h.src3, h.safe_V_piece h.few wick1_ok h.src_one,
    h.src3.safe h.bg wick3_ok h3 ht, h.src_one.safe h.bg wick1_ok h.few ht,
    h.safe_pair (fun k p => s.vk p k),
    h.safe_outer (fun k p => s.vk p k) (fun k p => s.vk1 p k)]
    with x ha hv hv1 r r1 hp ho
  intro p
  have piece {k : ℋ ℕ} {i} (l : Level k i) : VCost s.g i (s.Vk p x k) :=
    (hv p l).add (hv1 p l)
  refine ⟨fun l => (piece l).field, fun l => (piece l).L, ?_, ?_⟩
  · have hw := h.outerBoost.cost p
    refine (((r p).swept h.bg hw).add ((r1 p).swept h.bg hw)).congr ?_
    evt [h.bg.sym_verts, h.zplus_comm] with hs hz
    conv_rhs => rw [add_assoc, add_sub_assoc, src_wick _ _ _ hs (hz _), V_sweep, map_add, map_add]
    exact add_add_add_comm ..
  · intro k l
    exact ho k l.modt (h.v_outer l) p (hp k l.modt (h.v_first l) p) (ha p).A
      ((piece l).field.up (by unfold Dexp; price))

/-! ## The cubic correction H

`h_extend` etc: tensor prices via response estimates on Z pieces. Then
use realized Z bounds to get the exceptional contraction estimate and
equation for H by the insertion hypotheses.
-/

namespace Data
variable (d : Data q s)
include d

lemma respond (l : Level k i) (hR : Few N R) (hS : Few N S)
    {f : ℋ (↥q → R → S × J → Met)} (hf : Price i i .pos e f) :
    Hard s.g .pos (-0.5 + e + 1.5 * min i Iexp)
      (fun (p : ↥q) r u => ∑ j, s.F.B p j (lowI (f p r (u, j)))) :=
  let h := d.law.response id hR hS (by price [l.lo, I_bounds]) (by price)
    (clip hf hR (hS.prod d.few))
  ⟨h.1.up (by price), h.2⟩

/-- Respond to low pieces and sum. New noise is input. -/
lemma h_extend {f : ℋ (ℕ → ↥q → R → S → Met)}
    (hf : ZPrice f) (hR : Few N R) (hS : Few N S) :
    Hard s.g .pos (-2.23) (fun (p : ↥q) (r : J × R) t =>
      s.F.B p r.1 (lowI (∑ k ∈ highSet, f k p r.2 t))) := by
  simp only [map_sum]
  refine Hard.sum fun {k i} l => ?_
  have hf := (hf l).pad J Prod.swap id (fun h => Prod.swap_injective h) (fun h => h)
  have ht := d.respond l (d.few.prod hR) hS hf
  simp only [Prod.snd_swap, id_eq, Prod.fst_swap, apply_ite, map_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at ht
  exact ht.up (by price [l.lo])

lemma h_one : Hard s.g .pos (-2.5 - 0.5e-10)
    (fun (p : ↥q) j (_ : Unit) => s.h1 p j) := by
  have ht : Hard s.g .pos (-2.5 - 0.5e-10)
      (fun (p : ↥q) j (_ : Unit) => ∑ k ∈ highSet, ∑ i, s.F.B p i (lowI (s.zk p k i j))) := by
    refine Hard.sum fun {k i} l => ?_
    have hf := (d.zk_mixed l).reindex (α := id) (β := fun p : Unit × J => p.2)
      (Ev.all fun h => h) (Ev.all (fun h => Prod.ext (Subsingleton.elim ..) h))
    exact (d.respond l d.few (.const _) hf).up (by unfold Iexp; price)
  have hu : Hard s.g .pos (-2.5 - 0.5e-10)
      (fun (p : ↥q) j (_ : Unit) => ∑ i, s.h p i i j) := by
    refine ht.congr (Ev.all ?_)
    intro; funext p j _
    simp only [h, z, map_sum]
    exact Finset.sum_comm
  exact ⟨hu.field.mul_real 2, by simp only [h1, map_smul]; exact hu.L.mul_real 2⟩

lemma h_outer : Outer s.g (fun p : ↥q => s.h p) (fun p : ↥q => s.h1 p) :=
  ⟨(d.h_extend d.zk_free (d.few.prod d.few) (.const _) :),
    (d.h_extend d.zk_mix_up d.few d.few :), d.h_one.up (by price),
    d.z_comm.mono fun he _ _ _ _ => by unfold h; rw [he]⟩

end Data

namespace Data
variable (d : Data q s) (hz : WinZ s x p)
include d hz

lemma inserted (j : ℋ J) : Cost 1 1 .slice (-100)
    ((s.L + KOp s.g s.total (base p)) (s.F.B p j (s.r p x)) +
      (2:ℝ) • Qw s.g (base p) (s.r p x) (s.F.A p j)) := by
  simp only [r, Z, map_sum, LinearMap.sum_apply, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Cost.sum highSet_card fun k hk => ?_
  obtain ⟨_, hi, hi', hf⟩ := hz.insertPiece hk
  exact (d.law.insert p hi hi' hf).1 j

lemma insert_mean : Pass s.g (∑ j,
    ((2:ℝ) • Qw s.g (base p) (s.F.A p j) (s.F.B p j (s.r p x)) +
     (3:ℝ) • s.T (s.r p x) (s.F.A p j) (s.F.A p j))) := by
  simp only [r, Z, map_sum, LinearMap.sum_apply, Finset.smul_sum, ← Finset.sum_add_distrib]
  conv =>
    arg 2
    intro
    rw [Finset.sum_comm]
  refine Pass.sum highSet_card fun k hk => ?_
  obtain ⟨_, hi, hi', hf⟩ := hz.insertPiece hk
  exact (d.law.insert p hi hi' hf).2

/-- The exceptional contraction is a realized insert-mean term. -/
lemma exception_pass :
    Pass s.g (w2 x (fun j k => ∑ i, s.attached p i (s.h p i j k))) := by
  obtain ⟨_, _⟩ := I_bounds
  have hr := Boost.fixed (by price) Unit (hz.insertCost.band_mono (by price) le_rfl)
  have ha := d.Asup.at_param p
  have ht := (Price.Top_boost d.bg (.det (m := .sup) trivial) (.const _) (.const _) d.few
    (by price) (by price) (.inl (le_refl 0)) hr ha (ha.swap trivial)).cost () () ()
  have hp := (d.insert_mean hz).sub
    (cheap_pass (ht.mul_real 3) (by price) (by price) (by price))
  refine (hp.smul (a := (2:ℝ)⁻¹) (by dominance only)).congr (Ev.all ?_)
  intro
  simp only [Finset.sum_add_distrib, ← Finset.smul_sum, T, add_sub_cancel_right]
  rw [inv_smul_smul₀ (by norm_num), r_wick]
  simp only [w2, map_sum, map_smul, Finset.smul_sum]
  exact Finset.sum_comm

lemma insert_wave (hx : N.Bd 0 x) :
    Pass s.g ((s.L + KOp s.g s.total (base p)) (s.H p x) +
      (2:ℝ) • Qw s.g (base p) (s.r p x) (s.A p x)) := by
  let u : ℋ (J → Met) := fun j =>
    (s.L + KOp s.g s.total (base p)) (s.F.B p j (s.r p x)) +
      (2:ℝ) • Qw s.g (base p) (s.r p x) (s.F.A p j)
  refine (d.linear_pass (u := u) hx (d.inserted hz)).congr ?_
  unfold u
  evt [d.z_comm] with he
  rw [H_wick _ _ _ (he _)]
  simp only [w1, A, map_sum, map_smul, Finset.smul_sum, two_smul, smul_add, Finset.sum_add_distrib]

lemma h_eqn (hx : N.Bd 0 x) (ha : Cost 1 1 .sup (-1) (s.A p x))
    (hh : Cost 1 1 .sup (-1.73) (s.H p x)) :
    Pass s.g (Lw s.g (base p) (s.H p x) + (2:ℝ) • s.Q (s.r p x) (s.A p x)) := by
  obtain ⟨_, hm, hrep⟩ := d.total
  have hu : Cost 1 1 .sup (-1.73) (s.total (s.H p x)) :=
    hrep.price hm hh (.const _) (.const _)
  obtain ⟨_, _⟩ := I_bounds
  have hw := d.boost.cost p
  have ht := (hw.Top hw hh d.bg trivial (by price) (by price) (by price)
    (.inl (le_refl 0))).mul_real 3
  have ht' := ((hw.Top hz.insertCost ha d.bg trivial (by price) (by price) (by price)
    (.inl (le_refl 0))).mul_real 3).mul_real 2
  have hp := (d.insert_wave hz hx).sub (cheap_pass hu (by price) (by price) (by price))
  have hp := hp.sub (cheap_pass ht (by price) (by price) (by unfold radExp; price))
  refine (hp.sub (cheap_pass ht' (by price) (by price) (by unfold radExp; price))).congr
    (Ev.all ?_)
  intro
  simp only [Lw, L, Q, Qw_apply, KOp, LinearMap.add_apply, LinearMap.smul_apply, smul_add]
  abel

end Data

lemma Data.cubic (d : Data q s) :
    ∀ᶠ (x : ℋ (J → ℝ)) in safe N J, ∀ p : ℋ (↥q), WinH s x p := by
  have h3 := d.few.prod (d.few.prod d.few)
  have o := d.h_outer
  filter_upwards [d.first, d.quadratic, safe_noise d.few,
    wick3_ok.realize h3 o.free.field,
    wick3_ok.realize h3 o.free.L,
    wick1_ok.realize d.few o.lin.field,
    wick1_ok.realize d.few o.lin.L,
    d.safe_outer (fun _ p => s.h p) (fun _ p => s.h1 p)] with x ha hz hx c dc r₁ dr ho
  intro p
  have h : Cost 1 1 .sup (-1.73) (s.H p x) := ((c p).add (r₁ p)).up (by price)
  refine ⟨h, ?_, d.h_eqn (hz p) hx (ha p).A h,
    ho 0 zero_modt o p (d.exception_pass (hz p)) (ha p).A h⟩
  simp only [H, map_add, map_sum, map_smul]
  exact ((dc p).add (dr p)).up (by price)

/-! ## The last correction W -/

def lastOp [Trial] (g : Met) (v : Inlet) (r : Met) : MOp :=
  solveW g (base v) ∘ₗ ((2:ℝ) • Tay.Qop g r)

omit [Run] [Cut] in
lemma lower_star : Lower 1 0 0.56 1 1 := by unfold Lower; price

namespace Data
variable (d : Data q s)
include d

lemma light_base (v : ℋ (P → ↥q)) :
    Light 1 (fun p => (2:ℝ) • s.Q (base (v p))) :=
  Light.Q d.bg (Boost.base (fun p => d.feed (v p))) I_bounds.2 (by price) le_rfl

lemma correction_of_sup (hz : WinZ s x p) (hh : WinH s x p)
    (hw : Cost 1 1 .sup (-1.62) (s.W p x)) :
    WinW s x p := by
  have hl := d.light_base (fun _ : Unit => p)
  have hf : Cost 1 1 .slice (-1.46) ((2:ℝ) • s.Q (s.rStar p x) (s.H p x)) :=
    (((hz.star.band_mono (by price) le_rfl).Qop hh.H.toSlice d.bg trivial
      (by price) (by price) lower_star).mul_real 2).mono le_rfl (by price) (by price)
  have hu : Few N Unit := .const _
  refine ⟨hw, (Price.pert hf d.bg hl hu hu (by decide) steps).neg.up (by price), ?_, ?_⟩
  · simp only [W, solveW, LinearMap.neg_apply, map_neg]
    exact (Price.L_pert hf d.bg hl hu hu (by decide) steps).neg
  · have he : Cost 1 1 .slice (-1.46 - 1000)
        (Lw s.g (base p) (s.W p x) + (2:ℝ) • s.Q (s.rStar p x) (s.H p x)) := by
      simp only [W, solveW, LinearMap.neg_apply, map_neg,
        show ∀ a b : Met, -a+b = -(a-b) from fun _ _ => by abel]
      exact (Price.pert_error hf d.bg hl hu hu (by decide)).neg
    exact Pass.direct _ (by price) he.toSlab (by unfold radExp; price)

lemma adaptive (v : ℋ (P → ↥q)) (r : ℋ (P → Met))
    (hr : ∀ p : ℋ P, Cost 0 0.56 .sup (-1.73) (r p)) (hR : Few N R)
    {f : ℋ (↥q → R → Unit → Met)} (hf : Hard s.g .pos (-2.23) f) :
    Price 1 1 .pos (-3.12) (fun p i j => lastOp s.g (v p) (r p) (f (v p) i j)) := by
  have hb := Boost.of_slice (by price) (fun p => (hr p).toSlice)
  have hu := Few.const (N := N) Unit
  have hq := ((((hf.field.reparam v).Qop_boost d.bg hR hu
    (by price) lower_star hb).mul_real 2).mono le_rfl (b' := 1) (by price) le_rfl)
  exact (hq.pert d.bg (d.light_base v) hR hu (by decide) steps).neg.up (by price)

/-- Give the realization theorem an extra noise parameter (the second
copy), adaptive but restricted to the good event already known for Z. -/
lemma correction :
    ∀ᶠ (x : ℋ (J → ℝ)) in safe N J, ∀ p : ℋ (↥q), WinW s x p := by
  obtain ⟨E, hE, hz⟩ := safe_iff.mp d.quadratic
  let r : ℋ ((↥q × (J → ℝ)) → Met) :=
    fun p => if p.2 ∈ E then s.rStar p.1 p.2 else 0
  have hr (p : ℋ (↥q × (J → ℝ))) : Cost 0 0.56 .sup (-1.73) (r p) := by
    by_cases h : Ev (p.2 ∈ E)
    · exact ((hz _ h p.1).star.band_mono (by price) le_rfl).congr
        (h.mono fun h => (ite_eq_left h).symm)
    · exact Cost.zero.congr ((Ev.not_iff.mpr h).mono fun h => (ite_eq_right h).symm)
  have h3 := d.few.prod (d.few.prod d.few)
  have o := d.h_outer
  filter_upwards [safe_set hE, d.cubic,
    wick3_ok.realize h3 (d.adaptive Prod.fst r hr h3 o.free),
    wick1_ok.realize d.few (d.adaptive Prod.fst r hr d.few o.lin)]
    with x hx hh c c₁
  intro p
  refine d.correction_of_sup (hz x hx p) (hh p)
    (((c (p, x)).add (c₁ (p, x))).up (by price) |>.congr ?_)
  evt [hx] with hx
  change _ = lastOp s.g p (s.rStar p x) (s.H p x)
  simp only [H, map_add, map_sum, map_smul, r, ite_eq_left hx, wick1]

end Data

end Fixed

-- end internal

variable [Cut]
variable {J : ℋ Type} [∀ [Cur], Fintype J] [∀ [Cur], Nonempty J]

/-! ## Assembling realization -/

public lemma Data.nonempty {J : ℋ Type} [∀ [Cur], Fintype J]
    {q : ℋ (Set Inlet)} {s : ℋ (Scene J)} (d : Data q s) : ∀ [Cur], Nonempty ↥q := by
  have hz : ∀ [Cur], 0 ∈ q := @d.zero
  exact fun {_} => ⟨⟨0, hz⟩⟩

/-- Hilbert-Schmidt estimates. -/
public theorem Data.hs {q : ℋ (Set Inlet)} {s : ℋ (Scene J)}
    (h : Data q s) (p : ℋ (↥q)) :
    HS s p := /-impl-/ by
  have : ∀ [Cur], Nonempty ↥q := @h.nonempty
  exact {
    A := h.Asup.at_param p
    LA := ((h.law.LApos.bernPos h.few (by price)).up (by price)).at_param p
    h1 := ((h.h_one.field.bernPos h.few (by price)).toSlice.up (by price)).at_param p
    Lh1 := ((h.h_one.L.bernPos h.few (by price)).toSlice.up (by price)).at_param p
    zplus := (h.zplus_slice.relabel trivial (Equiv.prodPUnit _).symm).at_param p
    Lzplus := (h.Lzplus.relabel trivial (Equiv.prodPUnit _).symm).at_param p
    Lvk1 l := (h.Lvk1_slice l).at_param p
    vk1_void hm hi _ := (h.vk1_void hm hi).at_param p
  }

/-- Safe realization, simultaneously across all adaptive inputs. -/
public theorem Data.win {q : ℋ (Set Inlet)} {s : ℋ (Scene J)}
    (h : Data q s) :
    ∀ᶠ (x : ℋ (J → ℝ)) in safe N J, ∀ p : ℋ (↥q), Win s x p := /-impl-/ by
  have : ∀ [Cur], Nonempty ↥q := @h.nonempty
  filter_upwards [h.first, h.quadratic, h.cubic, h.correction, h.residual, h.law.line]
    with x a z h w v l
  exact fun p => ⟨a p, z p, h p, v p, w p, l⟩

-- begin internal

section Family

set_option linter.unusedSectionVars false
/-! ## Formulas used for stability

It'll suffice for this part to use exact identities in terms of realized
fields — not track intermediate tensors.
-/

section Stable
omit [Run] [Cut]
variable [Trial]
variable {J : Type} [Fintype J]
variable (s : Scene J)

structure Formulas : Prop where
  z (p : Inlet) (x : J → ℝ) : s.Z p x = sweep s.g (outer p)
    (Qw s.g (base p) (s.A p x) (s.A p x) -
      ∑ j, Qw s.g (base p) (s.F.A p j) (s.F.A p j))
  h (p : Inlet) (x : J → ℝ) : s.H p x = ∑ j, x j • s.F.B p j (s.r p x)
  v (p : Inlet) (x : J → ℝ) : s.V p x = sweep s.g (outer p)
    (s.T (s.A p x) (s.A p x) (s.A p x) +
      (2:ℝ) • s.Q (s.A p x) (s.Z p x - s.r p x) - s.M (s.A p x))

lemma formulas (hs : Tay.SymVerts s.g) (hz : ∀ p i j, s.z p i j = s.z p j i) :
    s.Formulas where
  z p x := by rw [Z_sweep, y_wick, add_sub_cancel_right]
  h p x := H_wick x s p (hz p)
  v p x := by
    rw [V_sweep, src_wick _ _ _ hs]
    intro i j
    unfold zplus
    rw [hz]

/-! ## Polynomial dependence -/

open Poly renaming Map → Deg

variable {E : Type} [AddCommGroup E] [Module ℝ E]
variable {a b n : ℕ} {u w : E → Met}

omit [Trial] in
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Poly.Map.act {M : E → MOp} (h : Deg a M) (hu : Deg b u) :
    Deg (a+b) (fun x => M x (u x)) :=
  h.bilinear hu (LinearMap.id : MOp →ₗ[ℝ] MOp)

lemma deg_solve (g : Met) (hw : Deg 1 w) (hu : Deg a u) :
    Deg (steps + a) (fun x => solveW g (w x) (u x)) := by
  have ht := (((hw.linear (Tay.Qop g)).const_smul 2).pert steps (raySolve g)).neg.act hu
  simpa only [Nat.mul_one] using! ht

lemma deg_sweep (g : Met) (hw : Deg 1 w) (hu : Deg a u) :
    Deg (steps + a) (fun x => sweep g (w x) (u x)) := by
  simp only [sweep, LinearMap.sum_apply]
  exact .sum _ fun k _ => deg_solve g hw (hu.linear (DSS.dyPass k))

omit [Trial] in
lemma deg_quad (g : Met) (hw : Deg 1 w) (hu : Deg a u) :
    Deg (1+a+a) (fun x => Qw g (w x) (u x) (u x)) :=
  ((hu.bilinear hu (Tay.Qop g)).mono (by omega)).add
    (((hw.bilinear hu (Tay.Top g)).act hu).const_smul 3)

def degreeBound (n : ℕ) := 10 * (1 + n + steps)

/-- Covers either direction of polynomiality. -/
lemma polynomial (hs : s.Formulas) (hA : Deg n s.F.A) (hB : Deg n s.F.B)
    {p : E → Inlet} {x : E → J → ℝ} (hp : Deg 1 p) (hx : Deg 1 x) :
    Deg (degreeBound n) (fun t => (s.script (x t)).read (p t)) := by
  let α := 1+n
  let ζ := steps+(1+α+α)
  have hj (j : J) := (hA.comp_one hp).eval j
  have ha : Deg α (fun t => s.A (p t) (x t)) :=
    .sum _ fun j _ => (hx.eval j).smul (hj j)
  have hsh : Deg 1 (fun t => s.shadow (x t)) :=
    Deg.const_smul (.sum _ fun j _ => (hx.eval j).smul_const (s.F.A 0 j)) _
  have ho := (deg_baseAt 0.39).comp_one hp
  have hw := deg_base.comp_one hp
  have hz : Deg ζ (fun t => s.Z (p t) (x t)) := by
    simp only [hs.z]
    exact deg_sweep _ ho ((deg_quad _ hw ha).sub (.sum _ fun j _ =>
      (deg_quad _ hw (hj j)).mono (by omega)))
  have hr : Deg ζ (fun t => s.r (p t) (x t)) := hz.linear lowI
  have hr' : Deg ζ (fun t => s.rStar (p t) (x t)) := hr.linear _
  have hh : Deg (1+(n+ζ)) (fun t => s.H (p t) (x t)) := by
    simp only [hs.h]
    exact .sum _ fun j _ => (hx.eval j).smul (((hB.comp_one hp).eval j).act hr)
  have hv : Deg (steps+(α+ζ)) (fun t => s.V (p t) (x t)) := by
    simp only [hs.v]
    exact deg_sweep _ ho (.sub (.add (((ha.bilinear ha s.T).act ha).mono (by omega))
      ((ha.bilinear (hz.sub hr) s.Q).const_smul 2)) ((ha.linear s.M).mono (by omega)))
  have hc := deg_solve s.g hw ((hr'.bilinear hh s.Q).const_smul 2)
  unfold degreeBound
  have ha := ha.mono (show α ≤ 10 * (1 + n + steps) by omega)
  exact (hsh.mono (by omega)).prod (ha.prod
    ((((ha.add (hz.mono (by omega))).add (hh.mono (by omega))).add
       (hv.mono (by omega))).add (hc.mono (by omega))))

end Stable

/-! ## Packet, symmetry and continuity calculus -/

variable {P : ℋ Type} [∀ [Cur], TopologicalSpace P] [∀ [Cur], Nonempty P]
variable {a b a' b' : ℝ}

structure Regular (a b : ℝ) (u : ℋ (P → Met)) : Prop where
  packet (p : ℋ P) : Packet a b (u p)
  symm (p : ℋ P) : Ev ((u p).Symm)
  cont : Ev (Continuous u)

structure RegularBg (c : ℋ (P → Cell)) : Prop where
  first : Ev (FirstCountableTopology P)
  bg (p : ℋ P) : Roll.Background (c p)
  cont : Ev (Continuous (fun p => (c p).g))

structure Wind (b : ℝ) (w : ℋ (P → Met)) : Prop where
  cost (p : ℋ P) : Cost 0 b .sup radExp (w p)
  cont : Ev (Continuous w)

namespace Regular

omit [Cut]
variable {u v w : ℋ (P → Met)} {c : ℋ (P → Cell)}

lemma mono (hu : Regular a b u) (ha : a' ≤ a) (hb : b ≤ b') : Regular a' b' u :=
  ⟨fun p => (hu.packet p).mono ha hb, hu.symm, hu.cont⟩

lemma congr (hu : Regular a b u) (he : Ev (∀ p, u p = v p)) : Regular a b v :=
  ⟨fun p => (hu.packet p).congr (he.mono fun h => h p),
    fun p => by evt [he, hu.symm p] with he hs; rwa [← he],
    by evt [he, hu.cont] with he hc; rwa [← funext he]⟩

lemma neg (hu : Regular a b u) : Regular a b (fun p => -u p) :=
  ⟨fun p => (hu.packet p).neg,
    fun p => (hu.symm p).mono fun h x i j => congrArg Neg.neg (h x i j),
    hu.cont.mono fun h => h.neg⟩

lemma add (hu : Regular a b u) (hv : Regular a b v) : Regular a b (fun p => u p + v p) := by
  refine ⟨fun p => (hu.packet p).add (hv.packet p), fun p => ?_, ?_⟩
  · evt [hu.symm p, hv.symm p] with h k
    exact fun x i j => congrArg₂ (·+·) (h x i j) (k x i j)
  · evt [hu.cont, hv.cont] with h k
    exact h.add k

lemma sub (hu : Regular a b u) (hv : Regular a b v) : Regular a b (fun p => u p - v p) := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

lemma smul (hu : Regular a b u) {t : ℋ (P → ℝ)} (ht : ∀ p : ℋ P, N.Modt (t p))
    (hc : Ev (Continuous t)) : Regular a b (fun p => t p • u p) :=
  ⟨fun p => (hu.packet p).smul (ht p),
    fun p => (hu.symm p).mono fun h x i j => congrArg (t p * ·) (h x i j),
    (hc.and hu.cont).mono fun h => h.1.smul h.2⟩

lemma const_smul (hu : Regular a b u) (t : ℝ) : Regular a b (fun p => t • u p) :=
  hu.smul (fun _ => (N.const_bd _).modt) (Ev.all continuous_const)

lemma sum {I : ℋ Type} [∀ [Cur], Nonempty I] {f : ℋ (I → P → Met)} {s : ℋ (Finset I)}
    (hs : N.Modt (Nat.cast (R := ℝ) s.card))
    (hf : ∀ i : ℋ I, Ev (i ∈ s) → Regular a b (f i)) :
    Regular a b (fun p => ∑ i ∈ s, f i p) := by
  refine ⟨fun p => Packet.finsetSum hs (fun i hi => (hf i hi).packet p), fun p => ?_, ?_⟩
  · have h : Ev (∀ i ∈ s, (f i p).Symm) :=
      Ev.forall_dep.mpr fun i => Ev.imp_iff.mpr fun hi => (hf i hi).symm p
    evt [h] with h
    intro x i j
    simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl fun k hk => h k hk x i j
  · have h : Ev (∀ i ∈ s, Continuous (f i)) :=
      Ev.forall_dep.mpr fun i => Ev.imp_iff.mpr fun hi => (hf i hi).cont
    exact h.mono fun h => continuous_finsetSum _ h

lemma Q {lo : ℝ} (hu : Regular a b u) (hv : Regular a' 1 v) (hc : RegularBg c)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hl : Lower lo a b a' 1) :
    Regular lo 1 (fun p => Tay.Qop (c p).g (u p) (v p)) :=
  ⟨fun p => ((hu.packet p).Qop (hv.packet p) (hc.bg p) hb (by price) hl).mono le_rfl (by price),
    fun p => (hc.bg p).sym_verts.mono fun h => h.Q_symm _ _,
    continuous_Qop hc.bg hc.cont hu.packet hu.cont hv.packet hv.cont⟩

lemma Q0 (hu : Regular 0 1 u) (hv : Regular 0 1 v) (hc : RegularBg c) :
    Regular 0 1 (fun p => Tay.Qop (c p).g (u p) (v p)) :=
  hu.Q hv hc (by price) le_rfl (.inl le_rfl)

lemma T (hw : ∀ p : ℋ P, Packet 0 1 (w p)) (hw' : Ev (Continuous w))
    (hu : Regular 0 1 u) (hv : Regular 0 1 v) (hc : RegularBg c) :
    Regular 0 1 (fun p => Tay.Top (c p).g (w p) (u p) (v p)) :=
  ⟨fun p => ((hw p).Top (hu.packet p) (hv.packet p) (hc.bg p)
      (by price) (by price) (by price) (.inl le_rfl)).mono le_rfl (by price),
    fun p => (hc.bg p).sym_verts.mono fun h => h.T_symm _ _ _,
    continuous_Top hc.bg hc.cont hw hw' hu.packet hu.cont hv.packet hv.cont⟩

lemma quad (hu : Regular 0 1 u) (hc : RegularBg c) (hw : Wind Iexp w) :
    Regular 0 1 (fun p => Qw (c p).g (w p) (u p) (u p)) :=
  (hu.Q0 hu hc).add ((T (fun p => (hw.cost p).packet.mono le_rfl I_bounds.2.le)
    hw.cont hu hu hc).const_smul 3)

lemma low (hu : Regular a b u) (hp : Ev (FirstCountableTopology P)) (i : ℝ) (hi : 0 ≤ i) :
    Regular a (min b i) (fun p => DSS.loPass (freq ^ i) (u p)) :=
  have ht := Ev.all (Real.one_le_rpow one_lt_freq.le hi)
  ⟨fun p => (hu.packet p).loPass ht (N.pow_mag i),
    fun p => (hu.packet p).loPass_symm (hu.symm p) ht,
    continuous_loPass hp ht hu.packet hu.cont⟩

lemma some_cost {z : ℋ Met} (hz : Packet a b z) :
    ∃ e, Cost a b .slice e z :=
  hz.bd.imp fun _ h => (Cost.sup_iff.mpr ⟨hz, h⟩).toSlice

lemma piece (hu : Regular 0 1 u) (hp : Ev (FirstCountableTopology P))
    {k : ℋ ℕ} {i : ℝ} (l : Level k i) :
    Regular i i (fun p => DSS.dyPass k (u p)) := by
  refine ⟨fun p => ?_, fun p => (hu.packet p).dyPass_symm (hu.symm p) k,
    continuous_dyPass hp k hu.packet hu.cont⟩
  obtain ⟨_, h⟩ := some_cost (hu.packet p)
  exact Cost.packet (l.dy h (.const _) (.const _))

lemma solve {i : ℝ} (hu : Regular i i u) (hc : RegularBg c) (hw : Wind b w)
    (hb : 0 ≤ b) (h : b < i) (hi : 0.46 ≤ i) (hi' : i ≤ 1) :
    Regular i i (fun p => solveW (c p).g (w p) (u p)) := by
  have hp (p : ℋ P) : Packet 0 2 (u p) := (hu.packet p).mono (by price) (by price)
  have hs := (SolidFam.Q hc.bg hc.cont
    (fun p => (hw.cost p).packet.mono le_rfl (by price)) hw.cont).pert hc.bg hc.cont hc.first steps
  simp only [solveW, LinearMap.neg_apply]
  refine neg ⟨fun p => ?_, fun p => (hs.solid p).symm (hp p) (hu.symm p), hs.cont hp hu.cont⟩
  obtain ⟨_, hf⟩ := some_cost (hu.packet p)
  have hl := Light.Q (hc.bg p) (Boost.fixed hb Unit (hw.cost p)) h hi hi'
  exact (hf.pert (K := (2:ℝ) • Tay.Qop (c p).g (w p)) (hc.bg p) hl (by decide) steps).packet

lemma swept (hu : Regular 0 1 u) (hc : RegularBg c) (hw : Wind 0.39 w) :
    Regular 0.46 1 (fun p => sweep (c p).g (w p) (u p)) := by
  simp only [sweep, LinearMap.sum_apply]
  refine sum highSet_card.modt fun k hk => ?_
  obtain ⟨i, l⟩ := high_exists hk
  exact ((hu.piece hc.first l).solve hc hw (by price) (by price [l.lo]) l.lo l.hi).mono l.lo l.hi

end Regular

/-! ## Families of scenes -/

structure Family (q : ℋ (X 4 → Set Inlet)) (s : ℋ (X 4 → Scene J)) : Prop where
  admits : Admits (fun v => (s v).g) q
  data (v : ℋ (X 4)) : Ev (v ∈ cube) → Data (q v) (s v)
  cont : Ev (ContinuousOn (fun v => (s v).g) cube)
  stable : Radiation.Stable q (fun v => (s v).F)
  mass : ∃ b : ℋ (X 4 → Mass.Box), Mass.Family b (fun v => (s v).M)

variable {q : ℋ (X 4 → Set Inlet)} {s : ℋ (X 4 → Scene J)}

lemma Family.identities (f : Family q s) : Ev (∀ v ∈ cube, (s v).Formulas) := by
  refine Ev.forall_dep.mpr fun v => Ev.imp_iff.mpr fun hv => ?_
  have d := f.data v hv
  have : ∀ [Cur], Nonempty ↥(q v) := @d.nonempty
  evt [d.bg.sym_verts, d.z_comm] with hs hz
  exact formulas _ hs hz

/-- Parametrize macro-input pairs and noises in a large ball by an auxiliary
space, for packet regularity and continuity. -/
structure Inputs (s : ℋ (X 4 → Scene J)) (q : ℋ (X 4 → Set Inlet))
    (vp : ℋ (P → ↥(inletGraph q))) (x : ℋ (P → J → ℝ)) : Prop
    extends Family q s where
  first : Ev (FirstCountableTopology P)
  zone : Ev (∀ t, ‖x t‖ < freq)
  cvp : Ev (Continuous vp)
  cx : Ev (Continuous x)

namespace Inputs
variable {vp : ℋ (P → ↥(inletGraph q))} {x : ℋ (P → J → ℝ)}
local notation "v" => (fun t => Prod.fst (Subtype.val (vp t)))
local notation "p" => (fun t => Prod.snd (Subtype.val (vp t)))

variable (h : Inputs s q vp x)
include h

lemma cv : Ev (Continuous v) :=
  h.cvp.mono fun h => (continuous_subtype_val.comp h).fst

lemma cp : Ev (Continuous p) :=
  h.cvp.mono fun h => (continuous_subtype_val.comp h).snd

lemma at_point (t : ℋ P) : Data (q (v t)) (s (v t)) :=
  h.data _ (Ev.all (vp t).2.1)

lemma bg : RegularBg (fun t => (s (v t)).c) :=
  ⟨h.first, fun t => (h.at_point t).bg,
    by evt [h.cont, h.cv] with hc hv; exact hc.comp_continuous hv (fun t => (vp t).2.1)⟩

lemma card : N.Modt (Nat.cast (R := ℝ) (Finset.univ (α := J)).card) :=
  (h.at_point Classical.ofNonempty).card.modt

lemma formulas : Ev (∀ t, (s (v t)).Formulas) :=
  h.toFamily.identities.mono fun hf t => hf _ (vp t).2.1

lemma feed (t : ℋ P) : Feeds (s (v t)).g (p t) :=
  (h.at_point t).feed ⟨p t, (vp t).2.2⟩

lemma wide : Wind Iexp (fun t => base (p t)) :=
  ⟨fun t => (h.feed t).base, h.cp.mono fun hp => continuous_base.comp hp⟩

lemma thin : Wind 0.39 (fun t => outer (p t)) :=
  ⟨fun t => (h.feed t).baseAt (by price) (by unfold Uexp; price),
    h.cp.mono fun hp => (continuous_baseAt _).comp hp⟩

lemma radiation_A (j : ℋ J) :
    Regular 0 1 (fun t => (s (v t)).F.A (p t) j) := by
  constructor
  · intro t
    exact ((h.at_point t).law.Apos.packet ⟨p t, (vp t).2.2⟩ j ()).mono (by price) le_rfl
  · exact fun t => h.stable.sym.mono fun hs => (hs _ (vp t).2.1 _ _).1
  · evt [h.stable.cont, h.cvp] with hc hv
    exact (continuous_apply j).comp (hc.comp hv)

lemma noise (j : ℋ J) {f : ℋ (P → Met)} (hf : Regular a b f) :
    Regular a b (fun t => x t j • f t) := by
  refine hf.smul (fun t => ?_) (h.cx.mono fun hx => (continuous_apply j).comp hx)
  have hd : N.g.Dom (x t j) N.val :=
    Gauge.Dom.of_le (h.zone.mono fun hx => (norm_le_pi_norm _ _).trans
      ((hx _).le.trans (le_abs_self _)))
  dominance only [hd]

lemma firstWave : Regular 0 1 (fun t => (s (v t)).A (p t) (x t)) :=
  Regular.sum h.card fun j _ => h.noise j (h.radiation_A j)

lemma shadow : Regular 0 1 (fun t => (s (v t)).shadow (x t)) := by
  have hq := h.admits
  have h0 : Inputs s q (fun t => ⟨(v t, 0), (vp t).2.1, hq.zero _⟩) x :=
    { h with cvp := h.cv.mono fun hv => (hv.prodMk continuous_const).subtype_mk _ }
  exact h0.firstWave.smul (t := fun _ => freq)
    (fun _ => N.val_mag.bd.modt) (Ev.all continuous_const)

lemma quadratic : Regular 0.46 1 (fun t => (s (v t)).Z (p t) (x t)) := by
  have hd : Regular 0 1 (fun t => ∑ j, Qw (s (v t)).g (base (p t))
      ((s (v t)).F.A (p t) j) ((s (v t)).F.A (p t) j)) :=
    Regular.sum h.card fun j _ => (h.radiation_A j).quad h.bg h.wide
  exact (((h.firstWave.quad h.bg h.wide).sub hd).swept h.bg h.thin).congr
    (h.formulas.mono fun hf t => ((hf t).z _ _).symm)

lemma insert : Regular 0.46 Iexp (fun t => (s (v t)).r (p t) (x t)) :=
  (h.quadratic.low h.first Iexp (by price [I_bounds])).mono le_rfl (min_le_right ..)

lemma radiation_B (j : ℋ J) :
    Regular 1 1 (fun t => (s (v t)).F.B (p t) j ((s (v t)).r (p t) (x t))) := by
  constructor
  · intro t
    exact (h.at_point t).law.Bpacket ⟨p t, (vp t).2.2⟩ j _ (h.insert.packet t)
  · exact fun t => h.stable.sym.mono fun hs => (hs _ (vp t).2.1 _ _).2 _
  · exact (h.stable.contB vp _ h.first (h.cvp.and h.insert.cont) h.insert.packet).mono fun h => h j

lemma cubic : Regular 1 1 (fun t => (s (v t)).H (p t) (x t)) := by
  have hf : Regular 1 1 (fun t => ∑ j,
      x t j • (s (v t)).F.B (p t) j ((s (v t)).r (p t) (x t))) :=
    Regular.sum h.card fun j _ => h.noise j (h.radiation_B j)
  exact hf.congr (h.formulas.mono fun hf t => ((hf t).h _ _).symm)

lemma correction : Regular 1 1 (fun t => (s (v t)).W (p t) (x t)) := by
  have hr : Regular 0 0.56 (fun t => (s (v t)).rStar (p t) (x t)) :=
    (h.insert.low h.first _ (by price)).mono (by price) (min_le_right ..)
  exact ((hr.Q h.cubic h.bg (by price) (by price) lower_star).const_smul 2).solve
    h.bg h.wide (by price [I_bounds]) I_bounds.2 (by price) le_rfl

lemma mass_A : Regular 0 1 (fun t => (s (v t)).M ((s (v t)).A (p t) (x t))) := by
  obtain ⟨_, hm⟩ := h.mass
  have hv : Ev (∀ t, v t ∈ cube) := Ev.all fun t => (vp t).2.1
  have ha := h.firstWave
  have hp (t : ℋ P) : Ev (v t ∈ cube) := hv.mono fun h => h t
  exact ⟨fun t => (hm.rep (hp t)).packet (hm.good (hp t)) (ha.packet t),
    fun t => (hm.rep (hp t)).symm (hm.good (hp t)) (ha.packet t),
    hm.continuous h.first (h.cv.and ha.cont) hv ha.packet⟩

lemma residual : Regular 0.46 1 (fun t => (s (v t)).V (p t) (x t)) := by
  have ha := h.firstWave
  have ht := Regular.T ha.packet ha.cont ha ha h.bg
  have hq := ha.Q0 ((h.quadratic.sub (h.insert.mono le_rfl I_bounds.2.le)).mono
    (by price) le_rfl) h.bg
  exact (((ht.add (hq.const_smul 2)).sub h.mass_A).swept h.bg h.thin).congr
    (h.formulas.mono fun hf t => ((hf t).v _ _).symm)

lemma wave : Regular 0 1 (fun t => (s (v t)).wave (p t) (x t)) :=
  (((h.firstWave.add (h.quadratic.mono (by price) le_rfl)).add (h.cubic.mono (by price) le_rfl)).add
    (h.residual.mono (by price) le_rfl)).add (h.correction.mono (by price) le_rfl)

end Inputs

end Family

omit [Run] [Cut] in
lemma lift_mem {α : ℋ Type} {E : ℋ (Set α)} [∀ [Cur], Nonempty ↥E] {p : ℋ α}
    (hp : Ev (p ∈ E)) : ∃ t : ℋ (↥E), Ev (t.val = p) :=
  (Ev.exists_dep (r := fun t : ↥E => t.val = p)).mp (hp.mono fun h => ⟨⟨_, h⟩, rfl⟩)

lemma transfer {v : ℋ (X 4)} {b : ℋ Script} {p p' : ℋ Inlet}
    (h : Works v b p) (he : Ev (p = p')) : Works v b p' where
  wave := h.wave.congr (he.mono fun e => by rw [e])
  cap := h.cap.congr (he.mono fun e => by rw [e])
  line := h.line
  shadow := h.shadow
  match_a := h.match_a.imp fun _ ⟨hn, hc⟩ => ⟨hn, hc.congr (he.mono fun e => by rw [e])⟩
  tail := h.tail.congr (he.mono fun e => by rw [e])

-- end internal

/-- Combining realization with a proof that the realized estimates suffice. -/
public theorem raw {q : ℋ (X 4 → Set Inlet)} {s : ℋ (X 4 → Scene J)}
    (hq : Admits (fun v => (s v).g) q)
    (hs : ∀ v : ℋ (X 4), Ev (v ∈ cube) → Data (q v) (s v))
    (hc : Ev (ContinuousOn (fun v => (s v).g) cube))
    (hf : Radiation.Stable q (fun v => (s v).F))
    {b : ℋ (X 4 → Mass.Box)} (hm : Mass.Family b (fun v => (s v).M))
    (hw : ∀ v : ℋ (X 4), Ev (v ∈ cube) →
      ∀ᶠ (x : ℋ (J → ℝ)) in safe N J, ∀ p : ℋ (↥(q v)),
        Win (s v) x p → Works v ((s v).script x) p) :
    ∃ n : ℕ, Raw q J n (fun v => (s v).script) := /-impl-/ by
  have f : Family q s := ⟨hq, hs, hc, hf, _, hm⟩
  obtain ⟨n, hd⟩ := f.stable.deg
  let D : ℋ Type := ↥(inletGraph q ×ˢ {x : J → ℝ | ‖x‖ < freq})
  have : ∀ [Cur], Nonempty D := fun {_} =>
    ⟨⟨((0, 0), 0), ⟨by simp [cube], hq.zero _⟩, by simpa using zero_lt_one.trans one_lt_freq⟩⟩
  have h : Inputs s q (fun t : D => ⟨t.1.1, t.2.1⟩) (fun t => t.1.2) := by
    refine ⟨f, ?_, Ev.all (fun t => t.2.2),
      Ev.all (continuous_subtype_val.fst.subtype_mk _),
      Ev.all continuous_subtype_val.snd⟩
    evt [f.admits.metrizable] with hm
    have := hm.toPseudoMetrizableSpace.firstCountableTopology
    exact (Homeomorph.Set.prod _ _).isEmbedding.firstCountableTopology
  have hs := h.shadow
  have ha := h.firstWave
  have hy := h.wave
  dsimp only at hs ha hy
  refine ⟨degreeBound n, ?_, ?_, ?_, ?_, ?_⟩
  · evt [hd, f.identities] with d i
    intro v hv x
    exact polynomial _ (i v hv) (d v hv).1 (d v hv).2 .id (.const x)
  · evt [hd, f.identities] with d i
    intro v hv p _
    exact polynomial _ (i v hv) (d v hv).1 (d v hv).2 (.const p) .id
  · evt [hs.cont, ha.cont, hy.cont] with cs ca cy
    exact continuousOn_iff_continuous_domRestrict.mpr (cs.prodMk (ca.prodMk cy))
  · intro v x p hv hx hp
    obtain ⟨t, ht⟩ : ∃ t : ℋ D, Ev (t.1 = ((v, p), x)) := lift_mem ((hv.and hp).and hx)
    refine ⟨(hs.packet t).congr ?_, (ha.packet t).congr ?_, (hy.packet t).congr ?_, ?_⟩
    · exact ht.mono fun h => by rw [h]; rfl
    · exact ht.mono fun h => by rw [h]; rfl
    · exact ht.mono fun h => by rw [h]; rfl
    · evt [hs.symm t, ha.symm t, hy.symm t, ht] with h₁ h₂ h₃ he
      rw [he] at h₁ h₂ h₃
      exact ⟨h₁, h₂, h₃⟩
  · intro v hv
    have d := f.data v hv
    filter_upwards [hw v hv, d.win] with x w h
    intro p hp
    have : ∀ [Cur], Nonempty ↥(q v) := @d.nonempty
    obtain ⟨p', he⟩ := lift_mem hp
    exact transfer (w p' (h p')) he

end Scene

end First.Stat

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
