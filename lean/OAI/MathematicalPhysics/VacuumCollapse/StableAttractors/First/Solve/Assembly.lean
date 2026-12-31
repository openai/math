module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.Peak
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.Score
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.Lift
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcSat
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcSaturation
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpillover
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CycleFrameScale
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.Concert
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev

/-!
# Assembling the solver; linear applications

* `challenge`: how to attain `Stage` (level-zero coercivity).
* In that setup we already have boosted coercivity (Concert),
  so get a linear solver (`Stage.pass`) including stationary
  case, and produce a score (`Stage.scored`) for further operations
  in [V] D.
* For the nonlinear solver see Solver; for choosing multipliers
  continuously see Label.

See also Peak (context).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve

set_option autoImplicit false

-- Price notation: ¤ and ¤[hs] for price only (optional ¤{ids} to unfold).

open scoped Budget

noncomputable section

open Red
open scoped FastGear

open Filter

variable {n m : ℕ} {v : Bool} {I : Set ℝ} {s : ℝ}
variable {k : ℋ ℕ} {a : ℋ Anchor} {x : ℋ Cell} {p : ℋ Coat} {L : ℋ LiftOp} {f : ℋ Met}

/-! ## Assembling level zero -/

public lemma thicken {J X : Type} {l : Filter X} [l.IsCountablyGenerated]
    {P : (ℋ J) → Prop} {q : ℋ (J → Prop)}
    (x : ℋ (J → X)) (sat : Sat P)
    (h : ∀ j : ℋ J, P j → Follows (x j) l → Ev (q j)) :
    ∃ S ∈ l, ∀ j : ℋ J, P j → Ev (x j ∈ S) → Ev (q j) := by
  obtain ⟨S, s, b⟩ := Spillover.uniform_sat x (fun j => P j → Ev (q j))
    ((sat.and (Sat.ev (fun j => ¬ q j))).iff fun _ => by rw [Classical.not_imp, Ev.not_iff])
    (fun j c p => h j p c)
  exact ⟨S, s, fun j p e => b j e p⟩

lemma family_cost {J : Type} {P : (ℋ J) → Prop} {q : ℋ (ℝ → J → Prop)}
    (sat : Sat P) (h : ∀ d : ℋ ℝ, Huge d → ∀ j : ℋ J, P j → Ev (q d j)) :
    ∃ C > (0 : ℝ), ∀ j : ℋ J, P j → Ev (q C j) := by
  obtain ⟨S, s, b⟩ := thicken (l := atTop) (q := fun z : ℝ × J => q z.1 z.2)
    Prod.fst (sat.comp Prod.snd) fun z p c => h _ (tendsto_atTop.mp c) _ p
  obtain ⟨C, c, t⟩ := ((eventually_gt_atTop 0).and (eventually_mem_set.mpr s)).exists
  exact ⟨C, c, fun j p => b (C, j) p (Ev.all t)⟩

/-- Two costs to cover: high prescription energy modulo lower norm;
local response versus actual reduction (the `w` is low target). -/
def BaseCost (k : ℕ) (v : Bool) (a : Anchor) (x : Cell) (p : Coat) (C : ℝ) : Prop :=
  ∀ f : Met, Test k f →
    1 / C * Mn k 0 f ^ 2 ≤ pairLin k f (edge k v a x p f) + C * Mn k (-1) f ^ 2 ∧
    ∀ u : Frame, u.Allowed v a.e → Gear.Has k 21 u →
    ∀ w d, Gear.Bd k 0 ((fill a.ref x).response a.g u - (w, 0)) d →
      pairLin k f w - pairLin k f (linT k v a x u.cell) ≤ C * (Mn k 0 f * d)

lemma Peak.baseCost (h : Peak n v I k a x p) {C : ℋ ℝ} (hc : Huge C) :
    Ev (BaseCost k v a x p C) := by
  refine Ev.forall_imp.mpr fun f hf => Ev.and_iff.mpr ⟨?_, ?_⟩
  · have e := (h.edge_leak h.zero ¤[h.altitude] (-1)).loss hc
    evt [e, h.lab_zero, hf] with e z hf
    have u := e f hf
    unfold Coat.hear at u
    rwa [z f hf] at u
  · refine Ev.forall_imp.mpr fun u r => Ev.imp_iff.mpr fun hu =>
      Ev.forall_iff.mpr fun w => Ev.forall_imp.mpr fun d e => ?_
    have g : Gear.O k 0 ((fill a.ref x).response a.g u - (w, 0)) d := Gear.pace_big e
    have t := h.toFleet.lower (j := 20 + 1) ¤ ¤[h.altitude]
    have i := inputs (m := 20) (r.mono And.left) (hu.mono fun g => g.fst) ¤
    have b := (t.gap_lin le_rfl i (hu.mono fun g => g.lower ¤) r
      (g.snd.congr (Ev.all (sub_zero _)))).2
    have l : Gear.O k 0 (w - dT a.ref x u.cell) d := (b.trans g.fst).flip
    have m := Gear.big_norm (hf.mono fun f => (f 0).2)
    evt [hc.bound (pair_dom m l ¤)
      ((m.nn.and l.nn).mono fun t => mul_nonneg t.1 t.2), t.entry, i] with b r i
    rw [linT_eq r i, ← map_sub]
    exact (le_abs_self _).trans b

/-- Given a (type-definable) family of peaks, issue a uniform low-frequency
challenge: it is enough to realize D times the atom operator to precision ε
as a local response, whatever the cost of doing so. -/
public theorem challenge {J : Type} {P : (ℋ J) → Prop}
    (k : ℋ (J → ℕ)) (a : ℋ (J → Anchor)) (x : ℋ (J → Cell)) (p : ℋ (J → Coat))
    (sat : Sat P) (pk : ∀ j : ℋ J, P j → Peak n v I (k j) (a j) (x j) (p j)) :
    ∃ (A : Atom.Choir) (D : ℝ), ∃ ε > (0 : ℝ), ∃ c > (0 : ℝ),
      ∀ j : ℋ J, P j →
      ∀ L : ℋ LiftOp, Load n v (k j) (a j).e L →
        Ev (Lift.Cert A D ε (k j) (fill (a j).ref (x j)) (a j).g L) →
        Ev (Loud (k j) 0 id (opLin (k j) v (a j) (x j) (p j) L) c) := by
  obtain ⟨C, c, t⟩ := family_cost (q := fun D j => BaseCost (k j) v (a j) (x j) (p j) D)
    sat (fun _ d j hj => (pk j hj).baseCost d)
  let r := 1 / C / 3
  have rp : 0 < r := by unfold r; positivity
  obtain ⟨A, D, g⟩ := absorb rp c (show (-1 : ℝ) < 0 from ¤)
  refine ⟨A, D, r / C, div_pos rp c, r, rp, fun j hj L l cert =>
    Ev.forall_imp.mpr fun f hf => ?_⟩
  have h := pk j hj
  obtain ⟨b, w⟩ := l f (hf.mono fun f => (f 0).2)
  evt [t j hj, cert, b, (w.lower (show (21 : ℝ) ≤ n from ¤[h.altitude])).has, hf,
    h.pos] with t cert b w hf hk
  rw [id_eq, opLin_split, map_add]
  have z := (t f hf).2 _ b w _ _ (cert f (hf 0).2)
  rw [map_smul, smul_eq_mul, pairLin_eq (hf 0).2 ((A.test_proj hk _ 0).2),
    A.pair_proj hk (hf 0).2] at z
  rw [show ∀ x : ℝ, C * (x * (r / C * x)) = r * x ^ 2 from fun x => by field_simp] at z
  unfold r at g z ⊢
  linarith only [(t f hf).1, z, g _ hk f hf]

/-- Convexity of the coercivity estimate as a condition on the low
lift, for gluing. -/
public theorem convex_loud (k : ℕ) (v : Bool) (a : Anchor) (x : Cell) (p : Coat)
    (s : ℝ) (B : Met → Met) (c : ℝ) :
    Convex ℝ {L | Loud k s B (opLin k v a x p L) c} := by
  intro L h M g y z hy hz e f hf
  let ℓ := (pairLin k (B f)).comp (linT k v a x)
  have cv := (convex_halfSpace_ge ℓ.isLinear (c * Mn k s f ^ 2)).translate_preimage_right
    (lead k p f)
  exact cv (x := (L f).cell) (y := (M f).cell) (h f hf) (g f hf) hy hz e

/-! ## Linear solver -/

/-- Two-sided on respective domains (but `F` needn't preserve level `m`). -/
structure Inverse (k m : ℕ) (I : Set ℝ) (F : Met →ₗ[ℝ] Met) (C : ℝ) (V : Met →ₗ[ℝ] Met) :
    Prop where
  cancel (f : Met) : Has k m f → V (F f) = f
  solve (w : Met) : Has k m w → Has k m (V w) ∧ F (V w) = w ∧
    ∀ j : ℕ, j ≤ m → (j : ℝ) ∈ I → Mn k j (V w) ≤ C * Mn k j w

lemma invert {k : ℕ} {F : Met →ₗ[ℝ] Met} {C : ℝ} (hk : 0 < k) (lo : 10 ≤ m)
    (zero : 0 ∈ I) (top : (m : ℝ) ∈ I) (c : 0 < C)
    (h : FLip k m F)
    (t : ∀ j : ℕ, j ≤ m → (j : ℝ) ∈ I → ∃ B R, Tune k j B R C ∧ Loud k j B F (1 / C)) :
    ∃ V, Inverse k m I F (C * C) V := by
  have b (j : ℕ) (l : j < m) (s : (j : ℝ) ∈ I) (y : Met) (hy : Has k m y) :
      Mn k j y ≤ C * C * Mn k j (F y) := by
    obtain ⟨_, _, r, g⟩ := t _ l.le s
    exact g.prior ¤[l] c h r.clear.toPairBd hy
  -- Injective at level m, by the level-zero estimate.
  let S : Submodule ℝ Met := {
    carrier := {f | Has k m f}, zero_mem' := has_zero
    add_mem' := Has.add, smul_mem' := fun _ _ h => h.smul _ }
  let A := F.comp S.subtype
  have i : LinearMap.ker A = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨f, hf : Has k m _⟩ (e : F f = 0)
    have z := b 0 ¤[lo] (by rwa [Nat.cast_zero]) _ hf
    rw [e, Mn, Mn, Gear.norm_zero, mul_zero] at z
    exact Subtype.ext (((hf.2.lower ¤).norm_eq_zero hk).mp (le_antisymm z (Gear.norm_nonneg ..)))
  let V := S.subtype.comp A.leftInverse
  have cancel f (hf : Has k m f) : V (F f) = f :=
    congrArg Subtype.val (A.leftInverse_apply_of_inj i ⟨f, hf⟩)
  refine ⟨V, cancel, fun w hw => ?_⟩
  obtain ⟨_, _, r, g⟩ := t _ le_rfl top
  obtain ⟨f, hf, rfl, est⟩ := g.solve hk ¤[lo] c h r.clear r.sep r.reg hw
  rw [cancel f hf]
  refine ⟨hf, rfl, fun j l s => ?_⟩
  rcases l.eq_or_lt with rfl | l
  · exact est
  · exact b j l s f hf

namespace Stage

lemma flight (h : Stage n v I k a x p L) (hf : Ev (Has k 20 f)) :
    Ev (Input 20 k v a.e (route k p L f)) :=
  inputs (route_valid h.toCrest h.low hf) (route_reg h.toCrest h.low hf le_rfl ¤[h.altitude]) ¤

lemma flights (h : Stage n v I k a x p L) (lo : 20 ≤ s) :
    Ev (∀ f, Has k s f → Input 20 k v a.e (route k p L f)) :=
  Ev.forall_imp.mpr fun _ hf => h.flight (hf.mono fun f => f.lower lo)

lemma lift_cost (h : Stage n v I k a x p L) (lo : 20 ≤ m) (hi : m + 1 ≤ n)
    {D : ℋ ℝ} (d : Huge D) :
    Ev (∀ f, Has k m f → Has k (m - 1) (opLin k v a x p L f) ∧
      Mn k (m - 1) (opLin k v a x p L f) ≤ D * Mn k m f) := by
  refine Ev.forall_imp.mpr fun f hf => ?_
  have sm := hf.mono fun f => f.lower (show (20 : ℝ) ≤ m from ¤[lo])
  have g := h.flight sm
  have w := h.push lo hi (g.mono Input.allowed)
    (route_bound h.toCrest h.low sm (Gear.big_norm (hf.mono fun f => f.2)) ¤ ¤[hi])
  evt [h.entry21 ¤[h.altitude], g, d.apply w] with t i b
  refine ⟨⟨?_, b.1⟩, b.2⟩
  rw [opLin_eq, linT_eq t i]
  exact t.dT_symm le_rfl i

lemma fLip (h : Stage n v I k a x p L) (hm : Active n I m) :
    Ev (FLip k m (opLin k v a x p L)) := by
  obtain ⟨lo, hi, _⟩ := hm
  have d := huge_index
  evt [h.lift_cost (m := m) ¤[lo] ¤[hi] d, h.lift_cost le_rfl ¤[hi] d, d 0] with r u c
  refine ⟨fun _ hf => (r _ hf).1, ↑Cur.n, fun f g hf hg => ?_⟩
  have t := hf.sub hg
  rw [← map_sub]
  obtain ⟨q, b⟩ := u _ (t.lower ¤[lo])
  exact ⟨(r _ t).2, (q.2.norm_lower ¤).trans (b.trans
    (mul_le_mul_of_nonneg_left ((t.2.lower ¤).norm_lower ¤[lo]) c))⟩

lemma inverse (h : Stage n v I k a x p L) (hm : Active n I m) :
    ∃ C > (0 : ℝ), ∃ V : ℋ (Met →ₗ[ℝ] Met), Ev (Inverse k m I (opLin k v a x p L) C V) := by
  obtain ⟨_, _, _, C, c, g⟩ := h.concert
  have lo := hm.lo
  have hi := hm.hi
  have zero := h.zero
  refine ⟨_, mul_pos c c, Ev.exists_iff.mp ?_⟩
  evt [g, h.pos, h.fLip hm] with g hk hl
  exact invert hk ¤[lo] zero hm.key c hl fun j l s =>
    ⟨_, _, (g _ s).1, (g _ s).2 ¤[l, hi]⟩

end Stage

section

variable {k : ℕ} {a : Anchor} {x : Cell} {p : Coat} {L : LiftOp}
  {C : ℝ} {V : Met →ₗ[ℝ] Met}

lemma Inverse.css (h : Inverse k m I (opLin k v a x p L) C V) (r : Entry 21 k v a x)
    (ha : Gear.CSS a.g) (hx : Gear.CSS x)
    (b : ∀ f, Has k m f → Input 20 k v a.e (route k p L f))
    (e : ∀ f, Has k m f → ∀ t, 0 < t → route k p L (Gear.scale t f) = Gear.scale t (route k p L f))
    (w : Met) (hw : Has k m w) (cw : Gear.CSS w) :
    Gear.CSS (linFill k v a x (route k p L (V w))) := by
  intro t ht
  obtain ⟨g, z, _⟩ := h.solve _ hw
  have q : Has k m (Gear.scale t (V w)) := ⟨g.1.scale _, g.2.scale ht⟩
  have u := b _ g
  have d := r.scale_dfill le_rfl u ha _ ht
  rw [hx _ ht, ← e _ g _ ht] at d
  have i := r.scale_fill ha _ ht
  rw [hx _ ht] at i
  rw [linFill_eq r u, ← d]
  -- Enough that the inverse preserves CSS. Check the scaled
  -- preimage, using equivariance of response.
  suffices Gear.scale t (V w) = V w by rw [this]
  suffices opLin k v a x p L (Gear.scale t (V w)) = w from
    (h.cancel _ q).symm.trans (congrArg V this)
  have y := Frame.response_scale (u := fill a.ref x) (g₀ := a.g)
    (v := dfill a.ref x (route k p L (V w))) ht
  rw [← d, ← i, ha _ ht, r.response le_rfl (b _ q), r.response le_rfl u,
    ← linT_eq r (b _ q), ← linT_eq r u, ← opLin_eq, ← opLin_eq, z] at y
  exact (congrArg Prod.fst y).trans (cw t ht)

end

lemma Stage.return (h : Stage n v I k a x p L) (hm : Active n I m) {C : ℝ} (c : 0 < C)
    {V : ℋ (Met →ₗ[ℝ] Met)} (r : Ev (Inverse k m I (opLin k v a x p L) C V))
    {M : ℋ ℝ} (d : Huge M) (w : ℋ Met) (hw : Ev (Has k m w)) :
    Ev (Passage v I k m a x w M (linFill k v a x (route k p L (V w)))) := by
  let y : ℋ Cell := route k p L (V w)
  obtain ⟨lo, hi, _⟩ := hm
  have hf := (r.and hw).mono fun t => (t.1.solve _ t.2).1
  have sm := hf.mono fun f => f.lower (show (20 : ℝ) ≤ m from ¤[lo])
  have b := h.flight sm
  have bd : Ev (∀ j : ℕ, j ≤ m ∧ (j : ℝ) ∈ I →
      Gear.Bd k j (linFill k v a x y) (M * Mn k j w) ∧
      Gear.Bd k (j + 1) y.g (M * Mn k j w)) := by
    have fin : Set.Finite {j : ℕ | j ≤ m ∧ (j : ℝ) ∈ I} :=
      (Set.finite_Iic m).subset fun _ b => b.1
    apply (Ev.forall_mem_finite fin).mpr
    rintro j ⟨l, s⟩
    have g : Gear.O k j (V w) (Mn k j w) := by
      refine ⟨C, c, ?_⟩
      evt [r, hw, hf]
      exact ⟨hf.2.lower ¤[l], (r.solve _ hw).2.2 j l s⟩
    have z := route_bound h.toCrest h.low sm g ¤ ¤[l, hi]
    exact (d.apply (h.dfilled ¤[lo] ¤[hi] (b.mono Input.allowed)
      (route_reg h.toCrest h.low hf ¤[lo] ¤[hi]) l z)).and (d.apply z.fst)
  evt [bd, r, hw, b, h.entry21 ¤[h.altitude]] with bd r hw i t
  rw [linFill_eq t i] at bd ⊢
  have e : dT _ _ y = w := (linT_eq t i).symm.trans (r.solve _ hw).2.1
  -- Metric survives filling unchanged.
  exact ⟨t.dfilled_allowed le_rfl i, fun j l s => bd j ⟨l, s⟩,
    (t.response le_rfl i).trans (congrArg (·, _) e),
    fun z g => (t.conserved le_rfl z i (show D _ _ = _ by rw [e]; exact g)).trans
      (congrArg (·, _) e)⟩

/-- Linear solver: matrix field → residual preimage under
`opLin` → cell via multiplier → frame via linearized filling.
Under stationary hypotheses this map preserves CSS. -/
public theorem Stage.pass (h : Stage n v I k a x p L) (hm : Active n I m) :
    ∃ C : ℝ, 0 < C ∧ ∃ R : ℋ (Met →ₗ[ℝ] Frame),
      Ev (∀ w, Has k m w → Passage v I k m a x w C (R w)) ∧
      (Still I k a p L → Ev (Gear.CSS x) →
        Ev (∀ w, Has k m w → Gear.CSS w → Gear.CSS (R w))) := by
  obtain ⟨C, c, V, r⟩ := h.inverse hm
  let R : ℋ LiftOp := (linFill k v a x).comp ((route k p L).comp V)
  have lo : (20 : ℝ) ≤ m := ¤[hm.lo]
  obtain ⟨M, d, b⟩ : ∃ M > (0 : ℝ), Ev (∀ w, Has k m w →
      Passage v I k m a x w M (R w)) :=
    uniform_cost fun _ d => Ev.forall_imp.mpr (h.return hm c r d)
  refine ⟨M, d, R, b, fun hs hx => ?_⟩
  evt [r, h.flights lo, h.entry21 ¤[h.altitude], route_scale h.toCrest hs,
    hs.css, hx] with r f t a g hx
  exact r.css t g hx f (fun _ l => a _ (l.lower lo))

/-! ## Export for [V] D -/

open Torus (br)

/-- The prescription meets the `Plays` interface at ordinary levels;
any huge sequence covers all required costs. -/
public theorem Stage.scored
    (h : Stage n false I k a x p L) (l : Load n false k lip L)
    {n' : ℕ} (hn' : n' ≤ n)
    {I' : Set ℝ} (hI : I' ⊆ I)
    (hr : ∀ s ∈ I', s + 50 ≤ n) {D : ℋ ℝ} (d : Huge D) :
    Ev (∃ b S R, Plays n' k D x a.ref I' ⟨route k p L, b, S, R⟩) := by
  obtain ⟨α, q, R, t⟩ := h.concertHuge
  have cmd : Ev (∀ f, Has k 30 f → (route k p L f).Allowed false lip ∧
      Gear.Bd k n' (route k p L f).cmd (D * Mn k 0 f)) :=
    Ev.forall_imp.mpr fun _ hf =>
      (route_valid h.toCrest l (hf.mono fun f => f.lower ¤)).and
        (d.apply ((route_cmd l (Gear.big_norm (hf.mono fun f => f.2.lower ¤))).lower ¤[hn']))
  have stages : Ev (∀ s ∈ I',
      Slow n' k (2 * s) D (p.bar s α) ∧
      (∀ z : Loc, z.1 ≠ 0 → br z.2 ^ (2 * s) / D ≤ p.key s z) ∧
      (∀ f, Has k 30 f → Has k s f →
        Gear.Bd k (s + 1) (route k p L f).g (D * Mn k s f) ∧
        Gear.Bd k (s + 2) ((route k p L f).g - DSS.op p.ia f) (D * Mn k s f))) := by
    refine (Ev.forall_mem_finite (h.fin.subset hI)).mpr fun s hs => ?_
    have hi := hr s hs
    have a := hI hs
    refine (slow_cost (h.bar a α) (h.style.mono fun b => b.bar_per a α) n' d).and
      ((h.key_cost a d).and (Ev.forall_imp.mpr fun _ f =>
        Ev.imp_iff.mpr fun g => ?_))
    have y := Gear.big_norm (g.mono fun g => g.2)
    have lo := h.nn a
    have sm := f.mono fun f => f.lower (show (20 : ℝ) ≤ 30 from ¤)
    exact (d.apply (route_bound h.toCrest l sm y lo ¤[hi]).fst).and
      (d.apply (route_lead h.toCrest l sm y lo ¤[hi]))
  have pole := slow_cost h.pole (h.style.mono fun b => b.pole_per) n' d
  have y := h.lift_cost le_rfl ¤[h.altitude] d
  evt [cmd, stages, pole, t D d, h.style, h.pole_cost d, y, h.entry21 ¤[h.altitude],
    h.flights le_rfl] with cmd g b t st r y r' flight

  refine ⟨p.pole, fun s => p.bar s α, R, {
    allowed _ f := (cmd _ f).1
    cmd _ f := (cmd _ f).2
    metric _ _ a f l := ((g _ a).2.2 _ f l).1
    leads _ _ a f l := ((g _ a).2.2 _ f l).2
    coercive := ?_
    sep s a :=
      let u := (t s (hI a)).1
      (u.clear.sep_iff u.reg).mpr u.sep
    reg s a := (t s (hI a)).1.reg
    b_slow := b
    b_odd _ _ h := st.odd h
    b_ne x y := r (x, y)
    S_slow _ a := (g _ a).1
    S_even _ a _ _ := st.bar_even (hI a) α
    S_pos _ a x y h := ((g _ a).2.1 (x, y) h).trans (le_add_of_nonneg_right q)
  }⟩
  intro s hs f hf
  obtain ⟨u, w⟩ := t s (hI hs)
  have l := w (hr s hs) f hf
  rw [pairLin_eq (u.clear.reg hf) (y _ (hf _)).1.2, opLin_eq,
    linT_eq r' (flight _ (hf _))] at l
  exact l

variable {p' : ℋ Coat} {L' : ℋ LiftOp}

public theorem Shift.delta30 {j : ℕ} {d : ℋ ℝ} {b b' g g' : ℋ Met}
    (h : Shift j k p L p' L' d) (hj : 30 ≤ j)
    (pk : Crest I k b g p) (pk' : Crest I k b' g' p')
    {f : ℋ Met} (hf : Ev (Has k 30 f)) :
    Gear.O k 30 ((route k p' L' f).g - (route k p L f).g) (d * Mn k 30 f) ∧
    Gear.O k j ((route k p' L' f).cmd - (route k p L f).cmd) (d * Mn k 30 f) := by
  have u := Gear.big_norm (hf.mono fun f => f.2)
  refine ⟨(h.flight pk pk' (hf.mono fun f => f.lower ¤) u ¤
    ¤ ¤[hj]).fst, (h.lift (u.lower ¤)).fst.snd.congr ?_⟩
  evt []
  change _ = 0 + (L' f).cell.cmd - (0 + (L f).cell.cmd)
  rw [zero_add, zero_add]; rfl

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve
