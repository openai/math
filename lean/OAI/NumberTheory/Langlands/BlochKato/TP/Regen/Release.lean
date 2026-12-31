module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Regen.Circuit
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Nation
public import OAI.NumberTheory.Langlands.BlochKato.TP.Regen.Return
public import OAI.NumberTheory.Langlands.BlochKato.TP.Regen.Recoil
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fare
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fees
import OAI.NumberTheory.Langlands.BlochKato.TP.Riff
import Mathlib.Tactic.Abel

/-!
# Regeneration

Geometry: lay out a row of pencils at later windings, covering the broad
seam at a chip. A wind recurrence on that marked slot matches the
vertical divisibility of the feedback operation. Thus we get true
regeneration.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Regen

open Scale Studio Studio.Fabric CX Filter
open scoped Studio.Slices Studio.RowGrowth

variable {I : Batch} {π : I.Blocks}
variable {q : RowSeq I Nat.Primes} {h : HB I} {S : Finset (Place ℚ)}

-- Tick exported so callers can know the coef condition.
public lemma Splinters.tick (s : Splinters π q h) : Tick S q where
  qp := s.qp
  outside := by
    apply s.good (P := fun r => (FinPlace.ratEquiv.symm r).toPlace ∉ S)
    have inj : Function.Injective (fun q =>
        (FinPlace.ratEquiv.symm q).toPlace) := by
      intro a b hab
      apply FinPlace.ratEquiv.symm.injective
      exact Place.finite.inj hab
    exact (S.finite_toSet.preimage inj.injOn).compl_mem_cofinite

variable {K : Type} [Group K] [TopologicalSpace K]
variable {x y : ℕ} {T : Finset ℕ}

section
variable [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {p : Panel K} {b t : HD I K}

lemma tax_laid : Laid I.all (tax S x : HD I K) := by
  unfold tax
  ultra
  simp

lemma petit_le : (petit S x : HD I K) ≤ tax S x :=
  mark_le_mark.mpr (HP.stamp_mono S (by row_growth []))

lemma cradle (ang : Angle p x y HB.wide T t) (eq : b + mark x wage = t) :
    Cradle p x y T (b - tax S x) := by
  have ht : Cradle p x y T t :=
    ⟨ang.unary, fun i => (ang.bound i).neg,
      fun h j k => ang.watch h j k⟩
  have hb := ht.sub_mark (wage_pico.nano)
  rw [← eq, add_sub_cancel_right] at hb
  refine hb.sub_mark ?_
  rw [HP.width_stamp]
  apply Nano.of_le (by row_growth []) HB.wide_nonneg

end

variable [GalCompact K] [Stabilizers K] [MeasurableSpace K] [BorelSpace K]
  [SecondCountableTopology K] [HasContact K]
variable {p : Panel K} {E : Point} {J : Set (HD I K)}
variable {U P X : Hull E I K}

lemma crosses (use : p.Use U.F) (fan : Fanout p x y T J)
    (nh : 0 ≤ h) (q : RowSeq I Nat.Primes)
    {B : HS I K} {r} (env : Envoy S x y B r) :
    Cross U.F J (chip x q h) (seam x y B) := by
  have tree := fan.tree
  have pin := HP.tagPrime_nonneg (K := K) q nh
  have fresh : y ∉ insert x T := by simp [env.ne.symm, fan.not_y]
  exact {
    left := tree.monic_mark use.loom x pin
    right := tree.monic_leaf use.loom env.ne fresh env.nonneg env.short.turn
    west := (fan.planted env.ne env.nonneg env.short).monic_mark use.loom x pin
    east := (tree.mark_at (Finset.mem_insert_self x T) pin).monic_leaf
      use.loom env.ne fresh env.nonneg env.short.turn
  }

variable [PaletteAPI K]
variable {D ι : Type} {w : Wind ι}

lemma schedule (s : Splinters π q h) (ne : x ≠ y)
    (coeff : ∀ i, Batch.QEntries (Roll.coefRow w q i))
    (fan : Fanout p x y T J)
    {B : HS I K} {c : HT I} (br : Broad p.P B c) :
    ∃ C, ∃ R : Riff w S x y q h C, C 0 = B ∧
      (∀ i : Fin w.n, Pencil π p.P (C i.succ)) ∧
      (∀ U : Hull E I K, p.Use U.F → R.Pulse U J) := by
  choose C' pen notch guard using fun i : Fin w.n =>
    PaletteAPI.regen br s.reef (show 0 < i.succ.val from Fin.succ_pos _)
  let C : Fin (w.n+1) → HS I K := Fin.cons B C'
  have first : C 0 = B := Fin.cons_zero ..
  have rest (i) : C (Fin.succ i) = C' i := Fin.cons_succ ..
  have pencil (i : Fin w.n) : Pencil π p.P (C i.succ) := rest i ▸ pen i

  have low : (HB.cubeFee : HB I)^2 * HB.natScale ^ 3 ≤ HB.cubeFee :=
    by row_growth []
  have R : Riff w S x y q h C := {
    envoy := by
      intro i
      cases i using Fin.cases with
      | zero =>
        rw [first]
        exact br.envoy ne (by row_growth [])
      | succ i =>
        exact (pencil i).envoy ne (low.trans (by row_growth []))
    small := fun i => (pencil i).envoy ne low
    double := fun i => (pencil i).envoy_double ne low
    le := petit_le
    tick := s.tick
    notch := by
      refine ⟨c, ?_⟩
      intro i
      cases i using Fin.cases with
      | zero =>
        rw [first]
        refine ⟨c, br.cue, ?_⟩
        exact .of_forall fun _ _ => by simp
      | succ i => rw [rest i]; exact notch i
    nonneg := s.nonneg
    den := entries_pow s.entries w.k
    coef := coeff
  }
  refine ⟨C,R,first,pencil,fun U use => {
    first := crosses use fan s.nonneg q (R.envoy 0)
    next := fun i => crosses use fan s.nonneg q (R.envoy i.succ)
    guard := fun i => ?_
  }⟩
  rw [first, rest i]
  exact (U.F.covers_subset (by simp [Set.insert_subset_iff, chip])).guard
    (guard i ne s.spring use)

variable [ForestTheorem]
variable [Fintype D] [DecidableEq D] [Fintype ι] [DecidableEq ι]

public lemma release {d : Dock U P X} {gp : Gambit P.F (D × ι)} {gx : Gambit X.F (D × ι)}
    {wt : Wind Unit}
    (s : Splinters π q h)
    (coeff : ∀ i, Batch.QEntries (Roll.coefRow w q i))
    (nt : Nation p d) (rp : gp.Right S P.spin w wt) (rx : gx.Right S X.spin w wt)
    {mu : U.F.Op U.F ∅ (mark x wage)} {mp : P.F.Op P.F ∅ (mark x wage)}
    {mx : X.F.Op X.F ∅ (mark x wage)}
    (m : Harmony S d gp gx mu mp mx)
    (melt : Melt p x (HP.tagPrime q h) mu (U.spin.single _ (entries_pow s.entries w.k))) :
    Regenerates p S π d gp.r gx.r x mp mx := by
  intro y T J b t B c ne fan ang br eq v
  obtain ⟨C, R, first, pen, pass⟩ := schedule (S := S) (E := E) s ne coeff fan br
  subst B
  have u := pass U nt.uUse
  have pp := pass P nt.pUse
  have xx := pass X nt.xUse

  -- after feedback, lift through chip residue *before* taking movement

  have ld : Laid I.all b := by
    rw [show b = t - mark x wage by rw [←eq]; abel]
    exact ang.laid.sub ((wage_laid _).mark _)
  let B : HD I K := seam x y (C 0)
  let a := chip x q h (K := K)
  have la : Laid I.all (C 0) := br.flat
  have lb : Laid I.all B := la.seam x y
  have paid : b-tax S x+B+mark x wage ≤ t-tax S x+B := by
    rw [← eq]; exact le_of_eq (by abel)
  have last : t-tax S x+B+a = t+a-tax S x+B := by abel

  have lift (i : ι) : ∃ l,
      U.τH _ _ (2-1)
        (((mu.cut (Set.empty_subset _)).map paid).H (2-1) (v i)) =
      U.τH _ _ (2-1) (sample (R.z U) J a B t (tax S x) l) := by
    unfold sample mouth
    rw [Set.insert_comm B a]
    obtain ⟨k,hk,steer⟩ := fan.steer
    exact return_chip nt.uUse nt.uTuned hk (steer nt.uUse)
      fan.spread ne fan.not_y br s.chop (m.stirs_u _) melt
      (cradle (S := S) ang eq) rfl
      ((ld.sub tax_laid).add lb)
      ((ang.laid.sub tax_laid).add lb) paid last (v i)
  choose l hl using lift

  -- slide m across, use projected equality from lift; Riff wins
  have hp := roll_glide pp.first.right rp.league_r m.calm_p (R.envoy 0)
    nt.pStirs m.natural_p fan.spread la tax_laid ang.laid eq.le paid (i := 2)
    (a := v) (z := fun i => sample (R.z U) J a B t _ (l i)) hl
  have hx := roll_glide xx.first.right rx.league_r m.calm_x (R.envoy 0)
    nt.xStirs m.natural_x fan.spread la tax_laid ang.laid eq.le paid (i := 2)
    (a := v) (z := fun i => sample (R.z U) J a B t _ (l i)) hl
  unfold Dock.pH Dock.xH
  rw [hp, hx]
  exact R.win nt.toRocks rp rx u pp xx pen t l

end OAI.NumberTheory.Langlands.BlochKato.TP.Regen

/-!
## From a single round

Here we close the feedback loop. It suffices now to construct
one round primitive for each axis. It should be epic
(via Circuit), cheap (iteration within wage),
and divisible on Seat slots marked by each chip.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Regen

open Studio Studio.Fabric Scale CX

variable {E : Point} {I : Batch}
variable {K : Type} [Group K] [TopologicalSpace K]
variable {D ι : Type} {S : Finset (Place ℚ)}

section

variable [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {U P X : Hull E I K} {J : Type}
variable {gp : Gambit P.F J} {gx : Gambit X.F J} {d : Dock U P X}
variable {f f' : HD I K}

private lemma roll_loops {R : Type} [Ring R] {F : Fabric R (HD I K)}
    {m : F.Op F ∅ f} {r : Roll F J}
    (h : r.Calm S m) (k : ℕ) (le : k • f ≤ f') :
    r.Calm S ((m.loops k).pay le) := by
  intro x y A s env i j
  have hh := ((show (r.move x y A s i j).Rhyme (m.cut (Set.empty_subset _))
    (m.cut (Set.empty_subset _)) from h env i j).loops k).pay le
  unfold Op.cut
  rw [Op.restrict_pay, Op.restrict_loops]
  exact hh

private lemma calm_loops {m : P.F.Op P.F ∅ f}
    (h : gp.Calm S m) (k : ℕ) (le : k • f ≤ f') :
    gp.Calm S ((m.loops k).pay le) :=
  ⟨roll_loops h.calm_r k le, roll_loops h.calm_t k le, roll_loops h.calm_v k le⟩

lemma Harmony.loops {mu : U.F.Op U.F ∅ f} {mp : P.F.Op P.F ∅ f} {mx : X.F.Op X.F ∅ f}
    (h : Harmony S d gp gx mu mp mx)
    (laid : Laid I.all f) (k : ℕ) (le : k • f ≤ f') :
    Harmony S d gp gx ((mu.loops k).pay le) ((mp.loops k).pay le)
      ((mx.loops k).pay le) where
  natural_p := (Op.Rhyme.loops h.natural_p k).pay le
  natural_x := (Op.Rhyme.loops h.natural_x k).pay le
  stirs_u g := (loops_stirs (laid.of_all g) (h.stirs_u g) k).pay le
  stirs_p g := (loops_stirs (laid.of_all g) (h.stirs_p g) k).pay le
  stirs_x g := (loops_stirs (laid.of_all g) (h.stirs_x g) k).pay le
  calm_p := calm_loops h.calm_p k le
  calm_x := calm_loops h.calm_x k le

/-- One good feedback round. -/
def CanTurn (p : Panel K) (S : Finset (Place ℚ)) {π : I.Blocks}
    {q : RowSeq I Nat.Primes} {h : HB I} (s : Splinters π q h)
    (d : Dock U P X) (gp : Gambit P.F J) (gx : Gambit X.F J) (x : ℕ) : Prop :=
  ∃ b : HP I K, 0 ≤ b ∧ Laid I.all (mark x b : HD I K) ∧ (∀ k : ℕ, k • b ≤ wage) ∧
  ∃ mu mp, ∃ mx : X.F.Op X.F ∅ (mark x b),
    Harmony S d gp gx mu mp mx ∧
    Melt p x (HP.tagPrime q h) mu (U.spin.single _ s.entries) ∧
    Circuit p X.spin x mx

end

variable [GalCompact K] [Stabilizers K] [MeasurableSpace K] [BorelSpace K]
  [SecondCountableTopology K] [HasContact K]
variable [PaletteAPI K] [ForestTheorem]
variable {U P X : Hull E I K} {gp : Gambit P.F (D × ι)} {gx : Gambit X.F (D × ι)}
variable {p : Panel K} {π : I.Blocks} {d : Dock U P X}
variable {w : Wind ι} {wt : Wind Unit}
variable [Fintype D] [DecidableEq D] [Fintype ι] [DecidableEq ι]

lemma recoil {q : RowSeq I Nat.Primes} {h : HB I} (s : Splinters π q h)
    (coeff : ∀ i, Batch.QEntries (Roll.coefRow w q i))
    (ok : p.OK) (nt : Nation p d) (rp : gp.Right S P.spin w wt) (rx : gx.Right S X.spin w wt)
    (can : ∀ x, CanTurn p S s d gp gx x) :
    Recoil p S π d gp gx := by
  intro x
  obtain ⟨b,nn,laid,pay,mu,mp,mx,m,melt,test⟩ := can x
  have fee : w.k • mark x b ≤ (mark x wage : HD I K) := by
    rw [← map_nsmul]
    exact mark_le_mark.mpr (pay _)
  have m' := m.loops laid w.k fee
  exact ⟨_,_,_, m', test.epic ok nt.xUse.loom.toAligned nn pay (m.stirs_x I.e) _ fee,
    release s coeff nt rp rx m' (Melt.pay (melt.loops_single _ _ (m.stirs_u _) w.k) fee)⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Regen
