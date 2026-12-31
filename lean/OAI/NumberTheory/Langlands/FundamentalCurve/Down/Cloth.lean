module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Atelier
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.LocalData
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Win
public import OAI.NumberTheory.Langlands.LengthRanked
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Stable

/-! An all-width family with simultaneous models. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open ED
open scoped Ac

variable [Division] {d : Type} [Fintype d] {G : Ac.{0}} [Abel G] {J : Type}
    {S : Atelier G J} {A : Diagram d G}

/-- Modeled family. -/
structure Cloth (S : Atelier G J) (A : Diagram d G) where
  patch : Patch A
  m (W) : S.M (A W)
  sec {W V} (f : Division.Arrow W V) : S.Sound (m W) (m V) (A.map f)
  sub (W u) : S.Sub S.tr (m W) (S.plus (m (W + twice u)) (m (W + twice u))) (pinc A W u)
  qu (W u) : S.Qu S.tr (S.plus (m W) (m W)) (m (W + twice u)) (pquo A W u)
  balance {K} (h : Invariant A K) (j W u) :
    2 * S.d j (m (W + twice u)) (K _) =
      S.d j (m W) (K _) + S.d j (m (W + twice u + twice u)) (K _)

/-- Degree in the width family. -/
def Cloth.val (F : Cloth S A) (j : J) (W) (U : Sb (A W)) : ℝ :=
  S.d j (F.m W) U

end OAI.NumberTheory.Langlands.FundamentalCurve.Down

/-! Dual-column interfaces. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

namespace Atelier

variable {G : Ac} [Abel G] [Measured G] {J : Type} (S : Atelier G J)

/-- In model x: common prefixes at tests a and c, on intervals with
endpoints vanishing at the transverse test b. -/
def Duet (a b c : J) {X} (x : S.M X) : Prop :=
  ∀ {K L : Sb X}, K ≤ L → S.d b x K = 0 → S.d b x L = 0 →
    ∀ t, ∃ U, S.d b x U = 0 ∧ Tip (S.d a x) K L t U ∧ Tip (S.d c x) K L t U

/-- On an iterated double. -/
def PowerDuet (a b c : J) : ℕ → {X : G} → S.M X → Prop
  | 0, _, x => S.Duet a b c x
  | n+1, _, x => PowerDuet a b c n (S.plus x x)

end Atelier

open ED
open scoped Ac

variable [Division] {d : Type} [Fintype d] {G : Ac.{0}} [Abel G] {J : Type}
    {S : Atelier G J} {A : Diagram d G}

namespace Cloth

variable (F : Cloth S A)

/-- Neutral base model. -/
class Still : Prop where
  total (j) : F.val j 0 ⊤ = 0
  nonpos (j U) : F.val j 0 U ≤ 0

/-- Invariant flats. -/
structure Flat (K : ∀ W, Sb (A W)) : Prop extends Invariant A K where
  zero (j) : F.val j 0 (K 0) = 0

/-- Common invariant subspaces for two sets of end operators (on an
arbitrary invariant interval) extend to invariant cuts. In use, operators
come from localized sections. -/
def Locks (a c : J) : Prop :=
  ∀ {K L}, Invariant A K → Invariant A L →
    ∀ W (U : Sb (A W)),
    (∀ f : Mor (A W) (A W),
      f.Sends (K W) (K W) → f.Sends (L W) (L W) →
      (S.Good a (F.m W) (F.m W) f ∨ S.Good c (F.m W) (F.m W) f) → f.Sends U U) →
    InvAt A W U

variable [Measured G]

/-- Tip attainable via invariant flats, also inside any such interval. -/
def Sharp (j : J) (W : Width d) : Prop :=
  ∀ {K L}, F.Flat K → F.Flat L → K ≤ L →
    ∀ t, ∃ P, F.Flat P ∧ Tip (F.val j W) (K W) (L W) t (P W)

/-! A pair of tests seeing all cuts; in either ordering a shear gives
the common-prefix and operator conditions. -/
def Wind (a b : J) : Prop :=
  ∃ c, (∀ n, S.PowerDuet a b c n (F.m 0)) ∧ F.Locks a c

structure Axis (a b : J) : Prop where
  left : F.Wind a b
  right : F.Wind b a
  detects (U : Sb (A 0)) :
    F.val a 0 U = 0 → F.val b 0 U = 0 → ∀ j, F.val j 0 U = 0

end Cloth
end OAI.NumberTheory.Langlands.FundamentalCurve.Down

/-! The complete lattice of invariant flats. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

namespace Atelier
variable {G : Ac} [Abel G] [Measured G] {J : Type}

def Tight (S : Atelier G J) (j : J) : Prop :=
  ∀ {X} (x : S.M X) (r : ℝ), IsComplete {K | r ≤ S.d j x K}

/-- Test degrees lie in span of interior test degrees (specified via
the tightness property). -/
class Spans (S : Atelier G J) : Prop where
  diff (j : J) : ∃ a b, S.Tight a ∧ S.Tight b ∧
    ∀ {X} (x : S.M X) (K : Sb X), S.d j x K = S.d a x K - S.d b x K

end Atelier

open ED
open scoped Ac

variable [Division] {d : Type} [Fintype d] {G : Ac.{0}} [Abel G] {J : Type}
    {S : Atelier G J} {A : Diagram d G}

namespace Cloth

/-- Pool of invariant flats. -/
structure Pool (F : Cloth S A) where
  view : ∀ W, Sb (A W)
  flat : F.Flat view

variable {F : Cloth S A} [n : F.Still]

private theorem operations {K L : ∀ W, Sb (A W)}
    (k : F.Flat K) (l : F.Flat L) (j) :
    F.val j 0 (K 0 ⊔ L 0) = 0 ∧ F.val j 0 (K 0 ⊓ L 0) = 0 := by
  have e : _ ≤ F.val j 0 (K 0 ⊔ L 0) + F.val j 0 (K 0 ⊓ L 0) := S.d_super ..
  change F.val j 0 _ + F.val j 0 _ ≤ _ at e
  rw [k.zero, l.zero, zero_add] at e
  exact ⟨le_antisymm (n.nonpos ..) (e.trans (add_le_of_nonpos_right (n.nonpos ..))),
    le_antisymm (n.nonpos ..) (e.trans (add_le_of_nonpos_left (n.nonpos ..)))⟩

namespace Flat
variable {K L : ∀ W, Sb (A W)}

omit n in
theorem bot : F.Flat ⊥ := ⟨.bot, fun _ => S.d_bot ..⟩

theorem top : F.Flat ⊤ := ⟨.top, n.total⟩

theorem sup (k : F.Flat K) (l : F.Flat L) : F.Flat (K ⊔ L) :=
  ⟨k.1.sup l.1, fun j => (operations k l j).1⟩

theorem inf (k : F.Flat K) (l : F.Flat L) : F.Flat (K ⊓ L) :=
  ⟨k.1.inf l.1, fun j => (operations k l j).2⟩

end Flat
namespace Pool

instance : CoeFun (F.Pool) (fun _ => ∀ W, Sb (A W)) := ⟨view⟩

omit n in
theorem ext {K L : F.Pool} (e : K.view = L.view) : K = L := by cases K; cases L; cases e; rfl

instance : Lattice F.Pool where
  le K L := K.view ≤ L.view
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h k := ext (h.antisymm k)
  sup K L := ⟨K.view ⊔ L.view, K.flat.sup L.flat⟩
  inf K L := ⟨K.view ⊓ L.view, K.flat.inf L.flat⟩
  le_sup_left _ _ := @le_sup_left (∀ W, Sb (A W)) _ _ _
  le_sup_right _ _ := @le_sup_right (∀ W, Sb (A W)) _ _ _
  sup_le _ _ _ := @sup_le (∀ W, Sb (A W)) _ _ _ _
  inf_le_left _ _ := @inf_le_left (∀ W, Sb (A W)) _ _ _
  inf_le_right _ _ := @inf_le_right (∀ W, Sb (A W)) _ _ _
  le_inf _ _ _ := @le_inf (∀ W, Sb (A W)) _ _ _ _

instance : BoundedOrder F.Pool where
  bot := ⟨⊥, .bot⟩
  top := ⟨⊤, .top⟩
  bot_le _ := fun _ => bot_le
  le_top _ := fun _ => le_top

variable (K L : F.Pool)

@[simp] theorem sup_apply (W) : (K ⊔ L) W = K W ⊔ L W := rfl
@[simp] theorem inf_apply (W) : (K ⊓ L) W = K W ⊓ L W := rfl
@[simp] theorem bot_apply (W) : (⊥ : F.Pool) W = ⊥ := rfl
@[simp] theorem top_apply (W) : (⊤ : F.Pool) W = ⊤ := rfl

theorem at_le (W) : K W ≤ L W ↔ K ≤ L := K.flat.1.le_iff F.patch L.flat.1 W

variable [Measured G]

instance : Ranked F.Pool where
  rk K := rk (K 0)
  rk_strictMono := by
    intro K L h
    apply rk_strictMono
    rwa [lt_iff_le_not_ge, at_le, at_le, ← lt_iff_le_not_ge]
  rk_sup_add_rk_inf K L := rk_sup_add_rk_inf (K 0) (L 0)

theorem rk_at (W) : rk (K W) = rk K := K.flat.1.rank F.patch W 0

instance : MetricSpace F.Pool := Ranked.metricSpace _
instance : RankMetric F.Pool := ⟨fun _ _ => rfl⟩

theorem dist_at (W) : dist (K W) (L W) = dist K L := by
  rw [dist_eq_rdist,dist_eq_rdist,rdist_eq,rdist_eq,
    ← sup_apply, ← inf_apply, rk_at,rk_at]

theorem isometry_at (W) : Isometry (fun U : F.Pool => U W) :=
  Isometry.of_dist_eq fun _ _ => dist_at ..

open scoped RankMetric
open Filter

variable [sp : S.Spans]

instance : CompleteSpace F.Pool := by
  apply (isometry_at (F := F) 0).isUniformInducing.completeSpace
  intro f hf he
  have ff : ∀ᶠ U in f, ∃ K : F.Pool, K 0 = U := le_principal_iff.mp he
  have pos j : ∀ᶠ U in f, 0 ≤ F.val j 0 U :=
    ff.mono (by rintro _ ⟨K,rfl⟩; exact (K.flat.zero j).ge)
  obtain ⟨a,_,ta,_⟩ := sp.diff S.tr
  obtain ⟨U,-,lim⟩ := ta (F.m 0) 0 f hf (le_principal_iff.mpr (pos a))
  have : f.NeBot := hf.1
  have z (b) (tb : S.Tight b) : F.val b 0 U = 0 :=
    le_antisymm (n.nonpos ..)
      ((tb _ 0).isClosed.mem_of_frequently_of_tendsto (pos b).frequently lim)
  have iu : InvAt A 0 U := by
    rw [F.patch.invAt_iff]
    intro g h
    apply Mor.sends_iff_push.mpr
    apply (isClosed_le g.continuous_push continuous_id).mem_of_frequently_of_tendsto _ lim
    apply Eventually.frequently
    apply ff.mono
    rintro _ ⟨K,rfl⟩
    exact Mor.sends_iff_push.mp (K.flat.1.stable F.patch h)
  obtain ⟨K,k,rfl⟩ := iu
  have flat : F.Flat K := by
    refine ⟨k, fun j => ?_⟩
    obtain ⟨b,c,tb,tc,d⟩ := sp.diff j
    unfold val
    rw [d, show S.d .. = 0 from z b tb, show S.d .. = 0 from z c tc, sub_self]
  exact ⟨_,⟨⟨K,flat⟩,rfl⟩,lim⟩

instance : RankCC F.Pool := RankMetric.rankCC_of_completeSpace _

instance : CompleteLattice F.Pool := Ranked.completeLattice _

instance : CutOK F.Pool where
  rk_bot := Sb.rk_bot _

end Pool

omit n in
/-- Width score on flats. -/
def bank (F : Cloth S A) (j : J) (W) (P : F.Pool) := F.val j W (P W)

end Cloth
end OAI.NumberTheory.Langlands.FundamentalCurve.Down
