module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Forcing.Loss
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Forcing.Lattice
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Forcing.Shifts
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.LinearCompactness
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Basic
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.InheritingTransversality

/-!
# Lifting forced images to compatible operators
-/

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration

open Matrix
open scoped PowerSeries LaurentSeries Kronecker
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems.FormalFlags

universe u

namespace FlagCategory

open Function Filter

variable {K : Type} [Field K] [CharZero K] (C : FlagCategory K)
  {x : Type} [DecidableEq x] [Fintype x] {X : C.FlagObject x} {m : ℤ}

/-- MonodromySpan condition on one object for one input. -/
def Accept (X : C.FlagObject x) (m : ℤ) (a r : x → K⟦X⟧) : Prop :=
  ∀ F, X.Test F → ∀ i : ℤ, a ∈ F.integral i → r ∈ F.integral (i-m)

variable {C} (rich : C.Rich)

lemma Accept.zero {r} (h : C.Accept X m 0 r) : r = 0 := by
  obtain ⟨F,g⟩ := X.hasTest
  obtain ⟨j,e⟩ := g.good.integral.bot
  have := h F g (j+m) (zero_mem _)
  rw [add_sub_cancel_right, e] at this
  exact this

variable {y : Type} [DecidableEq y] [Fintype y] {Y : C.FlagObject y}

section
include rich

lemma Accept.map {a r} (h : C.Accept X m a r) {p} (f : X.Hom Y p) :
    C.Accept Y m (castA p *ᵥ a) (castA p *ᵥ r) := by
  intro F g i ha
  obtain ⟨H,t,top⟩ := X.test_high rich i
  have hh := h _ ((t.plus g).comap (X.hom_one.pair f)
    (minj_of_leftInverse (matFst_mul_rows ..))) i
  simp only [ModuleFlag.mem_integral, latticeCoord_castA] at ha ⊢
  simp only [ModuleFlag.mem_integral, ModuleFlag.mem_comap, ModuleFlag.mem_plus, castL, fromRows_map,
    fromRows_mulVec] at hh
  exact (hh ⟨by rw [top]; exact Submodule.mem_top, ha⟩).2

lemma Accept.congr {a r} (h : C.Accept X m a r) {p q} (f : X.Hom Y p) (g : X.Hom Y q)
    (e : castA p *ᵥ a = castA q *ᵥ a) :
    castA p *ᵥ r = castA q *ᵥ r := by
  have h' := h.map rich (f.sub g)
  unfold castA at e
  rw [castA, Matrix.map_sub _ (_root_.map_sub _), sub_mulVec, sub_mulVec,
    sub_eq_zero.mpr e] at h'
  exact sub_eq_zero.mp h'.zero

end

include rich in
/-- Given a forced w, we get a response realizing it, even on any larger
object. Choose a most stringent Laurent test there by finite dimension,
i.e. a placing flag minimizing step (i−m). Specialize and project this
flag; the input places at i there, so w lifts to pass the test. -/
lemma forced_lift {i : ℤ} {b} {v w : x → K}
    (h : ∀ H, C.CR X.obj H → v ∈ H i → w ∈ H (i-m)) {p} (f : Y.Hom X p)
    (epi : Surjective p.mulVec) (hb : centerCoord (castA p *ᵥ b) = v) :
    ∃ r, C.Accept Y m b r ∧ centerCoord (castA p *ᵥ r) = w := by
  obtain ⟨hi,g₀,top⟩ := Y.test_high rich i
  let s := {F | Y.Test F ∧ latticeCoord b ∈ F i}
  obtain ⟨F,⟨g,g'⟩,min⟩ :=
    (wellFounded_lt.onFun (f := fun H : ModuleFlag K⸨X⸩ y => H (i-m))).has_min s
      ⟨hi, g₀, by rw [top]; exact Submodule.mem_top⟩
  rw [centerCoord_castA] at hb
  obtain ⟨_, ⟨r,hr,rfl⟩,e⟩ := h _ (C.cr_map f.1 epi (C.cr_sp g.1)) ⟨_, ⟨b,g',rfl⟩, hb⟩
  refine ⟨r, ?_, by rw [centerCoord_castA, ← e]; rfl⟩
  intro H gH j hH
  specialize min _ ⟨g.inf (gH.shift rich (i-j)), g',
    show latticeCoord b ∈ H (i-(i-j)) from by rw [sub_sub_cancel]; exact hH⟩
  change ¬ F (i-m) ⊓ H (i-m-(i-j)) < F (i-m) at min
  rw [show i-m-(i-j) = j-m by omega] at min
  exact (inf_eq_left.mp (inf_le_left.eq_or_lt.resolve_right min)) hr

structure Input (C : FlagCategory K) where
  n : FI
  D : C.FlagObject n
  a : n → K⟦X⟧

namespace Input

variable (I J : Input C)

def arrow (p : Matrix J.n I.n K) : Prop :=
  I.D.Hom J.D p ∧ castA p *ᵥ I.a = J.a

lemma arrow.id : I.arrow I 1 :=
  ⟨I.D.hom_one, by simp [castA]⟩

local instance : LE (Input C) :=
  ⟨fun J I => ∃ p, I.arrow J p ∧ Surjective p.mulVec⟩

lemma arrow.comp {I J L : Input C} {p q} (g : J.arrow L q) (f : I.arrow J p) :
    I.arrow L (q * p) := by
  refine ⟨g.1.comp f.1, ?_⟩
  rw [← g.2, ← f.2, mulVec_mulVec, castA, Matrix.map_mul]; rfl

local instance : Preorder (Input C) where
  le_refl i := ⟨_, arrow.id _, fun v => ⟨v, one_mulVec v⟩⟩
  le_trans := by
    rintro L J I ⟨q,g,t⟩ ⟨p,f,s⟩
    refine ⟨_, g.comp f, fun v => ?_⟩
    obtain ⟨u,h⟩ := t.comp s v
    exact ⟨u, by rw [← mulVec_mulVec]; exact h⟩

local instance : IsDirectedOrder (Input C) where
  directed i j := by
    exact ⟨⟨FI.of _, i.D.plus j.D, Sum.elim i.a j.a⟩,
      ⟨_, ⟨i.D.hom_fst j.D, by simp [castA, map_matFst, matFst_mulVec]⟩,
        msurj_of_rightInverse matFst_mul_matInl⟩,
      ⟨_, ⟨i.D.hom_snd j.D, by simp [castA, map_matSnd, matSnd_mulVec]⟩,
        msurj_of_rightInverse matSnd_mul_matInr⟩⟩

include rich in
/-- A natural family of responses. First, at every sufficiently high L
(projecting onto I), we have a local solution with the right output under
that projection. We average those solutions. For any one input J the
solution at L induces a solution there, eventually. And for any arrow
J → J', it induces solutions compatible along that arrow, eventually too:
sending responses along arrows is independent of arrow (`Accept.congr`). -/
lemma promote {i : ℤ} {w : I.n → K}
    (h : ∀ H, C.CR I.D.obj H → centerCoord I.a ∈ H i → w ∈ H (i-m)) :
    ∃ r : ∀ J : Input C, J.n → K⟦X⟧,
      (∀ J, C.Accept J.D m J.a (r J)) ∧
      (∀ J L p, J.arrow L p → castA p *ᵥ r J = r L) ∧
      centerCoord (r I) = w := by
  have choices (L : Input C) (le : I ≤ L) :
      ∃ r, C.Accept L.D m L.a r ∧ ∀ p, L.arrow I p → centerCoord (castA p *ᵥ r) = w := by
    obtain ⟨p,f,e⟩ := le
    obtain ⟨r,a,b⟩ := forced_lift rich (b := L.a) h f.1 e (by rw [f.2])
    exact ⟨r,a,fun q g => by rw [a.congr rich g.1 f.1 (g.2.trans f.2.symm), b]⟩
  choose! r ar br using choices
  have fans (J L : Input C) (le : J ≤ L) : ∃ p, L.arrow J p :=
    ⟨_,le.choose_spec.1⟩
  choose! q g using fans
  let net (J L : Input C) := castA (q J L) *ᵥ r L
  let : Nonempty (Input C) := ⟨I⟩
  refine ⟨fun J => blot atTop (net J), ?_, ?_, ?_⟩
  · intro J F hF j u
    apply blot_mem
    filter_upwards [eventually_ge_atTop I, eventually_ge_atTop J] with L k e
    exact (ar L k).map rich (g J L e).1 F hF j (by rw [(g J L e).2]; exact u)
  · intro J J' p f
    rw [← blot_mulVec]
    apply blot_congr
    filter_upwards [eventually_ge_atTop I, eventually_ge_atTop J,
      eventually_ge_atTop J'] with L k e e'
    have a := f.comp (g J L e)
    have b := g J' L e'
    dsimp only [net]
    rw [← (ar L k).congr rich a.1 b.1 (a.2.trans b.2.symm), mulVec_mulVec]
    simp only [castA, Matrix.map_mul]
  · apply center_blot
    filter_upwards [eventually_ge_atTop I] with L k
    exact br L k _ (g I L k)

end Input

include rich in
/-- The operator value assertion with the Laurent tests taken all
at once. Naturality already gives rational linearity by additivity. -/
public theorem value {i : ℤ} {v w : x → K}
    (h : ∀ H, C.CR X.obj H → v ∈ H i → w ∈ H (i-m)) :
    ∃ b : C.FilteredOperator m, centerCoord (b.op X (PowerSeries.C ∘ v)) = w := by
  let I {n : Type} [DecidableEq n] [Fintype n] (D : C.FlagObject n) (u : n → K⟦X⟧) : Input C :=
    ⟨FI.of _, D, u⟩
  obtain ⟨r,A,B,e⟩ := Input.promote rich (i := i) (m := m) (w := w)
    (I X (PowerSeries.C ∘ v)) (by simpa [I,centerCoord_C])
  let t {n : Type} [DecidableEq n] [Fintype n] (D : C.FlagObject n) (u) : n → K⟦X⟧ := r (I D u)
  have nat {n j : Type} [DecidableEq n] [Fintype n] [DecidableEq j] [Fintype j]
      {D : C.FlagObject n} {E : C.FlagObject j} {p} (f : D.Hom E p) u :
      t E (castA p *ᵥ u) = castA p *ᵥ t D u :=
    (B (I D u) (I E _) p ⟨f,rfl⟩).symm
  have add {n : Type} [DecidableEq n] [Fintype n] (D : C.FlagObject n) u v :
      t D (u+v) = t D u + t D v := by
    have f := nat (D.hom_fst D) (Sum.elim u v)
    have g := nat (D.hom_snd D) (Sum.elim u v)
    have h := nat ((D.hom_fst D).add (D.hom_snd D)) (Sum.elim u v)
    have hg : castA (matFst n n K + matSnd n n K) =
        castA (matFst n n K) + castA (matSnd n n K) := by
      unfold castA; rw [Matrix.map_add _ (map_add _)]
    rw [hg, add_mulVec, add_mulVec, ← f, ← g] at h
    simp only [castA, map_matFst, map_matSnd, matFst_mulVec, matSnd_mulVec] at h
    exact h
  refine ⟨⟨fun D =>
    let f := AddMonoidHom.mk' _ (add D)
    { f with map_smul' := map_rat_smul f }, nat, ?_⟩, e⟩
  intro n _ _ D F f j u
  exact A (I D u) F f j

end FlagCategory
end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration
