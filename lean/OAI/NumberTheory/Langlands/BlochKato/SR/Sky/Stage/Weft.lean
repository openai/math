module

import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import OAI.NumberTheory.Langlands.EntropyGeoMetric
public import OAI.NumberTheory.Langlands.BlochKato.SR.Sky.Stage.Lining
import OAI.NumberTheory.Langlands.BlochKato.Tone.ToneBasic
import OAI.NumberTheory.Langlands.BlochKato.Eye.Readings

/-!
# Thermal deals on baseline layers

Writing the relative-only edit does not change any other component
of the plan. Its J increments on the spool representative (which
has extra meter arrays) are the assay increments by prism.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR.Sky.Stage

open Analysis.Langlands

open EN Lab _root_.Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    {n m : ℕ} {B : Movie K n m} {S : Roll K}
    {T : Screen B S} {o : Bool} {Y : Sky T}
    {D : Deck} (s : Y.Stage o D) (N : ℕ → ℕ+)

/-- Deal over layer step indices; thermal temperature `j` dominated by
pulse input `g`, gauge `M`, and reported squared norm `n`. -/
structure Shift (t : Brush T (T.reg · s.a)) (M : ℝ) (g j : Age T.music.G)
    (n : T.music.Time → ℝ) (c : ℝ) : Prop where
  nonneg : 0 ≤ j
  pulse : 0 ≤ g
  bound : ∃ L : ℝ, ∀ z, j z ≤ L * g z
  norm z : (j z)^2 * M = (g z)^2 * n z
  deal p : (Y.A p).RelDeal o t M j c

variable {t : Brush T (T.reg · s.a)} {M : ℝ} {g j : Age T.music.G}
    {r : T.music.Time → ℝ} {c : ℝ}


/-- Amending only the relative component, on spool's actual label space. -/
private lemma patch (h : Y.Ready) (d : s.Shift t M g j r c) (p i) :
    let b := Y.spool o s.a N p
    ∃ σ : Script (T.surface i).D (b.full i).lab,
      σ.Valid ∧ σ.relOnly = σ ∧
      c ≤ (T.view o i).cost { b.plan i with rel := σ } ∧
      ∀ z, σ.rel z = j (T.blur i z) • b.spread i (t i) (T.record i z) := by
  let b := (Y.A p).render o (Edit.single 0 0 j t) (N p)
  have v : b.Sound := (h.capital p).gates _ (d.deal p).2.valid _ _ _
  let : IsEmpty b.q.Id := inferInstanceAs (IsEmpty Empty)

  let r := Y.spool o s.a N p
  refine ⟨(b.plan i).rel,(v.valid i).rel,(v.valid i).relOnly,?_,read_rel v i⟩
  have ax : (r.plan i).axis = (b.plan i).axis := by
    funext u k
    rcases k with k | (_|_)
    · rfl
    · rfl
    · cases u <;> rfl
  have eq : ({ r.plan i with rel := (b.plan i).rel }) = b.plan i :=
    congrArg (fun z => { r.plan i with rel := (b.plan i).rel, axis := z }) ax
  change c ≤ (T.view o i).cost { r.plan i with rel := (b.plan i).rel }
  rw [eq]
  exact (d.deal p).2.pays (N p) (Padding.none _) i

private lemma product_zero {A B : Lab finiteKit} (t : Tone A) {u : ℝ} (hu : 0 ≤ u) :
    u • t.product (0 : Tone B) = (u • t).product 0 := by
  funext a b
  simp only [Tone.product,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
  split_ifs <;> try simp
  rw [mul_max_of_nonneg _ _ hu,mul_zero]

/-- J difference at the public register. -/
def rayJ (t : Brush T (T.reg · s.a)) (x y : D.X)
    (I : ℕ × T.I) (z : TimeGroup (T.Gr I.2)) (u : ℝ) : ℝ :=
  let val (x : D.X) := (T.view o I.2).rel.J (Y.rep I (s.asPoint x))
    (u • t I.2 (T.record I.2 z)) z
  val y - val x

theorem hotStep (h : Y.Ready) (d : s.Shift t M g j r c) (I : ℕ × T.I) :
    let L := s.lining N
    ∃ v, (L.s I).Hot g r 0 c v ∧
      ∀ x y z, v (L.rep I x) (L.rep I y) z =
        s.rayJ t x y I z (j (T.blur I.2 z)) / g (T.blur I.2 z) := by
  obtain ⟨p,i⟩ := I
  let b := Y.spool o s.a N p
  let E := T.view o i
  obtain ⟨σ,valid,only,cost,rel⟩ := patch s N h d p i
  have ph := (d.deal p).1
  have nj (z) : 0 ≤ j z := d.nonneg z
  let := ((h.arena p).sound o i).cone
  refine ⟨fun x y z => E.readInc σ x y z / g (T.blur i z),
    ⟨σ, valid, only, ?wrap, ?strength, ?cost, ?quotes⟩, ?read⟩
  case cost => rw [one_pow,one_mul]; exact cost
  case quotes =>
    funext x y z
    rw [one_pow,one_mul]
    rfl
  case wrap =>
    intro a e
    let u k := b.spread i (t i) k a e
    obtain ⟨M,hM⟩ := (Set.finite_range (fun k => |u k|)).bddAbove
    obtain ⟨L,F⟩ := d.bound
    refine ⟨M * L, fun z => ?_⟩
    rw [rel z]
    change |j (T.blur i z) * u (T.record i z)| ≤ _ * g (T.blur i z)
    rw [abs_mul, abs_of_nonneg (nj _), mul_comm, mul_assoc M]
    have a := hM (Set.mem_range_self (T.record i z))
    exact mul_le_mul a (F _) (nj _) ((abs_nonneg _).trans a)
  case strength =>
    apply Eventually.of_forall
    intro z
    have eq : E.strength σ z = g (T.blur i z)^2 * r (T.blur i z) := by
      have good := ph.good i (T.record i z)
      rw [Engine.strength,rel z, Render.spread,
        Tone.state_smul E.X (good.product Tone.good_zero) (nj _),
        dist_dilate_zero _ (nj _),
        Tone.state_product _ good Tone.good_zero,
        Tone.state_zero, mul_pow, dist_tens_zero_sq]
      rw [show dist ((t i _).state E.X) 0 ^ 2 = M from ph.norm i (T.record i z)]
      simpa using d.norm (T.blur i z)
    change |1^2 * E.strength σ z - g (T.blur i z)^2 * r (T.blur i z)| ≤ 0 * _
    rw [eq,one_pow,one_mul,sub_self,abs_zero,zero_mul]
  case read =>
    intro x y z
    have good := ph.good i (T.record i z)
    let v := j (T.blur i z)
    have zero : (0 : Tone (b.array i).lab) = Tone.full _ 0 := (Tone.full_zero _).symm
    have rel' : σ.rel z =
        (v • t i (T.record i z)).product (Tone.full (b.array i).lab 0) := by
      rw [rel, ← zero]
      exact product_zero _ (nj _)
    have w := (h.arena p).rel o i
    have prism (x : D.X) :
        E.rel.J ((s.lining N).rep (p,i) x) (σ.rel z) z =
        E.rel.J (Y.rep (p,i) (s.asPoint x)) (v • t i (T.record i z)) z := by
      rw [rel']
      exact (w.1.J_prism w.2 _ _ (good.smul (nj _)) 0 z).trans (by rw [zero_mul,add_zero])
    change E.readInc σ ((s.lining N).rep (p,i) x) ((s.lining N).rep (p,i) y) z / _ = _
    rw [Engine.readInc, prism, prism]
    rfl

lemma dist_rep (I) (x y : D.X) :
    dist ((s.lining N).rep I x) ((s.lining N).rep I y) =
      dist (Y.rep I (s.asPoint x)) (Y.rep I (s.asPoint y)) :=
  dist_tens_tens_right _ _ _

theorem rayJ_bound (h : Y.Ready) (d : s.Shift t M g j r c)
    (x y : D.X) (I z) {u v} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    s.rayJ t x y I z u - s.rayJ t x y I z v ≤
      dist ((s.lining N).rep I y) ((s.lining N).rep I x) *
        (|u - v| * Real.sqrt M) := by
  rw [dist_rep]
  unfold rayJ
  dsimp only
  rw [sub_sub_sub_comm]
  have e := h.arena I.1
  let := (e.sound o I.2).cone
  refine (le_abs_self _).trans (((e.rel o I.2).1.J_mixed ..).trans ?_)
  have ph := (d.deal I.1).1
  have good := ph.good I.2 (T.record _ z)
  rw [Tone.state_smul (T.view o I.2).X good hu, Tone.state_smul (T.view o I.2).X good hv,
      dist_dilate_dilate _ hu hv, ← ph.norm I.2 (T.record _ z),
      Real.sqrt_sq dist_nonneg]
  exact le_rfl

theorem rayJ_zero (h : Y.Ready) (t) (x y : D.X) (I z) :
    s.rayJ t x y I z 0 = 0 := by
  have e := h.arena I.1
  let := (e.sound o I.2).cone
  simp [rayJ, (e.rel o I.2).1.J_zero_right]

end OAI.NumberTheory.Langlands.BlochKato.SR.Sky.Stage
