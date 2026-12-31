module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.AmpZoom
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Forge.ForgeComplement
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SatAux.SatDiagonal

/-!
# Abstract synthesis from interpolation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open _root_.Filter
open scoped Topology

namespace Forge

/-- Supply of test sets of sufficient size and shape. -/
structure Pattern (E : Type) where
  f : Filter E
  [ne : f.NeBot]
  Enough : ZIdx → Finset E → Prop
  exists_set (i) (p : E → Prop) : (∃ᶠ e in f, p e) →
    ∃ t, Enough i t ∧ t.Nonempty ∧ ∀ e ∈ t, p e

attribute [instance] Pattern.ne

variable {S : Space} {k : ℕ} {E : Type}

/-- Synthesis target data: quotient foil and large tests. -/
structure Target (S : Space) (k : ℕ) (E : Type) where
  pat : Pattern E
  I : Ivl S
  s : Set Wire
  B : ZIdx → Ivl S
  X : ZIdx → E → Cut S

variable (T : Target S k E)

structure Ready : Prop where
  foil : Foil k T.s T.B
  quot : ∀ᶠ i in thinU.f, (T.B i).IsQuot T.I
  bare : T.I.Bare
  supports : Supports T.s T.I
  test (i e) : T.I.Has (T.X i e) ∧ Supports T.s (T.X i e)
  inj : ∀ᶠ i in thinU.f, ∀ᶠ e in T.pat.f, (T.B i).lo ⊓ T.X i e = T.I.lo
  large {ε : ℝ} (h : 0 < ε) : ∀ᶠ i in thinU.f, ∀ e,
    (1 - ε) * zMass i ^ k ≤ T.I.size (T.X i e)

/-- Inputs to synthesis, including general-position interpolation
on an invariant lattice. -/
structure Anvil (Λ : Set (Cut S)) : Prop extends Ready T where
  has {x} : x ∈ Λ → T.I.Has x
  supp : ∀ x ∈ Λ, Supports T.s x
  closed : IsClosed Λ
  sup {x y} : x ∈ Λ → y ∈ Λ → x ⊔ y ∈ Λ
  mem (i e) : T.X i e ∈ Λ
  interpolate (D : ZIdx → Cut S) {u} (du : ∀ᶠ i in thinU.f, D i ∈ Λ) (hu : u ∈ Λ)
    (hn : u ≠ T.I.hi) (g : Tendsto (fun i => (D i).gap u) thinU.f (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in thinU.f, ∀ᶠ e in T.pat.f, T.I.size (D i ⊓ T.X i e) ≤ ε * zMass i ^ k

/-- A synthesis map. -/
structure Solution [Zoom] (a : Cut (zoom S k)) : Prop where
  hom : a.Hom (T.I.map (zStd k)) (zIvl k T.B)
  fills : ∃ A, a.ZRep A ∧
    (∀ᶠ i in thinU.f, (A i).Rel T.I (T.B i) ∧ (A i).dom = T.I.hi ∧ Supports T.s (A i)) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in thinU.f, ∃ t, T.pat.Enough i t ∧ ∀ e ∈ t,
      (1 - ε) * zMass i ^ k ≤ (T.B i).size ((A i).image (T.X i e))

variable {T}

lemma Solution.supports [Zoom] {a} (h : Solution T a) : Supports T.s a := by
  obtain ⟨_,r,e,_⟩ := h.fills
  exact r.supports (e.mono fun _ h => h.2.2)

namespace Anvil

variable {Λ : Set (Cut S)} (h : Anvil T Λ)
include h

lemma natural : Natural T.I Λ := by
  refine ⟨h.has,h.closed,h.sup,?_⟩
  intro τ _ _ x hx σ hσ
  have ev : ∀ᶠ i in thinU.f, ∀ j, ∀ᶠ e in T.pat.f,
      T.I.size (x j ⊓ T.X i e) ≤ (σ / 3) * zMass i ^ k := by
    rw [eventually_all]
    intro j
    exact h.interpolate (fun _ => x j) (.of_forall fun _ => (hx j).1) (hx j).1 (hx j).2
      (by simp) (by positivity)
  obtain ⟨i,ih,il⟩ := (ev.and (h.large (by norm_num : (0:ℝ) < 1/2))).exists
  obtain ⟨e,eh⟩ := (eventually_all.mpr ih).exists
  refine ⟨_,h.mem i e,fun j => (eh j).trans_lt ?_⟩
  linarith only [mul_le_mul_of_nonneg_left (il e) hσ.le, mul_pos hσ (pow_pos (zMass_pos i) k)]

private structure Approx (T : Target S k E) (i : ZIdx) (d : Cut S)
    (a : Cut S) (ε : ℝ) : Prop where
  rel : a.Rel T.I (T.B i)
  dom : a.dom = T.I.hi
  support : Supports T.s a
  kill : d ≤ a.ker
  err : (T.B i).size a.mulVal ≤ ε * zMass i ^ k
  fill : ∃ t, T.pat.Enough i t ∧ ∀ e ∈ t,
    (1 - ε) * zMass i ^ k ≤ (T.B i).size (a.image (T.X i e))

variable (D : ZIdx → Cut S) {u : Cut S} (du : ∀ᶠ i in thinU.f, D i ∈ Λ) (hu : u ∈ Λ)
  (hn : u ≠ T.I.hi) (g : Tendsto (fun i => (D i).gap u) thinU.f (𝓝 0))
include du hu hn g

private lemma approx {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in thinU.f, ∃ a, Approx T i (D i) a ε := by
  have he' : 0 < ε/3 := by positivity
  filter_upwards [du,h.quot,h.inj,h.interpolate D du hu hn g he',h.large he']
      with i di bi inj meet large
  obtain ⟨t,ht,tn,tm⟩ := T.pat.exists_set i _ (inj.and meet).frequently
  have : Nonempty (↥t) := tn.to_subtype
  obtain ⟨a,as',ar,ad,ak,ae,af⟩ := h.natural.project h.supp h.supports bi (h.foil.supports i)
    (fun j : t => T.X i j) (fun j => h.mem i j) (fun j => (tm _ j.2).1)
    di (mul_pos he' (pow_pos (zMass_pos i) k)) (fun j => (tm _ j.2).2)
  refine ⟨a,ar,ad,as',ak,?_,_,ht,fun e et => ?_⟩
  · linarith only [ae,mul_pos he (pow_pos (zMass_pos i) k)]
  · exact le_trans (by linarith only [large e]) (af ⟨e,et⟩)

open SatAux in
private lemma diag :
    ∃ (A : ZIdx → Cut S) (ε : ZIdx → ℝ), Tendsto ε thinU.f (𝓝 0) ∧
      ∀ᶠ i in thinU.f, Approx T i (D i) (A i) (ε i) := by
  have p (j : ZIdx) := h.approx D du hu hn g (zMass_pos j)
  obtain ⟨b,ev,lim⟩ := ((ev_diagonal thinU.f thinU (.of_forall p)).and
    (ev_tendsto thinU.f thinU (fun _ => tendsto_const_nhds) tendsto_zMass)).exists
  classical
  have ch (i) : ∃ a, (∃ a, Approx T i (D i) a (zMass (b i))) → Approx T i (D i) a (zMass (b i)) :=
    by
      by_cases h : ∃ a, Approx T i (D i) a (zMass (b i))
      · exact h.imp fun _ ha _ => ha
      · exact ⟨⊥,fun he => (h he).elim⟩
  choose A hA using ch
  exact ⟨A,_,lim,ev.mono hA⟩

lemma solve [Zoom] : ∃ a, Solution T a ∧ zCut k D ≤ a.ker := by
  obtain ⟨A,ε,lim,ev⟩ := h.diag D du hu hn g
  have zr := Ivl.ZRep.std k T.I
  have zb := h.foil.zRep
  have dz := zr.hi.of_le (du.mono fun _ hi => (h.has hi).2)
  have za := (zr.prod zb).hi.of_le (ev.mono fun _ hi => hi.rel.2)
  have rel : (zCut k A).Rel (T.I.map (zStd k)) (zIvl k T.B) :=
    (zr.prod zb).has za (ev.mono fun _ hi => hi.rel)
  refine ⟨_,⟨⟨rel, za.dom.eq zr.hi (ev.mono fun _ hi => hi.dom),?_⟩,
    A,za,ev.mono fun _ hi => ⟨hi.rel,hi.dom,hi.support⟩,?_⟩,
    dz.le za.ker (ev.mono fun _ hi => hi.kill)⟩
  · rw [← rel.has_mulVal.size_eq_zero,zb.size za.mulVal,
        ZRank.cls_eq_zero_iff (zb.bdd_size za.mulVal)]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
      (ev.mono fun i hi => div_nonneg hi.rel.has_mulVal.size_nonneg (pow_pos (zMass_pos i) k).le)
      (ev.mono fun i hi => (div_le_iff₀ (pow_pos (zMass_pos i) k)).mpr hi.err)
  · intro r hr
    filter_upwards [ev,lim.eventually (gt_mem_nhds hr)] with i hi (bi : ε i < r)
    obtain ⟨t,ht,fill⟩ := hi.fill
    refine ⟨_,ht,fun e et => le_trans ?_ (fill e et)⟩
    exact mul_le_mul_of_nonneg_right (by gcongr) (pow_pos (zMass_pos i) k).le

end Anvil

lemma Anvil.solve_const [Zoom] {Λ : Set (Cut S)} (h : Anvil T Λ)
    {u} (hu : u ∈ Λ) (hn : u ≠ T.I.hi) :
    ∃ a, Solution T a ∧ u.map (zStd k) ≤ a.ker := by
  rw [← (Cut.ZRep.std k u).zCut_eq]
  apply h.solve _ (.of_forall fun _ => hu) hu hn
  simp

end Forge

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
