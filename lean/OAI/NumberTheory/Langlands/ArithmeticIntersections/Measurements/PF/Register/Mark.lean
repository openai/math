module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Register.Seat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Dress

/-!
# Encoding row scores in small legs

Two-way comparison after marking rows with auxiliary tags. `paid_upper`
via cheap diagonal projections; `seat_lower` via erasing markers.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Register

open Filter Topology

open OC Literal _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
open scoped Ac
open Tensor (Format)
open Meters (favg)

variable {s : Scale} {f : Oscillator.Frame s}
variable {N I L S : Type} {F : Format S I} {r : Account}
variable {p₀ : Nat.Primes} {K : GField}
variable {A B : Bundle s}

structure Mark (A B : Bundle s) where
  J : Type
  T : Type
  [fJ : Finite J]
  [fT : Finite T]
  j : ∀ k, A.Row k → J
  t : ∀ k, B.Row k → T

attribute [instance] Mark.fJ Mark.fT

namespace Mark
open Classical
variable (m : Mark A B)

abbrev Index (I : Type) := (m.J × I) × m.T

def fmt (F : Format S I) : Format (S ⊕ Bool) (m.Index I) :=
  ((Format.single (.inr false)).prod (F.map Sum.inl)).prod (.single (.inr true))

def fee (u : m.J → ℝ) (v : m.T → ℝ) (w : Bill A B F) (i : m.Index I) : ℝ :=
  u i.1.1 + w.score i.1.2 + v i.2

lemma ok (u v) (w : Bill A B F) : (m.fmt F).LocalSum (m.fee u v w) :=
  .prod (.prod (.single ..) (w.ok.map _)) (.single ..)

abbrev seat (P : Placement A B F) (z) (h : (m.fmt F).LocalSum z) :
    Seat (m.fmt F) where
  tin := P.tin
  tout := P.tout
  coord := Sum.elim P.coord (fun
    | false => P.tin • Complex.I
    | true => P.tout • Complex.I)
  score := z
  ok := h

abbrev paid (P : Placement A B F) (u v) := m.seat P _ (m.ok u v P.toBill)

def fill (x : L → I → Block K A B) : L → m.Index I → Mat A.joint B.joint K :=
  fun l i k b a =>
    if i.1.1 = m.j k a ∧ i.2 = m.t k b then x l i.1.2 k b a else 0

lemma fill_map (x : L → I → Block K A B) {R : Type} [CommRing R] (σ : K →+* R) (l i k b a) :
    (m.fill x l i).map σ k b a =
      if i.1.1 = m.j k a ∧ i.2 = m.t k b then σ (x l i.1.2 k b a) else 0 := by
  change σ (if _ then _ else _) = _
  rw [apply_ite σ, map_zero]

variable [Finite I] (P : Placement A B F)

lemma paid_fmt (a : Apt N) (u v) (y i i')
    (h : ((Tags.single (0,P.tin) u ⊗ₜₛ P.tag a) ⊗ₜₛ Tags.single (0,P.tout) v).fmt.eqAt y i i') :
    ((m.paid P u v).tag a).fmt.eqAt y i i' := by
  rintro j hj
  rw [Tags.pair_eqAt, Tags.pair_eqAt, Tags.single_eqAt, Tags.single_eqAt] at h
  rw [fmt, Format.prod_eqAt, Format.prod_eqAt, Format.single_eqAt, Format.single_eqAt]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro rfl; apply h.left.left
    rw [← hj]; simp [Config.coord, Apt.site]
  · rintro j' rfl; exact h.left.right j' hj
  · rintro rfl; apply h.right
    rw [← hj]; simp [Config.coord, Apt.site]

lemma erase (a : Apt N) (z hz) :
    Erasure ((m.seat P z hz).tag a).fmt (P.tag a).fmt (fun _ => True)
      (fun i => some i.1.2) where
  drop := by simp
  localize i i' _ _ j j' e e' y h := by
    obtain rfl := Option.some.inj e
    obtain rfl := Option.some.inj e'
    intro t q
    exact (h (.inl t) q).1.2 _ rfl

private lemma leaf_zero (X : Space s) (t k a) :
    (Bundle.leaf X t).score k a = 0 :=
  Bundle.score_leaf ..

variable [Finite L] {P}
variable {x : L → I → Block K A B} {w : (K →+* ℂ) → Bill A B F}
variable (c : Credits f r.E p₀ K x w)
variable (X : Framed f N) (a : Apt N)

include c

theorem paid_upper (h : P.forward) (u : m.J → ℝ) (v : m.T → ℝ)
    (hu : ∀ᶠ k in s.U, ∀ a, u (m.j k a) ≤ P.inputScore k a)
    (hv : ∀ᶠ k in s.U, ∀ b, v (m.t k b) ≤ P.outputScore k b)
    (p : Nat.Primes) (i : X.sample p) :
    Valid (localBudget f p) (.leaf A.joint P.tin) (.leaf B.joint P.tout)
      ((m.paid P u v).tag a) (fun l j => (m.fill x l j).map (X.embed K p i)) ∧
    (m.paid P u v).read X a K (m.fill x) p i ≤ X.read K a P x p i := by
  have r := (X.fixed p i).readerLaw
  obtain ⟨g,le⟩ := r.dress (A := P.input) (B := P.output)
    (A' := .leaf A.joint P.tin) (B' := .leaf B.joint P.tout)
    (ta := P.tin) (tb := P.tout) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (Bundle.grade_leaf ..) (Bundle.grade_leaf ..) u v m.j m.t (fun _ => id) (fun _ => id)
    (by simp only [leaf_zero, zero_add]; exact hu) (by simp only [leaf_zero, zero_add]; exact hv)
    (c.valid p (X.embed K p i) a h)
  obtain ⟨g',le'⟩ := r.squeeze_equiv g (.refl _) (.refl _) (U := (m.paid P u v).tag a)
    (g := fun l j => (m.fill x l j).map (X.embed K p i)) (.refl _) (m.paid_fmt P a u v)
    (fun _ _ => .of_forall fun _ _ _ => fill_map ..)
    (fun _ _ => .of_forall fun _ _ _ _ => le_refl _)
  exact ⟨g',le'.trans le⟩

theorem seat_lower (h : P.forward) (z hz) (ε : ℝ)
    (he : ∀ᶠ k in s.U, ∀ l i b a, x l i k b a ≠ 0 →
      P.total i k b a ≤ z ((m.j k a, i), m.t k b) + ε)
    (p : Nat.Primes) (i : X.sample p) :
    X.read K a P x p i ≤ ((m.seat P z hz).read X a K (m.fill x) p i).shift ε := by
  let σ := X.embed K p i
  let U := (m.seat P z hz).tag a
  let M := Bundle.leaf A.joint P.tin
  let H := Bundle.leaf B.joint P.tout
  let y : Entries (QpBar p) L M H U := fun l j => (m.fill x l j).map σ
  have v : Valid (localBudget f p) M H U y := by
    obtain ⟨u,hu⟩ := P.input.jointScores.bound
    obtain ⟨v,hv⟩ := P.output.jointScores.bound
    have good := (m.paid_upper c X a h (fun _ => -u) (fun _ => -v)
      (hu.mono fun _ h a => (abs_le.mp (h a)).1)
      (hv.mono fun _ h b => (abs_le.mp (h b)).1) p i).1
    exact ⟨good.grade, good.runs⟩
  have r := (X.fixed p i).readerLaw
  obtain ⟨_,eq⟩ := r.join (ta := P.tin) (tb := P.tout) (fun _ => rfl) (fun _ => rfl)
    (c.valid p σ a h)
  refine eq.ge.trans ?_
  let ma : Route (P.input.join P.tin) M := .rescore M _
  let mb : Route (P.output.join P.tout) H := .rescore H _
  refine le_trans ?_ (r.thin v ma mb (U := P.tag a) _ _ (m.erase P a z hz)
    (fun _ _ => .of_forall fun _ _ _ _ => trivial) ε ?_)
  · apply le_of_eq
    congr 1
    funext l j k b a
    change _ = ∑ᶠ t : m.Index I, if some t.1.2 = some j then
      (m.fill x l t).map σ k b a else 0
    rw [finsum_eq_single _ ((m.j k a, j), m.t k b)]
    · rw [ite_eq_left rfl, fill_map, ite_eq_left ⟨rfl,rfl⟩]
    · rintro ⟨⟨j₁, i⟩, j₂⟩ ne
      split
      · rename_i e; obtain rfl := Option.some.inj e
        rw [fill_map, ite_eq_right (by rintro ⟨e,e'⟩; exact ne (Prod.ext (Prod.ext e rfl) e'))]
      · rfl
  · rintro d hd l ⟨⟨j₁,j⟩,j₂⟩ j' e; obtain rfl := Option.some.inj e
    filter_upwards [he] with k h b a hn
    change (m.fill x l _).map σ k b a ≠ 0 at hn
    rw [fill_map] at hn
    split at hn
    · rename_i g
      obtain ⟨rfl,rfl⟩ : j₁ = m.j k a ∧ j₂ = m.t k b := g
      rw [Bundle.score_join, Bundle.score_join, leaf_zero, leaf_zero, zero_add, zero_add]
      exact (h l j b a (fun e => hn (by rw [e,map_zero]))).trans (by gcongr)
    · contradiction

variable {Q : Nat.Primes → Placement A B F}
variable (e : Balance r K x w P Q)

omit [Finite I] [Finite L] c in
include e in
theorem layout (z hz) (u : Nat.Primes → m.J → ℝ) (v : Nat.Primes → m.T → ℝ) :
    r.rate • (m.seat P z hz).cfg.layout =
    ∑ p ∈ r.E, (m.paid (Q p) (u p) (v p)).cfg.layout := by
  refine Prod.ext (funext fun _ => ?_) (Prod.ext (funext fun _ => ?_) (funext fun j => ?_))
  · rw [Prod.fst_sum, Finset.sum_apply]; exact e.tin
  · rw [Prod.snd_sum, Prod.fst_sum, Finset.sum_apply]; exact e.tout
  · rw [Prod.snd_sum, Prod.snd_sum, Finset.sum_apply]
    rcases j with j|(_|_)
    · exact e.coord j
    · change r.rate • P.tin • Complex.I = ∑ p ∈ r.E, (Q p).tin • Complex.I
      rw [smul_smul, e.tin, Finset.sum_smul]
    · change r.rate • P.tout • Complex.I = ∑ p ∈ r.E, (Q p).tout • Complex.I
      rw [smul_smul, e.tout, Finset.sum_smul]

end Mark
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Register
