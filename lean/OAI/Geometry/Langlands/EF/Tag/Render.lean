module

public import OAI.Geometry.Langlands.EF.Tag.StepAPI
import OAI.Geometry.Langlands.EF.DSLOps
import OAI.Geometry.Langlands.EF.Rewire.Repack
import OAI.Geometry.Langlands.EF.FS.FastSum
import OAI.Geometry.Langlands.EF.XorOps

/-!
# Rendering a final plan as an XV tensor

We can realize many copies of a TV tensor (the final cell tensor
from cutting the plan) simply by assigning them equally to lanes.
The only problem: our final pins need to expose the original
worker layout. The assignment of workers to cells depends on a
global parameter in our sum, and doesn't respect lanes at all.

So for each pin bit we have to check correctness under this assignment,
which we can do with just an address-indexed projection. The corresponding
one-bit XV lemma is `Route`. It takes some extra pins for a fixed code;
the same code will be used for all the bits.
-/

noncomputable section

namespace OAI.Geometry.Langlands.EF.Tag.Render

@[expose] public section

def groupSize (s : Scale) := s.T / s.H

/-- Extra pins for fixed code. -/
abbrev Code (s : Scale) := BitVec (groupSize s * s.t)

/-- Pins for address-indexed projection check:
addresses, values, then values in addressed order. -/
abbrev Row (s : Scale) (I α : Type) :=
  (I → Addr s) × (s.Core → α) × (I → α)

def routeVal {s : Scale} (e : Addr s ≃ Workers s)
    {I α : Type} (x : s.Lane → Row s I α) : ℤ :=
  iv (∀ l i, (x (e ((x l).1 i)).1).2.1 (e ((x l).1 i)).2 = (x l).2.2 i)

/-- Route one bit. -/
def Route (s : Scale) : Prop :=
  ∀ (e : Addr s ≃ Workers s) (I : Type) [Finite I], Nat.card I = groupSize s →
    ∃ (R : (s.Lane → Row s I Bool × Code s) → ℤ) (d : s.Lane → Code s),
      XV (groupSize s * s.t) R ∧
        ∀ x, R (fun l => (x l, d l)) = routeVal e x

/-- Growth conditions. -/
structure Room (s : Scale) (k H : ℕ) : Prop where
  label :
    groupSize s * (s.t ^ 7 * s.T) +
      (groupSize s * s.n ^ 10 + groupSize s * s.t) ≤ s.tiny 12 / s.H
  coeff :
    s.t ^ 7 * s.T ^ 10 + (1 + (s.h ^ 2 + s.H * (s.tiny 12 / s.H))) +
      s.t ^ 7 * s.T ^ 2 ≤ s.tiny 11
  power : H * (s.t ^ 7 * s.e) ≤ s.e ^ 2
  body :
    (k * 2 * s.r + s.r * s.t) * (groupSize s * s.t) +
      groupSize s * s.r * s.t ^ 12 +
      groupSize s * (k * 2 * s.r + s.r * s.t) ≤ s.e * s.t ^ 16 / s.H

end

variable {s : Scale} {I α : Type} [Finite I] [Bits α]

/-- Route all bits using the same code. -/
lemma route (h : Route s) (e : Addr s ≃ Workers s)
    (hi : Nat.card I = groupSize s) :
    ∃ (R : (s.Lane → Row s I α × Code s) → ℤ) (d : s.Lane → Code s),
      XV (width α * (groupSize s * s.t)) R ∧
        ∀ x, R (fun l => (x l, d l)) = routeVal e x := by
  obtain ⟨R, d, xv, hr⟩ := h e I hi
  let bit (p : pos α) (x : Row s I α) : Row s I Bool :=
    (x.1, fun i => bits (x.2.1 i) p, fun i => bits (x.2.2 i) p)
  have rb (p) : Rewire (bit p) := by
    apply Rewire.of_zero
    unfold bit
    tvolume
    simp
  refine ⟨fun x => ∏ᶠ p, R (fun l => (bit p (x l).1, (x l).2)), d, ?_, fun x => ?_⟩
  · have cost : width α * (groupSize s * s.t) = ∑ᶠ _ : pos α, groupSize s * s.t := by
      simp [FS.sum_const, width]
    rw [cost]
    exact XV.finprod fun p => xv.rewire (.pair ((rb p).comp .fst) .snd)
  · have hb (p) := hr (fun l => bit p (x l))
    simp only [hb, routeVal, bit, ← iv_forall]
    congr 1
    apply propext
    constructor
    · exact fun h l i => bits.injective (funext fun p => h p l i)
    · exact fun h p l i => congrArg (fun a => bits a p) (h l i)

variable {δ : Type} [Bits δ]

/-- Place one copy per lane. Settings will hold the extra pins,
addresses specifying worker assignments, and the fixed code. -/
lemma place (h : Route s) (e : Addr s ≃ Workers s)
    (hi : Nat.card I = groupSize s) {F : δ × (I → α) → ℤ}
    {v : ℕ} (tv : TV v F)
    (hw : width (δ × (I → Addr s) × Code s) ≤ width (Label s)) :
    ∃ (f : (s.Lane → δ × (I → Addr s)) → s.Lane → Label s)
      (B : (s.Lane → Label s × (s.Core → α)) → ℤ),
      Rewire f ∧
      XV (width α * (groupSize s * s.t) + v + width (I → α)) B ∧
      ∀ z (x : Workers s → α),
        B (fun l => (f z l, fun i => x (l, i))) =
          ∏ᶠ l, F ((z l).1, fun i => x (e ((z l).2 i))) := by
  obtain ⟨R, d, xv, hr⟩ := route (α := α) h e hi
  obtain ⟨enc, read, he, hg, split⟩ := Rewire.exists_split hw
  let r (a : (Label s × (s.Core → α)) × (I → α)) : Row s I α × Code s :=
    (((read a.1.1).2.1, a.1.2, a.2), (read a.1.1).2.2)
  have rg : Rewire (fun a : (Label s × (s.Core → α)) × (I → α) => read a.1.1) :=
    hg.comp (.comp .fst .fst)
  have rr : Rewire r :=
    .pair (.pair (.comp .fst (.comp .snd rg)) (.pair (.comp .snd .fst) .snd))
      (.comp .snd (.comp .snd rg))
  refine ⟨fun z l => enc ((z l).1, (z l).2, d l), _, ?_,
    ((xv.rewire rr).mul ((XV.ofTV tv).rewire (.pair (.comp .fst rg) .snd))).trace, ?_⟩
  · exact .pi fun l => he.comp
      ((Rewire.fst.pair (.pair .snd (.const (d l)))).comp (.eval l))
  · intro z x
    simp only [r, split _]
    have val (y : s.Lane → I → α) :=
      hr (fun l => ((z l).2, fun i => x (l, i), y l))
    simp only [val, routeVal, Prod.mk.eta]
    rw [finsum_eq_single _ (fun l i => x (e ((z l).2 i)))]
    · simp
    · intro y hy
      have he : ¬ ∀ l i, x (e ((z l).2 i)) = y l i :=
        fun eq => hy (funext fun l => funext fun i => (eq l i).symm)
      simp [he]

variable {k : ℕ} {β S : Type} [Bits β] [Bits S]

abbrev Record (s : Scale) := Bool × s.Cost × (s.Lane → Label s)

/-- Use a TC table of records to collect valid choices.
Each valid record gives one summand: a dyadic multiple of
the XV tensor with settings as specified. -/
lemma collect {B : (s.Lane → Label s × (s.Core → Pin s k β)) → ℤ}
    (xv : XV (s.e * s.t ^ 16 / s.H) B)
    {f : S → Record s} {v : ℕ} (tc : TC v f)
    (hv : v + width (Record s) + width S ≤ s.tiny 11)
    (bound : ∀ w, (f w).1 = true → (s.exp (f w).2.1).natAbs ≤ s.e ^ 2) :
    ∃ o : Output s k β, o.Good ∧
      ∀ x, o.eval x = ∑ᶠ w, if (f w).1 then
        2 ^ s.exp (f w).2.1 * (B (fun l => ((f w).2.2 l, fun i => x (l, i))) : ℚ)
        else 0 := by
  refine ⟨⟨fun z => ∑ᶠ w, iv (f w = (true, z.2, z.1)), B⟩, ⟨?_, ?_, xv⟩, ?_⟩
  · exact ((tc.graph.rewire (.pair .snd (.comp (.pair (.const true) (.pair .snd .fst)) .fst)))
      |>.trace).mono hv
  · intro τ j h
    obtain ⟨w, hw⟩ := FS.exists_ne_of_sum_ne h
    have eq : f w = (true, j, τ) := by
      by_contra hn
      exact hw (by simp [hn])
    simpa only [eq] using bound w (by rw [eq])
  · intro x
    simp only [Output.eval, FS.intCast_sum, mul_finsum, finsum_mul]
    conv_lhs => arg 1; ext; rw [FS.sum_comm]
    rw [FS.sum_comm]
    apply finsum_congr
    intro w
    rcases e : f w with ⟨_ | _, j, τ⟩
    · simp
    · rw [finsum_eq_single _ τ, finsum_eq_single _ j]
      · simp
      · intro j' h; simp [Ne.symm h]
      · intro τ' h; simp [Ne.symm h]

variable {m b q H : ℕ}

abbrev Settings (p : Plan s k β m b) := Fin m → p.D × (Fin b → Addr s)

lemma body (h : Route s) (room : Room s k H)
    (hw : width β ≤ s.r * s.t)
    (size : m * b = s.T) (div : s.H ∣ m) (hq : q ≤ s.t ^ 7)
    {p : Plan s k β m b} (good : p.Good q H) (tv : TV (b * s.r * s.t ^ 12) p.cell)
    (e : Addr s ≃ Workers s) :
    ∃ (g : Settings p → s.Lane → Label s)
      (B : (s.Lane → Label s × (s.Core → Pin s k β)) → ℤ),
      Rewire g ∧ XV (s.e * s.t ^ 16 / s.H) B ∧
        ∀ z (x : Workers s → Pin s k β),
          B (fun l => (g z l, fun i => x (l, i))) =
            ∏ᶠ i, p.cell ((z i).1, fun j => x (e ((z i).2 j))) := by
  obtain ⟨n, hn⟩ := div
  obtain ⟨σ⟩ : Nonempty (s.Lane × Fin n ≃ Fin m) := Finite.card_eq.mp (by
    rw [Nat.card_prod, s.card_lane, Nat.card_fin, Nat.card_fin, ← hn])
  have hs : n * b = groupSize s := by
    have hpos : 0 < s.H := by rw [s.H_eq]; positivity
    rw [groupSize, ← size, hn, mul_assoc, Nat.mul_div_cancel_left _ hpos]
  let I := Fin n × Fin b
  have hi : Nat.card I = groupSize s := by simpa [I, Nat.card_prod]
  -- Pack `n` cells for one lane and apply `place`.
  let F (x : (Fin n → p.D) × (I → Pin s k β)) :=
    ∏ᶠ i, p.cell (x.1 i, fun j => x.2 (i, j))
  have tvF : TV (groupSize s * s.r * s.t ^ 12) F := by
    unfold F
    tvolume [tv]
    simp [FS.sum_const, ← hs, mul_assoc]
  have label : width ((Fin n → p.D) × (I → Addr s) × Code s) ≤ width (Label s) := by
    simp only [Addr, Code, Label, width_prod, width_fun, width_bitVec, hi, Nat.card_fin]
    refine le_trans (Nat.add_le_add_right ?_ _) room.label
    refine (Nat.mul_le_mul_left _ good.widthD).trans ?_
    rw [← hs, mul_assoc b, mul_assoc n b]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hq))
  obtain ⟨f, B, rf, xv, val⟩ := place h e hi tvF label

  -- Undo packing.
  let dist (z : Settings p) (l : s.Lane) :=
    (fun i => (z (σ (l, i))).1, fun t : I => (z (σ (l, t.1))).2 t.2)
  refine ⟨fun z => f (dist z), B, rf.comp ?_, xv.mono ?_, ?_⟩
  · apply Rewire.of_zero
    unfold dist
    tvolume
    simp
  · have wp : width (Pin s k β) ≤ k * 2 * s.r + s.r * s.t := by
      simpa [Pin, Axis] using hw
    rw [width_fun, hi]
    exact le_trans (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_right _ wp) _)
      (Nat.mul_le_mul_left _ wp)) room.body
  · intro z x
    rw [val]
    conv_rhs => rw [← finprod_comp_equiv σ, FS.prod_prod_type]

public theorem atScale (h : Route s) (room : Room s k H) : RenderAt s k H := by
  intro β _ hw m b q size div hq p good tv e
  obtain ⟨g, B, rg, xv, val⟩ := body h room hw size div hq good tv e
  let f (w : p.S) : Record s := ((p.desc w).1, (p.desc w).2.1, g (p.desc w).2.2)
  have tc : TC (0 + q * s.T ^ 10) f :=
    (TC.rewire (.pair .fst (.pair (.comp .fst .snd)
      (rg.comp (.comp .snd .snd))))).comp good.tc
  rw [zero_add] at tc
  have cost : q * s.T ^ 10 + width (Record s) + width p.S ≤ s.tiny 11 := by
    simp only [Record, Scale.Cost, Label, width_prod, width_bool, width_fun,
      width_bitVec, s.card_lane]
    exact le_trans (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_right _ hq) _)
      (good.widthS.trans (Nat.mul_le_mul_right _ hq))) room.coeff
  have bound : ∀ w, (f w).1 = true → (s.exp (f w).2.1).natAbs ≤ s.e ^ 2 :=
    fun w v => (good.range w v).trans ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hq)).trans
      room.power)
  obtain ⟨o, ho, ev⟩ := collect xv tc cost bound
  refine ⟨o, ho, fun x => ?_⟩
  simpa only [Plan.eval, f, val, Function.comp_apply, FS.intCast_prod] using ev x

end OAI.Geometry.Langlands.EF.Tag.Render
