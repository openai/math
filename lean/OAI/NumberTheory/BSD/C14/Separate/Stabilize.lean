module

public import OAI.NumberTheory.BSD.C14.Separate.Challenges
import OAI.NumberTheory.BSD.C14.Separate.Step

/-!
# Stabilize while retaining displacement

For one lens at a time, approximately minimize the squared norm subject to
two constraints: dominance of calls between shifts, and proximity to the
original flag even after adding any future comparison word and shifting by it
(already true at the start by hypothesis). These constraints are preserved
under a midpoint update: add the word, take the midpoint with the shifted flag,
remove by adding an opposite of the word. For proximity, both distances before
taking the midpoint are controlled at once: one uses proximity, the other moves
the current shift across and uses proximity for the combined word.
No cost in proximity proportional to the number of updates.

We don't use rounding here; we'll round afterwards for price comparisons.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C14.Separate
open ShaFiniteness HeckeWeil.AR

variable {σ : Type*} {B : Bank σ}

structure Candidate (B : Bank σ) (I : Finset ℕ) (x : B.X) : Prop where
  on_bits : B.On (bits I) x
  neutral : B.Neutral x
  boxed : Boxed x
  trace : len x = 0

variable {u : Param}

/-- Moves little under any future comparison, after adding its word score.
Two tolerances: 0.0001 initially, `τ u` after stabilization. -/
def Stable (s : Seed) (m : Gauge B) (y : Reg u.Γ)
    (I : Finset ℕ) (x : B.X) (r : ℝ) : Prop :=
  ∀ c : Probe u, Disjoint I c.J →
    dist (cadd x (c.score s m)) (B.act (c.gate y) (cadd x (c.score s m))) ≤ r

structure Feasible (s : Seed) (m : Gauge B) (y : Reg u.Γ)
    (a : B.X) (I : Finset ℕ) (x : B.X) : Prop extends Candidate B I x where
  sub : y.bits ⊆ I
  calls ⦃J : Finset ℕ⦄ (hd : Disjoint I J)
      ⦃f g⦄ (hf : DependsOn f J) (hg : DependsOn g J) (t : ℝ) :
    call (B.act (y.subGate f) x) (B.act (y.subGate g) x) t ≤
    call (B.act (y.subGate f) a) (B.act (y.subGate g) a) t
  prox (c : Probe u) (hd : Disjoint I c.J) :
    dist (cadd x (c.score s m)) (B.act (c.gate y) (cadd a (c.score s m))) ≤ 0.0001

variable {s : Seed} {m : Gauge B} {y : Reg u.Γ} {I I' : Finset ℕ} {a x : B.X}

lemma Stable.mono {r : ℝ} (h : Stable s m y I x r) (hi : I ⊆ I') :
    Stable s m y I' x r :=
  fun c hd => h c (hd.mono_left hi)

lemma Feasible.mono (h : Feasible s m y a I x) (hi : I ⊆ I') :
    Feasible s m y a I' x :=
  { h with
    sub := h.sub.trans hi
    on_bits := h.on_bits.mono (bits_mono hi)
    calls := fun _ hd => h.calls (hd.mono_left hi)
    prox := fun c hd => h.prox c (hd.mono_left hi) }

lemma Feasible.dist (h : Feasible s m y a I x) : dist x a ≤ 0.0001 := by
  obtain ⟨c,hJ,hp,hg⟩ := Probe.trivial s m y
  simpa only [hp, hg, cadd_zero, B.act_one] using h.prox c (by simp [hJ])

private lemma improve (ha : Candidate B y.bits a) (h : Feasible s m y a I x)
    (c : Probe u) (hd : Disjoint I c.J) :
    ∃ x', Feasible s m y a (I ∪ c.J) x' ∧
      dist 0 x' ^ 2 ≤ dist 0 x ^ 2 -
        dist (cadd x (c.score s m)) (B.act (c.gate y) (cadd x (c.score s m))) ^ 2 / 4 := by
  obtain ⟨n, hn, hnn, opp⟩ := normRead_opp s m c.bal c.dep
  change cadd (c.score s m) n = 0 at opp
  have hc := hd.mono_left h.sub
  have fix : B.act (c.gate y) (c.score s m) = _ := c.act_fix s m hc _
  have hx := h.on_bits.mono (bits_mono (show I ⊆ I ∪ c.J from Finset.subset_union_left))
  have hp := (c.score_on s m).mono (bits_mono (Finset.subset_union_right (s₁ := I)))
  have hn' := hn.mono (bits_mono (Finset.subset_union_right (s₁ := I)))
  have hs := hx.cadd hp
  have hn₀ := h.neutral.cadd (c.neutral s m)
  refine ⟨step (c.gate y) (c.score s m) n x, {
    on_bits := (hs.chord (hs.act_bits (c.on h.sub)) _).cadd hn'
    neutral := (hn₀.chord (hn₀.act _) _).cadd hnn
    boxed := step_boxed fix opp h.boxed
    trace := (step_len opp).trans h.trace
    sub := h.sub.trans Finset.subset_union_left
    calls := ?_
    prox := ?_
  }, step_energy fix opp⟩
  · intro J hj f g hf hg t
    obtain ⟨hj,hj'⟩ := Finset.disjoint_union_left.mp hj
    have commute {k : TapeBits → u.Γ} (hk : DependsOn k J) :
        B.act (y.subGate k) (step (c.gate y) (c.score s m) n x) =
        step (c.gate y) (c.score s m) n (B.act (y.subGate k) x) := by
      apply act_step _ (c.act_fix s m hc _) _
      · have hkc := Reg.control (hj.mono_left h.sub) hk
        rw [Probe.gate, Commute, SemiconjBy, ← hkc.subGate_add (c.control hc),
          ← (c.control hc).subGate_add hkc, add_comm]
      · apply hn.act_fix _ (disjoint_bits.mpr (Finset.disjoint_union_left.mpr ⟨hd,hj'.symm⟩))
        exact Reg.subGate_on (fun _ i => Finset.mem_union_left _ (h.sub i))
          (fun _ _ e => hk fun _ i => e _ (Finset.mem_union_right _ i))
    rw [commute hf, commute hg]
    exact (step_call opp ..).trans (h.calls hj hf hg t)
  · intro d hj
    rw [ext_step (disjoint_bits.mpr hj) hx hp hn' (c.on h.sub) (d.score_on s m)]
    obtain ⟨hj,hj'⟩ := Finset.disjoint_union_left.mp hj
    have haI := ha.on_bits.mono (bits_mono h.sub)
    have he := (disjoint_bits (σ := σ)).mpr (Finset.disjoint_union_left.mpr ⟨hd, hj'.symm⟩)
    have ha' : B.On (bits (I ∪ d.J)) (cadd a (d.score s m)) :=
      (haI.mono (bits_mono Finset.subset_union_left)).cadd
        ((d.score_on s m).mono (bits_mono Finset.subset_union_right))
    refine step_dist he (ha'.act_bits (d.on h.sub)) (c.score_on s m) hn opp (h.prox d hj) ?_
    -- The shifted endpoint uses the joint probe with product shift.
    obtain ⟨e, heJ, heS, heG⟩ := c.combine s m d hj' hc (hj.mono_left h.sub)
    have hjt : Disjoint I (c.J ∪ d.J) := Finset.disjoint_union_right.mpr ⟨hd,hj⟩
    have eq {z} (hz : B.On (bits I) z) :
        cadd z (e.score s m) = cadd (cadd z (d.score s m)) (c.score s m) := by
      rw [heS, cadd_comm (c.score s m)]
      exact (ext_assoc (disjoint_bits.mpr hjt) hz
        ((d.score_on s m).mono (bits_mono Finset.subset_union_right))
        ((c.score_on s m).mono (bits_mono Finset.subset_union_left))).symm
    have := h.prox e (heJ.symm ▸ hjt)
    have fix' : B.act (d.gate y) (c.score s m) = _ := c.act_fix s m hc _
    rwa [eq h.on_bits, eq haI, heG, B.act_mul, B.act_cadd (d.gate y), fix'] at this

lemma stabilize (ha : Candidate B y.bits a)
    (hs : Stable s m y y.bits a 0.0001) :
    ∃ (I : Finset ℕ) (x : B.X), Feasible s m y a I x ∧ Stable s m y I x (τ u) := by
  let S : Set ℝ := { z | ∃ I x, Feasible s m y a I x ∧ z = dist 0 x ^ 2 }
  have ha' : Feasible s m y a y.bits a :=
    ⟨ha, le_rfl, fun _ _ _ _ _ _ _ => le_rfl, hs⟩
  have hS : S.Nonempty := ⟨_, _, _, ha', rfl⟩
  have hb : BddBelow S := ⟨0, by rintro _ ⟨_, _, _, rfl⟩; positivity⟩
  have ht := τ_pos u
  obtain ⟨_, ⟨I,x,hx,rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hS
    (show sInf S < sInf S + τ u ^ 2 / 4 from lt_add_of_pos_right _ (by positivity))
  refine ⟨I,x,hx,fun c hd => le_of_sq_le_sq ?_ ht.le⟩
  obtain ⟨_, hf, hen⟩ := improve ha hx c hd
  linarith only [csInf_le hb ⟨_, _, hf, rfl⟩, hlt, hen]

lemma stabilize_all {V : Type*} [Finite V] {a : V → B.X}
    (ha : ∀ v, Candidate B y.bits (a v))
    (hs : ∀ v, Stable s m y y.bits (a v) 0.0001) :
    ∃ (I : Finset ℕ) (x : V → B.X), y.bits ⊆ I ∧
      (∀ v, Feasible s m y (a v) I (x v)) ∧ (∀ v, Stable s m y I (x v) (τ u)) := by
  let := Fintype.ofFinite V
  choose J x hx hx' using fun v => stabilize (ha v) (hs v)
  let I := y.bits ∪ Finset.univ.biUnion J
  have hi (v) : J v ⊆ I := fun i h => Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, h⟩)
  exact ⟨I,x,Finset.subset_union_left,fun v => (hx v).mono (hi v),fun v => (hx' v).mono (hi v)⟩

end OAI.NumberTheory.BSD.C14.Separate
