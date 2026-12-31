module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCircuitWiring
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.CircuitSpec
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHSum
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EvRW

/-!
# Building circuits

Composition rules for `Build`. In particular see `Build.fold`, combining
a family of sublayouts, given:
* a multiset `join` of sockets to hide (requires guard certificate for
  any feedback cuts in this multiset),
* an assignment of blocks to stages certifying the depth bound.

All freshness requirements are local: every block has its own address
subtree, and `join` uses slots outside every such subtree.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth

set_option autoImplicit false

open scoped EvRW

open Ep (K)

namespace Small

theorem const (n : ℕ) : Small n := K.const_bd (n : ℝ)

theorem congr {n m : ℋ ℕ} (h : Small n) (he : Ev (n = m)) : Small m := by
  unfold Small at h ⊢
  exact h.congr (by evt [he]; rw [he])

theorem sum {ι : Type*} {s : ℋ (Finset ι)} {f : ℋ (ι → ℕ)} (hs : Small s.card)
    (hf : ∀ i : ℋ ι, Ev (i ∈ s) → Small (f i)) :
    Small (∑ i ∈ s, f i) := by
  unfold Small at *
  exact (hs.hsum_zero (f := fun i => (f i : ℝ)) hf).congr (by evt []; rw [Nat.cast_sum])

end Small

section

variable {l l' : ℋ Layout} {s t : ℋ Socket}

theorem Behind.imp {P Q : (ℋ Turn) → Prop} (h : Behind l s P) (hl : Ev (l ⊆ l')) (e : Ev (s = t))
    (hp : ∀ v : ℋ Turn, P v → Q v) : Behind l' t Q := by
  obtain ⟨g, i, he, k⟩ := h
  exact ⟨g, i, by evt [he, hl, e]; rw [← e]; exact ⟨hl he.1, he.2⟩, fun j h => hp _ (k j h)⟩

theorem Behind3.mono (h : Behind3 l s) (hl : Ev (l ⊆ l')) (e : Ev (s = t)) : Behind3 l' t :=
  Behind.imp h hl e fun _ h =>
    Behind.imp h hl (Ev.all rfl) fun _ h =>
      Behind.imp h hl (Ev.all rfl) fun _ h => h

theorem Ahead.imp {P Q : (ℋ Turn) → Prop} (h : Ahead l s P) (hl : Ev (l ⊆ l')) (e : Ev (s = t))
    (hp : ∀ v : ℋ Turn, P v → Q v) : Ahead l' t Q := by
  obtain ⟨g, i, he, k⟩ := h
  exact ⟨g, i, by evt [he, hl, e]; rw [← e]; exact ⟨hl he.1, he.2⟩, fun j h => hp _ (k j h)⟩

theorem Ahead3.mono (h : Ahead3 l s) (hl : Ev (l ⊆ l')) (e : Ev (s = t)) : Ahead3 l' t :=
  Ahead.imp h hl e fun _ h =>
    Ahead.imp h hl (Ev.all rfl) fun _ h =>
      Ahead.imp h hl (Ev.all rfl) fun _ h => h

theorem Guard.extend (h : Guard l s) (hl : Ev (l ⊆ l')) (e : Ev (s = t)) : Guard l' t := by
  cases h with
  | before h => exact .before (h.mono hl e)
  | after h => exact .after (h.mono hl e)
  | before4 h => exact .before4 (h.imp hl e (fun _ h => h.mono hl (Ev.all rfl)))
  | after4 h => exact .after4 (h.imp hl e (fun _ h => h.mono hl (Ev.all rfl)))

theorem Guard.mono (h : Guard l s) (hl : Ev (l ⊆ l')) : Guard l' s :=
  h.extend hl (Ev.all rfl)

end

namespace Build

variable [Epoch]
variable {z z' : ℋ Zone} {r : ℋ Addr} {xs ys : ℋ (Multiset Socket)}
  {d d' : ℋ ℕ} {l : ℋ Layout}

theorem of_change {r' : ℋ Addr} {xs' ys' : ℋ (Multiset Socket)} {l' : ℋ Layout}
    (h : Build z r xs ys d l)
    (he : Ev (z.Sub z' ∧ r = r' ∧ xs = xs' ∧ ys = ys' ∧ d ≤ d' ∧ l = l')) :
    Build z' r' xs' ys' d' l' := by
  simp only [Ev.and_iff] at he
  obtain ⟨hz, hr, hx, hy, hd, hl⟩ := he
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · evt [h.wiring, hr, hx, hy, hl] with hw hr hx hy hl
    rwa [← hr, ← hx, ← hy, ← hl]
  · evt [h.flow, hx, hd, hl] with hf hx hd hl
    rw [← hx, ← hl]; exact hf.mono hd
  · intro g hg
    exact h.gate g (by evt [hg, hl]; rwa [hl])
  · intro s hs
    exact (h.guard_cut s (by evt [hs, hl, hy]; rwa [hl, hy])).mono
      (by evt [hl]; intro g hg; rwa [← hl])
  · exact h.size.congr (by evt [hl]; rw [hl])
  · evt [h.scope, hz, hl] with hs hz hl
    rw [← hl]
    exact fun _ hg => (hs _ hg).trans hz
  · evt [h.osc, hy, hl] with hc hy hl
    rwa [← hy, ← hl]

theorem mono (h : Build z r xs ys d l) (hle : Ev (d ≤ d')) :
    Build z r xs ys d' l :=
  h.of_change (by evt [hle]; exact ⟨.refl _, rfl, rfl, rfl, hle, rfl⟩)

theorem scope_mono (h : Build z r xs ys d l) (hle : Ev (z.Sub z')) :
    Build z' r xs ys d l :=
  h.of_change (by evt [hle]; exact ⟨hle, rfl, rfl, rfl, le_rfl, rfl⟩)

theorem ports_congr {xs' ys' : ℋ (Multiset Socket)} (h : Build z r xs ys d l)
    (hx : Ev (xs = xs')) (hy : Ev (ys = ys')) : Build z r xs' ys' d l :=
  h.of_change (by evt [hx, hy]; exact ⟨.refl _, rfl, hx, hy, le_rfl, rfl⟩)

end Build

/-- Local composition data: placement of subinterfaces at stages,
and freshness of sockets hidden during composition. -/
structure JoinPlan {ι : Type*} (r : Addr) (xs ys : Multiset Socket) (d : ℕ)
    (ids : Finset ι) (inputs outputs : ι → Multiset Socket) (depth : ι → ℕ)
    (join : Multiset Socket) (time : ι → ℕ) : Prop where
  hin : ∑ i ∈ ids, inputs i = join + xs
  hout : ∑ i ∈ ids, outputs i = join + ys
  nodup : join.Nodup
  slots : ∀ s ∈ join, s.id ∈ r.slots
  end_le : ∀ i ∈ ids, time i + depth i ≤ d
  feed : ∀ i ∈ ids, ∀ s ∈ inputs i, s ∈ xs ∨ s.cut ∨
    ∃ j ∈ ids, time j < time i ∧ time j + depth j ≤ time i ∧ s ∈ outputs j

section Fold

variable [Epoch] {ι : Type*} [Encodable ι] {r : ℋ Addr} {xs ys : ℋ (Multiset Socket)}
  {d : ℋ ℕ} {ids : ℋ (Finset ι)} {inputs outputs : ℋ (ι → Multiset Socket)}
  {depth : ℋ (ι → ℕ)} {block : ℋ (ι → Layout)}

theorem BoxPass.fold
    (hn : Small ids.card)
    (hb : ∀ i : ℋ ι, Ev (i ∈ ids) →
      BoxPass (r.child i) (inputs i) (outputs i) (depth i) (block i))
    (join : ℋ (Multiset Socket)) (time : ℋ (ι → ℕ))
    (hp : Ev (JoinPlan r xs ys d ids inputs outputs depth join time))
    (hg : ∀ s : ℋ Socket, Ev (s ∈ join ∧ s.cut) → Guard (∑ i ∈ ids, block i) s) :
    BoxPass r xs ys d (∑ i ∈ ids, block i) ∧
      Ev ((∑ i ∈ ids, block i).hidden ys =
        (∑ i ∈ ids, (block i).hidden (outputs i)) + join) := by
  let l : ℋ Layout := ∑ i ∈ ids, block i
  have data : Ev (∀ i ∈ ids,
      Wiring (r.child i).tree (inputs i) (outputs i) (block i) ∧
      Flow (inputs i) (depth i) (block i)) := by
    refine Ev.forall_iff.mpr fun i => Ev.imp_iff.mpr fun hi => ?_
    exact (hb i hi).wiring.and (hb i hi).flow
  have wire : Ev (Wiring r.tree xs ys l ∧ l.hidden ys =
      (∑ i ∈ ids, (block i).hidden (outputs i)) + join) := by
    evt [hp, data]
    exact Wiring.fold (fun _ h => (data _ h).1) join hp.hin hp.hout hp.nodup hp.slots
  obtain ⟨wire, hidden⟩ := Ev.and_iff.mp wire
  refine ⟨⟨wire, ?_, ?_, ?_, ?_⟩, hidden⟩
  · evt [hp, data]
    refine Flow.fold (fun _ h => (data _ h).2) time hp.end_le ?_
    intro i hi s hs
    rcases hp.feed i hi s hs with h | h | ⟨j, hj, hlt, hle, h⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨_, hj, hlt, hle, (data _ hj).1.output h⟩)
  · intro g hg
    have : Ev (∃ i ∈ ids, g ∈ block i) := by evt [hg]; exact Multiset.mem_sum.mp hg
    obtain ⟨i, hi⟩ := Ev.exists_iff.mp this
    obtain ⟨hi, hg⟩ := Ev.and_iff.mp hi
    exact (hb i hi).gate g hg
  · intro s hs
    have : Ev ((∃ i ∈ ids, s ∈ (block i).hidden (outputs i) ∧ s.cut) ∨
        s ∈ join ∧ s.cut) := by
      evt [hidden, hs]
      obtain ⟨hs, hcut⟩ := hs
      change s ∈ l.hidden ys at hs
      rw [hidden, Multiset.mem_add, Multiset.mem_sum] at hs
      rcases hs with ⟨i, hi, hs⟩ | hs
      · exact .inl ⟨i, hi, hs, hcut⟩
      · exact .inr ⟨hs, hcut⟩
    rcases Ev.or_iff.mp this with h | h
    · obtain ⟨i, hi⟩ := Ev.exists_iff.mp h
      obtain ⟨hi, hs⟩ := Ev.and_iff.mp hi
      exact ((hb i hi).guard_cut s hs).mono (by
        evt [hi]; exact fun _ h => Multiset.mem_sum.mpr ⟨i, hi, h⟩)
    · exact hg s h
  · have h := Small.sum (f := fun i => (block i).card) hn (fun i hi => (hb i hi).size)
    exact h.congr (by evt []; rw [Multiset.card_sum])

variable {z : ℋ Zone}

/-- Assemble a family in independent allocation areas, with `join` the
list of shared connections to hide. -/
theorem Build.fold
    (inputs outputs : ℋ (ι → Multiset Socket)) (depth : ℋ (ι → ℕ))
    (join : ℋ (Multiset Socket)) (time : ℋ (ι → ℕ))
    (hn : Small ids.card)
    (hb : ∀ i : ℋ ι, Ev (i ∈ ids) →
      Build z (r.child i) (inputs i) (outputs i) (depth i) (block i))
    (hp : Ev (JoinPlan r xs ys d ids inputs outputs depth join time))
    (hs : Ev (∀ s ∈ join, s.cut → s.zone.Supply))
    (hg : ∀ s : ℋ Socket, Ev (s ∈ join ∧ s.cut) → Guard (∑ i ∈ ids, block i) s) :
    Build z r xs ys d (∑ i ∈ ids, block i) := by
  obtain ⟨pass, he⟩ := BoxPass.fold hn (fun i h => (hb i h).toBoxPass) join time hp hg
  have data : Ev (∀ i ∈ ids,
      (∀ g ∈ block i, g.zone.Sub z) ∧
      ∀ s ∈ (block i).hidden (outputs i), s.cut → s.zone.Supply) := by
    refine Ev.forall_iff.mpr fun i => Ev.imp_iff.mpr fun hi => ?_
    exact (hb i hi).scope.and (hb i hi).osc
  refine ⟨pass, ?_, ?_⟩
  · evt [data]
    intro g h
    obtain ⟨i, hi, hg⟩ := Multiset.mem_sum.mp h
    exact (data i hi).1 g hg
  · evt [data, he, hs]
    intro s h
    rw [he, Multiset.mem_add, Multiset.mem_sum] at h
    rcases h with ⟨i, hi, h⟩ | h
    · exact (data i hi).2 s h
    · exact hs s h

/-- As `fold`, when the shared connections are all uncut. -/
theorem Build.fold_plain
    (inputs outputs : ℋ (ι → Multiset Socket)) (depth : ℋ (ι → ℕ))
    (join : ℋ (Multiset Socket)) (time : ℋ (ι → ℕ))
    (hn : Small ids.card)
    (hb : ∀ i : ℋ ι, Ev (i ∈ ids) →
      Build z (r.child i) (inputs i) (outputs i) (depth i) (block i))
    (hp : Ev (JoinPlan r xs ys d ids inputs outputs depth join time))
    (plain : Ev (∀ s ∈ join, s.cut = false)) :
    Build z r xs ys d (∑ i ∈ ids, block i) := by
  refine Build.fold inputs outputs depth join time hn hb hp ?_ ?_
  · evt [plain]
    intro s hs hc
    rw [plain s hs] at hc
    contradiction
  · intro s hs
    exact False.elim (Ev.const_iff.mp (by
      evt [plain, hs]
      rw [plain s hs.1] at hs
      exact Bool.false_ne_true hs.2))

/-- Parallel composition. -/
theorem Build.par
    (hn : Small ids.card)
    (hb : ∀ i : ℋ ι, Ev (i ∈ ids) →
      Build z (r.child i) (inputs i) (outputs i) d (block i)) :
    Build z r (∑ i ∈ ids, inputs i) (∑ i ∈ ids, outputs i) d (∑ i ∈ ids, block i) := by
  refine Build.fold_plain inputs outputs (fun _ => d) 0 (fun _ => 0) hn hb ?_ ?_
  · evt []
    refine ⟨(zero_add _).symm, (zero_add _).symm, by simp, by simp, by simp, ?_⟩
    exact fun i hi _ h => .inl (Multiset.mem_sum.mpr ⟨i, hi, h⟩)
  · evt []
    simp

end Fold

/-- Distinct, uncut sockets appropriate to join, in slots of `r`. -/
abbrev FreshWires (r : Addr) (w : Multiset Socket) : Prop :=
  w.Nodup ∧ ∀ s ∈ w, s.id ∈ r.slots ∧ s.cut = false

theorem FreshWires.mapped {ι : Type*} [Encodable ι] {r : Addr} (s : Finset ι) (f : ι → Socket)
    (h : ∀ i ∈ s, (f i).id = r.slot i ∧ (f i).cut = false) :
    FreshWires r (s.val.map f) := by
  refine ⟨(Multiset.nodup_map_iff_inj_on s.nodup).mpr ?_, fun u hu => ?_⟩
  · intro i hi j hj e
    apply r.slot_injective
    rw [← (h i hi).1, ← (h j hj).1, e]
  · obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hu
    rw [(h i hi).1]
    exact ⟨r.slot_mem _, (h i hi).2⟩

namespace Build

variable [Epoch] {z : ℋ Zone} {r : ℋ Addr}
  {x₀ y₀ x₁ y₁ : ℋ (Multiset Socket)} {d₀ d₁ : ℋ ℕ} {l₀ l₁ : ℋ Layout}

/-- To apply the family combinators at boolean indices. -/
theorem bool
    (h₀ : Build z (r.child false) x₀ y₀ d₀ l₀)
    (h₁ : Build z (r.child true) x₁ y₁ d₁ l₁) (i : ℋ Bool) :
    Build z (r.child i) (cond i x₁ x₀) (cond i y₁ y₀) (cond i d₁ d₀) (cond i l₁ l₀) := by
  have h : Ev (i = false ∨ i = true) := by evt []; cases i <;> simp
  rcases Ev.or_iff.mp h with h | h
  · exact h₀.of_change (by evt [h]; rw [h]; exact ⟨.refl _, rfl, rfl, rfl, le_rfl, rfl⟩)
  · exact h₁.of_change (by evt [h]; rw [h]; exact ⟨.refl _, rfl, rfl, rfl, le_rfl, rfl⟩)

/-- Two blocks in parallel (children `false`, `true`). -/
theorem pair
    (h₀ : Build z (r.child false) x₀ y₀ d₀ l₀)
    (h₁ : Build z (r.child true) x₁ y₁ d₀ l₁) :
    Build z r (x₀ + x₁) (y₀ + y₁) d₀ (l₀ + l₁) := by
  have hb := Build.par (inputs := fun i => cond i x₁ x₀)
    (outputs := fun i => cond i y₁ y₀) (block := fun i => cond i l₁ l₀)
    (ids := Finset.univ) (d := d₀) (z := z) (r := r) (Small.const _) (fun i _ =>
      (Build.bool h₀ h₁ i).mono (by evt []; simp))
  apply hb.of_change
  evt []
  simp [Zone.Sub.refl, add_comm]

/-- Two blocks in series, wiring outputs from the first into the second;
positive depth on the first. -/
theorem seq_pos {w : ℋ (Multiset Socket)}
    (h₀ : Build z (r.child false) x₀ (w + y₀) d₀ l₀)
    (h₁ : Build z (r.child true) (w + x₁) y₁ d₁ l₁)
    (hd : Ev (0 < d₀))
    (hw : Ev (FreshWires r w)) :
    Build z r (x₀ + x₁) (y₀ + y₁) (d₀ + d₁) (l₀ + l₁) := by
  refine (Build.fold_plain (block := fun i => cond i l₁ l₀)
    (ids := Finset.univ) (xs := x₀ + x₁) (ys := y₀ + y₁) (d := d₀ + d₁)
    (fun i => cond i (w + x₁) x₀) (fun i => cond i y₁ (w + y₀))
    (fun i => cond i d₁ d₀) w (fun i => cond i d₀ 0) (Small.const _)
    (fun i _ => Build.bool h₀ h₁ i) ?_ ?_).of_change ?_
  · evt [hw, hd]
    refine ⟨?_, ?_, hw.1, fun _ h => (hw.2 _ h).1, ?_, ?_⟩
    · rw [Fintype.sum_bool, Bool.cond_true, Bool.cond_false, add_assoc, add_comm x₁]
    · rw [Fintype.sum_bool, Bool.cond_true, Bool.cond_false, add_comm, add_assoc]
    · intro i _
      cases i <;> simp
    · intro i _ s h
      cases i with
      | false => exact .inl (Multiset.mem_add.mpr (.inl h))
      | true =>
        rw [Bool.cond_true, Multiset.mem_add] at h
        rcases h with hw | hx
        · exact .inr (.inr ⟨false, Finset.mem_univ _, hd,
            by simp, Multiset.mem_add.mpr (.inl hw)⟩)
        · exact .inl (Multiset.mem_add.mpr (.inr hx))
  · evt [hw]
    exact fun _ h => (hw.2 _ h).2
  · evt []
    simp [Zone.Sub.refl, add_comm]

/-- Like `seq_pos`, consuming all the outputs of the first block. -/
theorem seq_all {y w : ℋ (Multiset Socket)}
    (h₀ : Build z (r.child false) x₀ w d₀ l₀)
    (h₁ : Build z (r.child true) (w + x₁) y d₁ l₁)
    (hd : Ev (0 < d₀))
    (hw : Ev (FreshWires r w)) :
    Build z r (x₀ + x₁) y (d₀ + d₁) (l₀ + l₁) := by
  have g : Build z (r.child false) x₀ (w + 0) d₀ l₀ := by simpa only [add_zero] using h₀
  simpa only [zero_add] using g.seq_pos h₁ hd hw

/-- Two blocks in series, wiring outputs from the first into the second.
Allowing depth zero on either; conservatively add one round. -/
theorem seq {w : ℋ (Multiset Socket)}
    (h₀ : Build z (r.child false) x₀ (w + y₀) d₀ l₀)
    (h₁ : Build z (r.child true) (w + x₁) y₁ d₁ l₁)
    (hw : Ev (FreshWires r w)) :
    Build z r (x₀ + x₁) (y₀ + y₁) (d₀ + 1 + d₁) (l₀ + l₁) :=
  seq_pos (h₀.mono (Ev.all (Nat.le_succ _))) h₁ (Ev.all (Nat.succ_pos _)) hw

/-- Close feedback sockets of a layout (built in the child `()`). -/
theorem plug {w : ℋ (Multiset Socket)}
    (h : Build z (r.child ()) (w + x₀) (w + y₀) d₀ l₀)
    (hw : Ev (w.Nodup ∧ ∀ s ∈ w, s.id ∈ r.slots ∧ s.Osc))
    (hg : ∀ s : ℋ Socket, Ev (s ∈ w) → Guard l₀ s) :
    Build z r x₀ y₀ d₀ l₀ := by
  refine (Build.fold (block := fun _ => l₀) (ids := {()})
    (xs := x₀) (ys := y₀) (d := d₀) (r := r) (z := z)
    (fun _ => w + x₀) (fun _ => w + y₀) (fun _ => d₀) w
    (fun _ => 0) (Small.const _) (fun _ _ => h) ?_ ?_ ?_).of_change ?_
  · evt [hw]
    refine ⟨by simp, by simp, hw.1, fun _ hs => (hw.2 _ hs).1, by simp, ?_⟩
    intro _ _ s hs
    rcases Multiset.mem_add.mp hs with hs | hs
    · exact .inr (.inl (hw.2 _ hs).2.1)
    · exact .inl hs
  · evt [hw]
    exact fun _ hs _ => (hw.2 _ hs).2.2
  · intro s hs
    exact (hg s (Ev.and_iff.mp hs).1).mono (by
      evt []
      rw [Finset.sum_singleton]
      exact fun _ h => h)
  · evt []
    simp [Zone.Sub.refl]

end Build

theorem ChirpBound.congr {d : ℝ} {p q : ℋ Chirp} (h : ChirpBound d p) (he : Ev (p = q)) :
    ChirpBound d q := by
  evrw [← he]
  exact h

theorem TxValid.congr {x y : ℋ Tx} (h : TxValid x) (he : Ev (x = y)) : TxValid y := by
  evrw [← he]
  exact h

variable [Epoch]

theorem GateValid.congr {x y : ℋ Gate} (h : GateValid x) (he : Ev (x = y)) :
    GateValid y := by
  evrw [← he]
  exact h

/-- A single gate, exposing all inputs and outputs. -/
theorem Build.singleton {z : ℋ Zone} {r : ℋ Addr} {g : ℋ Gate}
    (hg : GateValid g) (hz : Ev (g.zone.Sub z)) (ha : Ev (g.addr ∈ r.tree)) :
    Build z r g.take g.give 1 {g} where
  wiring := by evt [ha]; exact Wiring.singleton _ ha
  flow := by evt []; exact Flow.singleton _
  gate g' hg' := hg.congr (by evt [hg']; exact (Multiset.mem_singleton.mp hg').symm)
  guard_cut _ h := False.elim (Ev.const_iff.mp (by
    evt [h]
    simp [Layout.hidden, Layout.gives] at h))
  size := (Small.const 1).congr (by evt []; simp)
  scope := by
    evt [hz]
    intro g' hg'
    rw [Multiset.mem_singleton.mp hg']
    exact hz
  osc := by evt []; simp [Layout.hidden, Layout.gives]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth
