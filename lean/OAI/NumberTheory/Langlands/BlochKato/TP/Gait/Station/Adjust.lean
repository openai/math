module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Width
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Station
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Savings
import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Notch

/-!
# Lines up a notch
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Station

open Scale Studio CX REC Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {I : Batch} {R : Type} [Ring R] {J : Type} [Fintype J] [DecidableEq J]
  {F : Fabric R (HD I K)}
  {p : Panel K} {d : Desk K} {M : Roll F J} {spin : F.Spin}
  {x y : ℕ} (s : Station p d M spin)
  {z : ℕ} {a b c : Pole K} {k : ℕ → ℕ}

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
private lemma fares (I : Batch) (d : Desk K) (xz : x ≠ z) (k) :
    ∃ t, d.bill I x k = offset I d.v t ∧
      ∀ a, (d.tune z a).bill I x k = offset I (d.tune z a).v t := by
  refine ⟨-d.head I x - mark x (d.stripe I k), ?_, fun a => ?_⟩ <;>
    rw [Desk.bill,Desk.leaf,Desk.start,offset_apply,← add_sub_assoc,← sub_eq_add_neg]
  · rfl
  · rw [d.tune_head _ xz]; rfl

include s

private lemma peek_higher (xz : x ≠ z) (ac : a ≤ c)
    (u : (d.tune z a).Rollup F J x) (hk : swift k) :
    (d.tune z c).peek x k (higher (d.tune_v_le z ac) u) =
      voiceUp (d.tune_bill_le I ac xz k) ((d.tune z a).peek x k u) := by
  obtain ⟨n,h⟩ := s.valid.roof_bill I x hk
  have q (o) : nest d.S (offset I (d.tune z o).v) x n ≤ (d.tune z o).bill I x k := by
    obtain ⟨t,he,eq⟩ := fares I d xz k
    rw [he] at h
    rw [eq]
    simpa [nest] using h
  rw [Desk.peek,Desk.peek,Desk.atPrice_eq _ (q c),Desk.atPrice_eq _ (q a)]
  funext j
  exact (up_comp (offset_mono (d.tune_v_le z ac) _) (q c) _).trans
    (up_comp (q a) (d.tune_bill_le I ac xz k) _).symm

variable [Fabric.ForestTheorem]

private lemma inj (xz : x ≠ z) (hk : swift k) {o : Pole K} {α β}
    (ac : a ≤ c) (bc : b ≤ c)
    (q : Rig.Notch F p (d.tune z a).v (d.tune z b).v (d.tune z c).v (d.tune z o).v z α β)
    {u u' : (d.tune z a).Mark F J x k} {v v' : (d.tune z b).Mark F J x k}
    (h : voiceUp (d.tune_bill_le I ac xz k) u + voiceUp (d.tune_bill_le I bc xz k) v =
      voiceUp (d.tune_bill_le I ac xz k) u' + voiceUp (d.tune_bill_le I bc xz k) v') :
    u = u' ∧ v = v' := by
  obtain ⟨t,_,eq⟩ := fares I d xz k
  have corner : (d.tune z a).bill I x k - β = (d.tune z o).bill I x k := by
    rw [eq,eq,q.corner]
  have zero := s.rig.leaf_zero q xz (Desk.purse_bill I (d := d.tune z o) s.base x hk)
  have r : F.Reg ∅ := s.rig.use.loom.reg (LoomTree.nil x).forest
  have w := (split_slot q.crt Set.finite_empty r
    (d.tune_bill_le I ac xz k) (d.tune_bill_le I bc xz k)
    (by rw [eq,eq,q.ca]) (by rw [eq,eq,q.cb])
    (by rw [corner]; exact zero.1) (by rw [corner]; exact zero.2)).1
  have each (j) : u j = u' j ∧ v j = v' j := eq_add_of_inj w (congrFun h j)
  exact ⟨funext fun j => (each j).1, funext fun j => (each j).2⟩

variable [PaletteAPI K]

theorem adjusts : d.Adjusts M where
  raise {z A} _ _ h _ _ ac u hu := by
    classical
    refine ⟨fun x => if x ∈ A then higher (d.tune_v_le z ac) (u x) else 0,
      ?_,fun _ hx => ite_eq_right hx, ?_⟩
    · intro x hx y hy ne
      simp only [ite_eq_left hx,ite_eq_left hy]
      exact s.rig.rel_higher _ h ne (hu x hx y hy ne)
    · intro x hx xz k hk
      simp only [ite_eq_left hx]
      exact s.peek_higher xz ac _ hk
  cut {z A} spare {η} h {a b c} r w hw := by
    have warm : Warm p.b d.v := by rw [s.base]; exact s.valid.warm
    let o := d.tune z (a - (c-b))
    have q : Rig.Notch F p (d.tune z a).v (d.tune z b).v (d.tune z c).v o.v z _ _ :=
      s.rig.notch warm (by rw [s.base]; exact r)
    have gap {x} (hx : x ∈ A) : x ≠ z := ne_of_mem_of_not_mem hx spare
    have split (x) : ∃ (u : (d.tune z a).Rollup F J x) (v : (d.tune z b).Rollup F J x),
        (x ∉ A → u = 0 ∧ v = 0) ∧ (x ∈ A → higher q.ac u + higher q.bc v = w x) := by
      by_cases hx : x ∈ A
      · obtain ⟨⟨u,v⟩,eq⟩ := (s.rig.stack_leaf_bijective q (gap hx)).2 (w x)
        exact ⟨u,v,fun n => (n hx).elim, fun _ => eq⟩
      · exact ⟨0,0,fun _ => ⟨rfl,rfl⟩,fun g => (hx g).elim⟩
    choose u v zero eq using split
    have rel (x) (hx : x ∈ A) (y) (hy : y ∈ A) (ne : x ≠ y) :
        Related η M (u x) (u y) ∧ Related η M (v x) (v y) := by
      let cost := burden p o.v y
      rw [s.rig.related_iff_heavy ne h cost, s.rig.related_iff_heavy ne h cost, ← forall_and]
      intro e
      rw [← forall_and]
      intro he
      apply s.rig.split_match _ _ ne he.card
        (s.rig.stack_edge_bijective q ne (gap hx) (gap hy) he).1
      rw [eq x hx,eq y hy]
      exact (s.rig.related_iff ne h).mp (hw x hx y hy ne) e he.card
    refine ⟨u,v,fun x hx y hy ne => (rel x hx y hy ne).1,
      fun x hx y hy ne => (rel x hx y hy ne).2, zero, ?_⟩
    intro x hx xz k hk m n e
    apply s.inj xz hk r.le₁ r.le₂ q
    rw [← s.peek_higher xz r.le₁ _ hk, ← s.peek_higher xz r.le₂ _ hk, ← map_add, eq x hx]
    exact e

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Station
