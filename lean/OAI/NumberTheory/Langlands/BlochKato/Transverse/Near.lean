module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Float

/-! Sublinear replacement for trajectories. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse
open Section Fam _root_.MeasureTheory Filter _root_.Topology
open scoped ENNReal RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}
  {m : Mesh} {n : ℕ}


variable {s r e : ℝ}

lemma Trail.like (hs : 0 < s) {f v a b : ℝ → ℝ≥0∞}
    (h : Trail s f r e) (ha : Trail s a 0 0) (hb : Trail s b 0 0)
    (lo : ∀ t, f t ≤ v t + a t) (hi : ∀ t, v t ≤ f t + b t) :
    Trail s v r e := by
  have hs : Trail s (fun t => v t + a t) r e :=
    Trail.squeeze hs h (((h.add hb).add ha).cast (by simp) (by simp))
      (Eventually.of_forall lo) (Eventually.of_forall fun t => add_le_add (hi t) le_rfl)
  exact (hs.drop ha (Eventually.of_forall fun _ => rfl)).cast (sub_zero _) (sub_zero _)

variable {g : Gap F} {x : F} {p : Nat.Primes}

lemma Berth.like {Y Z : ℝ → F} (h : Berth g p x Y s r e) (z : F.Rolls p s Z)
    (sub : ∀ t, Z t ≤ x)
    (a : Trail s (fun t => g (Y t) (Z t)) 0 0) (b : Trail s (fun t => g (Z t) (Y t)) 0 0) :
    Berth g p x Z s r e ∧ buoy g p x Y s = buoy g p x Z s := by
  have h' : Berth g p x Z s r e := { h with
    rolls := z
    sub := sub
    trail := Trail.like h.pos h.trail b a (fun _ => g.triangle ..) (fun _ => g.triangle ..) }
  refine ⟨h',?_⟩
  funext t
  exact (Trail.like h.pos (h.call t) a b
    (fun _ => (g.triangle ..).trans_eq (add_comm ..))
    (fun _ => (g.triangle ..).trans_eq (add_comm ..))).unique (h'.call t)

lemma fragment_loss_on (M : F.Model) x y (A A' : F) :
    g (fragment M x y A) (fragment M x y A') ≤ g (M.val ⊓ A) A' := by
  convert fragment_loss M x y g (M.val ⊓ A) A' using 2
  unfold fragment
  rw [inf_comm M.val, inf_assoc, inf_eq_right.mpr (M.tip_le _)]

namespace Shadow

variable {o : Shadow F} {Y Z : m.Index → ℝ → F} {C : FlagChain F.Generic n}

lemma near_rfl (o : Shadow F) (Y : m.Index → ℝ → F) : o.Near Y Y := by
  intro s
  constructor <;> exact Trail.zero.transfer (Eventually.of_forall fun _ => o.g.zero inf_le_right)

lemma Near.berth [F.Sound] [AxisAPI] [BasicAPI] (h : o.Near Y Z) (c : o.Clean C) (s i)
    (a : o.Floats s.val (Y s) e) (r : F.Rolls o.p s.val (Z s)) :
    Berth o.g o.p (o.space C i) (o.fragmentAt (Z s) C i) s.val (C.mass i)
      (o.step s.val (Y s) C i) ∧
    o.call s.val (Y s) C i = o.call s.val (Z s) C i :=
  (c.berth a s.pos i).like (fragment_rolls _ _ _ r) (fun _ => contained)
    (Trail.squeeze s.pos Trail.zero (h s).1 (Eventually.of_forall fun _ => bot_le)
      (Eventually.of_forall fun _ => fragment_loss_on ..))
    (Trail.squeeze s.pos Trail.zero (h s).2 (Eventually.of_forall fun _ => bot_le)
      (Eventually.of_forall fun _ => fragment_loss_on ..))
