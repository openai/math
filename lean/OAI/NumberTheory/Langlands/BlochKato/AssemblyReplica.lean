module

public import OAI.NumberTheory.Langlands.BlochKato.Fold
public import OAI.NumberTheory.Langlands.BlochKato.Insertion

/-!
# Flow through replication

Both quantitative bounds of Tuned hold verbatim in the replica by taking
limits. Thus slide. In passing the insertion laws: the potentially tricky
swivel ingredient (the mask depends on the signal) lifts effortlessly
because Drum products lift gates over the base to gates over the new base;
repackage as swivel via fiber permutations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open EN Lab Filter Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G}
  {ι : Type} [Fintype ι]
  {A U V : Lab finiteKit}
  {Y Z C : ALab finiteKit}
  {d : ι → B.D} {E : Engine B}
  {D : PosReal}

open Tone Assembly Drum

variable [ReplicaAPI] [Fintype B.Bad]

namespace Engine

lemma Tuned.rep {L : ℝ} (k : E.Tuned d L) (f : E.Flow) (p : E.Pays D) :
    (E.repl D).Tuned d L where
  resonance := by
    intro A t u ht hu x y
    obtain ⟨v, a⟩ := E.remote.refs_exists x
    obtain ⟨w, b⟩ := E.remote.refs_exists y
    exact ((p.line ht a).sub (p.line hu b)).abs.le
      (RevenueLimit.loud (gap_limit ht hu a b) (size_limit hu b) L)
      (fun n => k.resonance (ht.stack n) (hu.stack n) _ _)
  slide_bound := by
    intro U V u v hu hv t ht x y g hg T hT
    obtain ⟨s, a⟩ := plays_exists x
    obtain ⟨r, b⟩ := plays_exists y
    let P := flat U
    let Q := flat V
    let R := P.prod Q
    have w := (a.boost T).tens b
    have e := (w.route R g).spread w
    let ts n j := ((u j).copies n).product ((v j).copies n)
    have l := R.size (ts := ts) (hu.pairing hv)
      (fun n j => P.product Q (hu.tone j) (hv.tone j) n) (a.tens b)
    have i := R.line f p (hu.slid hv ht) (ts := fun n j => R.tone (t j) n)
      (fun _ _ => rfl) ((a.tens b).route R g)
    exact (i.sub (P.duo Q f p hu hv a b)).le (RevenueLimit.loud e l L)
      (fun n => k.slide_bound (hu.stack n) (hv.stack n)
        (fun j => P.slide Q (hu.tone j) (hv.tone j) (ht j) n)
        (s n) (r n) _ (fun i p => P.over Q _ (hg i p) n) hT)

variable (m : E.Modulated) (f : E.Flow)
include m

lemma Modulated.rep_modulated (f : E.Flow) (D) : (E.repl D).Modulated where
  tune d := (m.tune d).imp fun _ k => k.rep f (m.pays D)
  zero A := by
    have a := m.pays D (0 : Act _ A) (show Script.Valid 0 from Script.Chart.nil_presents.valid)
      (E.remote.refs_zero D A)
    refine tendsto_nhds_unique a ?_
    refine tendsto_const_nhds.congr fun n => ?_
    change 0 = _ * E.pay ⟨Script.copies n 0, 0⟩
    rw [Script.copies_zero, show (⟨0, 0⟩ : Act E.remote (rep n A)) = 0 from rfl, m.zero, mul_zero]

end Engine

omit [Fintype B.Bad] in
lemma Tone.Good.norm_copies (X : Geo finiteKit) (D) {t : Tone A} (h : t.Good) (n) :
    repScale D n * dist ((t.copies n).state X) 0 = dist (t.state (replica D X)) 0 := by
  rw [← dist_repEmbed, h.repEmbed, repEmbed_zero]

lemma Remote.RepRefs.tax
    {y : (E.repl D).remote.Refs V} {w} (b : E.remote.RepRefs w y) (r : Bool → ℝ) :
    RevenueLimit D (fun n => ∑ i, r i * E.remote.bill i (w n))
      (∑ i, r i * (E.repl D).remote.bill i y) := by
  simp only [RevenueLimit, bill, finsum_eq_sum_of_fintype, Finset.mul_sum]
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun p _ =>
    (((b i p).lon.const_mul _).const_mul _).congr fun _ => by ring

lemma Engine.Flow.replicate (f : E.Flow) (m : E.Modulated) (D) : (E.repl D).Flow where
  pay_zero := (m.rep_modulated f D).zero
  slide := by
    intro ι _ U V d
    obtain ⟨L, k⟩ := (m.rep_modulated f D).tune d
    intro u hu v hv t ht z x y hz
    exact k.slide hu hv ht hz
  spacer := by
    intro ι _ A d t ht x V
    obtain ⟨v, a⟩ := E.remote.refs_exists x
    have p : E.Pays D := m.pays D
    exact (duo _ _ f p ht (ht.blank V) (plays_flat a) ((flat V).plays_zero D _)).eq
      (p.line ht a) (fun n => by
        simp only [Pi.zero_apply, tone_zero]
        exact f.spacer (ht.stack n) _ _)

  relabel := by
    intro ι _ A U d t ht x g
    obtain ⟨v, a⟩ := E.remote.refs_exists x
    have p : E.Pays D := m.pays D
    have b : E.remote.RepRefs (fun n => E.remote.push ((rep n).gate g) (v n))
        ((E.repl D).remote.push g x) := fun i l => (a i l).push g
    refine (p.line (ht.like fun j => (ht.tone j).pull g.symm) b).eq (p.line ht a) (fun n => ?_)
    unfold stack
    simp only [copies_pull, ← KitFun.symm_gate]
    exact f.relabel (ht.stack n) (v n) ((rep n).gate g)
  gain := by
    intro ι _ U V d u hu v hv x y hy c hc z T
    obtain ⟨r, a⟩ := E.remote.refs_exists x
    have l : ∃ w, E.remote.RepRefs w y ∧
        ∀ n, w n = 0 ∨ v.copies n = Tone.full _ 1 := by
      rcases hy with rfl|rfl
      · exact ⟨_, E.remote.refs_zero D _, fun _ => .inl rfl⟩
      · exact (E.remote.refs_exists y).imp fun _ b => ⟨b, fun _ => .inr (copies_full ..)⟩
    obtain ⟨w, b, h⟩ := l
    have q : RevenueLimit D (fun n => dist ((v.copies n).state E.X) 0 ^ 2 * B.form T)
        (dist (v.state (E.repl D).X) 0 ^ 2 * B.form T) := by
      exact tendsto_const_nhds.congr fun n => by
        rw [← mul_assoc, ← mul_pow, hv.norm_copies]; rfl
    have k : Script.Good d (fun j => c j • v) := hu.like fun j => hv.smul (hc j)
    have p : E.Pays D := m.pays D
    refine ((duo _ _ f p hu k (plays_flat a) (plays_flat b)).sub
      (duo _ _ f p hu (hu.blank V) (plays_flat a) (plays_flat b))).eq
        (q.add (b.tax (E := E) (fun i => B.D.deg T (!i)))) (fun n => ?_)
    simp only [Pi.zero_apply, tone_zero,
      show ∀ j, (flat V).tone (c j • v) n = c j • v.copies n from
        fun j => copies_smul n (hc j) v]
    exact f.gain (hu.stack n) (hv.copies n) _ (h n) hc

end OAI.NumberTheory.Langlands.BlochKato

/-!
## Insertion through replication
-/

namespace OAI.NumberTheory.Langlands.BlochKato

open Analysis.Langlands

open EN Lab Filter Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G}
  {ι : Type} [Fintype ι]
  {A U V : Lab finiteKit}
  {Y Z C : ALab finiteKit}
  {d : ι → B.D} {E : Engine B}
  {D : PosReal}

open Tone Assembly Drum

omit [Fintype ι] in
lemma Pitched.tray_good {f : ι → Age G} (s : Pitched B f)
    {t : ι → Tone A} (ht : ∀ j, (t j).Good) :
    Script.Good (fun j => B.rel (f j)) t where
  slot j := .rel (s.nonneg j) (s.short j)
  sep := by
    intro i j h
    refine (B.rel.map_inf' ..).symm.trans (show B.rel (_ ⊓ _) = _ by rw [s.sep h, map_zero])
  tone := ht

def swivelFiber (g : U → Equiv.Perm V) : FiberGate U V V :=
  ⟨g, trivial⟩

set_option backward.isDefEq.respectTransparency.types false in
lemma swivel_eq (g : U → Equiv.Perm V) {c : ℝ} (h : 0 ≤ c) :
    swivel g c = ((0 : Tone U).product (full V c)).pull (swivelFiber g).gate := by
  classical
  funext x y
  simp only [swivel, single, Tone.product, Tone.pull, FiberGate.gate_apply, swivelFiber, full]
  split_ifs <;> simp [h]

lemma swivel_good (g : U → Equiv.Perm V) {c : ℝ} (h : 0 ≤ c) :
    (swivel g c).Good := by
  rw [swivel_eq g h]
  exact (good_zero.product (good_full ..)).pull _

lemma swivel_rep (g : U → Equiv.Perm V) {c : ℝ} (h : 0 ≤ c) (n) :
    ∃ f : rep n U → Equiv.Perm (rep n V),
      ((flat U).prod (flat V)).tone (swivel g c) n = swivel f c := by
  let e := FiberGate.ofGate _ ((flat U).over (flat V) (swivelFiber g).gate (fun _ => rfl) n)
  refine ⟨e.fiber, ?_⟩
  rw [swivel_eq g h, swivel_eq _ h, show swivelFiber e.fiber = e from rfl]
  unfold e
  rw [FiberGate.ofGate_gate,
    Drum.pull _ ((flat U).prod (flat V)),
    Drum.product _ _ good_zero (good_full ..), tone_zero]
  rw [show (flat V).tone (full V c) n = _ from copies_full n V c]

variable [ReplicaAPI]

lemma Remote.OneSide.rep {X : Geo finiteKit} {R : Remote B X} {i}
    {x : (R.repl D).Refs A} (s : (R.repl D).OneSide i x) :
    ∃ v, (flat A).Plays x v ∧ ∀ n, R.OneSide i (v n) := by
  obtain ⟨u, a⟩ := R.refs_exists x
  refine ⟨fun n j p => if j = !i then 0 else u n j p, plays_flat ?_, fun n p => by simp⟩
  intro j p
  by_cases h : j = !i
  · subst j
    simp only [ite_true, s p]
    exact repTo_zero ..
  · simpa [h] using a j p

namespace Engine

lemma replica_rate (X : Geo finiteKit) (D) (A : Lab finiteKit) (n) :
    repScale D n ^ 2 * rate X (rep n A) = rate (replica D X) A := by
  have a := congrArg (· ^ 2) ((Tone.good_full A 1).norm_copies X D n)
  simpa only [copies_full, state_full, mul_pow, dist_anchor_zero_sq, one_pow, one_mul] using a

lemma revenue_face (E : Engine B) (D) (t) (A : Lab finiteKit) :
    RevenueLimit D (fun n => E.face t (rep n A)) ((E.repl D).face t A) :=
  tendsto_const_nhds.congr fun n => (by unfold face; rw [mul_left_comm _ (_ / _), replica_rate]; rfl)

lemma Insertion.replicate {L : Type} {S : Stencil G L}
    (s : E.Insertion S) (k : E.Flow) (p : E.Pays D) :
    (E.repl D).Insertion S where
  passive := by
    intro ι _ A U f hf t ht x y i a
    obtain ⟨v, b⟩ := E.remote.refs_exists x
    obtain ⟨w, c, h⟩ := a.rep
    have l := hf.tray_good ht
    refine (duo _ _ k p l (l.blank U) (plays_flat b) c).eq (p.line l b) (fun n => ?_)
    simp only [Pi.zero_apply, tone_zero]
    exact s.passive hf (l.stack n).tone _ (h n)
  active := by
    intro ι _ A U V f hf coarse t ht x y i a g c hc u z
    obtain ⟨v, b⟩ := E.remote.refs_exists x
    obtain ⟨w, q, h⟩ := a.rep
    have l := hf.tray_good ht
    have r := hf.tray_good (t := u) (fun j => swivel_good _ (hc j))
    let P := (flat U).prod (flat V)
    let d j := B.rel (f j)
    let us n j := P.tone (u j) n
    let zs n := E.remote.tens (w n) (A' := rep n V) 0
    have m : P.Plays z zs := q.tens ((flat V).plays_zero D _)
    have low := P.line k p r (ts := us) (fun _ _ => rfl) m
    have mid := (duo _ _ k p l r (plays_flat b) m).sub (p.line l b)
    have step (n) :
        E.line d (fun j => (stack t n j).product (us n j)) (E.remote.tens (v n) (zs n)) -
          E.line d (stack t n) (v n) ∈
            Set.Icc (E.line d (us n) (zs n)) (E.face (∑ j, c j • f j) (rep n V)) := by
      choose g' e using fun j => swivel_rep (g j) (hc j) n
      rw [show us n = _ from funext e]
      exact s.active hf coarse (l.stack n).tone _ (h n) g' hc
    exact ⟨low.le mid (fun n => (step n).1),
      mid.le (revenue_face ..) (fun n => (step n).2)⟩

end Engine
end OAI.NumberTheory.Langlands.BlochKato
