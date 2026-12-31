module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.JobsAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Duel.Wrap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Measure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.BatchFeedback
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Tickets
import OAI.CategoryTheory.Langlands.TensorBiadditivity
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.PortsBasic

/-!
# Separation transfers attainability

Using a batched witness to feedback, with controlled memory.
Also the rank-zero alternative when a payload vanishes. Finally
induct to feedback over many ports.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Filter Real
open scoped Ac NNReal

namespace Duel

open CategoryTheory.Langlands

variable {I : Type} {C : Ac.{0}} [Tensor C] [QLinear C] {H : Type} [Zero H] {w : World I C H}

private lemma ahead_of_click {L} {p q : Player w L}
    (h : ∀ (r : Player w L) {ε z}, (r*p).Click ε z → (r*q).Click ε z) :
    p.Ahead q := by
  intro r x win _ _ pos lt
  exact (Player.Sim.right_comm ..).click (h _ ((Player.Sim.right_comm ..).click (win pos lt)))

variable {P Q : Ports C} {Z : C} {L : Type} [Finite L]
variable {u : ℝ} {c : ℝ≥0}

local notation "P'" => P ⊗ₚ Ports.leaf Z u c
local notation "Q'" => Q ⊗ₚ Ports.leaf Z u c
local notation "Tickets" => words w.t L

private lemma temp_load (f : L → Mor P.obj Q.obj) :
    (load w.t P Q f).Temp w.t w.k :=
  let ⟨a,h⟩ := budget_load w.t P Q f w.k
  ⟨a,.of_forall h⟩

theorem ahead_of_beam (du : HasDuels w.t w.k w.b.obs)
    (wp : PortBounds w.t w.k (port w.t Z))
    {m : Beam Tickets (cable w.t P) (cable w.t Q) (port w.t Z)}
    {f g} (closed : m.folded = load w.t P Q g)
    (opened : m.spread = load w.t (P') (Q') f)
    (tight : m.Tight w.t w.k 0) :
    (job w P Q g).Ahead (job w (P') (Q') f) := by
  apply ahead_of_click
  rintro R ε z ⟨T,⟨a,lt,size⟩,_,⟨o,_,oc,⟨p,q,pc,qc,rfl⟩,rfl⟩,h⟩
  obtain ⟨δ,pos,b⟩ := exists_between (sub_pos.mpr lt)
  have tf : m.folded.Temp w.t w.k := closed.symm ▸ temp_load g
  have ts : m.spread.Temp w.t w.k := opened.symm ▸ temp_load f
  change (o.pair (deliver _ p q)).Win w z at h
  rw [← closed] at h
  obtain ⟨S,small,U,V,x,r,v,win⟩ := Beam.separate du wp
    (size.modest.prod (modest_words ..))
    (tight.pull (selL T Tickets)) (tf.pull _) (ts.pull _)
    (R.legal oc) (pc.legal.pull (selS T Tickets)) (qc.legal.pull (selS T Tickets))
    h u c pos
  have p' : Panel w.t w.k (P') (widen p u c (x.left r)) :=
    (pc.pull _).pair ((Panel.leaf Z u c v.left).pull (selS S T))
  have q' : Panel w.t w.k (Q') (widen q u c (x.right r)) :=
    (qc.pull _).pair ((Panel.leaf Z u c v.right).pull (selS S T))
  refine ⟨S ×ₗ T, (small.prod size).slack (lt_sub_iff_add_lt.mp b), _,
    (R.adapt oc (selL S T)).mul (parcel_permits f p' q'), ?_⟩
  unfold parcel
  rw [← opened]
  exact (Offer.win_equiv (K := (S ×ₗ T) ×ₗ Tickets) _ (fun _ => Equiv.prodAssoc ..)).mpr win

lemma ahead_load_zero {g} (hg : ∀ i l, load w.t P Q g i l = 0) (R : Player w Tickets) :
    (job w P Q g).Ahead R := by
  apply ahead_of_click
  rintro T ε z ⟨S,_,_,⟨o,_,oc,⟨p,q,pc,qc,rfl⟩,rfl⟩,h⟩
  let d := o.pair (parcel w.t P Q g p q)
  have e (i l) : d.run i l = 0 := by
    change _ ⊗ₐ Jack.attach (load w.t P Q g i _) _ _ = _
    simp only [hg,Jack.attach,tMap_zero,Mor.seq_zero,Mor.zero_seq]
  have van : d.total = 0 := funext fun i => by simp [Offer.total,e]
  have safe : w.Safe d.src d.tgt d.total :=
    ((T.legal oc).pair (legal_parcel _ _ _ g pc qc)).safe h.balance
  have pos : 0 < w.b.call d.src d.tgt d.total (z-d.bill) := h.pos
  rw [van] at safe pos
  exact False.elim (pos.ne' (w.law.zero safe _))

lemma close_leaf (du : HasDuels w.t w.k w.b.obs) (good : w.k.good Z)
    {f : L → Mor (P').obj (Q').obj} {g : L → Mor P.obj Q.obj}
    (h : ∀ l, Feedback Z (f l) (g l)) :
    (job w P Q g).Ahead (job w (P') (Q') f) := by
  choose M hv using fun l => feedback_iff.mp (h l)
  have b (i) (l : Tickets i) :
      FeedbackAt ((phase w.t i).eval (M ∘ l)) (port w.t Z i)
        (load w.t (P') (Q') f i l) (load w.t P Q g i l) :=
    FeedbackAt.batch P Q (.leaf Z u c) (fun j => hv (l j))
  choose p q hpq using b
  rcases (w.k.rank_nonneg Z).eq_or_lt with zero | pos
  · apply ahead_load_zero
    intro i l
    have van : w.k.rank (port w.t Z i) = 0 := by
      rw [rank_port,← zero,zero_pow (w.t.pos i).ne']
    rw [(hpq i l).2, ← Mor.aid_seq (q i l), w.k.zero_of_rank (by
      rw [w.k.rank_tensor,van,mul_zero]),Mor.zero_seq,Mor.seq_zero]
  let m : Beam Tickets (cable w.t P) (cable w.t Q) (port w.t Z) :=
    fun i l => ⟨_,p i l,q i l⟩
  apply ahead_of_beam (m := m) du (port_bounds _ _ good pos)
    (funext fun i => funext fun l => (hpq i l).2.symm)
    (funext fun i => funext fun l => (hpq i l).1.symm)
  obtain ⟨r,hr⟩ := packed_rank w.k w.t M
  exact ⟨_,_,exp_linear w.t r,.of_forall hr⟩

/-! ### Multiple ports -/

def switch (X Y Z : C) : Mor ((X ⊗ₒ Y) ⊗ₒ Z) ((X ⊗ₒ Z) ⊗ₒ Y) :=
  (tAssoc ..).hom ≫ₐ X ◁ₐ (tBraid ..).hom ≫ₐ (tAssoc ..).inv

omit [QLinear C] in
lemma split {A B X Y : C} {f : Mor (X ⊗ₒ A ⊗ₒ B) (Y ⊗ₒ A ⊗ₒ B)} {g}
    (h : Feedback (A ⊗ₒ B) f g) :
    ∃ k, Feedback A k g ∧ Feedback B ((tAssoc ..).hom ≫ₐ f ≫ₐ (tAssoc ..).inv) k := by
  obtain ⟨M,p,q,rfl,rfl⟩ := h
  let p₁ := p ≫ₐ M ◁ₐ (tBraid ..).hom ≫ₐ (tAssoc ..).inv
  let q₁ := (tAssoc M B A).hom ≫ₐ M ◁ₐ (tBraid ..).hom ≫ₐ q
  let p₂ := (p ≫ₐ (tAssoc ..).inv) ▷ₐ A ≫ₐ switch ..
  let q₂ := (tAssoc (M ⊗ₒ A) A B).hom ≫ₐ switch M .. ≫ₐ q ▷ₐ A
  refine ⟨_,⟨_,p₁,q₁,rfl,?_⟩,⟨_,p₂,q₂,?_,?_⟩⟩
  · dsimp only [p₁,q₁]; strings
  · dsimp only [p₂,q₂,switch,opened]; strings
  · dsimp only [p₁,q₁,p₂,q₂,switch,opened]; strings

omit [QLinear C] in
lemma runit {X Y : C} {f : Mor (X ⊗ₒ tUnit C) (Y ⊗ₒ tUnit C)} {g}
    (h : Feedback (tUnit C) f g) :
    g ≫ₐ (tRUnit ..).inv = (tRUnit ..).inv ≫ₐ f := by
  obtain ⟨M,p,q,rfl,rfl⟩ := h
  unfold opened
  strings

public theorem closePorts (du : HasDuels w.t w.k w.b.obs) (routes : Routes w) :
    ClosePorts w := by
  intro P Q Z good L _ f g h
  induction Z using Ports.induction generalizing P Q with
  | one =>
    exact (routes (.symm (.runit P)) (.symm (.runit Q)) (fun l => runit (h l))).ahead
  | leaf =>
    exact close_leaf du (good ()) h
  | pair A B ia ib =>
    choose k h₁ h₂ using fun l => split (A := A.obj) (B := B.obj) (h l)
    apply Player.Ahead.trans (ia P Q good.left h₁)
    apply Player.Ahead.trans (ib (P ⊗ₚ A) (Q ⊗ₚ A) good.right h₂)
    apply Player.Sim.ahead
    apply routes (.assoc P A B) (.assoc Q A B)
    intro l
    rw [Mor.seq_assoc,Mor.seq_assoc,IsoA.inv_hom,Mor.seq_aid]

end Duel

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing
