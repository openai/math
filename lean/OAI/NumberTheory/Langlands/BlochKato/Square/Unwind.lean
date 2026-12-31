module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Button

/-!
# Unwinding split lanes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Section ArithmeticIntersections.Packet

open Mark _root_.Filter Topology

set_option linter.unusedSectionVars false

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable {S : Space}
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable [T2Space G] [SecondCountableTopology G] [Uncountable ι]
variable {A : Slots G ι S} {P Q R : Post G ι} {a b : Cut S}
variable {w : Width}
variable [Bench A]

variable {x y : Fronds A} {g h : Sym}

theorem Sent.internal {X : Type} [MulAction Sym X] {x : X} (p : Sent pkt g x) :
    Inside (g • x) := by
  rw [← p.act]
  obtain ⟨_,l,i,_⟩ := p
  exact Inside.act ⟨_,l,i⟩

theorem exists_unwind (P : Post G ι) (x : Fronds A) :
    ∃ a : Cut S, (P.box A).Has a ∧
      (∀ {g} (p : Sent pkt g P), Sent user g x → g • a = ev x p.internal) ∧
      (¬ Apart P x → a = (P.box A).lo) := by
  by_cases d : Apart P x
  · obtain ⟨g,p,k⟩ := sent_exists d
    refine ⟨g⁻¹ • ev x p.internal,?_,?_,fun n => False.elim (n d)⟩
    · simpa [Post.smul_box _ bs] using (ev_has x p.internal).smul g⁻¹
    intro h q n
    obtain ⟨s,l,i,u,v⟩ := p.common q
    obtain ⟨t,m,j,u',v'⟩ := k.common n
    have a : Supports (pkt '' s) (g • P) := by rw [← p.act]; exact pkt.supports_act l i
    rw [← mul_smul,(ev_support l m a j p.internal) _ (by
      rintro _ (⟨w,f,rfl⟩|⟨w,f,rfl⟩)
      · rw [mul_smul, ← u _ f,inv_smul_smul,v _ f,u _ f]
      · rw [mul_smul, ← u' _ f,inv_smul_smul,v' _ f,u' _ f])]
    congr 1
    rw [← p.act, ← q.act]
  · exact ⟨_,(P.box A).has_lo,fun p k => False.elim (d (p.apart k)),fun _ => rfl⟩

def readout (P : Post G ι) (x : Fronds A) := (exists_unwind P x).choose

theorem readout_has (P : Post G ι) (x : Fronds A) :
    (P.box A).Has (readout P x) := (exists_unwind P x).choose_spec.1

theorem Sent.spec (p : Sent pkt g P) (i : Sent user g x) :
    g • readout P x = ev x p.internal :=
  (exists_unwind P x).choose_spec.2.1 p i

theorem readout_junk (d : ¬ Apart P x) : readout P x = (P.box A).lo :=
  (exists_unwind P x).choose_spec.2.2 d

theorem wire_eq (g : Sym) {u v : Cut S} (h : g • u = g • v) : u = v := MulAction.injective _ h

theorem readout_smul (h : Sym) (P : Post G ι) (x : Fronds A) :
    readout (h • P) (h • x) = h • readout P x := by
  by_cases d : Apart P x
  · obtain ⟨g,p,i⟩ := sent_exists d
    apply wire_eq (Sent.perm h g)
    rw [(p.smul_pkt h).spec (i.smul_user h)]
    conv_rhs => rw [Sent.perm,mul_smul,inv_smul_smul,mul_smul,p.spec i,mul_smul, ← ev_smul,ev_pkt]
    congr 1
    rw [Sent.perm,mul_smul,inv_smul_smul,mul_smul,mul_smul,p.internal.user_fixed]
  · rw [readout_junk d,readout_junk, ← Post.smul_box _ bs]; rfl
    intro t
    exact d (by simpa using t.smul h⁻¹)

theorem Post.moves_off (P : Post G ι) (c : Circuit) : Moves P.wiresᶜ c := by
  refine (moves_meet ((P.get true).pack.moves c) ((P.get false).pack.moves c)).mono ?_
  rintro _ ⟨k,l⟩ ⟨i,rfl⟩
  cases i
  · exact l rfl
  · exact k rfl

theorem Post.apart_circuit (P : Post G ι) (c : Circuit) : Apart P c := by
  obtain ⟨_,l,m⟩ := c.exists_moves
  exact P.apart_iff.mpr ⟨_,(Local.of_finite l).inter_left _,(moves_meet m (P.moves_off c)).supports,
    Set.disjoint_left.mpr fun _ h => h.2⟩

variable (a : Actuator S) (c : Circuit)

theorem Sent.tap_user (i : Sent user g (c,x)) : Sent user g (tap a c x) :=
  i.imp fun k h => by rw [smul_tap, show k • c = _ from congrArg Prod.fst h,
    show k • x = _ from congrArg Prod.snd h]

theorem tap_apart (d : Apart P x) : Apart P (tap a c x) := by
  obtain ⟨_,p,i⟩ := sent_exists ((P.apart_circuit c).prod d)
  exact p.apart (i.tap_user ..)

theorem readout_tap (P : Post G ι) (x : Fronds A) :
    readout P (tap a c x) = (readout P x).map (a.act c) := by
  by_cases d : Apart P x
  · obtain ⟨g,p,i⟩ := sent_exists ((P.apart_circuit c).prod d)
    apply wire_eq g
    rw [p.spec (i.tap_user ..),ev_tap,pulse_smul,p.spec i.snd,button,i.fst.act]
  · rw [readout_junk d,readout_junk,
      pulse_fix _ _ P.wires_local (P.supports_box bs).loK (P.moves_off c)]
    intro t; apply d
    simpa [← tap_mul] using tap_apart a c⁻¹ t

theorem readout_wash {u : Pigment S} (d : Apart P u) :
    readout P (wash A u) = tint (P.box A) (pebble u) := by
  obtain ⟨g,p,i⟩ := sent_exists d
  have k : Sent user g (wash A u) := i.imp fun _ h => by rw [← wash_smul,h]
  have j : Sent user g (pebble u) := i.imp fun _ h => by rw [← pebble_smul,h]
  apply wire_eq g
  rw [p.spec k,ev_wash,token,j.act,tint_smul,P.smul_box bs]


variable (A) in
def rewire (g : Sym) : Fronds A ≃o Fronds A where
  toFun x := g • x
  invFun x := g⁻¹ • x
  left_inv _ := inv_smul_smul ..
  right_inv _ := smul_inv_smul ..
  map_rel_iff' := (Knob.rename S g).turn_le ..

theorem rw_sup (g : Sym) (x y : Fronds A) : g • (x ⊔ y) = g • x ⊔ g • y := map_sup (rewire A g) ..
theorem rw_inf (g : Sym) (x y : Fronds A) : g • (x ⊓ y) = g • x ⊓ g • y := map_inf (rewire A g) ..

theorem readout_gap (d : Apart P x) (e : Apart P y) :
    (readout P x).gap (readout P y) = gap (y P.w) (x P.w) := by
  obtain ⟨g,p,i⟩ := sent_exists (d.prod e)
  rw [← Cut.gap_smul g,p.spec i.fst,p.spec i.snd,gap_ev,Post.w_smul]

theorem readout_twin {a} (u : Twin A P Q a) (w : P.w = Q.w) (d : Apart (P,Q,a) x) :
    a.image (readout P x) = readout Q x := by
  obtain ⟨g,p,i⟩ := sent_exists d
  apply wire_eq g
  rw [Cut.smul_image,p.fst.spec i,p.snd.fst.spec i]
  exact ev_twin _ _ _ (by simpa using w) (u.smul bs g) p.snd.snd.internal

theorem readout_inf (d : Apart P x) (e : Apart P y) :
    readout P (x ⊓ y) = readout P x ⊔ readout P y := by
  obtain ⟨g,p,i⟩ := sent_exists (d.prod e)
  have j : Sent user g (x ⊓ y) := i.imp fun k h => by
    rw [rw_inf, show k • x = x from congrArg Prod.fst h,show k • y = y from congrArg Prod.snd h]
  apply wire_eq g
  rw [p.spec j,Cut.smul_sup,p.spec i.fst,p.spec i.snd,ev_inf]

@[simp] theorem readout_bot (P : Post G ι) :
    readout P (⊥ : Fronds A) = (P.box A).hi := by
  obtain ⟨g,p,i⟩ := sent_exists (P.supported.apart
    (y:= (⊥ : Fronds A)) (.of_fixed fun g => map_bot (rewire A g)))
  apply wire_eq g
  rw [p.spec i,ev_bot, ← P.smul_box bs]
  rfl

theorem readout_sup (d : Apart P x) (e : Apart P y) :
    readout P (x ⊔ y) = readout P x ⊓ readout P y := by
  obtain ⟨g,p,i⟩ := sent_exists (d.prod e)
  have j : Sent user g (x ⊔ y) := i.imp fun k h => by
    rw [rw_sup, show k • x = x from congrArg Prod.fst h,show k • y = y from congrArg Prod.snd h]
  apply wire_eq g
  rw [p.spec j,Cut.smul_inf,p.spec i.fst,p.spec i.snd,ev_sup]

@[simp] theorem readout_top (P : Post G ι) :
    readout P (⊤ : Fronds A) = (P.box A).lo := by
  obtain ⟨g,p,i⟩ := sent_exists (P.supported.apart
    (y:= (⊤ : Fronds A)) (.of_fixed fun g => map_top (rewire A g)))
  apply wire_eq g
  rw [p.spec i,ev_top, ← P.smul_box bs]
  rfl

variable {κ : Type}

theorem ev_limit_inf (x : κ → Fronds A) (p : Inside P) :
    Tendsto (fun s : Finset κ => ev (s.inf x) p) atTop (𝓝 (ev (⨅ i, x i) p)) := by
  classical
  let f (s : Finset κ) := (s.inf x) P.w
  have m : Antitone f := fun _ _ h => Finset.inf_mono (f:=x) h _
  have h : (⨅ s, f s) = (⨅ i, x i) P.w := by
    refine le_antisymm ?_ (le_iInf fun s => (Finset.le_inf fun i _ => iInf_le x i) _)
    rw [iInf_apply]; refine le_iInf fun i => ?_
    exact (iInf_le f {i}).trans (by simp [f])
  have := RankMetric.infConvergenceClass (Leaf A P.w)
  have t := tendsto_atTop_iInf m
  rw [h] at t
  exact ((Leaf.isometry_eval p rfl).continuous.tendsto _).comp t


theorem ev_limit_sup (x : κ → Fronds A) (p : Inside P) :
    Tendsto (fun s : Finset κ => ev (s.sup x) p) atTop (𝓝 (ev (⨆ i, x i) p)) := by
  classical
  let f (s : Finset κ) := (s.sup x) P.w
  have m : Monotone f := fun _ _ h => Finset.sup_mono (f:=x) h _
  have h : (⨆ s, f s) = (⨆ i, x i) P.w := by
    refine le_antisymm (iSup_le fun s => (Finset.sup_le fun i _ => le_iSup x i) _) ?_
    rw [iSup_apply]; refine iSup_le fun i => ?_
    exact le_trans (by simp [f]) (le_iSup f {i})
  have := RankMetric.supConvergenceClass (Leaf A P.w)
  have t := tendsto_atTop_iSup m
  rw [h] at t
  exact ((Leaf.isometry_eval p rfl).continuous.tendsto _).comp t

theorem ev_iInf_le {b : Cut S} {x : κ → Fronds A} (p : Inside P) :
    ev (⨅ i, x i) p ≤ b ↔ (P.box A).lo ≤ b ∧ ∀ i, ev (x i) p ≤ b := by
  classical
  refine ⟨fun h => ⟨(ev_has ..).1.trans h,fun i => ((ev_le ..).mpr (iInf_le x i _)).trans h⟩,?_⟩
  rintro ⟨l,h⟩
  refine le_of_tendsto' (ev_limit_inf x p) fun s => ?_
  induction s using Finset.induction with
  | empty => simpa using l
  | insert i _ _ ih => simpa using And.intro (h i) ih

theorem readout_iInf {x : κ → Fronds A} (d : Apart P x) :
    readout P (⨅ i, x i) = (P.box A).lo ⊔ Cut.span (fun i => readout P (x i)) := by
  obtain ⟨g,p,u⟩ := sent_exists d
  have t : Sent user g (⨅ i, x i) := u.imp fun k h => by
    rw [show k • (⨅ i, x i) = ⨅ i, (k • x) i from map_iInf (rewire A k) _, h]
  have r (i) := p.spec (u.imp (fun _ h => congrFun h i) (y:=x i))
  apply eq_of_forall_ge_iff
  intro b
  have w : BddAbove (Set.range (fun i => readout P (x i))) :=
    ⟨_,by rintro _ ⟨_,rfl⟩; exact (readout_has ..).2⟩
  rw [← Cut.smul_le_smul g,p.spec t,ev_iInf_le, ← P.smul_box bs,sup_le_iff]
  change (g • (P.box A).lo ≤ _ ∧ _) ↔ _
  simp_rw [← r]
  simp [Cut.span_le_iff w]

end OAI.NumberTheory.Langlands.BlochKato.Square
