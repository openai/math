module
public import OAI.NumberTheory.EllipticRank.Apex.Weave.High
public import OAI.NumberTheory.EllipticRank.Apex.Chorus.Base

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Virtual Chip Set Filter Topology

variable {S : Scene} {F : Fleet} {C : Frame S}

variable {D : F.Slot → Set C.M} {K L α : Type} [Field K] [NormedField L]

variable [Finite α] [Nonempty α] {v : K →+* L} {I : Type}

open Real (exp)

/-- Guarded representative, center zero. -/
structure Guarded (W : World S v α) (z : Sig S L α) (x : W.A 0)
    (s : Gates C) : Prop where
  eval : W.Eval 0 z
  val : W.val 0 z = x
  guard : W.Guard z s
  away : Away s

namespace Guarded
variable {W : World S v α} {z : Sig S L α} {x : W.A 0} {s : Gates C}

/-- Guard lets us convert semantic valuation into free literal tap by
`Guard.improve`. -/
lemma free (h : Guarded W z x s) {a : ℝ} (ha : High a x) :
    W.Tap z (rod (S.core 0) a) := by
  have tap := h.eval.weak (h.val ▸ ha)
  rw [←site_core C] at tap
  simpa only [World.Tap,MeasureTheory.integral_zero] using h.guard.improve h.eval tap tap a
    (.inl h.away) (fun _ => 0) (MeasureTheory.integrable_zero ..)
    (fun _ => le_rfl) (by simp)

lemma buy (h : Guarded W z x s) {a : ℝ} (an : 0 ≤ a) (hi : High 0 x)
    {U} (w : C.Window U) (sub : region s ⊆ U) :
    W.Can (a*C.mass U) (Lit z (rod (S.core 0) a)) := by
  have tap := h.eval.weak (h.val ▸ hi)
  rw [←site_core C] at tap
  obtain ⟨i,e⟩ := charge_info w a 0
  simp only [fee,mul_zero,add_zero] at e
  rw [mul_comm,←e]
  exact h.guard.improve h.eval tap tap a (.inl h.away) _ i (charge_nn (by simp [an]))
    (fun k hk => by simp [charge,indicator_of_mem (sub hk)])

end Guarded

namespace Theater

variable (T : Theater S v α)

/-- Signal in model algebra depending on log. -/
abbrev Voice := (u : Log S L α) → (T.showAt u).A 0

variable (base : Log S L α)

/-- Thus with a fixed guarded representative, targeting a voice's
valuation is equivalent to a literal tap. -/
lemma cmd_guarded {z : Sig S L α} {x : T.Voice} (o : Own base.1 z)
    {s : Gates C} (g : ∀ u, base ≤ u → Guarded (T.showAt u) z (x u) s) (a : ℝ) :
    T.Cmd base (fun u => High a (x u)) (rodTap z a) where
  footprint := by rwa [rodTap,used_single,Extra.vars]
  mono _ := T.E.mono_tap T.good _ _
  achieve u hu h := by
    have tap := World.tap_mem (W := T.showAt u)
      (Multiset.mem_of_le h (Multiset.mem_singleton_self _))
    rw [←(g u hu).val]
    exact tap.norm_le
  install t ht high := by
    simpa [cost,showAt,rodTap] using ((g t ht).free (high t le_rfl)).can.install_tap
      (Subset.trans o base.2)

/-- Depth knob equipped with guarded signal. -/
def Dial (U : Set C.M) (x : T.Voice) :=
  ∃ (z : Sig S L α) (s : Gates C), Own base.1 z ∧ region s ⊆ U ∧
    ∀ u, base ≤ u → Guarded (T.showAt u) z (x u) s

variable {T base} {x : T.Voice} {U : Set C.M}

/-- Dial enables midpoint mixing of thresholds. -/
lemma Dial.trio (d : T.Dial base U x) (a b c : ℝ) (eq : c = (a+b)/2) :
    T.Trio base (fun u => High a (x u)) (fun u => High b (x u)) (fun u => High c (x u)) := by
  obtain ⟨z,s,o,-,g⟩ := d
  refine ⟨_,_,_,T.cmd_guarded _ o g _,T.cmd_guarded _ o g _,T.cmd_guarded _ o g _,?_⟩
  have e : c = (1-1/2)*a+1/2*b := by cash
  rw [e]
  simpa only [mul_zero,add_zero] using!
    (Mix.tap (z := z) (x := 0) (y := 0) (u := 1/2) (a := a) (b := b))

/-- Turn up dial from zero at cost proportional to window mass. -/
lemma Reach.buy {b} {P} (h : T.Reach base b P) (d : T.Dial base U x)
    (w : C.Window U) (unit : ∀ u, base ≤ u → High 0 (x u)) {a : ℝ} (an : 0 ≤ a) :
    T.Reach base (b + a*C.mass U) (fun u => P u ∧ High a (x u)) := by
  obtain ⟨z,s,o,sub,g⟩ := d
  have cmd := T.cmd_guarded _ o g a
  obtain ⟨t,l,k,paid,done⟩ := h
  refine ⟨_,?_,k.plus cmd.physical cmd.mono,?_,?_⟩
  · exact l.trans (le_self_add : t.1 ≤ _)

  · rw [EReal.coe_add]
    exact (((g t l).buy an (unit t l) w sub).install_tap (Subset.trans o base.2)).trans
      (add_le_add paid le_rfl)
  · intro u le
    have lu : t ≤ u := (le_self_add : t.1 ≤ t.1 + rodTap z a).trans le
    exact ⟨done _ lu,cmd.achieve u (l.trans lu) (le_add_self.trans le)⟩

/-- Turn up many dials. -/
lemma Reach.drive [Fintype I] {b} {P} (h : T.Reach base b P)
    {U : I → Set C.M} {x : I → T.Voice} {a : I → ℝ}
    (d : ∀ i, T.Dial base (U i) (x i))
    (w : ∀ i, C.Window (U i)) (unit : ∀ i u, base ≤ u → High 0 (x i u))
    (an : ∀ i, 0 ≤ a i) :
    T.Reach base (b + ∑ i, a i*C.mass (U i)) (fun u => P u ∧ ∀ i, High (a i) (x i u)) := by
  suffices ∀ s : Finset I, T.Reach base (b + ∑ i ∈ s, a i*C.mass (U i))
      (fun u => P u ∧ ∀ i ∈ s, High (a i) (x i u)) by simpa using this Finset.univ
  intro s
  induction s using Finset.cons_induction with
  | empty => simpa
  | cons i _ _ ih =>
    rw [Finset.sum_cons,add_comm (_ * _),←add_assoc]
    refine (ih.buy (d i) (w i) (unit i) (an i)).map ?_ le_rfl
    exact fun _ _ e => ⟨e.1.1,by simp [e.2]; exact e.1.2⟩

end Theater
end OAI.NumberTheory.EllipticRank.Apex
