module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Word
public import OAI.Analysis.AsymptoticField.Hyperfinite.Hyper.List
public import OAI.Analysis.AsymptoticField.AnalyticDisc.DCoeffBasic

/-!
# Action laws

Admissibility under internal operations, and some consequences of
the laws: plots imply bounds and analyticity, equivalence and
congruence of schedules, pullback.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Hyperfinite
open scoped OAI.Analysis.AsymptoticField OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

/-! ## Admissibility -/

namespace VorticityPreparation.Asymptotic.Hyper

open LaunchDepth

variable {α β : Type} {w : Excursion.Schedule α} {d : Hyper ℝ}

@[simp] theorem back_back (w : Excursion.Schedule α) : w.back.back = w := by transfer i; simp

@[simp] theorem dil_one (w : Excursion.Schedule α) : w.dil 1 = w := by transfer i; simp

@[simp] theorem signed_one (w : Excursion.Schedule α) : w.signed 1 = w := by transfer i; simp

@[simp] theorem signed_zero (w : Excursion.Schedule α) : w.signed 0 = Hyper.nil := by transfer i; simp

@[simp] theorem length_back (w : Excursion.Schedule α) :
    w.back.length = w.length := by transfer i; simp

@[simp] theorem length_dil (w : Excursion.Schedule α) (d) : (w.dil d).length = w.length := by
  transfer i; simp

theorem length_recolor (w : Excursion.Schedule α) (g : Hyper (α → β)) :
    (w.recolor g).length = w.length := by transfer i; simp

theorem back_append (w v : Excursion.Schedule α) : (w ++ v).back = v.back ++ w.back := by
  transfer i; exact Word.back_append ..

theorem signed_of_pos (w : Excursion.Schedule α) {d : Hyper ℝ} (hd : 0 < d) :
    w.signed d = w.dil d := by
  transfer i [hd]; exact Word.signed_of_pos _ hd

theorem signed_of_neg (w : Excursion.Schedule α) {d : Hyper ℝ} (hd : d < 0) :
    w.signed d = w.back.dil (-d) := by
  transfer i [hd]; exact Word.signed_of_neg _ hd

theorem subst_eq_bind (w : Excursion.Schedule α) (f : Hyper (α → Excursion.Word β)) :
    w.subst f = w.bind ⌜fun e => (↧f e.atom).signed e.dur⌝ := by transfer i; rfl

theorem positive_iff : w.Positive ↔ ∀ e ∈ w, 0 < e.dur := by transfer i; rfl

theorem of_mem_back {e : Excursion.Event α} (h : e ∈ w.back) :
    ∃ p ∈ w, e.atom = p.atom ∧ e.dur = -p.dur := by
  transfer i [h]
  simp [Excursion.Word.back] at h
  obtain ⟨p, hp, h⟩ := h
  rw [← h]
  exact ⟨p, hp, rfl, rfl⟩

theorem of_mem_dil {e : Excursion.Event α} (h : e ∈ w.dil d) :
    ∃ p ∈ w, e.atom = p.atom ∧ e.dur = d * p.dur := by
  transfer i [h]
  obtain ⟨p, hp, eq⟩ := List.mem_map.mp h
  rw [← eq]
  exact ⟨p, hp, rfl, rfl⟩

theorem of_mem_recolor {e : Excursion.Event β} {g : Hyper (α → β)} (h : e ∈ w.recolor g) :
    ∃ p ∈ w, e.atom = g p.atom ∧ e.dur = p.dur := by
  transfer i [h]
  obtain ⟨p, hp, eq⟩ := List.mem_map.mp h
  rw [← eq]
  exact ⟨p, hp, rfl, rfl⟩

theorem atom_event (a : Hyper α) (d) : (Hyper.event a d).atom = a := by transfer i; rfl

theorem dur_event (a : Hyper α) (d) : (Hyper.event a d).dur = d := by transfer i; rfl

theorem unit_eq (a : Hyper α) : a.unit = (Hyper.event a 1).pureList := by transfer i; rfl

@[simp] theorem back_nil : (Hyper.nil : Excursion.Schedule α).back = Hyper.nil := by
  transfer i; rfl

@[simp] theorem dil_nil (d) : (Hyper.nil : Excursion.Schedule α).dil d = Hyper.nil := by
  transfer i; rfl

end VorticityPreparation.Asymptotic.Hyper

namespace VorticityPreparation.LaunchDepth.ScheduleFits

open Analysis.AsymptoticField Asymptotic.Hyper

variable [Scale] {α β : Type}
variable {A A' : Hyper α → Prop} {B : Hyper β → Prop}
variable {w v : Excursion.Schedule α}

private theorem build (len : w.length.Small)
    (m : ∀ e ∈ w, e.dur.Slow ∧ A e.atom) : Excursion.ScheduleFits A w :=
  ⟨len, fun e he => (m e he).1, fun e he => (m e he).2⟩

theorem mono (h : Excursion.ScheduleFits A w)
    (ha : ∀ ⦃a⦄, A a → A' a) : Excursion.ScheduleFits A' w :=
  ⟨h.length, h.dur, fun _ he => ha (h.atom he)⟩

theorem nil : Excursion.ScheduleFits A Hyper.nil :=
  ⟨by rw [Hyper.length_nil]; exact Hyper.small_zero, by simp, by simp⟩

theorem pureList {e : Excursion.Event α} (ha : A e.atom) (hd : e.dur.Slow) :
    Excursion.ScheduleFits A e.pureList :=
  ⟨by rw [Hyper.length_pureList]; exact Hyper.small_one, by simpa, by simpa⟩

theorem event {a} {d : Hyper ℝ} (ha : A a) (hd : d.Slow) :
    Excursion.ScheduleFits A (Hyper.event a d).pureList := by
  apply pureList <;> simpa [atom_event, dur_event]

theorem unit {a} (ha : A a) : Excursion.ScheduleFits A a.unit := by
  rw [unit_eq]
  exact event ha Hyper.slow_one

theorem append (h : Excursion.ScheduleFits A w)
    (k : Excursion.ScheduleFits A v) : Excursion.ScheduleFits A (w ++ v) :=
  ⟨by rw [Hyper.length_append]; exact h.length.add k.length,
   fun _ he => (Hyper.mem_append.mp he).elim (h.dur ·) (k.dur ·),
   fun _ he => (Hyper.mem_append.mp he).elim (h.atom ·) (k.atom ·)⟩

theorem sub (h : Excursion.ScheduleFits A v) (len : w.length ≤ v.length)
    (mem : ∀ ⦃e⦄, e ∈ w → e ∈ v) : Excursion.ScheduleFits A w :=
  ⟨h.length.mono len, fun _ he => h.dur (mem he), fun _ he => h.atom (mem he)⟩

theorem left (h : Excursion.ScheduleFits A (w ++ v)) : Excursion.ScheduleFits A w :=
  ScheduleFits.sub h (by transfer i; simp) fun _ he => Hyper.mem_append.mpr (Or.inl he)

theorem right (h : Excursion.ScheduleFits A (w ++ v)) : Excursion.ScheduleFits A v :=
  ScheduleFits.sub h (by transfer i; simp) fun _ he => Hyper.mem_append.mpr (Or.inr he)

theorem append_iff : Excursion.ScheduleFits A (w ++ v) ↔
    Excursion.ScheduleFits A w ∧ Excursion.ScheduleFits A v :=
  ⟨fun h => ⟨ScheduleFits.left h, ScheduleFits.right h⟩, fun h => ScheduleFits.append h.1 h.2⟩

theorem take (h : Excursion.ScheduleFits A w) (n) : Excursion.ScheduleFits A (w.take n) :=
  left (v := w.drop n) (by rwa [Hyper.take_append_drop])

theorem drop (h : Excursion.ScheduleFits A w) (n) : Excursion.ScheduleFits A (w.drop n) :=
  right (w := w.take n) (by rwa [Hyper.take_append_drop])

variable {U : Hyper (List (Excursion.Word α))}

theorem flatten (hlen : U.length.Small) (h : ∀ w ∈ U, Excursion.ScheduleFits A w) :
    Excursion.ScheduleFits A U.flatten := by
  refine build (hlen.length_flatten (fun w hw => (h w hw).length)) fun e he => ?_
  obtain ⟨w, hw, he⟩ := Hyper.mem_flatten.mp he
  exact ⟨(h w hw).dur he, (h w hw).atom he⟩

theorem of_flatten (h : Excursion.ScheduleFits A U.flatten)
    (hw : w ∈ U) : Excursion.ScheduleFits A w :=
  ScheduleFits.sub h (Hyper.length_le_flatten hw) fun _ he => Hyper.mem_flatten.mpr ⟨w, hw, he⟩

variable {L : Hyper (List β)} {f : Hyper (β → Excursion.Word α)}

theorem bind (hlen : L.length.Small) (h : ∀ b ∈ L, Excursion.ScheduleFits A (f b)) :
    Excursion.ScheduleFits A (L.bind f) := by
  rw [Hyper.bind_eq]
  refine flatten (by simpa) ?_
  intro w hw
  obtain ⟨b, hb, rfl⟩ := Hyper.mem_imap.mp hw
  exact h b hb

theorem of_bind (h : Excursion.ScheduleFits A (L.bind f))
    {b} (hb : b ∈ L) : Excursion.ScheduleFits A (f b) := by
  rw [Hyper.bind_eq] at h
  exact ScheduleFits.of_flatten h (Hyper.mem_imap.mpr ⟨b, hb, rfl⟩)

theorem repeatN (h : Excursion.ScheduleFits A w) {n : Hyper ℕ} (hn : n.Small) :
    Excursion.ScheduleFits A (w.repeatN n) := by
  rw [show w.repeatN n = (⌜List.replicate ↧n ↧w⌝).flatten by transfer i; rfl]
  refine flatten ?_ ?_
  · rwa [show (⌜List.replicate ↧n ↧w⌝).length = n by transfer i; simp]
  · intro v hv
    have : v = w := by transfer i [hv]; exact (List.mem_replicate.mp hv).2
    rwa [this]

theorem back (h : Excursion.ScheduleFits A w) : Excursion.ScheduleFits A w.back := by
  refine build (by simpa using h.length) fun e he => ?_
  obtain ⟨p, hp, ha, hd⟩ := of_mem_back he
  rw [ha, hd]
  exact ⟨(h.dur hp).neg, h.atom hp⟩

variable {d : Hyper ℝ}

theorem dil (h : Excursion.ScheduleFits A w) (hd : d.Slow) : Excursion.ScheduleFits A (w.dil d) := by
  refine build (by simpa using h.length) fun e he => ?_
  obtain ⟨p, hp, ha, he'⟩ := of_mem_dil he
  rw [ha, he']
  exact ⟨hd.mul (h.dur hp), h.atom hp⟩

theorem signed (h : Excursion.ScheduleFits A w) (hd : d.Slow) :
    Excursion.ScheduleFits A (w.signed d) := by
  rcases lt_trichotomy 0 d with l | rfl | l
  · rw [signed_of_pos _ l]; exact ScheduleFits.dil h hd
  · rw [signed_zero]; exact nil
  · rw [signed_of_neg _ l]; exact ScheduleFits.dil (ScheduleFits.back h) hd.neg

theorem subst (h : Excursion.ScheduleFits A w) {g : Hyper (α → Excursion.Word β)}
    (hg : ∀ ⦃a⦄, A a → Excursion.ScheduleFits B (g a)) :
    Excursion.ScheduleFits B (w.subst g) := by
  rw [subst_eq_bind]
  refine bind h.length fun e he => ?_
  convert (ScheduleFits.signed (hg (h.atom he))) (h.dur he) using 1
  transfer i; rfl

theorem recolor (h : Excursion.ScheduleFits A w) {g : Hyper (α → β)}
    (hg : ∀ ⦃a⦄, A a → B (g a)) : Excursion.ScheduleFits B (w.recolor g) := by
  refine build (by rw [length_recolor]; exact h.length) fun e he => ?_
  obtain ⟨p, hp, ha, he'⟩ := of_mem_recolor he
  rw [ha, he']
  exact ⟨h.dur hp, hg (h.atom hp)⟩

end VorticityPreparation.LaunchDepth.ScheduleFits

/-! ## Consequences of the laws -/

namespace VorticityPreparation.LaunchDepth.Action

open Analysis.AsymptoticField

variable [Scale] {α β X I : Type}
variable {a : Excursion.Action α X I} {w v : Excursion.Schedule α} {x y z : X}

theorem Param.const {c : 𝓡} (h : ‖c‖ < 1) : Excursion.Action.Param (fun _ => c) :=
  ⟨(BDisc.const c).weaken h.le, fun _ _ => h⟩

theorem Param.id : Excursion.Action.Param (fun x => x) := ⟨BDisc.id, fun _ h => h⟩

theorem Param.add {u v} (h : Excursion.Action.Param u)
    (g : Excursion.Action.Param v) : Excursion.Action.Param (fun t => u t + v t) := by
  refine ⟨?_, fun t ht =>
    (IsUltrametricDist.norm_add_le_max ..).trans_lt
      (max_lt (h.maps ht) (g.maps ht))⟩
  simpa only [max_self] using! h.disc.add g.disc

theorem Agrees.near (h : a.Agrees x y) : a.Near x y 0 := fun i => by simp [h i]

theorem Near.agrees (h : a.Near x y 0) : a.Agrees x y := fun i => by simpa [sub_eq_zero] using h i

@[refl] theorem agrees_refl (a : Excursion.Action α X I) (x) : a.Agrees x x := fun _ => rfl

@[symm] theorem Agrees.symm (h : a.Agrees x y) : a.Agrees y x := fun i => (h i).symm

theorem Agrees.trans (h : a.Agrees x y) (k : a.Agrees y z) : a.Agrees x z :=
  fun i => (h i).trans (k i)

@[refl] theorem same_refl (a : Excursion.Action α X I) (w) :
    a.Same w w := fun _ _ _ _ => Action.agrees_refl a _

@[symm] theorem Same.symm (h : a.Same w v) : a.Same v w := fun _ hu _ hx => Agrees.symm (h hu hx)

theorem Same.trans {q} (h : a.Same w v) (k : a.Same v q) : a.Same w q :=
  fun _ hu _ hx => Agrees.trans (h hu hx) (k hu hx)

namespace Laws

variable (l : a.Laws)
include l
variable {u : 𝓡}

theorem bound (hx : a.dom x) (i) : ‖a.obs i x‖ ≤ 1 := by
  obtain ⟨s⟩ := l.atlas
  exact (s.disc (s.const hx) i).norm_le (show ‖(0 : 𝓡)‖ < 1 by simp)

theorem maps (hw : a.Fits w) (hu : ‖u‖ < 1) (hx : a.dom x) :
    a.dom (a.sig w u x) := by
  obtain ⟨s⟩ := l.atlas
  exact s.maps (s.act hw Param.id (s.const hx)) hu

theorem disc (hw : a.Fits w) (hx : a.dom x) (i) :
    BDisc (fun u => a.obs i (a.sig w u x)) 1 := by
  obtain ⟨s⟩ := l.atlas
  exact s.disc (s.act hw Param.id (s.const hx)) i

theorem agrees (hw : a.Fits w) (hu : ‖u‖ < 1) (hx : a.dom x) (hy : a.dom y)
    (h : a.Agrees x y) : a.Agrees (a.sig w u x) (a.sig w u y) :=
  Near.agrees (l.lip hw hu hx hy (Agrees.near h))

theorem same_append {w' v'} (hw : a.Fits w) (hv : a.Fits v)
    (hw' : a.Fits w') (hv' : a.Fits v')
    (sw : a.Same w w') (sv : a.Same v v') :
    a.Same (w ++ v) (w' ++ v') := by
  intro u hu x hx
  have hy := Laws.maps l hw hu hx
  have hy' := Laws.maps l hw' hu hx
  exact Agrees.trans (l.append hw hv hu hx) <|
    (Agrees.trans (Laws.agrees l hv hu hy hy' (sw hu hx))) <|
    (Agrees.trans (sv hu hy')) (Agrees.symm (l.append hw' hv' hu hx))

theorem unback (hw : a.Fits w) (hu : ‖u‖ < 1) (hx : a.dom x) :
    a.Agrees (a.sig w u (a.sig w.back u x)) x := by
  simpa using l.back (ScheduleFits.back hw) hu hx

theorem same_cancel (hw : a.Fits w) : a.Same (w ++ w.back) Hyper.nil :=
  fun _ hu _ hx =>
    Agrees.trans (l.append hw (ScheduleFits.back hw) hu hx)
      (Agrees.trans (l.back hw hu hx) (Agrees.symm (l.nil hu hx)))

theorem same_back (hw : a.Fits w) (hv : a.Fits v) (s : a.Same w v) :
    a.Same w.back v.back := by
  intro u hu x hx
  have hy := Laws.maps l (ScheduleFits.back hw) hu hx
  exact Agrees.trans (Agrees.symm (l.back hv hu hy)) <|
    (Laws.agrees l) (ScheduleFits.back hv) hu (Laws.maps l hv hu hy) hx <|
      (Agrees.trans (Agrees.symm (s hu hy))) (Laws.unback l hw hu hx)

end Laws

/-! ## Pullback -/

/-- Change alphabet, expanding schedules to schedules;
and restrict the domain. -/
def pull (a : Excursion.Action α X I) (B : Hyper β → Prop)
    (f : Excursion.Schedule β → Excursion.Schedule α)
    (dom : X → Prop) : Excursion.Action β X I where
  allowed := B
  dom := dom
  obs := a.obs
  sig w := a.sig (f w)

theorem Laws.pull (l : a.Laws) {B : Hyper β → Prop} {f : Excursion.Schedule β → Excursion.Schedule α}
    {dom : X → Prop}
    (fit : ∀ ⦃w⦄, Excursion.ScheduleFits B w → a.Fits (f w))
    (ni : NearlyInternalOn f Set.univ)
    (nil : f Hyper.nil = Hyper.nil)
    (app : ∀ w v, f (w ++ v) = f w ++ f v)
    (back : ∀ w, f w.back = (f w).back)
    (dil : ∀ w d, 0 < d → f (w.dil d) = (f w).dil d)
    (sub : ∀ ⦃x⦄, dom x → a.dom x)
    (maps : ∀ ⦃w u x⦄, Excursion.ScheduleFits B w → ‖u‖ < 1 → dom x → dom (a.sig (f w) u x)) :
    (Action.pull a B f dom).Laws := by
  constructor
  · obtain ⟨s⟩ := l.atlas
    refine ⟨⟨fun g => s.plot g ∧ ∀ ⦃t⦄, ‖t‖ < 1 → dom (g t),
      fun hx => ⟨s.const (sub hx), fun _ _ => hx⟩, fun h => h.2,
      fun h => s.disc h.1, fun hw hu h => ?_⟩⟩
    exact ⟨s.act (fit hw) hu h.1, fun _ ht => maps hw (hu.maps ht) (h.2 ht)⟩
  all_goals simp only [Action.pull, Excursion.Action.Fits,
    Excursion.Action.Near, Excursion.Action.Agrees]
  · intro u x hu hx i
    exact (l.ni hu (sub hx) i).comp (ni.mono (Set.subset_univ _)) fun _ => (fit ·)
  · exact fun _ _ _ _ _ hw hu hx hy => l.lip (fit hw) hu (sub hx) (sub hy)
  · rw [nil]
    exact fun _ _ hu hx => l.nil hu (sub hx)
  · exact fun _ _ hw hx => l.zero (fit hw) (sub hx)
  · intro w v u x hw hv hu hx
    rw [app]
    exact l.append (fit hw) (fit hv) hu (sub hx)
  · intro w u x hw hu hx
    rw [back]
    exact l.back (fit hw) hu (sub hx)
  · intro w u x hw hu hx d hd
    rw [dil _ _ hd]
    exact l.dil (fit hw) hu (sub hx) hd

end VorticityPreparation.LaunchDepth.Action

end

end OAI.MathematicalPhysics.NavierStokes
