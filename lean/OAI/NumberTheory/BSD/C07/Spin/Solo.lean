module

public import OAI.NumberTheory.BSD.C07.Spin.Orbit

/-!
# A spin as a motion

Given tuning, take limits via Tickets. Zero-shift transfers show
independence of Anchor on the domain. We then prove standardness:
* Naturality from shifted flows.
* Passenger from a right-tensored Anchor.
* Integrality from a neutral Anchor.
-/

@[expose] public section
noncomputable section

open Filter
open OAI.NumberTheory.ShaFiniteness Stage Obj
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.Spin.Orbit
open C07 Window

variable {E : Geo} {S : ArithSys} {s : Spindle E S} {o : Orbit s}
  {X Y : ℚ → S.A.G.Obj} {A : Anchor s.foot X} {B : Anchor s.foot Y}
  {d e t : ℚ}

/-- Carry maps transport through Tickets. -/
theorem Ticket.carry (i : o.Ticket A d) (j : o.Ticket B e) {F : A.Flow B t}
    {he : e = d+t} {f} (h : F.Carries he f) :
    i.l.relHom j.l (fun w => (s.scale w).id ⊗ₕ F.carry w he) (o.V.g.map f) :=
  rel_across o.tr.F.limit i.rel j.rel (o.drift.ax.rel_map f)
    ((eventually_ready d).mono fun w hw => F.cmp (s.scale w) hw h)

private theorem pair_load (w : Window) (Y R : S.A.G.Obj) :
    ((s.load w).pair.iso Y R).symm.hom =
      (assoc (S.A.nG.obj (s.load w).J) Y R).hom := by
  suffices e : (s.load w).pair.iso Y R = (assoc (S.A.nG.obj (s.load w).J) Y R).symm by
    rw [e, Iso.symm_symm]
  apply Iso.ext
  suffices t : ((s.load w).pair.iso Y R).hom = (assoc _ Y R).symm.hom from
    have k := DFunLike.congr_fun t
    k
  change (assoc _ Y R).symm.hom ∘ₒ (Obj.id _ ⊗ₕ (Y ⊗ₒ R).id) = _
  rw [id_tens_id, Hom.comp_id]

def seat (A : Anchor s.foot X) (R : S.A.G.Obj) (w : Window) (d) :
    A.target (s.scale w) w d ⊗ₒ R ⟶ₒ (A.right R).target (s.scale w) w d :=
  (s.scale w).id ⊗ₕ (A.hallRight R w d).hom ∘ₒ (assoc ..).hom

/-- Passenger comparisons transport through Tickets. -/
theorem Ticket.seated {R} (i : o.Ticket A d) (j : o.Ticket (A.right R) d) :
    (i.l.tens (o.drift.ac.G.app R)).relHom j.l
      (fun w => seat A R w d) (o.V.pair.iso (X d) R).symm.hom := by
  have t := i.rel.tens (o.drift.ac.G.app R).rel_id
  rw [id_tens_id] at t
  refine rel_across o.tr.F.limit t j.rel (o.drift.pair (X d) R).symm.hom
    (.of_forall fun w => ?_)
  rw [pair_load]
  exact A.cmp_right R (s.scale w) w d

/-- Neutral models on both sides: tickets are covered. -/
theorem Ticket.covered {X : ℚ → S.A.N.Obj}
    (A : Anchor (fly s.P s.q) X) (i : o.Ticket A.gen d) :
    Covered o.tr.F.nSqG (fun w => A.target (s.weight w) w d)
      (o.V.n.obj (X d)) i.l :=
  (o.drift.covered (X d)).along (Y := fun w => A.target (s.weight w) w d) i.l.adm i.rel (fun w => A.cmp_written (s.weight w) w d)

variable (o)

/-- The output action via a chosen anchor and comparison links. -/
def Plays (A : Anchor s.foot X) (p : Set ℚ) (v : Voice (fun d => o.V.g.obj (X d))) : Prop :=
  ∃ i : ∀ d ∈ p, o.Ticket A d,
    Ties E x p (fun w => A.beat (s.scale w) w) v (fun d hd => (i d hd).l)

variable {o} {p : Set ℚ} {v : Voice (fun d => o.V.g.obj (X d))}

theorem Plays.seated (h : o.Plays A p v) {R} {v'} (h' : o.Plays (A.right R) p v') :
    v'.Intertwines (v.push (o.V.ext.F.G.obj R).tensRight) E x p
      (fun d => (o.V.pair.iso (X d) R).hom) := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := h'
  have k := (hi.tensRight (o.drift.ac.G.app R)).inter hj (f:=seat A R)
    (fun w _ _ _ _ k _ => (Anchor.scale_sq R (A.play_right R w _ _ (Pin.σ k)) (s.scale w)).flip.w)
    (fun d hd => (i d hd).seated (j d hd))
  simpa only [Iso.symm_symm] using k.inv

theorem Plays.written {X : ℚ → S.A.N.Obj}
    (A : Anchor (fly s.P s.q) X) {v} (h : o.Plays A.gen p v)
    (hd : d ∈ p) (he : e ∈ p) {k} (hk : k ∈ marks E (x.w (e-d))) :
    Written o.T.A.nG (o.V.n.obj (X d)) (o.V.n.obj (X e)) (v.op d e k) := by
  obtain ⟨i,hi⟩ := h
  exact ((i d hd).covered A).written ((i e he).covered A) (hi.op hd he hk)
    (fun w => (A.play_written w d e (Pin.σ k)).id_tens (s.weight w))

theorem Plays.shift (h : o.Plays A p v) {p' v'} (h' : o.Plays B p' v')
    (F : A.Flow B t) (maps : ∀ d ∈ p, d+t ∈ p')
    {f : ∀ d, X d ⟶ₒ Y (d+t)} (hf : ∀ d ∈ p, F.Carries rfl (f d)) :
    v.Intertwines (v'.shift t) E x p (fun d => o.V.g.map (f d)) := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := h'
  exact hi.inter ((hj.shift t).mono (fun {_} => maps _))
    (fun w _ _ _ _ k _ => ((F.play w rfl rfl (Pin.σ k)).map (s.scale w).tensLeft).flip.w)
    (fun d hd => (i d hd).carry (j _ (maps d hd)) (hf d hd))

theorem Plays.change (h : o.Plays A p v) {A' : Anchor s.foot X}
    (j : ∀ d ∈ p, o.Ticket A' d)
    (F : A.Flow A' 0) (hf : ∀ d ∈ p, F.Carries (add_zero d).symm (X d).id) :
    o.Plays A' p v := by
  obtain ⟨i,hi⟩ := h
  refine ⟨j,⟨?_⟩⟩
  intro d e k hd he hk
  have r := fun d hd => (i d hd).carry (he:=(add_zero d).symm) (j d hd) (hf d hd)
  simp only [AddFun.map_id] at r
  apply (r d hd).of_comp_surjective Function.surjective_id
  exact ((r e he).comp (hi.op hd he hk)).congr (fun w =>
    ((F.play w (add_zero d).symm (add_zero e).symm (Pin.σ k)).map (s.scale w).tensLeft).w.symm)

variable (o)

def spin : Motion o.V.g where
  run {X} p v :=
    have : Nonempty (Voice (fun d => o.V.g.obj (X d))) := ⟨⟨fun _ _ _ => 0⟩⟩
    Classical.epsilon (fun k => ∀ A, A.Fits p v.toVoice → o.Plays A p k)

variable [MarkAPI] [AG.EncodeAPI] [AG.stage.GradeAPI] [AG.stage.SetupAPI]
  [LexCogenAPI] [EP.EulerAPI]
  (hs : s.Tuned) {v : GVoice X} (hv : v.Valid E S.k.G.toScalars x p)

include hs hv

theorem plays (a : A.Fits p v.toVoice) : o.Plays A p (o.spin.run p v) := by
  have i (B : Anchor s.foot X) (b : B.Fits p v.toVoice) (d) (hd : d ∈ p) : o.Ticket B d :=
    (o.ticket B b hd ((hs hv.voice b).2 d hd)).some
  let k := takeVoice (fun w => A.beat (s.scale w) w) (fun d hd => (i A a d hd).l)
  have pk : o.Plays A p k := ⟨i A a,ties_takeVoice⟩
  have ex : ∃ k, ∀ B : Anchor s.foot X, B.Fits p v.toVoice → o.Plays B p k := by
    refine ⟨k,fun B b => ?_⟩
    obtain ⟨F,hF⟩ := a.pass b hv.voice.nonempty hv.voice.upper .refl
    exact pk.change (i B b) F hF
  exact Classical.epsilon_spec ex A a

omit hv

variable [VoiceBuildAPI] [LexMod.XPStageAPI] [LexMod.XPAPI] [Probes.API]

theorem valid : o.spin.Valid E S.k.G.toScalars o.T.k.G.toScalars := by
  apply Motion.Valid.of_voice
  · intro p X v hv
    obtain ⟨A,a⟩ := Anchor.exists_fits s.linear hv.voice
    obtain ⟨lin,sound⟩ := hs hv.voice a
    obtain ⟨i,h⟩ := o.plays hs hv a
    exact h.valid_tail o.tr.F.limit o.tr.linear.G hv.voice.nonempty hv.voice.upper
      (fun d hd => (eventually_ready d).mono (fun w hw =>
        A.beat_valid (s.scale w) w lin (sound d hd) hw))
  · intro p q X Y v w _ hv hw maps f hf
    obtain ⟨A,a⟩ := Anchor.exists_fits s.linear hv.voice
    obtain ⟨B,b⟩ := Anchor.exists_fits s.linear hw.voice
    obtain ⟨F,h⟩ := a.flow b hv.voice.nonempty hv.voice.upper maps hf.voice
    exact (o.plays hs hv a).shift (o.plays hs hw b) F maps h

theorem standard : o.V.Standard E o.spin where
  valid := o.valid hs
  passenger := by
    apply Motion.Passenger.of_voice
    intro p X v hv R
    obtain ⟨A,a⟩ := Anchor.exists_fits s.linear hv.voice
    exact (o.plays hs hv a).seated
      (o.plays hs (hv.push (S.k.G.tensRight_linear R)) (a.right R))
  integral {_ _ _} hv hi _ _ _ hd he hk := by
    obtain ⟨u,hu,h⟩ := hi.exists_voice S.k.nG_linear hv
    obtain ⟨A,a⟩ := Anchor.exists_fits (s.good.linear (test s.q)) hu
    exact Plays.written A (o.plays hs hv (a.gen h)) hd he hk

end OAI.NumberTheory.BSD.Spin.Orbit
