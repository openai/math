module
public import OAI.NumberTheory.EllipticRank.Apex.Chorus.Dial

@[expose] public section
set_option autoImplicit false
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Virtual Chip Set Filter Topology

variable {S : Scene} {F : Fleet} {C : Frame S}

variable {D : F.Slot → Set C.M} {K L α : Type} [Field K] [NormedField L]

variable [Finite α] [Nonempty α] {v : K →+* L} {I : Type}

open Real (exp)

namespace Theater
variable (T : Theater S v α)

/-- A compilation job. -/
structure Rehearsal where
  J : Job S v α
  held : J.word.All (T.c.Holds (S.core J.center))
  first : Block J

namespace Rehearsal
variable {T} (R : T.Rehearsal)

def atLog (u : Log S L α) : Trial R.J :=
  ⟨α,id,Function.surjective_id,T.showAt u,by rw [Word.map_id]; exact R.held⟩

lemma installed {u : Log S L α} {B : Block R.J} (l : B.tape ≤ u.1) :
    (R.atLog u).Has B := by
  change copy id B.tape ≤ u.1
  rwa [copy_id]

/-- A voice available on this block. -/
structure Cue (B : Block R.J) (x : T.Voice) (z : Sig S L α) : Prop where
  own : B.Owns z
  tap : ∃ a : ℝ, ∀ t : Trial R.J, t.Has B →
    t.W.Tap (signalPull t.f z) (rod (S.core 0) a)
  voicing (u : Log S L α) : B.tape ≤ u.1 → (T.showAt u).val 0 z = x u

lemma Cue.eval {B : Block R.J} {x : T.Voice} {z} (h : R.Cue B x z)
    {u : Log S L α} (l : B.tape ≤ u.1) : (T.showAt u).Eval 0 z := by
  obtain ⟨a,tap⟩ := h.tap
  have t : (T.showAt u).Eval 0 (signalPull id z) :=
    (tap (R.atLog u) (R.installed l)).eval
  rwa [sig_id] at t

/-- Eventual if holds on a dense open above first block.
Thus combine any finite number of compilation requests. -/
def stage : Filter (Block R.J) where
  sets := {s | ∀ B, R.first ≤ B → ∃ A, B ≤ A ∧ ∀ G, A ≤ G → G ∈ s}
  univ_sets B _ := ⟨B,le_rfl,by simp⟩
  sets_of_superset h f _ l :=
    let ⟨_,e,g⟩ := h _ l
    ⟨_,e,fun _ le => f (g _ le)⟩
  inter_sets h k B l :=
    let ⟨A,a,u⟩ := h B l
    let ⟨_,g,w⟩ := k A (l.trans a)
    ⟨_,a.trans g,fun _ le => ⟨u _ (g.trans le),w _ le⟩⟩

omit [Finite α] [Nonempty α] in
instance : R.stage.NeBot := Filter.neBot_iff.mpr (by
  intro eq
  have h : ∀ᶠ _ in R.stage, False := by simp [eq]
  obtain ⟨_,_,k⟩ := h _ le_rfl
  exact k _ le_rfl)

omit [Finite α] [Nonempty α] in
lemma began : ∀ᶠ B in R.stage, R.first ≤ B :=
  fun B l => ⟨B,le_rfl,fun _ le => l.trans le⟩

/-- Voice eventually available: there is a signal on block giving this
voice, with tap control on all trials containing the block
(so that we can apply `Block.project`). -/
def Plays (x : T.Voice) := ∀ᶠ B in R.stage, ∃ z, R.Cue B x z

lemma silence : R.Plays 0 :=
  .of_forall fun _ => ⟨0,by simp [Block.Owns,Own,vars],
    ⟨0,fun t _ => by rw [map_zero]; exact t.W.tap_zero _⟩,fun u _ => (T.showAt u).val_zero _⟩

variable {R} {x y : T.Voice}

lemma Plays.sub (h : R.Plays x) (g : R.Plays y) : R.Plays (x - y) := by
  unfold Plays at *
  filter_upwards [h,g] with B f k
  obtain ⟨z,hz⟩ := f
  obtain ⟨w,hw⟩ := k
  obtain ⟨a,ta⟩ := hz.tap
  obtain ⟨b,tb⟩ := hw.tap
  refine ⟨z - w,hz.own.sub hw.own,⟨min a b,fun t e => ?_⟩,fun u l => ?_⟩
  · rw [map_sub]
    exact ((ta t e).lower (min_le_left ..)).sub ((tb t e).lower (min_le_right ..))
  · rw [(hz.eval _ l).val_sub (hw.eval _ l), hz.voicing _ l, hw.voicing _ l]
    rfl

lemma Plays.add (h : R.Plays x) (g : R.Plays y) : R.Plays (x + y) := by
  simpa using h.sub (R.silence.sub g)

lemma Plays.mul (h : R.Plays x) (g : R.Plays y) : R.Plays (x * y) := by
  unfold Plays at *
  filter_upwards [h,g] with B f k
  obtain ⟨z,hz⟩ := f
  obtain ⟨w,hw⟩ := k
  obtain ⟨a,ta⟩ := hz.tap
  obtain ⟨b,tb⟩ := hw.tap
  refine ⟨z * w,hz.own.mul hw.own,⟨a+b,fun t e => ?_⟩,fun u l => ?_⟩
  · rw [map_mul]
    exact (ta t e).mul_rod (tb t e)
  · rw [(hz.eval _ l).val_mul (hw.eval _ l), hz.voicing _ l, hw.voicing _ l]
    rfl

lemma Plays.sum {f : I → T.Voice} (h : ∀ i, R.Plays (f i)) (s : Finset I) :
    R.Plays (fun u => ∑ i ∈ s, f i u) := by
  induction s using Finset.cons_induction with
  | empty => simp; exact R.silence
  | cons i _ _ ih =>
    simp only [Finset.sum_cons]
    exact (h i).add ih

/-- Suitable spectral words available (`Block.compile`). -/
lemma play_word (w : Word S L α) (held : ∀ t : Trial R.J,
    (w.map t.f).All (t.W.c.Holds (S.core 0))) :
    R.Plays (fun u => (T.showAt u).value 0 w) := by
  intro B _
  obtain ⟨A,d,z,o,a,k⟩ := B.compile w held
  refine ⟨A,d,fun G g => ⟨z,o.up g,
    ⟨a,fun t e => (k t (e.down g)).1⟩,fun u l => ?_⟩⟩
  rw [←sig_id z]
  simpa only [atLog,Word.map_id] using!
    (k (R.atLog u) ((R.installed l).down g)).2

variable {U : Set C.M} {s : Gates C}

/-- Project and keep wall guards. -/
lemma Plays.project (h : R.Plays x) (p : Virtual.Path U s) :
    ∀ᶠ B in R.stage, ∃ z, R.Cue B (fun u => (T.showAt u).e 0 C U (x u)) z ∧
      ∀ u : Log S L α, B.tape ≤ u.1 → (T.showAt u).Keeps z 0 s := by
  intro B l
  obtain ⟨A,d,e⟩ := h B l
  obtain ⟨z,hz⟩ := e A le_rfl
  obtain ⟨a,ta⟩ := hz.tap
  have ax := Finset.mem_singleton_self (axis C 0 a)
  obtain ⟨G,g,y,o,k⟩ := Block.project hz.own (fun t e =>
    World.tapped_singleton.mpr (by rw [plot_axis]; exact ta t e)) ax p
  refine ⟨G,d.trans g,fun _ j => ⟨y,⟨o.up j,⟨a,fun t e =>
    (k t (e.down j)).tapped.on_axis ax⟩,fun u l => ?_⟩,fun u l => ?_⟩⟩
  · rw [←hz.voicing u (show A.tape ≤ u.1 from le_trans (g.trans j) l)]
    rw [←sig_id y,←sig_id z]
    exact (k _ ((R.installed l).down j)).val ax
  · rw [←sig_id y]
    exact (k _ ((R.installed l).down j)).keeps

lemma Plays.cut (h : R.Plays x) (w : IsCell U) :
    R.Plays (fun u => (T.showAt u).e 0 C U (x u)) :=
  (h.project (path w).choose_spec).mono fun _ ⟨_,c,_⟩ => ⟨_,c⟩

/-- Available voice yields a dial (in sufficiently extended block)
for the voice cut down to a window. -/
lemma Plays.dial (h : R.Plays x) (w : C.Window U) :
    ∀ᶠ B in R.stage, ∀ b : Log S L α, B.tape ≤ b.1 →
      T.Dial b U (fun u => (T.showAt u).e 0 C U (x u)) := by
  obtain ⟨s,p⟩ := path w.cell
  have away := p.dichotomy.resolve_left (by
    obtain ⟨i,l⟩ := w.bounded
    exact fun a => (l a).1.not_ge i.pos.le)
  refine (h.project p).mono ?_
  rintro B ⟨z,c,k⟩ b l
  exact ⟨z,s,c.own.mono l,p.eq.subset,fun u le =>
    ⟨c.eval _ (l.trans le),c.voicing _ (l.trans le),(k u (l.trans le)).guard,away⟩⟩

end Rehearsal
end Theater
end OAI.NumberTheory.EllipticRank.Apex
