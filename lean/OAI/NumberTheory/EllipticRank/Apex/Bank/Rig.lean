module
public import OAI.NumberTheory.EllipticRank.Apex.Bank.Tune

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Set
open scoped Pointwise RealInnerProductSpace

variable {S : Scene} {C : Frame S} {U V : Set C.M}

variable {F : Fleet} {G I : Type} [Fintype I]

variable {J : Stencil C F G} {L : Desk C I G}

open Virtual Chip Filter Theater Sheet

variable {K P α : Type} [Field K] [NormedField P] [Finite α] [Nonempty α] {v : K →+* P}
variable {W : World S v α} {T : Theater S v α}

variable {N : Lens J}

namespace Reel
variable (D : Reel T N L)

/-- Budget statements and control dials needed for midpoint mixing. -/
structure Rig (b : Log S P α) (q p : ℝ) : Prop where
  finite : ⊥ < T.cost b.1
  sound (u) : b ≤ u → D.Sound u
  diff (i) : T.Dial b (L.U i) (D.diff i)
  tone (s) : T.Dial b (N.span s) (D.tone s)
  note (e z) : T.Dial b (N.pan z) (D.note e z)
  ask : T.Reach b q (T.Passes (Ask J L D.f))
  full : T.Reach b p (T.Passes (Full L D.f))
  finish (g : J.Good) {d : ℝ} (hd : 1 ≤ d) {k : F.I → ℝ} (hn : ∀ i, 0 ≤ k i)
    {x} (win : T.Reach b x
      (fun u => T.Passes (Full L D.f) u ∧ T.Shines D.w d k u)) :
    p + ((∑ s, d*C.mass (J.D s)) + F.payoff J.R J.q k) ≤ x

variable {R : T.Rehearsal}

lemma play_old
    (word : R.J.word = readout D.f) (center : R.J.center = 0)
    (i) : R.Plays (D.old i) := by
  refine Rehearsal.play_word _ (fun t => ?_)
  have h := t.held
  rw [word,Word.all_map,center,readout_all _ _ (by intro _ _ _; rfl)] at h
  exact h i

abbrev base (R : T.Rehearsal) (B : Block R.J) : Log S P α := ⟨_,B.physical⟩

/-- Equip the midpoint argument with its semantic budgets and dials.
Get a suitable common starting tape from eventuality in the `stage` filter. -/
lemma exist_rig (e : Hydro T.E)
    {ts} (g : Valid T.c ts) (finite : ⊥ < T.cost 0)
    {f : I → α → P} (held : ∀ i, T.c.Holds (S.core 0) (f i))
    (unit : ∀ i k, ‖f i k‖ ≤ 1)
    (q p : ℝ) (eq : T.endpoint ts (Ask J L f) = q) (ep : T.endpoint ts (Full L f) = p)
    (r : N.Route L) :
    ∃ (D : Reel T N L), ∃ b, D.Rig b q p := by
  obtain ⟨c⟩ := Cage.nonempty J.slot
  obtain ⟨R,w,word,center,le,amp⟩ := lift e g finite c (readout f)
    ((readout_all _ _ (by intro _ _ _; rfl)).mpr held)
  let D : Reel T N L := ⟨r,f,w⟩
  have sw (s) : R.Plays (T.sw D.w s) := Rehearsal.play_sw le s
  have tone (s) : R.Plays (D.tone s) := (sw _).cut (N.win s).cell
  have share (i) : R.Plays (D.share i) := .sum tone _
  have trem (e j) : R.Plays (D.trem e j) :=
    Rehearsal.Plays.sum (f := fun t : N.Fine × N.Fine => D.tone t.1 * D.tone t.2)
      (fun _ => (tone _).mul (tone _)) _
  have a : ∀ᶠ B in R.stage, ∀ i, T.Dial (base R B) (L.U i) (D.diff i) :=
    eventually_all.mpr fun i =>
      (((D.play_old word center i).sub (share i)).dial (L.win i)).mono
        fun _ h => h _ le_rfl
  have s : ∀ᶠ B in R.stage, ∀ i, T.Dial (base R B) (N.span i) (D.tone i) :=
    eventually_all.mpr fun i =>
      ((sw i.1).dial (N.win i)).mono fun _ h => h _ le_rfl
  have n : ∀ᶠ B in R.stage, ∀ e z, T.Dial (base R B) (N.pan z) (D.note e z) :=
    eventually_all.mpr fun e => eventually_all.mpr fun z =>
      ((trem e z.1).dial (N.screen z)).mono fun _ h => h _ le_rfl
  obtain ⟨B,⟨l,h⟩,d,t,v⟩ := (amp.and (a.and (s.and n))).exists
  have valid := full_valid L held g
  refine ⟨D,base R B,h.finite,fun u m => D.sound u (l.trans m) unit,d,t,v,
    h.start (ask_valid J L held g) q eq.le,
    h.start valid p ep.le, ?_⟩
  intro good d hd k hn x win
  have price := h.finish valid _ good.wet good.rate hd hn win
  rw [ep,←EReal.coe_add] at price
  exact EReal.coe_le_coe_iff.mp price

end Reel
end OAI.NumberTheory.EllipticRank.Apex
