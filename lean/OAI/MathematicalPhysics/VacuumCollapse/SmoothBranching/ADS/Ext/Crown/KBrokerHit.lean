module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.KBrokerTrial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkChair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.KPayGesture

/-!
# Hitting a degree

Connect the degree tests on an individual pen's emissions with
replays. We need two tests:

* Structural (`Backed`). Immediate at the seeds, extended to
  solutions by the support theorem.
* Twist (`Strike`). A settlement violation after passing the first
  test affords a variation of the pen testing a nonzero dial rate.
  By replay, there is no output at that degree.

These arguments need freshness of the stamps for the pen in question,
but only through the degree to be tested.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown

set_option autoImplicit false

@[expose] public section
noncomputable section

open Logic Score ZoomCalc Pen Set

variable [Request] [Design] [Forecast] [Press] [Chief] [Zoom]
  {p : Plan} {σ ρ : Type} {a : Agency p σ ℕ ρ} {i : p.Leaf}
  {k : Plays p σ ℕ ρ} {u : User a} {d : MI σ} {b : Cases ℕ ρ}

abbrev Agency.folio (a : Agency p σ ℕ ρ) (i : p.Leaf) (b)
    (z : Clocks p.tune.key × K4) :=
  ((a.snap i b).device (i.key a.m)).page (z.1 i.seat.tile 0) (z.1 i.seat.mask 0) (z.1 i.seat.hard) z.2

namespace User

theorem ink_folio (u : User a) (f) (k : Plays p σ ℕ ρ) (i : p.Leaf) (b d z) :
    (u.ink f k b).seed i.seat.hard d z =
      (a.folio i b z).emit (f b i z.1) (a.rig 0 i).drum (k.pen i b z.1) (a.stamps.pen i) d := by
  rw [Tune.Seat.hard, seed_pen, Rig.seed, Agency.rig_device]
  rfl

/-! ## Structural test -/

theorem onset (h : (u.ink 0 k b).seed i.seat.hard d ≠ 0) :
    ∃ n : Nib (i.staff a.m), n.On (a.stamps.pen i) d := by
  obtain ⟨z,hz⟩ := Function.ne_iff.mp h
  rw [ink_folio] at hz
  exact Page.on_of_emit_ne_zero hz

variable [Finite σ]

theorem Stereo.apart (st : u.Stereo k) (l : k.Loose a b i d)
    (m) (hm : m ≠ i.seat.hard) (e) (he : e ≤ d)
    (h : (u.ink 0 k b).seed m e ≠ 0) : e ∘ a.stamps.pen i = 0 := by
  cases m using p.noteCases with
  | pen j r =>
    by_cases hr : r = 0
    · subst r
      obtain ⟨n, hn⟩ := onset h
      refine funext fun c => hn.off_range ?_
      rintro ⟨y,hy⟩
      cases st.licensed.stamps.sep hy
      exact hm rfl
    · rw [seed_pen, Rig.seed, Device.seed, ite_eq_right hr] at h
      exact (h rfl).elim
  | guest v =>
    rw [seed_guest] at h
    obtain ⟨z,hz⟩ := Function.ne_iff.mp h
    have : ∃ n, MI.basis (a.stamps.guest n) = e := by
      by_contra! hn
      exact hz (congrFun (((u.guest v).single b).emit_of_ne _ hn) (z.1 (p.guestNote v),z.2))
    obtain ⟨n,rfl⟩ := this
    exact funext fun c => MI.basis_ne (st.licensed.stamps.ne i c n)
  | tone v j =>
    rw [seed_tone] at h
    exact l.tone v j he h

variable {s : Set p.tune.Note}

theorem Reveals.unbacked [Finite ρ] [PriceTheory] (hs : u.Reveals s) (st : u.Stereo k)
    (hd : d ∈ a.D) (l : k.Loose a b i d)
    (fail : ¬ Backed (d ∘ a.stamps.pen i)) :
    (u.score b).EmptyAt (u.ink 0 k b) (a.Ω b) s d := by
  obtain ⟨_, _, _, h, _⟩ := hs.install 0 a.allows_zero
  have r : (a.hall.score (u.lines 0) b).Rest (u.ink 0 k b) (a.Ω b) d := by
    refine (h.played st.playsUse).rest hd b (fun e => Backed (e ∘ a.stamps.pen i))
      Backed.zero (fun _ _ _ => Backed.add) ?_ ?_ fail
    · intro e he f
      by_contra hb
      rw [l.bed he hb] at f
      exact f Backed.zero
    · intro e he f m
      by_contra hb
      by_cases hm : m = i.seat.hard
      · subst m
        obtain ⟨_, ho⟩ := onset hb
        exact f (ho.backed (st.licensed.stamps.pen i))
      · rw [st.apart l m hm e he hb] at f
        exact f Backed.zero
  rw [h.score] at r
  exact ⟨r.h hs.cut, r.e hs.cut, r.ham hs.cut⟩

/-! ## Twist test -/

section
omit [Finite σ] [Request] [Design] [Forecast] [Press] [Chief]

private theorem veil {t : Tune} {s : Staff} {r : Rig t σ ℕ ρ s} {pig : Pigment t ℕ ρ}
    {w y : ℝ} {g : Gesture s}
    (h : r.Legible y pig) (pay : pig.Pays s (-w)) (tiny : Price (w+1) g.scale)
    (fog : ∀ b θ, r.veil b θ = g.fog b.1 (pig b θ)) :
    r.Veiled y := by
  have e : r.trial =
      fun b θ l j n z => g.scale b.1 l n * pig b θ l j n z := by
    funext b θ; rw [Rig.trial, fog]; rfl
  refine {
    miss := by intros; rw [fog, fog]; rfl
    ψ := by intros; rw [fog, fog]; rfl
    γ := by intros; rw [fog, fog]; rfl
    trial := ?_
    tiny := ⟨_, zero_lt_one, ?_⟩ }
  · rw [e]
    exact {
      periodic b θ := {
        periodic l j n x z m hm := congrArg (_ * ·)
          ((h.periodic _ _).periodic l j n x z m hm)
        plain l j n z x hx := congrArg (_ * ·) ((h.periodic _ _).plain l j n z x hx) }
      skip b θ i hi z l j n := funext fun x =>
        congrArg (_ * ·) (congrFun (h.skip b θ i hi z l j n) x)
      lifts l j n m := (LiftsOn.const (g.scale m l n)).mul (h.lifts l j n m)
      hol l j n m z x := (Hol.const (g.scale m l n)).mul (h.hol l j n m z x) }
  · rw [e]
    intro b θ l j n z
    exact ((tiny b.1 l n).mul (pay b θ l j n z)).mono (by linarith only)
end

theorem Stereo.folio (st : u.Stereo k) (i) : FlatCase (a.folio i) := by
  intro n m v
  have he : a.snap i (n,v) = a.snap i (m,v) := congrArg
    (fun z => z.snap (i.menu a.m) i.cell) (st.stage i n m v)
  unfold Agency.folio
  rw [he]

theorem Stereo.test [PayTheory] (st : u.Stereo k)
    (ss : ∀ b, Static (i.key a.m) (a.snap i b) ((a.snap i b).device (i.key a.m)))
    (backed : Backed (d ∘ a.stamps.pen i)) (fail : ¬ Settled (d ∘ a.stamps.pen i)) :
    ∃ τ f, u.Test k i d τ f := by
  classical
  obtain ⟨w',pay⟩ := (st.playsUse.pen i).bound
  let w := max ((i.key a.m).w 500000) (-w')
  have hw : 0 ≤ w := ((i.key a.m).pos _).le.trans (le_max_left ..)
  have hp : (k.pen i).Pays (i.staff a.m) (-w) := fun b θ l j n z =>
    (pay b θ l j n z).mono (neg_le.mp (le_max_right ..))
  obtain ⟨g, τ, t⟩ := PayTheory.strike (s := i.staff a.m) (d := d)
    (st.licensed.stamps.pen i) backed fail hw
  let f : a.Drapes := fun b =>
    Function.update 0 i (fun θ => g.fog b.1 (k.pen i b θ))
  have lone (b j) (hj : j ≠ i) : f b j = 0 := Function.update_of_ne hj ..
  have fog (b θ) : f b i θ = g.fog b.1 (k.pen i b θ) := by
    unfold f
    rw [Function.update_self]
  refine ⟨τ, f, {
    hit := t.hit
    fresh := t.fresh
    lone := lone
    allows := ?_
    zero := ?_
    twist := ?_ }⟩
  · intro j
    by_cases hj : j = i
    · subst j
      exact veil (((st.playsUse.pen i).any f).legible) hp t.tiny fog
    · exact .zero (funext fun b => lone b j hj) _
  · intro v
    apply Series.ext
    intro m
    funext z
    rw [ink_folio, ink_folio, fog]
    exact t.zero ..
  · intro v j l
    have r := t.twist (a.folio i (0,v)) (fun z => k.pen i (0,v) z.1) (a.rig 0 i).drum
      (fun z l => hp _ _ l)
      (fun _ _ hx => (ss _).flare hx _ _ _ _)
      (fun _ _ hx => ((ss _).base hx _ _ _ _).mono (neg_le_neg (le_max_left ..)))
      j l
    refine r.congr (MI.down_le d) ?_
    intro n m _ z _
    change _ = (u.ink f k (n,v)).seed i.seat.hard m z j l
    have pe : k.pen i (n,v) = k.pen i (0,v) :=
      congrArg (fun z => z.pen i) (st.plays ..)
    rw [ink_folio, st.folio i n 0 v, fog, pe]

variable [Finite ρ] [ArcTheory] [RawTheory] [Lucid.LucidTheory]
  [Score.Theory] [Logic.Theory] [Avg.PersistTheory] [PriceTheory] [PayTheory]

/-- A cut admitting replays gets the full settlement conclusion. -/
theorem Reveals.settles (hs : u.Reveals s) (st : u.Stereo k)
    (ss : ∀ (i : p.Leaf) b, Static (i.key a.m) (a.snap i b) ((a.snap i b).device (i.key a.m))) :
    u.Settles k s := by
  have e {d i b} (hd : d ∈ a.D) (l : k.Loose a b i d)
      (fail : ¬ Settled (d ∘ a.stamps.pen i)) :
      (u.score b).EmptyAt (u.ink 0 k b) (a.Ω b) s d := by
    by_cases backed : Backed (d ∘ a.stamps.pen i)
    · obtain ⟨_, _, t⟩ := st.test (ss i) backed fail
      exact hs.empty st t hd l (st.apart l)
    · exact hs.unbacked st hd l backed
  exact {
    h hd l hn := of_not_not (fun f => hn (e hd l f).h)
    e hd l hn := of_not_not (fun f => hn (e hd l f).e)
    ham hd l hn := of_not_not (fun f => hn (e hd l f).ham) }

end User

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown
