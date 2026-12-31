module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Exterior.Board.InsideVoice

/-!
# Arranging the exterior matches

The slow solve for an exterior mean stage will combine
* an exterior-only correction (at the tip), after which a smooth forcing
  remains, assembled with forces sent by interior cells;
* a through-solution (in the pinned case, supplied by the broadcast);
* at the modulation step, an amplified column.

Here we define the parts (`Prelude`, `Motet`, `Handbill`, …),
state requirements on the slow solvers, and show this arrangement gives
all mean solves needed for the matching protocol. In particular we check
that we can meet the low-order estimates — for which we need a slimmer
budget on some terms even than the subpower budget used throughout — and
bookkeep the shift payment (pinned). Putting this together with wave
stages and initialization, this yields full engine runs in the exterior.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Exterior.Board

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Filter Topology Ultra
open scoped ContDiff
open scoped FastInstances FastInstances.Normed

open GlobalK Next Engine EAlg Ray WJ
open scoped Matrix Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix
set_option genInjectivity false
set_option genSizeOf false

variable {θ : Turf} {B : Board θ} {o : Organ θ} {φ : Scalar} {m : Mode} {β : Budget}

lemma hum_physical {g : MeanFn} {x : Sp} (hx : B.BareAt x)
    (hg : Reduced.Good (B.key.base x)) : B.hum g x = B.key.L g x := by
  have h : Sample.dactual B.τ.scene B.key.base g x = 0 := hx.denv ..
  rw [hum, dRess, h, Key.L, Key.lc, Reduced.lin_resid (z := B.key.state x) hg]
  rfl

section
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

lemma twin_bounded {U : Set X} {f : Hy (X → Y)} :
    Twin (.unit U) β 1 f ↔ BoundedOn β U f := by
  constructor
  · intro h
    refine ⟨tests_unit.mp h.hi, h.lo.mono fun k x hx =>
      k.cd ⟨id,x,1⟩ ⟨x,hx,rfl⟩, h.lo.mono fun k j => ?_⟩
    obtain ⟨C,hc⟩ := tests_std_iff.mp k j
    exact ⟨C * |(1:ℝ)|, fun x hx => (hc ⟨id,x,1⟩ ⟨x,hx,rfl⟩).2⟩
  · intro h
    refine ⟨tests_unit.mpr h.jet, ?_⟩
    filter_upwards [h.smooth,h.bounded] with _ hs hb
    rw [tests_std_iff]
    intro j
    obtain ⟨C,hc⟩ := hb j
    refine ⟨C,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨contDiffAt_infty.mp (hs x hx) j,(hc x hx).trans (by simp)⟩

end

/-- Slow solution through the whole zone. No size requirement on
the drive here. -/
structure Motet (B : Board θ) (o : Organ θ) (m : Mode) (β : Budget)
    (w : Hy (Duo (Vox θ))) (s : Hy (Duo (Slow θ))) (F : Hy (Duo TenField)) : Prop where
  backing : B.Backing o m β w s
  speaks : Ev (∀ i, ∀ x ∈ B.D, ContDiffAt ℝ ∞ (w i).1 x)
  through (j i) : Twin (.unit (B.fleet.diamond j (15 * B.fleet.L))) β 1 (w i).1
  sings : Ev (∀ i, Set.EqOn (B.hum (w i).1) (F i) B.D)

variable {w : Hy (Duo (Vox θ))} {s : Hy (Duo (Slow θ))}
namespace Motet
open scoped Ultra.Grow
variable {F : Hy (Duo TenField)}

lemma mono (h : B.Motet o m β w s F) {γ} (hb : β ≤ γ) :
    B.Motet o m γ w s F :=
  ⟨h.backing.mono hb, h.speaks, fun j i => (h.through j i).mono_budget hb, h.sings⟩

variable [Sample.API]

lemma layer (h : B.Motet o m β w s F) {v : Hy (Duo (Vox θ))} {r : Hy (Duo (Slow θ))}
    (k : B.Motet o m β v r 0) (a : B.Theatre) :
    B.Motet o m β (w+v) (s+r) F where
  backing := h.backing.add k.backing
  speaks := by
    filter_upwards [h.speaks,k.speaks] using fun _ h k i x hx => (h i x hx).add (k i x hx)
  through j i := (h.through j i).add (k.through j i)
  sings := by
    filter_upwards [h.speaks,k.speaks,h.sings,k.sings] with _ h k hs ks i x hx
    exact (a.hum_add (fun _ hx => h i _ hx.1) (fun _ hx => k i _ hx.1)
      (h i x hx) (k i x hx)).trans (by rw [hs i hx,ks i hx]; exact add_zero _)

lemma scale_silent (h : B.Motet o m β w s 0) (a : B.Theatre)
    {c : Hy ℝ} (hc : c ≲[β] 1) :
    B.Motet o m β (c • w) (c • s) 0 where
  backing := h.backing.smul hc
  speaks := h.speaks.mono fun k i x hx => (k i x hx).const_smul (c : ℝ)
  through j i := ((h.through j i).const_smul hc).mono (by ugrow [])
  sings := h.sings.mono fun k i x hx =>
    show B.hum (c • (w i).1) x = 0 by
      rw [a.hum_scale, Pi.smul_apply, k i hx]
      exact smul_zero _

end Motet

def forceOf (F : ChorusForce) : Duo TenField :=
  fun i => (F (probe i)).uncurry

/-- The tip contribution; F left to play on the full chamber. -/
structure Prelude (B : Board θ) (o : Organ θ) (m : Mode) (β : Budget)
    (T : ℝ) (t : Hy Timbre) (F : Hy ChorusForce)
    (w : Hy (Duo (Vox θ))) (s : Hy (Duo (Slow θ))) : Prop where
  backing : B.Backing o m β w s
  quiet : B.Shares T w (fun _ => 0)
  sings : Ev (∀ i, ∀ x ∈ B.E, (t.1 i).1 x + B.hum (w i).1 x + forceOf F i x = 0)

def throughVoice (B : Board θ) (w : Hy (Duo (Vox θ))) : Slot B.key → Hy MeanFn :=
  fun q => (w q.2).1

/-- Through-forcing regularity also at the slimmer budget if called for. -/
structure Libretto (B : Board θ) (β : Budget) (z : Hy ℂ) (F : Hy ChorusForce) : Prop where
  profile : Ev (∀ c, Ha.Profile ⊤ (F c))
  shift : Ev (∀ c t, (F c) (t + B.P) = (F (c * z)) t)
  jets (c : Hy ℂ) (x : Hy Sp) :
    ‖c‖ ≲ 1 → x 0 ≲ 1 → AllJetAt β 1 (F c).uncurry x

structure Couplet (B : Board θ) (m : Mode) (β : Budget) (T : ℝ)
    (t : Hy Timbre) (f : Slot B.key → Hy MeanFn) : Prop where
  reach : B.key.Range T
  ok : (B.softPair m.z (pitch θ m.tangent) B.sector).Ok β 1 t.1
  through (q) : BoundedOn β (B.fleet.diamond q.1 T) (f q)
  matchOn (q) : Ev (Set.EqOn (f q) (-(t.1 q.2).1) (B.key.overlap q.1 T))

def InPrice (B : Board θ) (β : Budget) : Prop :=
  β = B.ω.sub ∨ β = B.ω.slim

/-- Provision. Extend the through forcing to a whole smooth through
forcing that will work after a pure correction at the tip. -/
def Writes (B : Board θ) (o : Organ θ) (m : Mode) : Prop :=
  ∀ {β T} {t : Hy Timbre} {f}, B.InPrice β → B.Couplet m β T t f →
    ∃ (F : Hy ChorusForce) (w : Hy (Duo (Vox θ))) (s : Hy (Duo (Slow θ))),
      B.Libretto β m.z F ∧ B.ExtendsF T f F ∧ B.Prelude o m β T t F w s

open Port Port.Control

def forSong (song : Cx (Song θ)) : Duo TenField :=
  fun i => (song (probe i)).force.uncurry

/-- Solve with control in free case; read broadcast in pinned. -/
structure Mass [Tracks] (B : Board θ) (o : Organ θ) (m : Mode) (v : Show θ) : Prop where
  control : m.pin = false → ∀ {β} {F : Hy ChorusForce},
    B.InPrice β → B.Libretto β m.z F →
    ∃ (w : Hy (Duo (Vox θ))) (s : Hy (Duo (Slow θ))), B.Motet o m β w s (forceOf F)
  pinned : m.pin = true →
    ∀ {δ r : Hy ℝ} {dev} {h : Hy ℝ} {F : Hy ChorusForce}
      {y} {song : Hy (Cx (Song θ))} {p Z},
      B.key.Broadcast v δ r dev m.z h F y song p Z →
        ∃ s : Hy (Duo (Slow θ)), B.Motet o m B.ω.sub (duet song) s (forSong song)

/-- Amplifiable slow column. -/
structure Soloist (B : Board θ) (o : Organ θ) (m : Mode)
    (C : Cast) (J : Badge B.Ink) (w : Hy (Duo (Vox θ))) (s : Hy (Duo (Slow θ))) :
    Prop extends B.Motet o m B.ω.sub w s 0 where
  column : Ev (∀ i, (w i).1 = C.column i)
  low : Ev (J.col = B.alto m s 0)

structure Handbill [Tracks] [Cusp.Engine] (B : Board θ) (o : Organ θ)
    (φ : Scalar) (m : Mode) (L : Rates) (C : Cast) (v : Show θ)
    (Γ : Seed B.key) (a : Hy (AmpRaw B.count)) (J : Badge B.Ink) :
    Prop extends B.Soundtrack o φ m L C where
  cost : L.cost ≲[B.ω.sub] 1
  pin : m.pin = true ↔ C.kind = .pin
  beams : B.Beams v φ Γ a
  writes : B.Writes o m
  mass : B.Mass o m v
  straight : B.ModeReady .straight
  gain : C.gain ≲[B.ω.slim] 1
  kick : C.kind = .nonlinear → ∀ [UIdx], J.kick = C.gain • B.strike a
  quiet : C.kind ≠ .nonlinear → Ev (J.kick = 0)
  bed : Ev (J.bgKick = C.gain • B.strike a)
  low : C.kind.start ≤ 2 → ∃ (w : Hy (Duo (Vox θ))) (s : Hy (Duo (Slow θ))),
    B.Soloist o m C J w s
  rest : C.kind = .control ∨ C.kind = .pin → Ev (J.col = 0)

variable {F : Hy ChorusForce} {T : ℝ} {t : Hy Timbre} {f : Slot B.key → Hy MeanFn}
variable {C : Cast} {L : Rates} {n : ℕ} {J : Badge B.Ink}

lemma Libretto.twined (k : B.Libretto B.ω.sub m.z F) (b : B.Basic) :
    B.key.Twined m.z F where
  profile := k.profile
  shift := by rw [show B.key.fleet.P = B.P from b.period]; exact k.shift
  jets := k.jets

def bill (B : Board θ) (n : ℕ) := if n = 2 then B.ω.slim else B.ω.sub

lemma price_bill : B.InPrice (B.bill n) := by
  by_cases h : n = 2 <;> simp [bill,h,InPrice]

lemma InPrice.sub (h : B.InPrice β) : β ≤ B.ω.sub := by
  rcases h with rfl|rfl
  · exact le_rfl
  · exact B.ω.slim_le

variable {u : B.Screens} {S : Hy Output}

lemma Revue.couplet [Tracks] [Cusp.Engine] (k : B.Revue o φ m L C n .a T S u t)
    (h : B.Begins T n u f) :
    B.Couplet m (B.bill n) T t f where
  reach := k.range
  ok := by
    unfold bill
    split
    · exact k.sheet.low ‹_›
    · exact k.sheet.mean
  through q := by
    unfold bill
    split
    · exact (h q).slim ‹_›
    · exact (h q).regular
  matchOn q := by
    filter_upwards [(h q).edge,k.face_t q] with _ he hf x hx
    exact (he x hx).trans (congrArg Neg.neg (hf.mean hx).symm)

/-- Premium estimates after including any required column corrections. -/
def Premium (B : Board θ) (m : Mode) (n : ℕ) (C : Cast) (J : Badge B.Ink)
    (w : Hy (Duo (Vox θ))) (s : Hy (Duo (Slow θ))) : Prop :=
  n = 2 →
    (∀ j i, Twin (.unit (B.fleet.diamond j (15 * B.fleet.L))) B.ω.slim 1
      ((w i).1 - B.ω.L • C.column i)) ∧
    ∃ c : Hy (Duo (Slow θ)), Ev (J.col = B.alto m c 0) ∧
      (B.slowSource m).Ok B.ω.slim 1 (s - B.ω.L • c)

lemma Motet.returns
    (h : B.Motet o m B.ω.sub w s (forceOf F)) (pr : B.Premium m n C J w s)
    (a : B.Seating φ) (ht : B.key.Range T) (hx : B.ExtendsF T f F) :
    B.Returns T n C f (B.throughVoice w) := by
  intro q
  refine ⟨twin_bounded.mp (h.through q.1 q.2),
    fun hn => twin_bounded.mp ((pr hn).1 q.1 q.2), ?_⟩
  filter_upwards [hx q, h.sings] with _ hf hs x hx
  have hm := B.key.fleet.diamond_mono _ ht.to_max hx
  have hd := a.core.geometry.diamond _ hm
  rw [←hum_physical (a.bare hm) (a.core.base_good hd)]
  exact (hs q.2 hd).trans (hf hx)

lemma Soloist.layers {v : Hy (Duo (Vox θ))} {r : Hy (Duo (Slow θ))} (col : B.Soloist o m C J v r)
    (h : B.Motet o m B.ω.slim w s (forceOf F)) :
    B.Premium m n C J (w + B.ω.L • v) (s + B.ω.L • r) := by
  intro _
  refine ⟨fun j i => ?_,r,col.low,?_⟩
  · refine (h.through j i).congr ?_
    filter_upwards [col.column] with _ hc
    change (w i).1 + _ - _ = _
    rw [← hc i]
    exact add_sub_cancel_right ..
  · simpa only [add_sub_cancel_right] using h.backing.ok

lemma Premium.registers {r : Hy (Duo (Slow θ))}
    (pr : B.Premium m n C J w s)
    (h : (B.slowSource m).Ok (B.bill n) 1 r)
    (k : B.ModeReady m) :
    B.Registers m n J (r + s) := by
  refine Registers.by_alto k fun hn => ?_
  obtain ⟨c,hc,hl⟩ := (pr hn).2
  simp only [bill, hn, ↓reduceIte] at h
  exact ⟨c,hc,by simpa only [add_sub_assoc] using (B.slow_valid m).add h hl⟩

namespace Prelude

variable (p : B.Prelude o m β T t F w s)
include p

lemma mono {γ} (hb : β ≤ γ) : B.Prelude o m γ T t F w s :=
  ⟨p.backing.mono hb, p.quiet, p.sings⟩

lemma shares {v : Hy (Duo (Vox θ))} :
    B.Shares T (w + v) (B.throughVoice v) := by
  intro q
  filter_upwards [p.quiet q] with _ he x hx
  exact (congrArg (· + _) (he hx)).trans (zero_add _)

lemma fill [Tracks] [Cusp.Engine] [Sample.API]
    {Y G : Hy (Duo TenField)} {v : Hy (Duo (Vox θ))} {r : Hy (Duo (Slow θ))}
    (hb : β ≤ B.ω.sub)
    (a : B.Amplifier o φ m L)
    (h : B.Motet o m B.ω.sub v r G)
    (he : Ev (G + Y = forceOf F)) (reg : B.Registers m n J (s+r)) :
    B.Cantabile o m n t J Y (w + v) := by
  have hp := p.backing.mono hb
  refine ⟨⟨_,hp.add h.backing,reg⟩,?_⟩

  filter_upwards [p.sings,h.sings,a.backing_range hp,a.backing_range h.backing,he]
    with _ hp hs vp vs eq i x hx
  have add := a.theatre.hum_add (vp i).speaks (vs i).speaks ((vp i).speaks x hx)
    ((vs i).speaks x hx)
  rw [← eq] at hp
  change _ + B.hum ((w i).1 + (v i).1) x + _ = _
  rw [add, hs i hx.1, ← add_assoc ((t.1 i).1 x), add_assoc (_ + _)]
  exact hp i x hx

end Prelude

variable [Tracks] [Cusp.Engine]
variable {v : Show θ} {Γ : Seed B.key} {a : Hy (AmpRaw B.count)}

namespace Handbill

variable (k : B.Handbill o φ m L C v Γ a J)
include k
variable [Sample.API]

lemma soloists {n : ℕ} (hst : C.kind.start ≤ n)
    (g : B.Motet o m (B.bill n) w s (forceOf F)) :
    ∃ (x : Hy (Duo (Vox θ))) (r : Hy (Duo (Slow θ))),
      B.Motet o m B.ω.sub x r (forceOf F) ∧ B.Premium m n C J x r := by
  by_cases hn : n = 2
  · subst n
    obtain ⟨_,_,c⟩ := k.low hst
    simp only [bill, ↓reduceIte] at g
    exact ⟨_,_,(g.mono B.ω.slim_le).layer
      (c.toMotet.scale_silent k.amp.theatre B.ω.L_sub.1) k.amp.theatre,c.layers g⟩
  · exact ⟨_,_,g.mono price_bill.sub,fun e => (hn e).elim⟩

variable [Reduced.ReducedAPI] [Wedge.Capsule.ForwardAPI]

lemma free (hn : C.kind ≠ .pin) (rev : B.Revue o φ m L C n .a T S u t) :
    B.key.EFree T n C u ((B.rig o φ m L).Won B.port C J n .a S T) := by
  have hnp : m.pin = false := by simpa using k.pin.not.mpr hn
  refine rev.free k.beams.phase hnp hn fun f hf => ?_
  obtain ⟨_,_,_,hl,hx,p⟩ := k.writes price_bill (rev.couplet hf)
  obtain ⟨_,_,h⟩ := k.mass.control hnp price_bill hl
  obtain ⟨_,_,g,pr⟩ := k.soloists rev.start h
  exact ⟨_,_,p.fill price_bill.sub k.amp g (.of_forall (add_zero _))
    (pr.registers p.backing.ok k.amp.admits), p.shares, g.returns pr k.seats rev.range hx⟩

variable {δ r : Hy ℝ} {dev : Fin B.key.count → Hy Device}

lemma pinned (hp : C.kind = .pin) (hd : δ ≺ 1) (hr : r ≺ 1)
    (rev : B.Revue o φ m L C n .a T S u t) :
    B.key.EPin T n (fun i => C.gain • Γ i) (B.key.exchange v δ r dev m.z C.gain)
      u ((B.rig o φ m L).Won B.port C J n .a S T) := by
  have hmp := k.pin.mpr hp
  have hn : n ≠ 2 := by
    rintro rfl
    have h := rev.start
    rw [hp] at h
    exact (by decide : ¬ Kind.pin.start ≤ 2) h
  refine rev.pin k.beams ⟨k.beams.burst,k.straight,k.gain,k.bed⟩ hmp hp hd hr
    (fun f hf => ?_)
  have cp := rev.couplet hf
  rw [bill, ite_eq_right hn] at cp
  obtain ⟨F,_,_,hl,hx,p⟩ := k.writes (.inl rfl) cp
  refine ⟨_,F,⟨_,p.backing⟩, hl.twined k.seats.toBasic,hx, ?_⟩
  intro y song _ _ hb
  obtain ⟨_,g⟩ := k.mass.pinned hmp hb
  refine ⟨⟨_,g.backing⟩, p.fill le_rfl k.amp g ?_ (fun he => (hn he).elim), p.shares⟩
  apply Ev.of_forall
  intro _
  funext i
  exact add_sub_cancel ..

theorem slices {χ : Exchange B.key} (ok : C.kind = .pin →
    ∃ (δ r : Hy ℝ), ∃ dev,
      δ ≺ 1 ∧ r ≺ 1 ∧ χ = B.key.exchange v δ r dev m.z C.gain) :
    (B.rig o φ m L).Slices B.port Γ C J χ := by
  intro n j T hn hst hj ht S he u hu
  obtain ⟨t,hs⟩ := k.amp.sheet_music he
  have rev : B.Revue o φ m L C n j T S u t :=
    ⟨k.toSoundtrack,hn,hst,hj,ht,he,hu,hs⟩
  by_cases hj' : j = .a
  · subst j
    rw [Key.EGame,ite_eq_left (show Even n from hj)]
    split
    next hp =>
      obtain ⟨_,_,_,hd,hr,rfl⟩ := ok hp
      exact k.pinned hp hd hr rev
    next hp => exact k.free hp rev
  exact rev.wave_game hj' k.beams.wave Γ χ

theorem runs {χ : Exchange B.key} (ok : C.kind = .pin →
    ∃ (δ r : Hy ℝ), ∃ dev,
      δ ≺ 1 ∧ r ≺ 1 ∧ χ = B.key.exchange v δ r dev m.z C.gain) :
    (B.rig o φ m L).Runs B.port Γ C J χ where
  bg := B.space_ok _
  act := B.space_ok _
  cost := k.cost
  diag hn := rig_diag _ _ (k.credits.tangent.mpr hn)
  smooth := k.amp.smooth k.seats k.credits
  badged hn := by
    have hm := k.amp.admits.straight (k.credits.tangent.mpr hn)
    subst m
    exact k.amp.strike_badged k.seats k.beams.burst k.gain (k.kick hn)
  no_kick := k.quiet
  no_col := k.rest
  slices := k.slices ok

end Handbill

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Exterior.Board
