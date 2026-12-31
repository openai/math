module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.InsideCantabile
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board

/-!
# Arranging the exterior matches

The slow solve for an exterior mean stage will combine
* in general, an exterior-only correction (at the tip), after which a smooth forcing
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

Pinned: now the remaining forcing can be amended by credits *in the
through-solve*. It is essential that credit columns vanish on interior
diamonds. And in the special leading step (`Exhibit`), the tip
correction can be skipped: after the first-stage clearance rule, we
can use the desired *exact* broadcast. See `Handbill.opening`.

-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter Topology SmoothBranching.Ultra
open scoped ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

open Branching.Stab.Laser.GlobalK SmoothBranching.Stab.Laser.GlobalK Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next Engine Branching.EAlg SmoothBranching.EAlg Branching.Stab.Laser.Ray SmoothBranching.Stab.Laser.Ray Branching.WJ SmoothBranching.WJ
open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise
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
open scoped SmoothBranching.Ultra.Grow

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

open Branching.Stab.Port SmoothBranching.Stab.Port Branching.Stab.Port.Control SmoothBranching.Stab.Port.Control

def forSong (song : Cx (Song θ)) : Duo TenField :=
  fun i => (song (probe i)).force.uncurry

/-- Solve with control in free case; read broadcast in pinned. -/
structure Mass [Tracks] (B : Board θ) (o : Organ θ) (m : Mode) (v : Show θ) : Prop where
  control : m.pin = false → ∀ {β} {F : Hy ChorusForce},
    B.InPrice β → B.Libretto β m.z F →
    ∃ (w : Hy (Duo (Vox θ))) (s : Hy (Duo (Slow θ))), B.Motet o m β w s (forceOf F)
  pinned : m.pin = true →
    ∀ {δ r : Hy ℝ} {dev} {h : Fin B.count → Hy ℝ} {F : Hy ChorusForce}
      {y} {song : Hy (Cx (Song θ))} {p Z},
      B.key.Broadcast v δ r dev m.z h F y song p Z →
        ∃ s : Hy (Duo (Slow θ)), B.Motet o m B.ω.sub (duet song) s (forSong song)

/-- Amplifiable slow column. -/
structure Soloist (B : Board θ) (o : Organ θ) (m : Mode)
    (C : Cast B.count) (J : Badge B.Ink) (w : Hy (Duo (Vox θ))) (s : Hy (Duo (Slow θ))) :
    Prop extends B.Motet o m B.ω.sub w s 0 where
  column : Ev (∀ i, (w i).1 = C.column i)
  low : Ev (J.col = B.alto m s 0 0)

structure Handbill [Tracks] [Cusp.Engine] (B : Board θ) (o : Organ θ)
    (φ : Scalar) (m : Mode) (L : Rates B.nCols) (C : Cast B.count) (v : Show θ)
    (Γ : Seed B.key) (a : Hy (AmpRaw B.count)) (J : Badge B.Ink) :
    Prop extends B.Soundtrack o φ m L C where
  cost : L.cost ≲[B.ω.sub] 1
  pin : m.pin = true ↔ C.kind = .pin
  beams : B.Beams v φ (fun i => C.gain i • Γ i) a
  writes : B.Writes o m
  mass : B.Mass o m v
  straight : B.ModeReady .straight
  award : J.award → C.kind = .pin
  kick : C.kind = .nonlinear → ∀ [UIdx], J.kick = B.strike a
  quiet : C.kind ≠ .nonlinear → Ev (J.kick = 0)
  bed : Ev (J.bgKick = B.strike a)
  low : C.kind.start ≤ 2 → ∃ (w : Hy (Duo (Vox θ))) (s : Hy (Duo (Slow θ))),
    B.Soloist o m C J w s
  rest : C.kind = .control ∨ C.kind = .pin → Ev (J.col = 0)

/-- Extra pinned capabilities. The through-force can be amended
by credits to find a broadcast. In a special case, a broadcast has
been selected by the observer and will be read at first order (i.e.
order four). -/
structure Playbook [Tracks] (B : Board θ) (o : Organ θ)
    (m : Mode) (L : Rates B.nCols) (C : Cast B.count) (v : Show θ)
    (δ r : Hy ℝ) (dev : Fin B.count → Hy Device) (J : Badge B.Ink) : Prop where
  narrow : δ ≺ 1
  short : r ≺ 1
  play (F : Hy ChorusForce) (y : Bool → Fin B.count → Hy Density) :
    B.key.Twined m.z F → (∀ i j, Offset B.ω.sub (y i j)) →
      ∃ (c : Hy (Credit B.nCols)) (G : Hy ChorusForce) (s : Hy (Cx (Song θ))), ∃ p Z,
        ‖c‖ ≲[B.ω.sub] 1 ∧ Ev (forceOf G = forceOf F + L.pay c) ∧ B.key.Twined m.z G ∧
        B.key.Broadcast v δ r dev m.z C.gain G y s p Z
  clear : J.award → J.flash → ∀ j i, B.key.Clear j 4 (C.role j i)
  chosen : J.award → J.flash →
    ∃ (F : Hy ChorusForce) (s : Hy (Cx (Song θ))) (d : Hy (Duo (Slow θ))), ∃ p Z,
      B.key.Twined m.z F ∧ B.key.Broadcast v δ r dev m.z C.gain F 0 s p Z ∧
      Ev (L.act = 0 ∧ forceOf F = L.force ∧ J.label = B.alto m d 0 0) ∧
      B.Motet o m B.ω.sub (duet s) d (forSong s)

variable {F : Hy ChorusForce} {T : ℝ} {t : Hy Timbre} {f : Slot B.key → Hy MeanFn}
variable {C : Cast B.count} {L : Rates B.nCols} {n : ℕ} {J : Badge B.Ink}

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
def Premium (B : Board θ) (m : Mode) (n : ℕ) (C : Cast B.count) (J : Badge B.Ink)
    (w : Hy (Duo (Vox θ))) (s : Hy (Duo (Slow θ))) : Prop :=
  n = 2 →
    (∀ j i, Twin (.unit (B.fleet.diamond j (15 * B.fleet.L))) B.ω.slim 1
      ((w i).1 - B.ω.L • C.column i)) ∧
    ∃ c : Hy (Duo (Slow θ)), Ev (J.col = B.alto m c 0 0) ∧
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

lemma zero_credit : ‖(0 : Credit B.nCols)‖ ≲[B.ω.sub] 1 := by
  simp only [norm_zero]; exact .zero

lemma Backing.zero : B.Backing o m β 0 0 where
  ok := (B.slow_valid m).zero
  voiced := .of_forall (fun i => by rw [map_zero]; exact ⟨fun _ _ => rfl, rfl⟩)

lemma Premium.registers {r : Hy (Duo (Slow θ))}
    (pr : B.Premium m n C J w s)
    (h : (B.slowSource m).Ok (B.bill n) 1 r)
    (ha : ¬ J.award) :
    B.Registers m L n J (r + s) 0 := by
  refine ⟨zero_credit, fun _ => .of_forall (map_zero _), fun hn => ?_, fun hx => (ha hx.1).elim⟩
  obtain ⟨c,hc,hl⟩ := (pr hn).2
  simp only [bill, hn, ↓reduceIte] at h
  exact ⟨c,hc,.of_forall rfl,by simpa only [add_sub_assoc] using (B.slow_valid m).add h hl⟩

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
    {c : Hy (Credit B.nCols)}
    (he : Ev (G + Y - L.pay c = forceOf F)) (reg : B.Registers m L n J (s+r) c) :
    B.Cantabile o m L n t J Y (w + v) := by
  have hp := p.backing.mono hb
  refine ⟨_,_,hp.add h.backing,reg,?_⟩

  filter_upwards [p.sings,h.sings,a.backing_range hp,a.backing_range h.backing,he]
    with _ hp hs vp vs eq i x hx
  have add := a.theatre.hum_add (vp i).speaks (vs i).speaks ((vp i).speaks x hx)
    ((vs i).speaks x hx)
  rw [← eq] at hp
  change _ + (B.hum ((w i).1 + (v i).1) x - _) + _ = _
  rw [add, hs i hx.1, add_assoc, sub_add_eq_add_sub, add_assoc, add_sub_assoc, ← add_assoc]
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
  refine ⟨_,_,p.fill price_bill.sub k.amp g ?_
    (pr.registers p.backing.ok (hn ∘ k.award)), p.shares, g.returns pr k.seats rev.range hx⟩
  exact .of_forall (by intro; rw [map_zero, add_zero, sub_zero])

variable {δ r : Hy ℝ} {dev : Fin B.key.count → Hy Device}

omit [Sample.API] [Reduced.ReducedAPI] [Wedge.Capsule.ForwardAPI] in
lemma tangent (hp : C.kind = .pin) : m.tangent = true :=
  Bool.eq_true_of_not_eq_false (by rw [k.credits.tangent, hp]; decide)

omit [Reduced.ReducedAPI] [Wedge.Capsule.ForwardAPI] in
lemma opening (hp : C.kind = .pin)
    (bk : B.Playbook o m L C v δ r dev J)
    (rev : B.Revue o φ m L C 4 .a T S u t)
    (hx : J.Exhibit 4)
    (pure : Ev (S = Rig.diff (fun y => (B.rig o φ m L).F y 0 0)))
    (h : ∀ q, Ev (f q = 0)) :
    B.DuetPlan o m L 4 T t J v δ r dev C.gain f 0 := by
  obtain ⟨F,s,d,p,Z,ht,hb,hf,g⟩ := bk.chosen hx.1 hx.2.1
  have entry : Ev (∀ i, Set.EqOn (t.1 i).1 (-forceOf F i) B.E ∧
      Set.EqOn (t.2.1 i) 0 (B.rays 10)) := by
    filter_upwards [hf, pure, rev.sheet.eq] with _ hf hs he i
    rw [hs, pure_test k.seats k.amp.bedrock (k.tangent hp) hf.1, ← hf.2.1] at he
    constructor
    · intro x hx
      have e := congrArg (fun a : Output => (a i).1 x) he.symm
      simpa only [hears, closeView, Set.indicator_of_mem hx] using e
    · intro x hx
      have e := congrArg (fun a : Output => (a i).2.1 x) he.symm
      simpa only [hears, closeView, Set.indicator_of_mem hx] using e

  refine ⟨⟨_,Backing.zero⟩,fun _ => entry.mono fun e => ⟨rfl,fun i => (e i).2⟩, ?_⟩
  intro y _ hy
  obtain rfl := hy hx
  refine ⟨F,s,p,Z,ht,?_,hb,⟨_,g.backing⟩,?_,?_⟩
  · intro q
    filter_upwards [hf, (bk.clear hx.1 hx.2.1 q.1 q.2).2, h q, k.credits.force q.2]
      with _ hf hc hz hg
    change Set.EqOn (forceOf F q.2) _ _
    rw [hf.2.1, hg, hz]
    exact hc.mono (B.fleet.diamond_mono _ rev.range.2.le)
  · simp only [zero_add]
    refine ⟨d,0,g.backing,⟨zero_credit, fun _ => .of_forall (map_zero _), by simp,
      fun _ => hf.mono fun e => e.2.2⟩, ?_⟩
    filter_upwards [entry,g.sings] with _ he hg i x hx
    rw [(he i).1 hx, hg i hx.1, map_zero]
    change -forceOf F i x + (forSong s i x - 0) + (forceOf F i x - forSong s i x) = 0
    abel
  · simp only [zero_add]
    exact fun _ => .of_forall (fun _ => rfl)

lemma pinned (hp : C.kind = .pin)
    (bk : B.Playbook o m L C v δ r dev J)
    (rev : B.Revue o φ m L C n .a T S u t)
    (pure : J.Exhibit n → Ev (S = Rig.diff (fun y => (B.rig o φ m L).F y 0 0))) :
    B.key.EPin T n C (fun i => C.gain i • Γ i) (B.key.exchange δ r dev C.gain)
      u ((B.rig o φ m L).Won B.port C J n .a S T) := by
  have hmp := k.pin.mpr hp
  refine rev.pin k.beams ⟨k.beams.burst,k.straight,k.bed⟩ hmp hp bk.narrow bk.short ?_ ?_
  · rintro ⟨ha,hf,rfl⟩; exact bk.clear ha hf
  intro f hf hf0
  by_cases hx : J.Exhibit n
  · obtain rfl := hx.2.2
    exact ⟨_, k.opening hp bk rev hx (pure hx) (hf0 hx)⟩
  have hn : n ≠ 2 := by
    rintro rfl
    have h := rev.start
    rw [hp] at h
    exact (by decide : ¬ Kind.pin.start ≤ 2) h
  have cp := rev.couplet hf
  rw [bill, ite_eq_right hn] at cp
  obtain ⟨F,_,_,hl,he,p⟩ := k.writes (.inl rfl) cp
  refine ⟨_, ⟨_,p.backing⟩, fun e => (hx e).elim, ?_⟩
  intro y hy _
  obtain ⟨c,G,song,_,_,hc,eq,ht,hb⟩ := bk.play F y (hl.twined k.seats.toBasic) hy
  obtain ⟨_,g⟩ := k.mass.pinned hmp hb
  refine ⟨G,song,_,_,ht,?_,hb,⟨_,g.backing⟩,
    p.fill le_rfl k.amp g ?_ ⟨hc, by simp [k.tangent hp], fun e => (hn e).elim,
      fun e => (hx e).elim⟩, p.shares⟩
  · intro q
    filter_upwards [he q, eq, k.credits.clear] with _ he heq hc x hx
    change forceOf G q.2 x = _
    rw [heq, Pi.add_apply, Pi.add_apply, hc c q.2 q.1
      (B.fleet.diamond_mono _ rev.range.2.le hx), Pi.zero_apply, add_zero]
    exact he hx
  · filter_upwards [eq] with _ eq
    change forSong song + (forceOf G - forSong song) - _ = _
    rw [add_sub_cancel, eq, add_sub_cancel_right]

theorem slices {χ : Exchange B.key} (ok : C.kind = .pin →
    ∃ (δ r : Hy ℝ), ∃ dev,
      B.Playbook o m L C v δ r dev J ∧ χ = B.key.exchange δ r dev C.gain) :
    (B.rig o φ m L).Slices B.port Γ C J χ := by
  intro n j T hn hst hj ht S he pure u hu
  obtain ⟨t,hs⟩ := k.amp.sheet_music he
  have rev : B.Revue o φ m L C n j T S u t :=
    ⟨k.toSoundtrack,hn,hst,hj,ht,he,hu,hs⟩
  by_cases hj' : j = .a
  · subst j
    simp only [Key.EGame, ite_eq_left (show Even n from hj)]
    split
    next hp =>
      obtain ⟨_,_,_,bk,rfl⟩ := ok hp
      exact k.pinned hp bk rev fun h => pure h.1 h.2.2 rfl
    next hp => exact k.free hp rev
  exact rev.wave_game hj' k.beams.wave Γ χ

theorem runs {χ : Exchange B.key} (ok : C.kind = .pin →
    ∃ (δ r : Hy ℝ), ∃ dev,
      B.Playbook o m L C v δ r dev J ∧ χ = B.key.exchange δ r dev C.gain) :
    (B.rig o φ m L).Runs B.port Γ C J χ where
  bg := B.space_ok _
  act := B.space_ok _
  cost := k.cost
  diag hn := rig_diag _ _ (k.credits.tangent.mpr hn)
  smooth := k.amp.smooth k.seats k.credits
  badged hn := by
    have hm := k.amp.admits.straight (k.credits.tangent.mpr hn)
    subst m
    exact k.amp.strike_badged k.seats k.beams.burst (k.kick hn)
  no_kick := k.quiet
  no_col := k.rest
  slices := k.slices ok
  award := k.award

end Handbill

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board
