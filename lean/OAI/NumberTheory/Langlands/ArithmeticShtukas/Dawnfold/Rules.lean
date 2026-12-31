module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold.Rule
public import OAI.NumberTheory.Langlands.LatticeModifications.Packet
import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.Freight
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold.Dusk
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold.Unlash

/-!
# Rule via packet theorem

Goal: SlotRule (Rule), an order-transfer test for the two-port geometry. The
test goes from sightings ("Kept") through the far diary, back to sightings
through the near diary; it is an instance of Diary.Tied.

The pontoon is set up to tie the targets in the two diaries via spec,
making them observations of a *single* lagged family (Pontoon.Raises).
This is what permits interpolation. Here is the blueprint:

* `Fasten`: by averaging ultrafilters we reduce it to success in good epochs.
  On each of these we can read both diaries through some common route.
  Transfer there is far Kept → far Packed → near PackedLong → near Kept.
  Use PacketTheorem for first and last arrows. It is vital that the inputs
  called for on the far side can all be determined *before* knowing the
  epoch — including the finite grid of fares.
* `Fair`: the remaining step, Hoists (Packed → PackedLong) at one epoch.
  Packed means success of a panel-array containment test (Covers).
  We put that in slot language: each leg a single Slot.Lot. This uses
  Festival+Carousel to rewrite Covers on homogeneous terrains in terms
  of Canopy.Here. Now the step is precisely the year-transfer lemma (Dusk),
  since the target really is an array of lagged observations.
* `Dusk`: core year transfer, via the canopy relay (Canopy); in turn
  via LaunchPass. This is where synchronized interpolation is used to
  pull back the containment test. Requiring the input success uniform in
  duration but allowing the output success just eventually in duration
  (PackedLong) is useful in this pullback.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold

open LatticeModifications Slot Filter FieldSetup Scope.Quake MGL
open scoped Ac
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}

/-! ### Festival: Plot test at one venue -/

section
open Anchor
variable {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}
local notation "Ven" => Venue l (fun _ => a)

lemma pair_lift (ord : a.Ordinary) {t} (y : (a.play l t).String false) :
    ∃ B : (a.play l t).Pair, y = B.string false := by
  rcases a with ⟨w,step,rank,nd,mem⟩
  obtain ⟨w₀,rfl⟩ : ∃ w₀, w = fun _ => w₀ :=
    ⟨w false,funext (Bool.rec rfl (Eq.symm ord))⟩
  refine ⟨⟨fun _ => y,Classical.ofNonempty,fun _ => rfl,?_⟩,rfl⟩
  intro i j h
  let a : S.QuakeShape := ⟨_,step,rank,nd,mem⟩
  have bound (k : (a.profile false).Vertex) : k.val ≤ w₀.length :=
    (Nat.le_of_lt_succ k.isLt).trans_eq (a.arr false).length_profile
  have : i = j := Fin.ext (by
    have e : min i.val w₀.length = min j.val w₀.length := by
      simpa only [List.length_take] using h.length_eq
    rwa [min_eq_left (bound _),min_eq_left (bound _)] at e)
  subst j
  exact rfl

variable (b : Banner l a)

namespace Canopy

open CategoryTheory.Langlands

def silk (f : Portico S) (j δ : ℝ) : Canopy l a where
  allows _ B := Tags.String.Synch δ b.root (B.string false)
  left := (f.left b.w).trace
  right := (f.right b.w).trace
  f i := (a.arr false).boxSpeed p b.w i * j⁻¹

lemma relays_silk (hw : b.Native) (f : Portico S) {j j' : ℝ} (hj : 0 < j) (lt : j < j')
    (δ dc : ℝ) :
    (silk b f j δ).Relays (silk b f j' (min δ dc)) dc := by
  have fast := (a.arr false).boxSpeed_fast p.2.pos hw
  refine ⟨?_, le_rfl, le_rfl, (fast.scale (inv_pos.mpr hj)).toNative,
    (fast.scale (inv_pos.mpr (hj.trans lt))).toNative,
    fun i => mul_lt_mul_of_pos_left ((inv_lt_inv₀ (hj.trans lt) hj).mpr lt) (fast.pos _)⟩
  intro t B t' B' h grip
  have s : Tags.String.Synch dc (B.string false) (B'.string false) :=
    ⟨grip.lat false,grip.aux false⟩
  exact (Tags.String.Synch.mono h (min_le_left ..)).trans (s.mono (min_le_right ..))

variable {b}

-- Spill packages the spot condition. Rest gives a uniform tier bound within spots,
-- allowing us to work with staged panels even though Covers doesn't request a tier.
abbrev Spill (g : Blot S) {v : Ven} {s} (c : Option ((v.quake s).String false))
    (L : Lot S) (t : ℝ) (P : v.Pose L.A.slots) :=
  (∃ h, ∃ y ∈ c, P.pair ⟨s,h⟩ ∈ g.spot y t) ∧ P.Inside L.x L.lens.micro L.A

def Rest (b : Banner l a) (g : Blot S) (n : ℕ) :=
  ∀ tag {δ t}, 0 < δ → 0 < t →
    ∀ z : (a.play l tag).String false, Tags.String.Synch δ b.root z →
      ∀ y ∈ g.spot z t, y.Tier n

lemma rests (hw : b.Native) (f : Portico S) :
    ∃ n, Rest b (f.left b.w) n ∧ Rest b (f.right b.w) n := by
  obtain ⟨n,hn⟩ := (f.left b.w).spot_tier b.root hw
  obtain ⟨m,hm⟩ := (f.right b.w).spot_tier b.root hw
  exact ⟨max n m,
    fun t _ _ hd ht z s y h => (hn t hd ht z s y h).mono (le_max_left ..),
    fun t _ _ hd ht z s y h => (hm t hd ht z s y h).mono (le_max_right ..)⟩

abbrev allDay (t : Paint S p) : Ven := ⟨fun _ => t⟩
local notation "flat" => allDay (a := a) (l := l)

lemma row_iff
    {f : Portico S} {j δ H : ℝ} (hj : 0 < j) (hd : 0 < δ) (hp : 0 < H)
    {t : Paint S p} {B : (a.play l t).Pair} (syn : (silk b f j δ).allows t B)
    {n} {g : Blot S} (w : g.w = b.w) (rest : Rest b g n)
    {L : Lot S} {s} (hs : s ∈ L.A.slots) {N}
    (P : Fin N → (flat t).Pose L.A.slots) :
    (∀ i, Spill (v := flat t) (s := s) g (some (B.string false)) L (H/j) (P i)) ↔
      L.Staged n H (silk b f j δ).f B (fun i => Pose.pick (P i) s hs) ∧
      (∀ i, (Pose.pick (P i) s hs).pair.label ∈ g.trace) := by
  let q := a.play l t
  have contact (x : q.Pair) :
      q.Contact g.w (H/j) (B.string false) (x.string false) ↔
      Box (fun k => H*(silk b f j δ).f k) B x := by
    have e : (fun k => H*(silk b f j δ).f k) =
        fun k => (a.arr false).boxSpeed p b.w k * (H/j) := by
      funext k; dsimp [silk]; ring
    rw [w,e]
    exact Iff.rfl
  constructor
  · intro h
    have spot (i) : (Pose.pick (P i) s hs).pair ∈ g.spot (B.string false) (H/j) := by
      obtain ⟨_,y,e,z⟩ := (h i).1
      cases e
      exact z
    exact ⟨fun i => ⟨⟨rest t hd (div_pos hp hj) _ syn _ (spot i),(h i).2⟩,
      (contact _).mp (spot i).1⟩,fun i => (spot i).2⟩
  · rintro ⟨st,tr⟩ i
    exact ⟨⟨hs,_,rfl,(contact _).mpr (st i).2,tr i⟩,(st i).1.inside⟩

def allAt {t : Paint S p} {Z} (P : Pose (a.play l t)) : (flat t).Pose Z :=
  ⟨fun _ => P.pair,P.offset⟩

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    {D : Vox R p C} {q : Gears}

def tub (D : Vox R p C) (L : Lot S) {v : Ven} {N} (H : ℝ) (P : Fin N → v.Pose L.A.slots) :
    Sb (win H (L.wire D)) :=
  Finset.univ.sup fun i => genRed H (D.panelCut L.x L.lens.layer L.P L.s (P i) L.word)

lemma tub_eq (D : Vox R p C) (L : Lot S) {v : Ven} {N} (H : ℝ)
    (P : Fin N → v.Pose L.A.slots) (s) (single : L.A.slots = {s}) (hs) :
    tub D L H P = L.sum D H (fun i => Pose.pick (P i) s hs) := by
  have key (z) (hz : z ∈ L.A) : z.slot = s := by
    have : z.slot ∈ L.A.slots := Finset.mem_image_of_mem _ hz
    simpa [single] using this
  simp only [tub,Lot.sum,Lot.cut_pick _ _ _ _ _ key]

variable [LocalCore C] [SemTensor C] [TailTensor C]

-- The Covers test stripped of year sequences.
def Square (b : Banner l a) (f : Portico S) (D : Vox R p C) (q : Gears) (L M : Lot S)
    (v : Ven) (x : Sb (gen C (L.wire D ⊗ₒ M.wire D))) (j δ α ε H : ℝ) :=
  ∀ c, b.Near v δ c → ∀ N N', Pays q L α N → Pays q M α N' →
  ∀ (P : Fin N → v.Pose L.A.slots) (Q : Fin N' → v.Pose M.A.slots),
    (∀ i, Spill (v := v) (s := b.x) (f.left b.w) c L (H/j) (P i)) →
    (∀ i, Spill (v := v) (s := b.z) (f.right b.w) (b.centerZ v c) M (H/j) (Q i)) →
    gap ((tub D L H P).tensor (tub D M H Q)) (genRed H x) / H ≤ ε * (wage q L * wage q M)

-- Equivalence on homogeneous venues because every near string has a pair (ord),
-- and each lot has just one slot — so a single pose suffices.
lemma silk_iff {v : Ven} {L M : Lot S}
    (ord : a.Ordinary) (h : ∀ s, v.tag s = v.tag 0)
    {f j δ H α ε x} {n}
    (rest : Rest b (f.left b.w) n ∧ Rest b (f.right b.w) n)
    (hj : 0 < j) (hd : 0 < δ) (hp : 0 < H)
    (sx : L.A.slots = {b.x}) (sz : M.A.slots = {b.z}) :
    (silk b f j δ).Test D q n L M (v.tag 0) x α ε H ↔
      Square b f D q L M v x j δ α ε H := by
  obtain ⟨t,rfl⟩ : ∃ t, v = flat t := ⟨_,Venue.ext (funext h)⟩
  have hx : b.x ∈ L.A.slots := by simp [sx]
  have hz : b.z ∈ M.A.slots := by simp [sz]
  have idZ (c) : b.centerZ (flat t) c = c := by
    exact b.centerZ_eq _ rfl _
  constructor
  · rintro test c ⟨y,e,syn⟩ N N' u u' P Q left right
    obtain ⟨B,rfl⟩ := pair_lift ord y
    cases e
    have hB : (silk b f j δ).allows t B := syn
    rw [idZ] at right
    obtain ⟨sP,tP⟩ := (row_iff hj hd hp hB rfl rest.1 hx P).mp left
    obtain ⟨sQ,tQ⟩ := (row_iff hj hd hp hB rfl rest.2 hz Q).mp right
    rw [tub_eq _ _ _ P _ sx hx,tub_eq _ _ _ Q _ sz hz]
    exact test B hB N N' u u' _ _ sP sQ tP tQ
  · intro sell B hB N N' u u' P Q sP sQ tP tQ
    let c := some (B.string false)
    have deal := sell c ⟨_,rfl,hB⟩ N N' u u' (fun i => allAt (P i)) (fun i => allAt (Q i))
    rw [idZ,tub_eq _ _ _ _ _ sx hx,tub_eq _ _ _ _ _ sz hz] at deal
    exact deal ((row_iff hj hd hp hB rfl rest.1 hx _).mpr ⟨sP,tP⟩)
      ((row_iff hj hd hp hB rfl rest.2 hz _).mpr ⟨sQ,tQ⟩)

end Canopy

end

variable [GenericKit.{0}] [VelocityKit.{0}]
  {I : Type} {U : UFrame I} {B : Backdrop} {o : Outpost B}
  {l : S.Scope o.p} {a : S.QuakeShape}
  {W V : I → WireSys B.N}
local notation "T" => Terrain l (fun _ => a)

open Anchor Almanac
variable {b : Banner l a} {p : Pontoon (W := W) (o := o) (l := l) (a := a)}
  {r : Mission.Run V o l (fun _ => a)}
  {s : I → Shipment} {dc : ℝ}

/-! ### Hoist: Packet-level hoist -/

section
variable (p r)

abbrev here (y : Dispatch S W s) : r.Actual (word s) :=
  fun j => (p.showAt j.1 0).sp (y j.1)

abbrev there (y : Dispatch S W s) : p.far.Actual (word s) :=
  fun j => (p.showAt j.1 j.2).sp (y j.1)

abbrev board (r : Mission.Run V o l (fun _ => a)) (w : Route I) : Route r.Log :=
  w.reindex Sigma.fst

def Hoists (b : Banner l a) (dc : ℝ) (y : Dispatch S W s) (U : UFrame I) : Prop :=
  ∀ (w : Route I), Partition b.x b.z w.X w.Y w.A →
    ∀ (t t' : T), ((board r w).land r.site t).Valid (r.during U) w.A →
    ∀ (f : Portico S) {j j' δ ε ε'}, 0 < j → j < j' → 0 < δ → ε' < ε →
    Packed b (stage o _) ((board p.far w).land p.far.site t') w.X w.Y (p.far.during U)
      ((board p.far w).unzip (there p y)) f j' (min δ dc) ε' →
    PackedLong b (stage o _) ((board r w).land r.site t) w.X w.Y (r.during U)
      ((board r w).unzip (here p r y)) f j δ ε

end

/-! ### Fasten: Kept through good epochs gives Tied -/

section
variable [Serre.Available.{0}]

abbrev InTune (P : Placard o b r.site (fun j => s j.1))
    (Q : Placard o b p.far.site (fun j => s j.1))
    (U : UFrame I) :=
  U.CI ∧ ∃ w : Route I, ∃ t t',
    P.Registered (r.during U) (board r w) t ∧
    Q.Registered (p.far.during U) (board p.far w) t'

variable {P : Placard o b r.site (fun j => s j.1)}
    {Q : Placard o b p.far.site (fun j => s j.1)}
    {y : Dispatch S W s}

-- Single epoch: far Kept at grid → far Packed → near PackedLong → near Kept.
-- (Slots don't enter yet: h here just plays the role of the middle arrow.)
lemma keystone (packet : PacketTheorem) (shine : Shine o)
    (pos : 0 < dc) (reg : InTune P Q U)
    (h : Hoists p r b dc y U) {f : Portico S} (read : b.Reads f)
    {q : Fare} {j j' δ ε ε' ε'' η : ℝ}
    (fit : q.Fits j) (hj : j < j') (high : j' < b.j)
    (hd : 0 < δ) {G : Finset Fare} (grid : GridSet j' b.j G)
    (lt : G.card*η < ε'') (mid : ε'' < ε') (bound : ε' < ε*(1-(q.1+q.2)/j))
    (far : ∀ k ∈ G, Q.Kept (p.far.during U) (there p y) f k (min δ dc) η) :
    P.Kept (r.during U) (here p r y) f q δ ε := by
  obtain ⟨_star,⟨_win⟩⟩ := shine
  obtain ⟨_ci,w,t,t',l,r⟩ := reg
  have jp := (Fare.Fits.left fit).1.trans (Fare.Fits.left fit).2
  rw [l.kept_iff]
  refine (l.packet packet).of_packed _ read ⟨jp,hj.trans high⟩ hd fit bound ?_
  apply h w l.part t t' l.valid _ jp hj hd mid
  exact (r.packet packet).packed _ read ⟨jp.trans hj,high⟩ (lt_min hd pos) grid lt
    (fun k hk => r.kept_iff.mp (far k hk))

variable {J : Type} {L : UFrame J} {e : J → UFrame I}
variable {tie : ∀ i, (W i).Spec (V i)}

omit [VelocityKit] [Serre.Available] in
lemma during_avg (r : Mission.Run V o l (fun _ => a)) (avg : Averages L e U) :
    Averages L (r.during ∘ e) (r.during U) := fun {_} => avg

-- Across epochs: we can fix all parameters for this argument in advance.
lemma suspended (packet : PacketTheorem) (shine : Shine o)
    (pos : 0 < dc) (avg : Averages L e U)
    (good : ∀ᶠ i in L.f, InTune P Q (e i) ∧ Hoists p r b dc y (e i)) :
    Clasp P (r.during U) (here p r y) Q (p.far.during U) (there p y) := by
  refine clasp_of_epoch (during_avg r avg) (during_avg p.far avg) ?_
  intro f read q fit δ hd ε hp
  obtain ⟨j,hj,high⟩ := exists_between fit.2.2
  have fit' : q.Fits j := ⟨fit.1,fit.2.1,hj⟩
  have jp := (Fare.Fits.left fit').1.trans (Fare.Fits.left fit').2
  obtain ⟨j',lt,high⟩ := exists_between high
  obtain ⟨G,grid⟩ := gridSet (jp.trans lt) high
  obtain ⟨v,hv,bound⟩ := exists_between (mul_pos hp (sub_pos.mpr ((div_lt_one jp).mpr hj)))
  obtain ⟨u,hu,mid⟩ := exists_between hv
  let η := u / (G.card+1)
  have he : 0 < η := by unfold η; positivity
  have small : G.card*η < u := by
    calc
      _ < (G.card+1)*η := (mul_lt_mul_of_pos_right (lt_add_one _) he)
      _ = u := mul_div_cancel₀ _ (by positivity)
  refine ⟨G,?_,min δ dc,lt_min hd pos,η,he,?_⟩
  · intro k hk
    obtain ⟨x,y,z⟩ := grid.1 k hk
    exact ⟨x.1,y.1,z⟩
  · filter_upwards [good] with i g
    exact keystone packet shine pos g.1 g.2 read fit' lt high hd grid small mid bound

lemma fasten (packet : PacketTheorem) (shine : Shine o)
    (pos : 0 < dc)
    (activate : ∀ v : UFrame I,
      (∀ᶠ i in v.f, (r i).terrain = fun _ => p.base i) →
      p.Raises v dc → Hoists p r b dc y v)
    (flo : ∀ᶠ i in U.f, p.Floats i)
    (doc : ∀ᶠ i in U.f, p.Docked tie r i)
    (hot : p.Raises U dc)
    (acc : Across U (fun v => InTune P Q v)) :
    (Almanac.Diary.mk r P).Tied U (fun i => (tie i).sp (y i))
      (Almanac.Diary.mk p.far Q) U y := by
  refine ⟨here p r y,there p y,doc.mono (fun i h => h.shows (y i)),
    flo.mono (fun i h => h.shows (y i)),?_⟩
  obtain ⟨_,_,_,avg,reg⟩ := acc
  apply suspended packet shine pos avg
  obtain ⟨s,t,sp,ad,h⟩ := hot
  filter_upwards [reg,avg.mp doc,avg.mp h] with i ri di hi
  exact ⟨ri,activate _ (di.mono fun _ d => d.site) ⟨s,t,sp,ad,hi⟩⟩

end

/-! ### Carousel: Silk through a route -/

section
namespace Canopy

variable (b) (f : Portico S) (w : Route I)
    (T' : I → Terrain l (fun _ => a)) (t : Terrain l (fun _ => a))
    (Z : (stage o I).PairCuts (w.land T' t) w.X w.Y)

abbrev fairground (w : Route I) (T' : I → T) (i : I) (X : Badges) :=
  lot (T' i) X (w.zoom i)

lemma covers_iff_square (j δ ε α : ℝ) (i : I) (H) :
    Covers b (stage o I) (w.land T' t) w.X w.Y Z f j δ ε α i H ↔
      Square b f o.vox B.gears
        (fairground w T' i w.X) (fairground w T' i w.Y)
        (T' i).venue (Z i) j δ α ε H := by
  constructor
  · classical
    intro h c
    let z : b.Centers (venues T') := Function.update (fun _ => none) i c
    have e : z i = c := by simp [z]
    rw [← e]
    exact h z
  · intro h z
    exact h (z i)

lemma covers_iff_here
    {n} (ord : a.Ordinary) (pa : Partition b.x b.z w.X w.Y w.A)
    (rest : Rest b (f.left b.w) n ∧ Rest b (f.right b.w) n)
    {j δ ε α : ℝ} {i : I} {H}
    (hj : 0 < j) (hd : 0 < δ) (hp : 0 < H)
    (tag : ∀ s, (T' i).venue.tag s = (T' i).venue.tag 0) :
    Covers b (stage o I) (w.land T' t) w.X w.Y Z f j δ ε α i H ↔
      (silk b f j δ).Here o.vox B.gears n w.X w.Y (w.zoom i) (T' i) (Z i) α ε H := by
  erw [covers_iff_square, Here, and_iff_right tag]
  exact (silk_iff ord tag rest hj hd hp pa.left pa.right).symm

end Canopy

end

/-! ### Fair: Hoist via Canopy -/

section
omit [VelocityKit] in
lemma detour {W : WireSys B.N} (σ : W.Spec o.sys) (w t : Sigils)
    (y : B.Cuts S W w) :
    redirect o S t (σ.sp y) = σ.sp (changeWord (B.Cuts S W) t y) := by
  by_cases e : w = t
  · subst t
    exact (changeWord_self (o.Cuts S) w _).trans (congrArg σ.sp (changeWord_self _ w y).symm)
  · simp only [redirect,changeWord,dite_eq_right e]
    exact σ.sp_bot.symm

-- We may redirect words in the arithmetic input (the target used here depends on the
-- chosen route). Thus we have launches for the redirected, unzipped observations.
def carry (p : Pontoon (W := W) (o := o) (l := l) (a := a))
    (m : I → Shipment) (y : Dispatch S W s) (i : I) (k : ℤ) :
    Sb (gen o.C (o.vox.parcel S (m i).x ⊗ₒ o.vox.parcel S (m i).y)) :=
  (m i).unzip S o (redirect o S _ ((p.showAt i k).sp (y i)))

lemma launches_carry (hot : p.Raises U dc) (m : I → Shipment) (y : Dispatch S W s) :
    Launches o.vox U p.site (carry p m y) dc := by
  obtain ⟨z,d,su,ad,h⟩ := hot
  refine ⟨z,d,su,ad,?_⟩
  filter_upwards [h] with i hi
  unfold carry
  simp only [detour]
  exact (hi (changeWord (B.Cuts S (W i)) (m i).w (y i))).release

open Canopy

lemma hoists_year (ord : a.Ordinary) (hw : b.Native) (pos : 0 < dc)
    (eq : ∀ᶠ i in U.f, (r i).terrain = fun _ => p.base i)
    (hot : p.Raises U dc) (y : Dispatch S W s) :
    Hoists p r b dc y U := by
  intro w pa t t' vl f j j' δ ε ε' hj lt hd small packed α ha
  obtain ⟨n,rest⟩ := rests hw f
  have spin := spinYear (r := r) (n := n) (e := p) (U := U)
    (X := w.X) (Y := w.Y) (base := t) (x := carry p w.shipment y) (z := w.zoom)
    (relays_silk b hw f hj lt δ dc)
    small ha ord (vl.mono pa.cat.left) (vl.mono pa.cat.right) eq (launches_carry hot w.shipment y)
  have far := packed α ha
  refine (spin ?_).mono ?_
  · filter_upwards [far] with i h
    intro tag H big
    exact (covers_iff_here b f (board p.far w) p.far.site t'
      ((board p.far w).unzip (there p y))
      ord pa rest (hj.trans lt) (lt_min hd pos) (zero_lt_one.trans_le big) tag).mp (h H big)
  · intro i h
    filter_upwards [h,eventually_gt_atTop 0] with H hi hp
    exact (covers_iff_here b f (board r w) r.site t
      ((board r w).unzip (here p r y))
      ord pa rest hj hd hp hi.1).mpr hi

end

variable [Serre.Available.{0}]

/-! ### Conclusion -/

public lemma slotRule_of_packet (shine : Shine o) (packet : PacketTheorem) : SlotRule o := by
  intro F _ _ S l a b I U W V s dc tie p D E ord hw far hot pos flo doc regs y
  rcases E with ⟨r,Q⟩
  change r = _ at far
  subst r
  exact fasten packet shine pos (fun v eq h => hoists_year ord hw pos eq h y) flo doc hot regs

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold
