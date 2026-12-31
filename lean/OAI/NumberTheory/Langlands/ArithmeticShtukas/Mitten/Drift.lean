module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.Replay
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Sight.SightAlgebra
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Reindex
import OAI.NumberTheory.Langlands.LatticeModifications.Place.Podium.Measure

/-!
# More paid EP receipts for reissued D years
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten
open Filter LatticeModifications Custodian Epic Mirror
open scoped Ac

section Cuts


open Showroom Low Display
variable [Wires.ExtensionKit.{0,0}] {d c : ℝ} {hd : 0 < d}
open scoped _root_.Topology

section

variable {A : Cloud} [A.Central] (T : Stage A) (hc : 0 < c) (le : c ≤ d) {X : A.N}

def lower (t : Ticket T hd X) : Ticket T hc X :=
  ⟨t.sp,(down (T.F X) le).push t.clip⟩

abbrev Seed (T : Stage A) (hd : 0 < d) (X : A.N) :=
  Bond (rawGear T hd) (cell X)

def lowerBond (b : Seed T hd X) : Seed T hc X :=
  ⟨b.E,(down (T.F (X ⊗ₒ A.decenter b.E)) le).push b.trim⟩

lemma lower_loss (b : Seed T hd X) (t : Ticket T hd X) :
    (lowerBond T hc le b).loss (lower T hc le t) ≤ b.loss t := by
  change dist (band T hc ((down _ le).push _) (A.decenter b.E)) _ ≤ _
  erw [band_down T hc hd]
  exact add_le_add (Mor.gap_push ..) (Mor.gap_push ..)

lemma lower_reserves {b : Seed T hd X} {t : Ticket T hd X}
    (h : Reserves (shelf T hd) t b) :
    Reserves (shelf T hc) (lower T hc le t) (lowerBond T hc le b) := by
  have g : T.door.On hd t.clip := h.sal
  exact ⟨h.rank, g.down_push hc le, credential_down T (Y := X) (F := A.decenter b.E) hc le h.tenant⟩

end

variable [Serre.Available.{0}] [Brew] [Blend]
    {I J M : Type} {B : Cloud} [B.Central] {D : DiskChart}
    {V : UFrame M} {S : Slots B D V} {a : Band D}
    {U : UFrame I} {P : Pod B D} {W : UFrame J} {L : Slide S a}
    {R : Stage B} {T : Theater L R} [U.CI] [W.CI]
    {k : T.Back} (v : L.Valid P) (r : W.Reindex U) (z : a.Ends J)
    {Y : (eve L U).N} {t : Vouch k hd Y}

theorem haul_matches (h : Secured v t) {ps}
    (m : (k.sight v (.id W) z).Matches hd (haul v r t).clip ps) :
    (k.sight v r z).Matches hd t.clip ps := by
  refine ⟨h.on,(k.train_wash v r z h.on).trans ?_⟩
  rw [← k.train_id v]
  exact m.eq

theorem haul_spin {ts}
    (m : Matches (k.sight v r z) d t.sp ts) :
    Matches (k.sight v (.id W) z) d (haul v r t).sp ts := by
  obtain ⟨f,g,e⟩ := m
  exact ⟨f,match_comp (f := t.sp.val) r (.id W) z g,e⟩


theorem reduce_spin {ts}
    (m : Matches (k.sight v r z) d t.sp ts) (le : c ≤ d) :
    Matches (k.sight v r z) c t.sp ts := by
  obtain ⟨f,g,e⟩ := m
  exact ⟨f,Sight.MatchesArrow.down (f := t.sp.val) g le,e⟩

end Cuts


set_option linter.unusedSectionVars false

open Lander Place Cabinet Supply

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
    [GenericKit.{0}] [VelocityKit.{0}]
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {B : Backdrop} [QLinear B.N] {m : Actual B p}
    {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {t : Timbral m} {g : Foundry B S} {s : g.Shop} {H : Fleet B.rates p}
    (w : m.Warranty s l H)
variable {Z : Finset ℕ} {σ : Type} (L : Legend l y Z σ)
    (z : Island l y)
    {I : Type} (U : UFrame I) (c : I → Cabin) (e : I → ℝ)
    (ρ : I → Badge → ℕ) (A : Badges)
open Chief FieldSetup.Scope

namespace Drift

/-- Static episode clearance, for receipts shining together. -/
structure Pair (v : t.Valid) (k : Spots z c)
    (r : KioskRun t g z L c e)
    (E : East.Kiosk w L (loft c e)) : Prop where
  catches (W : ℝ) : Catches (w := w) (W := W) v k r E
  near (i a u) : NearPar (c i).V (fun _ => (eastLocker w (e i)).shelf)
    (fun j => E ⟨i,j⟩ a u)
  clear {P : Legend.Patch l} {ω : FrostCode S.clock.totalDim} {f : Face}
    {U : UFrame I} [U.CI] {ρ A} :
    Episode t w L z U ρ A P ω f →
    ∀ d : Route z c, d.Good L U P f → d.hop = k →
    Quote L.O (hue L z A) (d.crate w L U e ρ A) →
    East.Clear w L (Cabin.era U c) (loft c e) (loft c ρ) A d.T (hue L z A) E

variable {w L} {β : Pouch t w L} {v : t.Valid} (h : β.Valid v)


include h

theorem here (k : Spots z c) :
    Pair w L z c e v k
      (fun i => (β.chief z).sale (c i) (e i))
      (fun j => (β.chief z).echo _ _ (k j.1) j.2) where
  catches _ i a u := ((h.etched (rows z c i) (e i) u a).shines (k i)).matches_sp
  near i a u := (h.etched (rows z c i) (e i) u a).near (k i)
  clear ep _ good eq := eq ▸ ep.east_clear h good


section Haul

variable (c' : I → Cabin) (j : ∀ i, (c i).Reindex (c' i))
    (k : Spots z c)

variable (L v) in
abbrev coin (i) (a : L.O.Fee) (u) : dCoin t (rows z c i) (e i) u :=
  flow v (rows z c' i) (j i) (e i) u (flint t L (rows z c' i) (e i) u a)

variable (v β) in
abbrev rebook (i) (a : L.O.Fee) (u) : dGift t (rows z c i) (e i) u g :=
  (β.chief z).hauled v (c i) (c' i) (j i) (e i) a u

local notation "CQ" => coin L z c e v c' j
local notation "RQ" => rebook z c e β v c' j

lemma rebook_clip (i a u) :
    (RQ i a u).clip = (stamp t w (rows z c i) (e i) u).sp (CQ i a u) :=
  (congrArg _ (h.etched (rows z c' i) (e i) u a).clip).trans
    (flow_stamp w v (rows z c' i) (j i) (flint_shows ..))


lemma harvest (i a u) :
    ∃ ds, Sees v (rows z c i) (e i) u (k i) (CQ i a u) ds ∧
    ∃ ys : (c i).J → eastGift w (e i) u,
      (∀ b, (ys b).clip = (eastStamp w (e i) u).sp (ds b)) ∧
      NearPar (c i).V (fun _ => (eastLocker w (e i)).shelf) ys ∧
      Matches (t.post v z.v.a (c i) (k i)) (span (e i)) (RQ i a u).sp (fun b => (ys b).sp) := by
  have vis : Shows t (rows z c i) (e i) u (CQ i a u) :=
    (spring v (rows z c' i) (j i)).soap.on (flint_shows ..)
  obtain ⟨ds,sight⟩ := vis.sees v (k i)
  have mat := sight.matches_stamp w v
  rw [← rebook_clip z c e h c' j] at mat
  let et := h.etched (rows z c' i) (e i) u a
  obtain ⟨ys,clip,shines,n⟩ := et.charter.offer
    (w.polished.back.full w.polished.full)
    (haul_matches (v.valid _) (j i) (k i) et.secured mat)
  exact ⟨_,sight,ys,clip,n,haul_spin _ _ _ shines.matches_sp⟩

theorem hauled : ∃ E, Pair w L z c e v k RQ E := by
  choose ds sight extra using harvest z c e h c' j k
  choose ys clip near mat using extra
  refine ⟨fun b a u => ys b.1 a u b.2,fun _ => mat,near,?_⟩
  intro P ω f U _ ρ A ep d good eq pr a live room


  subst k
  have adm := (d.room w L U e ρ A a).mp room
  let D : dDust t z c e ρ A := fun i => CQ i a (marks ρ A i)
  let G : d.dust m e ρ A := fun b => ds b.1 a (marks ρ A b.1) b.2
  have twin : d.Twin v D G := fun i => sight i a _
  have full := recycle w ep h c c' j e a live ((bank_room ..).mpr adm)
  have df : (bank t w L z U c e ρ A).Full a (dMint t w z c e ρ A D) :=
    (congrArg ((bank t w L z U c e ρ A).Full a)
      (funext fun i => rebook_clip z c e h c' j i a (marks ρ A i))).mp full
  refine (congrArg ((d.crate w L U e ρ A).Full a) ?_).mp
    (ep.full_ep good adm df twin live pr)
  funext b
  exact (clip b.1 a _ b.2).symm

end Haul


open scoped _root_.Topology

theorem reduced (k : Spots z c) (f : I → ℝ) (le : Lower e f) :
    ∃ E, Pair w L z c e v k
      (fun i => (β.chief z).reduced (c i) (e i) (f i) (le i)) E := by
  let T := east (t.back z.v.a)
  let E : East.Kiosk w L (loft c e) :=
    fun b a u =>
      lower T (span_pos _) (le b.1)
        (X := m.emb.op (g.lib.v u)) (hd := span_pos _)
        (β.east (rows z c b.1) (f b.1) a u (k b.1) b.2)
  refine ⟨E,fun _ i a u => ?_,fun i a u => ?_,?_⟩
  · exact reduce_spin (t := β.sale (rows z c i) (f i) a u) _ _ _
      ((h.etched (rows z c i) (f i) u a).shines (k i)).matches_sp (le i)
  · obtain ⟨b,res,near⟩ := (h.etched (rows z c i) (f i) u a).near (k i)
    refine ⟨fun j => lowerBond T (span_pos _) (le i)
      (X := m.emb.op (g.lib.v u)) (hd := span_pos _) (b j),
      fun j => lower_reserves T (span_pos _) (le i) (res j),
      squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) near⟩
    exact lower_loss T _ _ (b j) _

  intro P ω r U _ ρ A ep d good eq pr a live room
  subst k
  have adm := (d.room w L U e ρ A a).mp room
  have low := (loft_adm U c e a).mpr adm
  have high : Admits U (heights f) a := by
    obtain ⟨n,x,y,b,k⟩ := adm
    exact ⟨n,x,y,b,k.mono fun i hi => hi.trans (le i)⟩
  let G : d.dust m f ρ A := fun b =>
    β.replicas (rows z c b.1) (f b.1) a (marks ρ A b.1) (d.hop b.1) b.2
  have et := fun i => h.etched (rows z c i) (f i) (marks ρ A i) a
  have twin : d.Twin v (dFlint t L z c f ρ A a) G :=
    fun i => (et i).sees (d.hop i)
  have full := ep.dFlint_full c live high

  have cred : Credible (d.ore m L ρ A) (Cabin.era U c) (heights (loft c f)) a
      (L.O.pay (hue L z A) a) G := by
    refine ⟨ep.catches_ep good high full twin live.valid, fun ε pos => ?_⟩
    have price := twin.price U ((ep.dFull_price c high _).mp full).2
    rw [ep.quoted c live high] at price
    exact (price.eventually_le_const (lt_add_of_pos_right _ pos)).mono fun b hb =>
      (div_le_iff₀ ((d.cap m ρ A).unit_pos b)).mp hb


  let R : d.dust m e ρ A := fun b =>
    (up _ (le b.1)).pull (G b)
  have nar : Narrow (Cabin.era U c) G R :=
    Eventually.of_forall fun b => ⟨le b.1, rfl⟩
  refine (congrArg ((d.crate w L U e ρ A).Full a) ?_).mp
    ((East.full pr low live R).mpr (cred.narrow nar low))
  funext b
  exact (m.toPodium.stamp_narrow w.polished.back w.tuned (span_pos _) (le b.1)
    (marks ρ A b.1) (G b)).trans
    (congrArg _ ((et b.1).imprint (d.hop b.1) b.2).symm)


theorem issued {d : Deck U} (k : Spots z c) {u}
    (q : (β.chief z).Qualified c e d v u) :
    ∃ E, Pair w L z c e v k u E := by
  cases q with
  | here => exact ⟨_,here z c e h k⟩
  | haul c' j => exact hauled z c e h c' j k
  | reduce f _ le => exact reduced z c e h k f le

end Drift

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten
