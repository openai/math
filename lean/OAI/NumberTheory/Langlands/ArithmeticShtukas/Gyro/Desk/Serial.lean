module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gyro.Echo
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.Resize

/-!
# Cells with epic row data
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gyro

open scoped Ac
open LatticeModifications Place Supply PIT Timbral Yard

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {B : Backdrop} [QLinear B.N] {p : Nat.Primes} {m : Actual B p}

namespace Desk

variable {d : Desk m} {w : Height} {z : d.End} {X Y Z E : d.N}

/-- Passive D arrow (field raw) and annual actual passive rows indexed by ep.
Ready: printing in each endpoint is precisely the assembly there.
-/
structure Serial (d : Desk m) (X Y : d.N) where
  raw : Mor (d.left X) (d.left Y)
  row : d.End → ∀ j, Mor (d.atWire j X) (d.atWire j Y)

namespace Serial

abbrev tip (s : d.Serial X Y) (z : d.End) : Mor (d.right X) (d.right Y) :=
  d.send X Y (s.row z)

structure Ready (s : d.Serial X Y) (w : Height) : Prop where
  ok : (d.medium w).ok (live s.raw)
  match_ep (z : d.End) : d.Paired w z X Y s.raw (s.tip z)

def seq (s : d.Serial X Y) (t : d.Serial Y Z) : d.Serial X Z where
  raw := s.raw ≫ₐ t.raw
  row z j := s.row z j ≫ₐ t.row z j

def wr (s : d.Serial X Y) (Z : d.N) : d.Serial (X ⊗ₒ Z) (Y ⊗ₒ Z) where
  raw := s.raw ▷ₐ d.left Z
  row z j := s.row z j ▷ₐ d.atWire j Z

def hub (f : Mor X Y) : d.Serial X Y where
  raw := enter f
  row _ j := m.A.op.R.stored.into.map ((Showroom.room m.A d.cabin.V j).map f)

variable {s : d.Serial X Y}

lemma tip_seq (s : d.Serial X Y) (t : d.Serial Y Z) (z : d.End) :
    (s.seq t).tip z = s.tip z ≫ₐ t.tip z :=
  Showroom.send_seq m.A d.cabin.V X Y Z (s.row z) (t.row z)

lemma tip_wr (s : d.Serial X Y) (Z : d.N) (z : d.End) :
    (s.wr Z).tip z = s.tip z ▷ₐ d.right Z :=
  Showroom.send_wr m.A d.cabin.V X Y Z (s.row z)

lemma tip_hub (f : Mor X Y) (z : d.End) : (hub f).tip z = enterEp f :=
  Showroom.send_wire m.A d.cabin.V X Y f

lemma Ready.seq (h : s.Ready w) {t : d.Serial Y Z} (k : t.Ready w) :
    (s.seq t).Ready w := by
  constructor
  · change (d.medium w).ok (d.D.B.F.map (s.raw ≫ₐ t.raw))
    rw [AF.map_seq]
    exact (d.medium w).seq h.ok k.ok
  intro z
  rw [tip_seq]
  exact (h.match_ep z).seq (k.match_ep z)

lemma Ready.wr (h : s.Ready w) (Z : d.N) : (s.wr Z).Ready w := by
  constructor
  · change (d.medium w).ok (d.D.B.F.map (s.raw ▷ₐ d.left Z))
    rw [← d.D.B.A.wr_passive]
    exact (d.medium w).wr h.ok _
  intro z
  rw [tip_wr]
  exact (h.match_ep z).wr Z

lemma ready_hub (f : Mor X Y) (w : Height) : (hub f).Ready w := by
  refine ⟨ok_enter w f, fun z => ?_⟩
  rw [tip_hub]
  exact (Arc.entered w z f).paired

end Serial

/-! ### Spinning panels -/

structure Battery (d : Desk m) (E : d.N) : Prop where
  rank : d.D.B.rank E = 1
  each (j) : d.A.B.rank (d.atWire j E) = 1

variable {R T : d.N} {g : d.Serial R (T ⊗ₒ R)}

structure Spin (g : d.Serial R (T ⊗ₒ R)) : Prop where
  raw : (⟨d.left R, g.raw⟩ : Spigot (d.left T)).Rotor d.D.B.rank
  each (z j) :
    (⟨d.atWire j R, g.row z j⟩ : Spigot (d.atWire j T)).Rotor d.A.B.rank
  ready (w : Height) : g.Ready w

lemma spin (h : Material d.t) (T : d.N) :
    ∃ R : d.N, ∃ g : d.Serial R (T ⊗ₒ R), Spin g := by
  obtain ⟨v,hv,hj⟩ := Mitten.static_rotor d.cabin.V ((d.t.slide d.band).rig d.cabin.V)
    h.supply T
  exact ⟨v.carrier, Serial.hub v.val, Mitten.centered_rotor d.west hv,
    fun _ j => Mitten.centered_rotor m.A.op (hj j), Serial.ready_hub _⟩

def body (r : d.Serial T (X ⊗ₒ E)) (g : d.Serial R (T ⊗ₒ R)) : d.Panel X where
  T := T
  E := E
  R := R
  cell := ⟨r.raw, g.raw⟩
  row z j := ⟨r.row z j, g.row z j⟩

def through (r : d.Serial T (X ⊗ₒ E)) (g : d.Serial R (T ⊗ₒ R)) :
    d.Serial R (X ⊗ₒ E ⊗ₒ R) :=
  g.seq ((r.wr R).seq (.hub (tAssoc X E R).hom))

lemma serial_pronto {r : d.Serial T (X ⊗ₒ E)} (hr : r.Ready w) (hg : g.Ready w) :
    (through r g).Ready w :=
  hg.seq ((hr.wr R).seq (Serial.ready_hub _ w))

abbrev Freed (w : Height) (f : d.Act Y X) (r : d.Serial (Y ⊗ₒ E) (X ⊗ₒ E)) :=
  Wrapped (X := d.left Y) (Y := d.left X) (E := d.left E) (d.medium w) f r.raw

abbrev score (w : Height) (f : d.Act Y X) : d.Cut w X :=
  ((d.D.eye w).map f).range

abbrev value (w : Height) (z : d.End) (f : d.Act Y X) : d.Target w X :=
  (sp w z f).range

/-- Coverage by an active generator, before releasing it to the trim. -/
structure Scores (J : d.Cut w X) (f : d.Act Y X) (loss : ℝ) (epi : d.End → ℝ) :
    Prop where
  raw : Quota J (score w f) loss
  ep (z : d.End) : Quota (d.washed w z J) (value w z f) (epi z)

theorem sound {f : d.Act Y X} {r : d.Serial (Y ⊗ₒ E) (X ⊗ₒ E)}
    {g : d.Serial R ((Y ⊗ₒ E) ⊗ₒ R)} {J : d.Cut w X} {loss epi}
    (he : d.Battery E) (hg : Spin g)
    (hf : (d.medium w).ok f) (hr : r.Ready w) (h : Freed w f r)
    (hj : Free J) (hs : Scores J f loss epi) :
    (body r g).Sound w J loss epi := by
  have t := serial_pronto hr (hg.ready w)
  exact {
    valid := ⟨he.rank, hg.raw⟩
    trim_ok := hr.ok
    wheel_ok := (hg.ready w).ok
    nozzle_ok := t.ok
    cover := h.cover he.rank hj hs.raw
    trim := hr.match_ep
    wheel := (hg.ready w).match_ep
    nozzle := t.match_ep
    annual := fun z => {
      valid := fun j => ⟨he.each j, hg.each z j⟩
      cover := cover_ep hf (hr.match_ep z) h he.rank hj (hs.ep z)
    }
  }

lemma wash_sb (z : d.End) (J : d.Cut w X) :
    rk (d.washed w z J) = rk J := by
  have h : ((d.film w z).wash X).scale = 1 :=
    ((d.probe z).scale w X).trans (d.t.epProbe_scale d.v d.band d.cabin z)
  exact (((d.film w z).wash X).rk_apply J).trans (by rw [h, one_mul])

lemma value_le (f : d.Act Y X) (hf : (d.medium w).ok f) (z : d.End) :
    value w z f ≤ d.washed w z (score w f) :=
  ((d.film w z).follows hf).range

omit [Wires.ExtensionKit] [Serre.Available] [Brew] [Blend] [GenericKit] in
lemma quota_gap {b : Bench} {e : Socket b} {X : b.N}
    {J L : Sb (e.eye.eval X)} (h : L ≤ J) : Quota J L (gap J L) := by
  rw [gap, inf_eq_right.mpr h]
  exact ⟨h,le_rfl⟩

def charges (J : d.Cut w X) (f : d.Act Y X) (z : d.End) :=
  gap (d.washed w z J) (value w z f)

lemma scores {J : d.Cut w X} {f : d.Act Y X}
    (hf : (d.medium w).ok f) (h : score w f ≤ J) :
    Scores J f (gap J (score w f)) (charges J f) :=
  ⟨quota_gap h,
    fun z => quota_gap ((value_le f hf z).trans (((d.film w z).wash X).monotone h))⟩

lemma charges_bound {J : d.Cut w X} {f : d.Act Y X}
    (hf : (d.medium w).ok f) (h : score w f ≤ J) (z : d.End) :
    gap J (score w f) ≤ charges J f z := by
  rw [gap, inf_eq_right.mpr h, charges, gap, wash_sb]
  exact sub_le_sub_left
    ((rk_mono (inf_le_right.trans (value_le f hf z))).trans (wash_sb z _).le) _

/-- Native exposure and epic charge at every endpoint, with common allowance. -/
structure LoadedBoth (J : d.Cut w X) (v : Coin d.D.B X) (epi : d.End → ℝ) :
    Prop where
  native (z : d.End) : ∃ (T E : d.D.B.N) (q : Mor T (d.left X ⊗ₒ E)),
    TurnedVia v q ∧ Cover (d.D.socket w) J q (epi z)
  charge (z : d.End) : d.Charge w z J v (epi z)

lemma Panel.Sound.both {b : d.Panel X} {J : d.Cut w X} {loss epi}
    (h : b.Sound w J loss epi) (he : ∀ z, loss ≤ epi z)
    {v : Coin d.D.B X} (hv : Spark (d.medium w) v b.cell.nozzle) :
    LoadedBoth J v epi :=
  ⟨fun z =>
    ⟨_,_,b.cell.trim,⟨h.valid.battery,_,h.valid.rotor,hv.exposes⟩,
      h.cover.range,h.cover.size.trans (he z)⟩,h.charge hv⟩

end Desk

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gyro

/-!
## Narrowing and ticket issuance
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gyro

open scoped Ac
open LatticeModifications Place Supply PIT Timbral Yard

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {B : Backdrop} [QLinear B.N] {p : Nat.Primes} {m : Actual B p}

namespace Desk

variable {d : Desk m} {w : Height} {z : d.End} {X Y Z E : d.N}

variable {u : Height}

lemma ok_down (le : u ≤ w) {f : d.Act X Y}
    (h : (d.medium w).ok f) : (d.medium u).ok f :=
  Dye.ok.res (D := d.t.dye d.v d.band d.cabin) h le

lemma res_sp (le : u ≤ w) {f : d.Act X Y} (h : (d.medium w).ok f) (z : d.End) :
    d.east.W.res (show (u : ℝ) ≤ w from le) (tall (sp w z f)) =
      tall (sp u z f) := by
  have r := (Arc.of_ok h z).ray.res (show (u : ℝ) ≤ w from le)
  erw [high, Wires.res_coeff] at r
  exact r.unique (Arc.of_ok (ok_down le h) z).ray

lemma res_see (le : u ≤ w) (g : Mor (d.right X) (d.right Y)) :
    d.east.W.res (show (u : ℝ) ≤ w from le) (tall (see w g)) = tall (see u g) :=
  d.east.W.res_coeff le (d.Ep.B.F.map g)

lemma Paired.down {f g} (h : d.Paired w z X Y f g) (le : u ≤ w) :
    d.Paired u z X Y f g := by
  refine ⟨ok_down le h.arc.ok, ?_⟩
  change tall (sp u z (live (X := X) (Y := Y) f)) = tall (see u (X := X) (Y := Y) g)
  rw [← res_sp le h.arc.ok z, h.arc.sp_eq, res_see le]

lemma Serial.Ready.down {s : d.Serial X Y} (h : s.Ready w) (le : u ≤ w) :
    s.Ready u :=
  ⟨ok_down le h.ok, fun z => (h.match_ep z).down le⟩

def narrow (le : u ≤ w) (J : d.Cut w X) : d.Cut u X :=
  (d.out u X).symm ((d.west.W.down le X).push (d.out w X J))

lemma narrow_mono (le : u ≤ w) : Monotone (narrow (d := d) (X := X) le) :=
  (d.out u X).symm.monotone.comp
    ((d.west.W.down le X).push_mono.comp (d.out w X).monotone)

def narrowEp (le : u ≤ w) (J : d.Target w X) : d.Target u X :=
  (d.far u X).symm ((d.east.W.down le X).push (d.far w X J))

abbrev outMap (f : d.Act X Y) (w : Height) :
    Mor (d.west.W.eval w X) (d.west.W.eval w Y) :=
  d.west.W.coeff (X := X) (Y := Y) f w

lemma out_score (f : d.Act X Y) (w : Height) :
    d.out w Y (score w f) = (outMap f w).range :=
  Cloud.spread_range ((d.D.eye w).map f)

lemma far_value (f : d.Act X Y) (w : Height) (z : d.End) :
    d.far w Y (value w z f) = (tall (sp w z f)).range :=
  Cloud.spread_range (sp w z f)

lemma narrow_score (le : u ≤ w) (f : d.Act X Y) :
    narrow le (score w f) = score u f := by
  apply (d.out u Y).injective
  rw [narrow, OrderIso.apply_symm_apply, out_score, out_score,
    ← Mor.range_seq, outMap, Wires.coeff_down, (d.west.W.down_epic _ _).range_seq]

lemma narrow_value (le : u ≤ w) (f : d.Act X Y) (hf : (d.medium w).ok f) (z : d.End) :
    narrowEp le (value w z f) = value u z f := by
  apply (d.far u Y).injective
  erw [narrowEp, OrderIso.apply_symm_apply, far_value, far_value,
    ← Mor.range_seq, ← Wires.down_res, res_sp le hf, (d.east.W.down_epic _ _).range_seq]

/-!
### Tickets

The heart of the argument: one robust generator, releasing to a
ready serial arrow, gives panel soundness and a bank-supported
coin specializing off that panel.
-/

/-- A generating ticket across all epic scenarios. -/
structure Ticket (J : d.Cut w X) where
  f : d.Act X X
  ok : (d.medium w).ok f
  exact_score : score w f = J
  exact_value (z : d.End) : value w z f = d.washed w z J
  E : d.N
  battery : d.Battery E
  r : d.Serial (X ⊗ₒ E) (X ⊗ₒ E)
  freed : Freed w f r
  ready : r.Ready w

def Tickets (d : Desk m) :=
  ∀ {w : Height} {X : d.N} (J : d.Cut w X), Nonempty (Ticket J)

lemma Tickets.ammo (s : Tickets d) (h : Material d.t)
    (J : d.Cut w X) (hj : Free J) :
    ∃ b : d.Panel X, b.Sound w J 0 (fun _ => 0) := by
  obtain ⟨t⟩ := s J
  obtain ⟨R,g,hg⟩ := spin h (X ⊗ₒ t.E)
  refine ⟨_, sound t.battery hg t.ok t.ready t.freed hj ⟨?_, ?_⟩⟩
  · rw [t.exact_score]
    exact Quota.full _
  · intro z
    rw [t.exact_value]
    exact Quota.full _

abbrev after (f : d.Act X Y) (j : Mor (d.left Y) (d.left Z)) : d.Act X Z :=
  f ≫ₐ live j

lemma score_after (f : d.Act X Y) (j : Mor (d.left Y) (d.left Z)) (w : Height) :
    score w (after f j) = ((d.D.eye w).eval.map j).push (score w f) := by
  erw [score,after,Bench.Eye.map_seq,Mor.range_seq]
  rfl

lemma value_after (f : d.Act X Y) (hf : (d.medium w).ok f)
    (j : Mor (d.left Y) (d.left Z)) (hj : (d.medium w).ok (live j)) (z : d.End) :
    value w z (after f j) = (sp w z (live j)).push (value w z f) := by
  have r := ((Arc.of_ok hf z).seq (Arc.of_ok hj z)).sp_eq
  rw [value, after, r, Mor.range_seq]

/-- Charge for the narrowed projected epic wash. -/
def levy (le : u ≤ w) (Γ : d.Cut w Y) (j : Mor (d.left Y) (d.left X))
    (J : d.Cut u X) (z : d.End) :=
  gap (d.washed u z J)
    (narrowEp le ((sp w z (live j)).push (d.washed w z Γ)))

lemma Ticket.charges {Γ : d.Cut w Y} (t : Ticket Γ)
    (le : u ≤ w) (j : Mor (d.left Y) (d.left X)) (hj : (d.medium w).ok (live j))
    (J : d.Cut u X) :
    charges J (after t.f j) = levy le Γ j J := by
  have ok : (d.medium w).ok (after t.f j) := (d.medium w).seq t.ok hj
  funext z
  rw [levy, ← t.exact_value, ← value_after _ t.ok _ hj z, narrow_value le _ ok z]
  rfl

/-- Firing an annual ticket into a support bank. -/
structure Shot (Γ : d.Cut w X) (r : d.west.S.Region) (v : Coin d.D.B X) : Prop where
  ok : (d.medium w).ok v
  support : d.D.B.s.Supports r v
  range : ((d.D.eye w).map v).range ≤ Γ

lemma clear (d : Desk m) (w : Height) : (d.medium w).Clear :=
  d.t.medium_clear d.v d.band d.cabin w

lemma Ticket.fire {Γ : d.Cut w Y} (t : Ticket Γ)
    {r} (hb : d.west.S.Bank r) (hs : (d.D.ctrl w).Supports r Γ)
    {R} {g : d.Serial R ((Y ⊗ₒ t.E) ⊗ₒ R)} (hg : Spin g) :
    ∃ v, Shot Γ r v ∧ Spark (d.medium w) v (body t.r g).cell.nozzle := by
  obtain ⟨v,hv,a,b⟩ := t.freed.ignite (d.clear w) t.battery.rank hg.raw.rank
    g.raw hb hs t.exact_score.le
  exact ⟨v,⟨hv.ok (serial_pronto t.ready (hg.ready w)).ok, a,b⟩,hv⟩

/-- Exposure through a ticket and serial rotor. -/
def Primed (Γ : d.Cut w Y) (v : Coin d.D.B Y) :=
  ∃ (t : Ticket Γ) (R : d.N) (g : d.Serial R ((Y ⊗ₒ t.E) ⊗ₒ R)),
    Spin g ∧ Spark (d.medium w) v (body t.r g).cell.nozzle

def struck (Γ : d.Cut w Y) (r : d.west.S.Region) : Coin d.D.B Y :=
  Classical.epsilon fun v => Shot Γ r v ∧ Primed Γ v

theorem Tickets.issue (s : Tickets d) (h : Material d.t)
    {Γ : d.Cut w Y} {r} (hb : d.west.S.Bank r) (hs : (d.D.ctrl w).Supports r Γ) :
    Shot Γ r (struck Γ r) ∧ Primed Γ (struck Γ r) := by
  apply Classical.epsilon_spec (p := fun v => Shot Γ r v ∧ Primed Γ v)
  obtain ⟨t⟩ := s Γ
  obtain ⟨R,g,hg⟩ := spin h (Y ⊗ₒ t.E)
  obtain ⟨v,hv,hk⟩ := t.fire hb hs hg
  exact ⟨v,hv,t,R,g,hg,hk⟩

theorem Primed.offer {Γ : d.Cut w Y} {v : Coin d.D.B Y} (hv : Primed Γ v)
    (le : u ≤ w) (j : Mor (d.left Y) (d.left X)) (hj : ∃ f, enter f = j)
    {J : d.Cut u X} (hf : Free J)
    (hin : narrow le (((d.D.eye w).eval.map j).push Γ) ≤ J) :
    LoadedBoth J (v ≫ₐ live j) (levy le Γ j J) := by
  obtain ⟨t,R,g,hg,hk⟩ := hv
  obtain ⟨f,rfl⟩ := hj
  -- It suffices to spend the actual epic loss (width u).
  rw [← t.charges le (enter f) (ok_enter w f)]
  have ok : (d.medium u).ok (after t.f (enter f)) :=
    (d.medium u).seq (ok_down le t.ok) (ok_enter u f)
  have inc : score u (after t.f (enter f)) ≤ J := by
    rw [← narrow_score le, score_after, t.exact_score]
    exact hin
  have sr := (t.ready.down le).seq ((Serial.ready_hub f u).wr t.E)
  refine (sound t.battery hg ok sr ?_ hf (scores ok inc)).both (charges_bound ok inc) ?_
  · exact (t.freed.post (enter f)).mono (fun g => ok_down le g)
  · exact (hk.trim (enter f)).mono (fun g => ok_down le g)

end Desk

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gyro
