module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Carrier.Pay
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Span
import OAI.NumberTheory.Langlands.WireSys.FlagSpec

/-!
# Angle chest calculus

* Coordinate change between ambient chest tags and Ketch-via-Vendor
  chest tags under a fixed global file map (zero in inaccessible grade).
* Given-marker agreement through wash over angle years, deduce
  angle specialization for the chest proposal `pick`; then also
  for compressed ranges by comparison.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

open Filter LatticeModifications
open scoped Ac

open Supply PIT WireSys

variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Script}
  {x : Costume E S} {a : S.Record} {H : Grade → K}
  {u w : Atom K Grade}

namespace Carrier

section File

variable (c : Carrier x a H) (v : x.View)
  (T : Tray) (file : ∀ g : Grade, Mor (E.collect T g) (H g))

/-- Suffices to compare with Ketch at the tray T being used there.
Direction is one-way only: the clause at inaccessible grade
just says the maps from the gear component agree (it is null). -/
def Files : Prop :=
  ∀ g, x.deposit a T g ≫ₐ x.wire.map (file g) = (c.leg g).lift

abbrev door (u w : Atom K Grade) : Mor (chest (E.collect T) u w) (chest H u w) :=
  bip.map (aid _) (w.aux ◁ₐ file _)

variable {c T file}

private theorem slot_lift (Y : K) (g) :
    (c.slot Y g).lift = (x.wire Y ◁ₐ (c.leg g).lift) ≫ₐ (x.wire.mul ..).hom := by
  rw [Leg.lift, Leg.lift, wl_seq, Mor.seq_assoc]
  rfl

theorem lift_echo (h : c.Files T file) (f : x.entry a u w) :
    x.lift a T u w f ≫ₐ x.B.F.map (x.wire.map (w.aux ◁ₐ file _)) = c.echo f := by
  rw [Costume.lift, Mor.seq_assoc, ← x.B.F.map_seq, Mor.seq_assoc,
    ← x.wire.mul_nat_left, ← Mor.seq_assoc, ← wl_seq, h, echo, slot_lift]

theorem turn (h : c.Files T file) (p : x.Msg u.aux u.aux) (f : x.entry a u w) :
    x.pair p (x.lift a T u w f) ≫ₐ x.B.F.map (x.wire.map (door T file u w)) =
      x.pair p (c.echo f) := by
  rw [Costume.pair, Mor.add_seq, Mor.seq_assoc, Mor.seq_assoc,
    ← x.B.F.map_seq, ← x.wire.map_seq, ← x.B.F.map_seq, ← x.wire.map_seq,
    door, bip.inl_map, Mor.aid_seq, bip.inr_map, x.wire.map_seq, x.B.F.map_seq,
    ← Mor.seq_assoc (x.lift ..), lift_echo h]
  rfl

theorem turn_range (h : c.Files T file) (p : x.Msg u.aux u.aux) (f : x.entry a u w) :
    (tags x v).map (door T file u w) (x.range v (x.pair p (x.lift a T u w f))) =
      x.range v (x.pair p (c.echo f)) := by
  rw [← turn h]
  unfold Costume.range Bench.Eye.map
  rw [(x.eye v).view.map_seq, Mor.range_seq]
  rfl

end File

section

variable (c : Carrier x a H) (v : x.View)
variable {I : Type} {U : UFrame I}
variable {S' : I → Script} {x' : ∀ i, Costume E (S' i)} {a' : ∀ i, (S' i).Record}
  (c' : ∀ i, Carrier (x' i) (a' i) H) (v' : ∀ i, (x' i).View)
  {T : I → WireSys K} (θ : (tags x v).Junction T)
  (σ : ∀ i, (tags (x' i) (v' i)).Spec (T i))

/-- Agreement of signed markers through wash. No assertion that either σ
or a raw Year view turns all cuts into a valid junction. -/
structure Meets : Prop where
  hi (g) : θ.rel (c.hi v g) (fun i => (σ i).sp ((c' i).hi (v' i) g))
  lo (g) : θ.rel (c.lo v g) (fun i => (σ i).sp ((c' i).lo (v' i) g))

variable {c v c' v' θ σ}

private theorem spectator (h : θ.Valid U)
    {Y : K} {q : (tags x v).pred Y} {q' : ∀ i, (tags (x' i) (v' i)).pred Y}
    (hq : θ.rel q (fun i => (σ i).sp (q' i))) (X : K) :
    θ.rel ((tags x v).ten.lcyl X q)
      (fun i => (σ i).sp ((tags (x' i) (v' i)).ten.lcyl X (q' i))) := by
  simp only [Spec.sp_lcyl]
  exact h.map _ (h.cyl _ hq)

theorem Meets.spectator_hi (m : c.Meets v c' v' θ σ) (h : θ.Valid U)
    (X : K) (g) :
    θ.rel ((tagPort x v).tag (c.floor v X g).hi) (fun i => (σ i).sp
      ((tagPort (x' i) (v' i)).tag ((c' i).floor (v' i) X g).hi)) := by
  simp only [floor_hi]
  exact spectator h (m.hi g) X

theorem Meets.spectator_lo (m : c.Meets v c' v' θ σ) (h : θ.Valid U)
    (X : K) (g) :
    θ.rel ((tagPort x v).tag (c.floor v X g).lo) (fun i => (σ i).sp
      ((tagPort (x' i) (v' i)).tag ((c' i).floor (v' i) X g).lo)) := by
  simp only [floor_lo]
  exact spectator h (m.lo g) X

theorem Meets.roof (m : c.Meets v c' v' θ σ) (h : θ.Valid U) (u w) :
    θ.rel (c.roof v u w) (fun i => (σ i).sp ((c' i).roof (v' i) u w)) := by
  unfold Carrier.roof
  exact h.congr (h.pre bip.snd (spectator h (m.hi _) _)) (Eventually.of_forall fun i =>
    ((σ i).sp_pre_of_split _ bip.inr (bip.inr_snd _ _) _).symm)

variable {f : x.entry a u w}
  {r : ∀ i, (tags (x' i) (v' i)).pred (chest H u w)}

theorem Meets.pick (m : c.Meets v c' v' θ σ) (h : θ.Valid U)
    (hr : θ.rel (c.send v f) (fun i => (σ i).sp (r i))) :
    θ.rel (c.flag v f) (fun i => (σ i).sp ((c' i).pick (v' i) (r i))) :=
  span h σ (c.compl v) (c.flag_le v f) hr (m.roof h ..)

/-- Compression clause. On EP the bound is a per-year equality; on slot
take σ₀ an admissible EP reading via the order lemma applied to
`cash`. In both applications `q i` is the range of a read arrow. -/
theorem Meets.receive (m : c.Meets v c' v' θ σ) (h : θ.Valid U)
    (hr : θ.rel (c.send v f) (fun i => (σ i).sp (r i)))
    {q : ∀ i, (T i).pred (chest H u w)}
    (hle : ∀ᶠ i in U.f, q i ≤ (σ i).sp ((c' i).pick (v' i) (r i)))
    {T₀ : I → WireSys K} {θ₀ : (tags x v).Junction T₀} (h₀ : θ₀.Valid U)
    {σ₀ : ∀ i, (tags (x' i) (v' i)).Spec (T₀ i)}
    (m₀ : c.Meets v c' v' θ₀ σ₀)
    (hr₀ : θ₀.rel (c.send v f) (fun i => (σ₀ i).sp (r i)))
    (bound : ∀ᶠ i in U.f,
      rk ((T₀ i).map bip.fst ((σ₀ i).sp ((c' i).pick (v' i) (r i)))) ≤
      rk ((T i).map bip.fst (q i))) :
    θ.rel (c.flag v f) q :=
  hit h (m.pick h hr) hle bip.fst (c.rk_flag v f) h₀ (m₀.pick h₀ hr₀) bound

end

end Carrier

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus
