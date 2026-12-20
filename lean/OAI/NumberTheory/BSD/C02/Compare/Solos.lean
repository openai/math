module

public import OAI.NumberTheory.BSD.C02.Compare.Show
public import OAI.NumberTheory.BSD.C02.Compare.EmitPattern
public import OAI.NumberTheory.BSD.C02.LA.Covers
public import OAI.NumberTheory.BSD.C02.Courier.API
import OAI.NumberTheory.BSD.C02.Compare.Chorus
import OAI.NumberTheory.HeckeWeil.T.Width.Basic

/-!
# Staff and box pads

The two LA Notes with fees, as pads (the chip factors
in the pressure comparison).

Each staff chip is just two records at the endpoints of a stem
over its wall (centering bonus removed); explicit elementary rent.
No stamps in this case.

Each box chip, after also removing the centering bonus, is
accounted for by one stamp occurrence; thus one stamp for the
whole box note at all levels. Its rent scales in market average to
the prescribed baseline, by exactly the same compatibility of finite
chips and pressure bells (Displays) with an additional record at
center. The height range in Displays suffices since we required the
height fit (`Ok`) for the pad calculation (and fixed k and l will
eventually ensure fits).

* `Staff.encodes`, `Staff.good`: prescribed dilation normalized
  as a staff pad.
* `Solo.encodes`, `Solo.good`: likewise for box pad, for a `Bud`
  satisfying Displays and with roomy modulus for all places.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C02.Rehearsal

open Filter Topology Wisp Mill
open scoped RankCircuits NumberField Classical

variable {B : Bench}

theorem mk_kronPi {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]
    {α : ι → Type} (x : (i : ι) → Silk Arena2 (α i → K)) :
    mk (Silk.kronPi x) = ∏ i, (mk (x i)).pull (· i) := by
  simp only [pull, map_mk, prod_mk]
  rfl

abbrev zone (B : Bench) (n : ℕ+) := B.grid.rep n
abbrev depth {n : ℕ+} (i : zone B n) := (B.grid n).d i.2.1
def shrink (B : Bench) (n : ℕ+) (z : ℝ) := z / B.fuel n

abbrev roll (B : Bench) (A : Row ℕ+) (n : ℕ+) := B.grid.batch A n (batches n)

/-- The actual Duo ray is repetition with shrinking factor. -/
lemma encodes_notes {A : Row ℕ+}
    (x : ∀ v : B.V, Note v.val.1 A)
    (v : B.V) (l : Gear) (t : Time) (z : ℝ) :
    Encodes ((Duo.ofNotes B x).getLeft v l t z)
      (∏ i : zone B t.n,
        (mk ((x v t.n (depth i) t.t).dilate (shrink B t.n z))).pull (· i)) := by
  unfold Duo.getLeft Duo.ofNotes Note.stream
  rw [← Silk.spit_dilate, Note.dilate_play, mul_one, Note.play, Note.batch,
    Silk.dilate_kronPi, ← mk_kronPi]
  exact .self _

namespace Staff

/-- A pair of endpoints for two copies of the chip letter. -/
structure Stem where
  a : Arena2
  b : Arena2

namespace Stem
variable (s : Stem)

def sig (K : Type) [Field K] (A : Slot) (d : ℝ) : Signal K A :=
  record K (d • s.a) A * record K (d • s.b) A

def ticket (A : Slot) : ℝ :=
  HeckeWeil.T.width {s.a,s.b,(0:Arena2)} * Real.log (Fintype.card A)

variable {K : Type} [Field K] (A : Slot)
variable {c : HeckeWeil.T.Tariff K} [Dry c] (P : HeckeWeil.T.Price Arena2 c)

lemma cost (d) (hd : 0 < d) : (s.sig K A d).cap.cost P = ↑(d * s.ticket A) := by
  have h := HeckeWeil.T.Width.smul d {s.a,s.b,(0:Arena2)}
  simp only [Finset.image_insert, Finset.image_singleton, smul_zero, abs_of_pos hd] at h
  rw [sig, cost_cap_records, h, mul_assoc, ticket]

lemma slide : Slide P (s.sig K A) := by
  refine slide_of ?_ (Straight.linear (s.ticket A)) (s.cost A P)
  have h := Deform.dilate (record K s.a A * record K s.b A)
  unfold sig
  simpa only [dilate_mul, dilate_record] using h

end Stem

variable (B : Bench) (A : Row ℕ+)

def tip (z : ℝ) {n} (i : zone B n) : Arena2 :=
  shrink B n z • vert (n * 1 / (depth i : ℝ))

def unit (z : ℝ) (v : B.V) {n} (i : zone B n) : Signal (B.K v) (A n) :=
  record _ 0 _ * record _ (tip B z i) _

def stem (z J : ℝ) {n} (i : zone B n) : Stem :=
  ⟨wall (J^6), J^5 • tip B z i + wall (J^6)⟩

variable (z : ℝ)

lemma stem_unit (J k) (v : B.V) {n} (i : zone B n) :
    (stem B z J i).sig (B.K v) (A n) k =
      ((unit B A z v i).dilate (k * J^5)).send (· + wall (k * J^6)) := by
  simp only [stem, Stem.sig, unit, dilate_mul, send_mul, dilate_record,
    send_record, smul_zero, zero_add, smul_add, smul_smul, ← map_smul, smul_eq_mul]

lemma echo_unit (v : B.V) {n} (i : zone B n) (t : ℕ+) :
    (mk ((Note.staff v.val.1 A 1 n (depth i) t).dilate
      (shrink B n z))).Echo (unit B A z v i) := by
  simp only [Note.staff, Silk.staff, Silk.dilate_bonus, Silk.dilate_prod, Silk.dilate_record,
    smul_zero, ← bonus_mk]
  rw [unit, tip, record, atom, record, atom, mul_mk]
  exact Echo.symm ⟨_,rfl⟩

@[implicit_reducible]
def pad : Pad B where
  list := .empty _
  row := roll B A
  unit v t := ∏ i : zone B t.n, (unit B A z v i).pull (· i)
  part J _ d v t := ∏ i : zone B t.n, ((stem B z J i).sig (B.K v) (A t.n) d).pull (· i)
  cfg g := ∑ i : zone B g.n, (Config.record (g.peg (stem B z g.J i).a) (· i) +
                               Config.record (g.peg (stem B z g.J i).b) (· i))
  sym _ i := Empty.elim i
  bg g _ := ∑ i : zone B g.n, (stem B z g.J i).ticket (A g.n)

theorem encodes (v : B.V) (l : Gear) (t : Time) :
    Encodes ((Duo.ofNotes B (fun v => Note.staff v.val.1 A 1)).getLeft v l t z)
      ((pad B A z).unit v t) :=
  (encodes_notes ..).echo (.prod fun _ => (echo_unit ..).pull _)

theorem fee : (pad B A z).fee = 0 := SetList.fee_empty

lemma rent (g : Stage B) (k l) (v : B.V) (t)
    (P : HeckeWeil.T.Price Arena2 (B.tariff v l ⟨g.n,t⟩)) :
    ((pad B A z).cell g k v t).rent P = (pad B A z).bg g t := by
  rw [Pad.cell]
  dsimp [pad]
  rw [rent_pi (A := roll B A g.n) (D := fun _ => A g.n)
        (f := fun i a => a i) Function.bijective_id (fun i =>
          ((stem B z g.J i).slide (A g.n) P).live 1 one_pos)]
  refine Finset.sum_congr rfl fun i _ => real_eq P ?_
  rw [Stem.cost _ _ _ _ one_pos, one_mul]

theorem good [Timbre] [Chime.API] : (pad B A z).Good where
  diagonal J k v t := by
    simp only [pad, dilate_prod, send_prod, dilate_pull, send_pull, stem_unit]
  slide _ _ _ t _ P :=
    Slide.pi (A := roll B A t.n) (D := fun _ => A t.n)
      (f := fun i a => a i) Function.bijective_id (fun _ => Stem.slide _ _ P)
  final _ := by
    simp only [pad, Config.final_sum, Config.final_add, Config.final_record, and_self, implies_true]
  charge _ _ := by
    simp only [pad, map_sum, map_add, Config.charge_record, add_zero, Finset.sum_const_zero]
  sep _ _ _ h _ := by
    simp only [pad, same_sum, Config.same_add, Config.same_record] at h
    exact funext fun i => (h i (Finset.mem_univ _)).1
  fits _ i := Empty.elim i
  bell g k l _ _ v := by
    unfold Pad.cell
    simp only [Pad.tokens, pad, Fintype.prod_empty, mul_one]
    refine (g.raise_prod l v Finset.univ (fun (i : zone B g.n) _ =>
      ((stem B z g.J i).sig (B.K v) (A g.n) 1).pull (fun a : roll B A g.n => a i))).trans ?_
    simp only [Stem.sig, one_smul, Stage.raise_pull, Stage.raise_mul, Stage.raise_record,
      map_add, map_sum, Config.scale_record, map_mul, Bell.pull_record,
      Function.id_comp, Stage.loc_atScale, enc_sum, enc_add, enc_record]
  rent g k l _ _ v S M := by
    simp only [rent, RankCircuits.Mean.const, sub_self, mul_zero]
    rw [show (pad B A z).list = .empty B from rfl, SetList.base_empty]
    exact tendsto_const_nhds

end Staff

/-! ## Box pad -/

open Angle (Stamp)

/-- One box script, at a positive dilation. -/
structure Solo (B : Bench) [Timbre] where
  make ::
  t : Target B.F B.size
  N : Modulus
  room (v : B.V) : Bud.Room t N v
  bud : Bud t
  displays : bud.Displays (fun C => C.run)
  xi : ℝ
  pos : 0 < xi

namespace Solo
variable [Timbre] (p : Solo B)

open NumberField

@[implicit_reducible]
def stamp : Stamp B.F B.size where
  t := p.t
  emb := (NF.inclusion p.t.le).toRingHom.comp p.t.σ.toRingEquiv.toRingHom
  basis := ⟨.of p.t.F.Ix, RingOfIntegers.basis p.t.F⟩
  N := p.N
  order := Bud.order p.t
  xi := p.xi

lemma good_stamp : p.stamp.Good B.S where
  pos := p.pos
  dvd v hv := .of_forall (p.room ⟨v,hv⟩)
  tendsto := by
    -- Same as Tent/Rays
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun n : ℕ+ => p.t.B.h + 1/n) divF _ by
        simpa [stamp] using (tendsto_real.const_div_atTop 1).const_add p.t.B.h) ?_ ?_
    · intro n
      exact (le_div_iff₀' (by positivity)).mpr (Nat.le_ceil _)
    · intro n
      have h : 0 ≤ n * p.t.B.h := mul_nonneg (by positivity) p.t.B.pos.le
      refine (div_le_div_of_nonneg_right (Nat.ceil_lt_add_one h).le (by positivity)).trans ?_
      exact le_of_eq (by field_simp)

/-! ## One chip -/

abbrev letterChip (n) := Bud.row p.t p.N n

/-- Undo centering score, then shrink. -/
abbrev unitChip (v : B.V) (n d t : ℕ+) : Silk Arena2 (p.letterChip n → B.K v) :=
  ((p.bud.chip p.N v n d t).bonus (-Bud.bonus p.t n d 1)).dilate (shrink B n p.xi)

/-- Single-chip contribution. -/
abbrev slab (J k : ℝ) (v : B.V) (n d t : ℕ+) :=
  ((p.unitChip v n d t).dilate (k * J^5)).send (· + wall (k * J^6))

lemma echo_unit (v : B.V) (n d t : ℕ+) :
    (mk ((p.bud.chip p.N v n d t).dilate (shrink B n p.xi))).Echo (mk (p.unitChip v n d t)) := by
  rw [unitChip, Silk.dilate_bonus, ← bonus_mk]
  exact ⟨_,rfl⟩

lemma live (J k) (v : B.V) (n d t : ℕ+) :
    (cap (A := p.letterChip n) (mk (p.slab J k v n d t))).Live := by
  apply Live.cap
  have free : (p.slab J k v n d t).Free := (p.bud.fits p.N v).free n d t
  obtain ⟨a⟩ := (p.letterChip n).ne
  obtain ⟨i,hi⟩ := free.exists_one a
  rw [Live, values_mk]
  exact ⟨_,⟨i,rfl⟩, fun h => one_ne_zero (hi.symm.trans (congrFun h a))⟩

section
variable (g : Stage B) (k : ℝ) (l : Gear)

abbrev height := g.height k l p.stamp
abbrev site := g.atScale l (wall (k * g.J ^ 6))

lemma height_pos (hk : 0 < k) : 0 < p.height g k l :=
  div_pos (mul_pos (mul_pos hk (pow_pos g.pos _)) p.pos) l.prop

lemma frame (v : B.V) (d t : ℕ+) :
    g.raiseSilk l v (p.slab g.J k v g.n d t) =
      (p.bud.frame p.N v g.n d (p.height g k l) g.R (site g k l) t).bonus
        (-Bud.bonus p.t g.n d (p.height g k l)) := by
  have h : p.height g k l = g.s l * (k * g.J^5 * shrink B g.n p.xi) := by
    have := B.fuel_pos g.n
    simp only [height, Stage.height, Stage.L, Stage.s, stamp, shrink]
    field_simp
  have b (z : ℝ) : -Bud.bonus p.t g.n d z = z * -Bud.bonus p.t g.n d 1 := by unfold Bud.bonus; ring
  rw [b, Stage.raiseSilk, slab, unitChip, Silk.dilate_dilate, Silk.dilate_bonus,
    Silk.send_bonus, Silk.send_bonus, Silk.scale_bonus, ← mul_assoc, ← h]
  congr 1
  simp only [Bud.frame, Silk.dilate, Silk.send_scale, Silk.send_send, Silk.scale_scale, h]
  congr 2
  ext1 x
  simp only [Function.comp_apply, Stage.atScale, Stage.set, map_add, add_assoc,
    smul_add, map_smul, smul_smul, site]

abbrev sym (n) := Bud.sym p.t p.N n

lemma mark (v : B.V) (j : g.Occ p.stamp) :
    (g.mark k l p.stamp j).cart (p.stamp.color v) (p.sym g.n) (p.stamp.order g.n) =
      Bud.cart p.t p.N v g.n (p.stamp.d j) (p.height g k l) g.R (site g k l) := by
  have e : k * p.stamp.T g.n g.L l = g.n * p.height g k l := by
    unfold height Stage.height Stamp.T
    ring
  rw [Stage.mark, Stamp.mark, Mail.cart, e, ← Stage.set_wall]
  rfl

lemma token (v : B.V) (j : g.Occ p.stamp)
    (hk : 0 < k) (ok : p.height g k l ≤ g.n) :
    g.raise l v (fun t => mk (p.slab g.J k v g.n (p.stamp.d j) t)) =
      g.token k l v p.stamp j (p.sym g.n) := by
  simp only [Stage.raise_mk, p.frame, Silk.bell_bonus]
  rw [p.displays _ _ _ _ _ (p.height_pos g k l hk).le ok, Stage.token, p.mark,
    mul_assoc, ← Bell.cash_add, add_neg_cancel, Bell.cash_zero, mul_one]

abbrev pack (j : g.Occ p.stamp) : Mail :=
  (g.mark k l p.stamp j).join (.hold (g.atScale l 0))

abbrev cart (v : B.V) (j : g.Occ p.stamp) :=
  (p.pack g k l j).cart (p.stamp.color v) (p.sym g.n) (p.stamp.order g.n)

variable (v : B.V)

lemma base_cost [CourierAPI] (M : Bell.Market v.val.1) (j : g.Occ p.stamp) :
    M.cost (p.cart g k l v j).run = g.base k l v p.stamp j := by
  rw [Stage.base, Stamp.baseline, Mail.billAt, ← Stage.center_scaled]
  exact CourierAPI.cost_mail (p.stamp.shellSet_shell j g.R v.val.1) M
    (p.stamp.color v) (p.N.pos _) (p.room v g.n) (Bud.full p.t p.N g.n)
    (show (p.pack g k l j).On _ from ⟨p.stamp.mark_on .., trivial⟩)

variable [RunFacts]

lemma hold (x) :
    (BSD.C02.hold v.val.1 x (p.sym g.n)).run = Bell.record v.val.1 id (loc x) := by
  rw [Cart.run_hold, Bell.record_congr _ _ (g := id)]
  exact fun _ _ => (Bud.full p.t p.N g.n).inj.eq_iff

lemma raise_cap (j : g.Occ p.stamp) (hk : 0 < k) (ok : p.height g k l ≤ g.n) :
    g.raise l v (fun t =>
      mk (p.slab g.J k v g.n (p.stamp.d j) t) *
        record _ 0 (p.letterChip g.n)) = (p.cart g k l v j).run := by
  rw [Stage.raise_mul, p.token g k l v j hk ok, Stage.raise_record, cart, pack, Mail.cart,
      Mail.cart, Cart.run_add, p.hold]
  rfl

variable [Chime.API] [CourierAPI]

lemma safe (j : g.Occ p.stamp) : (p.cart g k l v j).run.Safe := by
  refine ⟨?_, CourierAPI.upper _⟩
  refine (Bell.safe_id_record v.val.1 (p.letterChip g.n) (loc (g.atScale l 0))).lower.mono ?_
  rw [← p.hold g v, cart, pack, Mail.cart, Mail.cart, Cart.run_add]
  exact le_mul_of_one_le_left' (Cart.stock _).pos

lemma rent_slab (j : g.Occ p.stamp) (hk : 0 < k) (ok : p.height g k l ≤ g.n)
    (S : Stock B) (M : Bell.Market v.val.1) :
    Tendsto (fun t => g.s l * (M.mean t).avg (fun P =>
      rent (A := p.letterChip g.n) (mk (p.slab g.J k v g.n (p.stamp.d j) t))
        (g.quote l v S t P))) divF (𝓝 (g.base k l v p.stamp j)) := by
  rw [← p.base_cost g k l v M j, ← p.raise_cap g k l v j hk ok]
  exact g.heard l v S M _ ((p.raise_cap g k l v j hk ok).symm ▸ p.safe g k l v j)

end

/-! ## All chips together -/

abbrev ix (n) := p.stamp.Occ B.grid n
abbrev reg := p.t.lab p.N
abbrev row := roll B (letter p.reg)

def look {n} (j : p.ix n) (x : p.row n) : p.letterChip n :=
  (Bud.pack p.t p.N n).symm (x j.1) j.2

lemma look_bij (n) : Function.Bijective (fun x (j : p.ix n) => p.look j x) :=
  ((Equiv.piCongrRight (fun _ : zone B n => (Bud.pack p.t p.N n).symm)).trans
    (Equiv.curry ..).symm).bijective

@[implicit_reducible] def list : SetList B where
  Ix := Unit
  stamp _ := p.stamp
  good _ := p.good_stamp

@[implicit_reducible] def pad : Pad B where
  row := p.row
  list := p.list
  unit v t := ∏ j : p.ix t.n,
    (mk (p.unitChip v t.n (p.stamp.d j) t.t)).pull (p.look j)
  part J k _ v t := ∏ j : p.ix t.n,
    (mk (p.slab J k v t.n (p.stamp.d j) t.t)).pull (p.look j)
  cfg _ := 0
  sym g _ j := p.sym g.n ∘ p.look j
  bg _ _ := 0

lemma fee : p.pad.fee = p.xi * p.t.price B.C p.N.w :=
  Fintype.sum_unique (fun _ : Unit => p.stamp.fee B.C)

lemma diagonal (J k v t) :
    p.pad.part J k k v t =
      ((p.pad.unit v t).dilate (k * J^5)).send (· + wall (k * J^6)) := by
  simp only [pad, slab, dilate_prod, send_prod, dilate_pull, send_pull, dilate_mk, send_mk]

lemma unwrap (v : B.V) (n d t : ℕ+) (r : ℝ) :
    mk (((p.bud.X p.N v n d t).dilate r)) =
      (∏ j, (mk ((p.bud.chip p.N v n d t).dilate r)).pull (· j)).pull
        (Bud.pack p.t p.N n).symm := by
  rw [← mk_kronPi, ← Silk.dilate_kronPi, pull, map_mk]
  rfl

theorem encodes (v : B.V) (l : Gear) (t : Time) :
    Encodes ((Duo.X B p.bud p.N).getLeft v l t p.xi)
      (p.pad.unit v t) := by
  have e : p.pad.unit v t =
      ∏ i : zone B t.n, ∏ j : p.t.X t.n,
        (mk (p.unitChip v t.n (depth i) t.t)).pull (p.look (i,j)) :=
    Fintype.prod_prod_type (α₁ := zone B t.n) (α₂ := p.t.X t.n) _
  rw [e]
  refine (encodes_notes ..).echo ?_
  simp only [p.unwrap, pull_prod, pull_pull]
  exact .prod fun _ => .prod fun _ => (p.echo_unit ..).pull _

lemma slide (J k) {v : B.V} {l : Gear} {t : Time}
    (P : HeckeWeil.T.Price Arena2 (B.tariff v l t)) :
    Slide P (fun d => p.pad.part J k d v t) :=
  Slide.pi (A := p.row t.n) (D := fun _ => p.letterChip t.n) (f := p.look)
    (p.look_bij t.n) (fun _ => .const (p.live ..))

lemma rent (g : Stage B) (k l) (v : B.V) (t)
    (P : HeckeWeil.T.Price Arena2 (B.tariff v l ⟨g.n,t⟩)) :
    (p.pad.cell g k v t).rent P =
      ∑ j : g.Occ p.stamp, Wisp.rent (mk (p.slab g.J k v g.n (p.stamp.d j) t)) P :=
  rent_pi (p.look_bij _) (fun _ => p.live ..)

lemma base_pad (g k l v) :
    p.pad.list.base g k l v = ∑ j, g.base k l v p.stamp j :=
  Fintype.sum_unique (fun _ : Unit => ∑ j, g.base k l v p.stamp j)

lemma tokens_pad (g k l v) :
    p.pad.tokens g k l v =
      ∏ j, g.token k l v p.stamp j (p.sym g.n ∘ p.look j) :=
  Fintype.prod_unique (fun _ : Unit => ∏ j, g.token k l v p.stamp j (p.sym g.n ∘ p.look j))

variable [RunFacts] [Chime.API] [CourierAPI]

theorem good : p.pad.Good where
  diagonal := p.diagonal
  slide _ _ _ _ _ := p.slide _ _
  final _ := Config.final_zero
  charge _ _ := map_zero _
  sep g _ _ _ h :=
    (p.look_bij _).injective (funext fun j => (Bud.full p.t p.N g.n).inj (h () j))
  fits _ _ j := Pad.fit_pull (Bud.full ..).fits (p.look j)
  bell g k l hk ok v := by
    rw [p.tokens_pad, show p.pad.cfg g = 0 from rfl, map_zero, enc_zero, one_mul]
    refine (g.raise_prod l v Finset.univ (fun (j : g.Occ p.stamp) t =>
      (mk (p.slab g.J k v g.n (p.stamp.d j) t)).pull (p.look j))).trans ?_
    simp only [Stage.raise_pull, fun j => p.token g k l v j hk (ok ()), Stage.pull_token]
  rent g k l hk ok v S M := by
    rw [p.base_pad]
    simp only [p.rent, show p.pad.bg g = fun _ => 0 from rfl, sub_zero,
      RankCircuits.Mean.sum, Finset.mul_sum]
    exact tendsto_finsetSum _ (fun j _ => p.rent_slab g k l v j hk (ok ()) S M)

end Solo
end OAI.NumberTheory.BSD.C02.Rehearsal
