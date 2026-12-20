module

public import OAI.NumberTheory.BSD.C02.Transfer.API
public import OAI.NumberTheory.BSD.C02.Pair.API
public import OAI.NumberTheory.BSD.C02.Spray.API
public import OAI.NumberTheory.BSD.C02.Extremal.API
public import OAI.NumberTheory.BSD.C02.Contact.Monotone
import OAI.NumberTheory.BSD.C02.Transfer.Pattern
import OAI.NumberTheory.BSD.C02.Fixed.Backdrop
import OAI.NumberTheory.BSD.C02.Mark.Basic
import OAI.NumberTheory.BSD.C02.Backup.Web
import OAI.NumberTheory.BSD.C02.Compare.PathOps
import OAI.NumberTheory.HeckeWeil.T.Scored
import OAI.NumberTheory.HeckeWeil.T.Width.Hub

noncomputable section

namespace OAI.NumberTheory.BSD.C02.Transfer

open Filter Topology RankCircuits HeckeWeil.AR

variable {B : Bench} {R : Run B} {D : Catalog Arena2} {reg : Registry D}
variable {A : Slot}

section comb

variable {I : Type 1} {K : Type} [Field K] [CharZero K]
  {C : Canvas I K} [C.toAtmos.Air] (c : Coda C D)

lemma clean_point (r : Rack D) (x : CT A r.slot) (z : Comb ℤ (A * r.slot))
    (hl : x ≤ z.toCT) (hr : z.toCT ≤ x) :
    c.pt r x = c.point r (columnMist r z C) :=
  show c.pt r x = c.pt r z.toCT from le_antisymm (c.pt_mono r hl) (c.pt_mono r hr)

end comb

abbrev valCT (s : Stack R D) (ω : Leaf R) (r : Rack D) (x : CT A r.slot) :=
  len ((s ω).pt r x)

namespace Casting.Crowned

variable [SprayerAPI] [HeckeWeil.T.Price.ScoreRules]

section common

variable {k : Casting R reg} {s : Stack R D} (hs : k.Crowned s)

include hs

private lemma limit (ω : Leaf R) (r : Rack D) (x : CT A r.slot) (z : Comb ℤ (A * r.slot))
    (hl : x ≤ z.toCT) (hr : z.toCT ≤ x) :
    Tendsto (fun a : Gear => net reg a.val r z a.2) far (𝓝 (valCT s ω r x)) := by
  rw [valCT, clean_point (s ω) r x z hl hr, ← outer_far ω.2.2.2]
  apply tendsto_map'_iff.mpr
  obtain ⟨b, hb, h⟩ := z.toCT.exists_abs_score_le
  have := leaf_air ω
  exact tendsto_diagonal (outer ω) (k.branch ω) _ (fun m => m.1.2) (k.branch_track ω)
    (fun m _ _ _ => (k.branch_track ω m).sharp.toSound.match_eq)
    (outer_top ω) (s ω) (hs ω) r z hb (z.toCT.compare _ b h)
    (fun _ => z.toCT.compare _ b h)

lemma common_val (r : Rack D) (x : CT A r.slot) (ω ω' : Leaf R) :
    valCT s ω r x = valCT s ω' r x := by
  obtain ⟨z, hl, hr⟩ := x.unimod
  exact tendsto_nhds_unique (limit hs ω r x z hl hr) (limit hs ω' r x z hl hr)

end common

end Casting.Crowned

variable {f : Sep.Schedule}

/-- Choose one cleaned tensor for each desired contact. -/
def contacts (w : Store f) : Pin.Family w.cat :=
  fun e => ⟨w.A e, (w.P e).unimod.choose⟩

namespace Casting.Crowned

variable {w : Store f} {book : Registry w.cat} {k : Casting R book} {s : Stack R w.cat}

lemma plate [SprayerAPI] [HeckeWeil.T.Price.ScoreRules] [Contact.VolumeLimitAPI]
    [Contact.HubAPI] (hs : k.Crowned s)
    {P : Basecoat} (tune : R.Tuned P.base)
    (life : book.Life P.base (contacts w)) (ω : Leaf R) :
    ∃ off, w.Plate P.wide off (fun r _ x => valCT s ω r x) := by
  -- To see how the registry rates compare to ordinary prices,
  -- we may inspect any one sample.
  obtain ⟨m⟩ := R.allMean.nonempty
  let C := R.canvases (ratioGear 0) m
  have hc : C.Tuned P.base := tune _ _ _
  have hp := fun a => k.track root a m
  let off r := limUnder far (fun a : Gear => book.fee a.val r)
  have t r : Tendsto (fun a : Gear => book.fee a.val r) far (𝓝 (off r)) :=
    Mean.Bounded.tendsto_limUnder ⟨book.slack r, fun a => (hp a).fee_bd r⟩ _
  have diagonal (r) {A : Slot} (x : CT A r.slot) (z : Comb ℤ (A * r.slot))
      (hl : x ≤ z.toCT) (hr : z.toCT ≤ x) :
      Tendsto (fun a : Gear => book.rate a.val (wallPark r z a.2))
        far (𝓝 (valCT s ω r x + off r)) := by
    simpa [net] using (limit hs ω r x z hl hr).add (t r)
  refine ⟨off, ?_, ?_, ?_⟩
  · intro r r'
    apply tendsto_nhds_unique (t (r*r'))
    apply ((t r).add (t r')).congr
    intro a
    have eq := (hp a).sharp.toSound.fee_mul r r'
    rw [(hp a).fee, (hp a).fee, (hp a).fee, ← map_add, Cost.real_inj] at eq
    exact eq.symm
  · intro r h same A x
    obtain ⟨z, hl, hr⟩ := x.unimod
    obtain ⟨F, tf, g⟩ := CT.orig_park P r h same x z hl hr
    apply le_of_tendsto_of_tendsto' (tf.comp far_tendsto) (diagonal r x z hl hr)
    intro a
    have e := (hp a).sharp.dom ((wallPark r z a.2).tile _ _)
    rw [(hp a).park, g a.2 C hc, WithBot.coe_le_coe, Cost.real_le_real] at e
    exact le_of_add_le_add_left e
  · intro e
    let r := w.single e
    let z := (w.P e).unimod.choose
    obtain ⟨hl, hr⟩ := (w.P e).unimod.choose_spec
    obtain ⟨F, tf, g⟩ := CT.orig_park P r _ (w.same_single e) (w.P e) z hl hr
    apply le_of_tendsto_of_tendsto' (diagonal r (w.P e) z hl hr) (tf.comp far_tendsto)
    intro a
    have E := (life.contact a.2 hc (hp a) e).trans (g a.2 C hc)
    rw [(hp a).park, WithBot.coe_eq_coe, Cost.real_inj] at E
    exact (add_left_cancel E).le

end Casting.Crowned
end OAI.NumberTheory.BSD.C02.Transfer

end

/-!
## Transfer for fixed rational tensors

The source in the desired comparison is the product of a vowed ray
and a free test ray. This is still vowed (use closure). Further,
the target is a product of a second test at time one and a fixed
comparison tensor. Its valuation is sample-independent by additivity
and the common valuations of both factors. Clean up the fixed tensor
to get a genuine pattern with exactly these source and target points;
this does not change any of the points, by order sandwiching.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.C02.Transfer

open HeckeWeil.AR
open scoped RankCircuits

variable {B : Bench} {R : Run B} {P : Album B} {D : Catalog Arena2}

section shoe

variable (s : Shoe R D)

def target (r : Rack D) {A : Row Time} (m : Reed (A * r.slot.row)) (ω : s.mesh.Ω) :
    s.web ω r A :=
  (s.coda ω).point r ((s.trial ω).reed m)

/-- The intermediate comparison. Needs the common valuation hypothesized
in the reading experiment. -/
def MatchesPatterns (s : Shoe R D) (P : Album B) : Prop :=
  ∀ {r : Rack D} (p : Pattern P r),
    (∀ ω ω', len (target s r p.reed ω) = len (target s r p.reed ω')) →
    s.mesh.Compare (fun ω =>
      -rayPair (fun t => (s.web ω).pad r (s.trail p.duo ω t))
        (target s r p.reed ω)) p.fee

variable {A K G : Row Time}

lemma source_eq (r : Rack D) (x : Duo B A) (k : Duo B (K*G))
    (hx : x.Realized R) (hk : k.Realized R) (hp : (x.prod k).Realized R)
    (ω : s.mesh.Ω) (t : ℝ) :
    Assign.source (s.web ω) r (s.trail x ω t) (s.trail k ω t) =
      (s.web ω).pad r (s.trail ((x.prod k).reix (Row.prodAssoc A K G).symm) ω t) := by
  rw [Assign.source]
  apply congrArg
  unfold Shoe.trail
  rw [WOps.pull_reindex, WOps.pull_ltensor,
    Trial.path_reix _ _ hp, Trial.path_prod _ _ hx hk]

lemma target_eq (r : Rack D) {G : Slot}
    (m : Reed A) (hm : (m.duo B).Realized R)
    (y : CT G r.slot) (z : Comb ℤ (G * r.slot)) (hl : y ≤ z.toCT) (hr : z.toCT ≤ y)
    (ω : s.mesh.Ω) :
    target s r (tandem m z) ω =
      (s.web ω).ltensor (s.trail (m.duo B) ω 1) (s.pt r y ω) := by
  rw [target, tandem_point _ _ _ _ _ hm ((s.coda ω).gen_card r z.toCT),
    ← clean_point (s.coda ω) r y z hl hr,
    WOps.pull_ltensor]

lemma comparison (close : P.Close) (valid : P.Valid R)
    (common : s.LenBase) (patterns : MatchesPatterns s P) :
    Assign.Comparison s.web slimRoster s.base s.test (s.vow P) s.mesh.Compare := by
  rintro r A _ K G _ fee _ _ _ ⟨x, hx, rfl⟩ ⟨m, hm, rfl⟩ ⟨k, hk, rfl⟩ ⟨y, rfl⟩
  obtain ⟨z, hl, hr⟩ := y.unimod
  have plays : P.plays (x.prod (k.duo B)) fee := add_zero fee ▸ close.prod hx (close.free hk)
  have rz := valid (close.free hm)
  have src := source_eq s r x (k.duo B) (valid hx) (valid (close.free hk)) (valid plays)
  have dst := target_eq s r m rz y z hl hr
  simp only [src, ← dst]
  refine patterns {
    row := A*K.row*G.row
    duo := (x.prod (k.duo B)).reix (Row.prodAssoc A K.row G.row).symm
    fee := fee
    plays := close.reix _ plays
    reed := tandem m z
    neat := tandem_neat hm z
  } ?_
  intro ω ω'
  rw [dst, dst, RowWeb.len_ltensor, RowWeb.len_ltensor, common _ _ ω ω']
  exact congrArg (· + _) (rz.len_eq _ _ _ _ _)

end shoe

def finalShoe (s : Stack R D) : Shoe R D where
  mesh := tree R
  idx := leafIdx
  trial := leafTrial
  coda := s

variable [Registry.TransferAPI] [ShortenAPI] [PairAPI] [SprayerAPI] [RecoveryAPI] [MomentAPI]
  [Contact.VolumeLimitAPI] [Contact.HubAPI]

public theorem transferAPI : TransferAPI where
  shoe R P cold tune close valid comp _ w := by
    obtain ⟨book, life⟩ := Registry.TransferAPI.create cold.base (contacts w)
    obtain ⟨k, step⟩ := Casting.exists_stepped life tune comp
    obtain ⟨s, hs⟩ := k.crown
    have common : (finalShoe s).LenBase := fun r _ x => hs.common_val r x
    refine ⟨finalShoe s, ⟨common, fun ω => ⟨_, hs.plate tune life ω⟩⟩,
      comparison (finalShoe s) close valid common ?_⟩
    exact fun p => pattern_compare comp valid hs step p

end OAI.NumberTheory.BSD.C02.Transfer
