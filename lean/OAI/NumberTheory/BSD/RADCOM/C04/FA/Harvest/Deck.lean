module

public import OAI.NumberTheory.BSD.RADCOM.C04.FA.Harvest.Stock
import OAI.NumberTheory.BSD.RADCOM.C04.FA.Grant

/-! # Deck properties at padded widths -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.FA.Orchard.Stock

open Filter Sheet OAI.NumberTheory.HeckeWeil.AR
open scoped Topology

variable {V : Coh} [V.Zonal] {P : GoodSet} {E : Curve} [V.RRegular P]
variable {o : Orchard V P E} (S : o.Stock)
variable {A A' : HMat ℕ} {e f : TI} {v : QRow ℕ}
open Recovery

def deck (A : HMat ℕ) : Deck V E where
  fam := V.rf (S.obj A)
  cone v Q β B w := o.cone (A,w) v Q β B

lemma holds_deck (ha : Rich A) : o.Holds A (S.deck A).fam :=
  S.holds ha.rat

lemma deck_rank (ha : Rich A) (B) : (S.deck A).rank B = density A * B.mass := by
  rw [Deck.rank, (S.holds_deck ha).rho]

lemma tape_eq (ha : Rich A) (w) : (S.deck A).tape w = o.gen (A,w) :=
  congrArg V.η.ob ((S.holds_deck ha).obj w)

/-- Ready at box B. -/
structure Ready (A : HMat ℕ) (B : Box) (w : ℝ) : Prop where
  live : Live (A,w)
  le : B.mass ≤ w
  eval : o.Shows (A,w) (o.rootBits (A,w) B) ((S.deck A).fam.evalKer B w)

lemma ready (ha : Rich A) (B : Box) : ∀ᶠ w in atTop, S.Ready A B w := by
  filter_upwards [ha.live, eventually_ge_atTop B.mass, (S.holds_deck ha).eval ha B] with w hx hb he
  exact ⟨hx, hb, he ▸ o.shows_bare hx hb⟩


variable {B T U : Box} {w β : ℝ} {Q : E.Point KB}

lemma Ready.cone {S} (hb : Ready (o := o) S A B w) (hv : v.Primitive) (hq : Q ∈ E.labels)
    (hp : 0 < β) :
    o.Shows (A,w) (o.coneBits (A,w) v Q β B) ((S.deck A).cone v Q β B w) :=
  o.shows_cone hb.live hv hq hp hb.le

lemma Ready.tooth {S} (hb : Ready (o := o) S A B w) (ht : S.Ready A T w)
    (hv : v.Primitive) (hq : Q ∈ E.labels) (hp : 0 < β) :
    o.Shows (A,w) (o.rootBits (A,w) B ⊓ o.coneBits (A,w) v Q β T)
      ((S.deck A).tooth v Q β B T w) :=
  hb.eval.sup (ht.cone hv hq hp)

lemma profile (ha : Rich A) (hv : v.Primitive) (hq : Q ∈ E.labels) :
    (S.deck A).Profile v (extent A v) Q where
  reg T hp := by
    filter_upwards [S.ready ha T] with w ht
    rw [(S.holds_deck ha).obj]
    exact (ht.cone hv hq hp).reg
  ker T hp := by
    filter_upwards [S.ready ha T] with w ht
    apply ht.eval.le (ht.cone hv hq hp)
    filter_upwards [o.shoot_ripe ht.live hv] with i hi j
    exact ((hi j).cone hq).bare ht.le hp
  shrink {_} T U hp h := by
    filter_upwards [S.ready ha T, S.ready ha U] with w ht hu
    apply (hu.cone hv hq hp).le (ht.cone hv hq hp)
    filter_upwards [o.shoot_ripe ht.live hv] with i hi j
    exact ((hi j).cone hq).mono hu.le hp h

  length {_} B T hp h := by
    filter_upwards [S.ready ha B, S.ready ha T] with w hb ht
    rw [S.tape_eq ha, S.deck_rank ha]
    apply (hb.tooth ht hv hq hp).codim hb.live.allowed
    filter_upwards [o.shoot_ripe ht.live hv] with i hi j
    rw [← mul_assoc, ← mul_assoc]
    exact ((hi j).cone hq).length hb.le ht.le hp h
  compare {_} _ B T U hp hp' h h' g := by
    filter_upwards [S.ready ha B, S.ready ha T, S.ready ha U] with w hb ht hu
    apply (hb.tooth hu hv hq hp').le (hb.tooth ht hv hq hp)
    filter_upwards [o.shoot_ripe ht.live hv] with i hi j
    exact ((hi j).cone hq).compare hb.le ht.le hu.le hp hp' h h' g
  escape {_} _ B T U hp hp' h h' g := by
    filter_upwards [S.ready ha B, S.ready ha T, S.ready ha U] with w hb ht hu
    apply (hb.eval.inf (hu.cone hv hq hp')).le (ht.cone hv hq hp)
    filter_upwards [o.shoot_ripe ht.live hv] with i hi j
    exact ((hi j).cone hq).escape hb.le ht.le hu.le hp hp' h h' g

lemma prime (ha : Rich A) (hv : v.Primitive) {p : Nat.Primes} (hp : p ∈ P) :
    (S.deck A).Prime v (extent A v) p where
  free {ι} _ _ B _ _ _ hq hs hb hβ hr hz := by
    have k : ∀ᶠ w in atTop, ∀ i, S.Ready A (B i) w ∧ (B i).h * logPrime p ≤ w :=
      eventually_all.mpr fun i => (S.ready ha _).and (eventually_ge_atTop _)
    filter_upwards [ha.live, k] with w hx hk
    unfold Deck.red
    rw [(S.holds_deck ha).obj]
    obtain ⟨s⟩ : Nonempty (Sector ⊥ (some p)) := inferInstance
    apply o.verdant hx.allowed (fun i => (hk i).1.cone hv (hq i) hβ) s hz
    filter_upwards [o.shoot_local hx hv hp s] with i hi j
    exact (hi j).free hq hs hb (fun i => (hk i).2) hβ hr
  cross {_} s _ B T _ _ _ _ hn h hq hq' hc hβ hz he := by
    filter_upwards [S.ready ha B, S.ready ha T, eventually_ge_atTop (T.h * logPrime p)]
      with w hb ht hk
    rw [Deck.red, Deck.red, (S.holds_deck ha).obj]
    apply (ht.cone hv (E.dyadic_labels hq') hβ).under (hb.cone hv (E.dyadic_labels hq) hβ) s hz
    filter_upwards [o.shoot_local hb.live hv hp s] with i hi j
    exact ((hi j).flows_cross hn h hk hq hq' hc hβ).target hz (factor_pos ..) B rfl he

  contact {_} s B T _ _ _ _ h hq hq' hl hc hz he := by
    filter_upwards [S.ready ha B, S.ready ha T, eventually_ge_atTop (T.h * logPrime p)]
      with w hb ht hk
    rw [Deck.red, Deck.red, (S.holds_deck ha).obj]
    apply (ht.cone hv hq' zero_lt_one).under (hb.cone hv hq zero_lt_one) s hz
    filter_upwards [o.shoot_local hb.live hv hp s] with i hi j
    exact ((hi j).flows_contact hk hq hq' hl hc).target hz (mul_pos T.nuLo_pos hl) B h he

lemma ordinary (ha : Rich A) (hv : v.Primitive) :
    (S.deck A).Ordinary P o.T.C v (extent A v) where
  rf := (S.holds_deck ha).rf
  pos := extent_pos ha.pos hv.ne
  profile := S.profile ha hv
  rad T hq hβ := by
    filter_upwards [S.ready ha T] with w ht p hp w' hw
    rw [(S.holds_deck ha).rad hp hw]
    exact o.cone_map (.radix ha.rat hp hw) ht.live hv hq hβ ht.le
  prime := S.prime ha hv
  price k B Q d hh hq hd hd' := by
    filter_upwards [o.valid.unary k B (extent A v) Q d, eventually_gt_atTop 0] with β hu hβ
    filter_upwards [S.ready ha B, S.ready ha (roof B β d), hu] with w hb ht hu
    rw [Deck.Charge, (S.holds_deck ha).obj, S.tape_eq ha]
    apply (hb.tooth ht hv ⟨k, hq⟩ hβ).charge
    filter_upwards [o.shoot_ripe hb.live hv] with i hi j
    exact (hi j).unary k hh hq hd hd' hβ ht.le hu


lemma along (ha : Rich A) (hv : v.Primitive) (h : ∀ w, Edge P (A,w) (A',w) e) :
    (S.deck A).Along v (S.deck A') (fun w => (V.vertex P (.tape w)).arr (S.arr A A' e)) := by
  intro Q β T hq hβ
  filter_upwards [S.ready ha T] with w ht
  rw [S.arr_eq h]
  exact o.cone_map (h w) ht.live hv hq hβ ht.le

lemma clear (ha : Rich A) (hv : v.Primitive) {t : ℝ} (hr : RatReal t) (ht : 0 < t)
    (h : ∀ w, Edge P (A',w) (A,w) (TI.wall' v 0 t)) :
    (S.deck A).Clear P v (extent A v) t
      (fun w => (V.vertex P (.tape w)).arr (S.arr A' A (TI.wall' v 0 t))) := by
  intro p hp Q β T hq hβ hlt z hz
  filter_upwards [S.ready ha T, eventually_ge_atTop (T.h * logPrime p)] with w hw hb
  rw [Deck.red, (S.holds_deck ha).obj, S.arr_eq h, o.red_im (h w) _ hz.le]
  exact o.clear hw.live hv hr ht hp hq hβ hw.le hb hlt hz

open QMat

lemma paired (ha : Rich A) (hd : A.Diagonal) {m l : ℕ} (hne : m ≠ l) :
    (S.deck A).Paired (unitRow m) (unitRow l) (extent A (unitRow m)) (extent A (unitRow l)) := by
  have hv := (normed_unitRow m).toPrimitive
  have hu := (normed_unitRow l).toPrimitive
  have aux {w : ℝ} (hx : Live (A,w)) {n : ℤ} (hn : n = 1 ∨ n = -1) :
      ∀ᶠ i : Plan in o.U, ∀ j,
        RipePair (o.field (A,w) i j) (extent A (unitRow m)) (extent A (unitRow l))
          (o.root (A,w) i j) (o.shoot (A,w) i j (unitRow m)) (o.shoot (A,w) i j (unitRow l))
          (o.shoot (A,w) i j (unitRow m + n • unitRow l)) n := by
    filter_upwards [o.indexed hx.allowed, o.pace.axes {m,l}] with i hi hs j
    have hm : m ∈ i.t.axes := hs (by simp)
    have hl : l ∈ i.t.axes := hs (by simp)
    have hp := ((o.ripe i).here ((hi j).live hx)).pair
      (by rw [(hi j).A]; exact (HMat.Diagonal.diagId _).add hd) hm hl hne hn
    rw [(hi j).span hx (probe_unitRow hm), (hi j).span hx (probe_unitRow hl),
      ← o.field_eq (hi j)] at hp
    exact hp
  constructor

  · intro Q Q' β T U B n hq hq' hβ h h' hh hn
    filter_upwards [S.ready ha B, S.ready ha T, S.ready ha U] with w hb ht hk
    have hp := (probe_pair (s := {m,l}) (by simp) (by simp) hne hn).toPrimitive
    apply (hb.cone hp (E.labels.add_mem hq (E.labels.zsmul_mem hq' n)) hβ).le
      ((ht.cone hv hq hβ).sup (hk.cone hu hq' hβ))
    filter_upwards [aux hb.live hn] with i hi j
    exact (hi j).add hq hq' hβ h h' hh hb.le
  · intro Q Q' β B T U hq hq' hβ h h'
    filter_upwards [S.ready ha B, S.ready ha T, S.ready ha U] with w hb ht hk
    rw [S.deck_rank ha, S.tape_eq ha]
    apply ((hb.tooth ht hv hq hβ).sup (hb.tooth hk hu hq' hβ)).le_codim hb.live.allowed
    filter_upwards [aux hb.live (.inl rfl)] with i hi j
    rw [← _root_.mul_assoc, ← _root_.mul_assoc, ← _root_.mul_assoc]
    exact (hi j).lower hb.le ht.le hk.le hq hq' hβ h h'

open Budget

variable {I : Type}

/- Sum the budgets over the slots, then take the limit. -/
omit [V.RRegular P] in
private lemma budget {X} (hx : Allowed X)
    {J : Type} [Fintype J] {rate deal : ℝ} {margin : I → ℝ} {m : ℝ}
    {x : Term I J → o.Bits X} {y : Term I J → V.G.Cut}
    (showing : ∀ t, o.Shows X (x t) (y t))
    (bud : ∀ᶠ i : Plan in o.U, ∀ j, ∃ b : Term I J → ℝ,
      Grant rate deal margin (i.t.scale * m) (fun t => (o.field X i j).r (x t i j)) b ∧
      ∀ t, (o.field X i j).AtMost (x t i j) (b t)) :
    ∃ b : Term I J → ℝ, Grant rate deal margin m (fun t => (o.gen X).codim (y t)) b ∧
      ∀ t, V.qdeg (o.obj X) (y t) ≤ b t := by
  have he : ∀ᶠ i : Plan in o.U, ∃ b : Term I J → ℝ,
      Grant rate deal margin (∑ _j : i.Slots X, i.t.scale * m)
        (fun t => (o.line X).length (x t) i) b ∧
      ∀ t, (o.line X).bill (x t) i ≤ b t := by
    filter_upwards [bud] with i hi
    choose b hb hc using hi
    exact ⟨_, Grant.sum hb, fun t => Finset.sum_le_sum (fun j _ => (hc j t).2)⟩
  obtain ⟨s, hs, h⟩ := eventually_iff_exists_mem.mp he
  choose! b hb hc using h
  obtain ⟨r, hr, ht⟩ := Grant.ultralimit (eventually_iff_exists_mem.mpr ⟨s,hs,hb⟩)
    (o.limits hx m) (r₀ := fun t => (o.gen X).codim (y t)) (fun t => (showing t).length)
  exact ⟨r, hr, fun t => o.R.cost (showing t)
    (eventually_iff_exists_mem.mpr ⟨s, hs, fun i hi => hc i hi t⟩) (ht t)⟩

lemma hasGrid [Fintype I] (ha : Rich A) (v : I → QRow ℕ) (hv : ∀ i, (v i).Primitive) :
    (S.deck A).Grid o.T.C v (fun i => extent A (v i)) := by
  let a := fun i => extent A (v i)
  intro k hk B hh
  filter_upwards [eventually_gt_atTop 0,
    eventually_all.mpr (fun i => o.valid.grid k B (a i))] with β hβ hg
  filter_upwards [S.ready ha B, eventually_all.mpr (fun i =>
    S.ready ha (roof B β (pitch k (a i)))), eventually_all.mpr hg] with w hb ht hg
  intro y
  let x : Term I (grid E k) → o.Bits (A,w) :=
    fun t i j => (o.field (A,w) i j).gridTerm a (o.root (A,w) i j)
      (fun l => o.shoot (A,w) i j (v l)) k B β t
  have hs (t) : o.Shows (A,w) (x t) (y t) := by
    induction t with
    | bot =>
      change o.Shows _ (o.bases _) ((S.deck A).tape w).full
      rw [S.tape_eq ha]
      exact o.shows_base hb.live.allowed
    | top => exact hb.eval
    | atom l Q =>
      exact hb.tooth (ht l) (hv l) ⟨k, E.grid_le_packetField k Q.2⟩ hβ
    | sup _ _ ih ih' => exact ih.inf ih'
    | inf _ _ ih ih' => exact ih.sup ih'
  have he : ∀ᶠ i : Plan in o.U, ∀ j, ∃ b,
      Grant (boxRate o.T.C k B w) (deal B w) (fun l => margin o.T.C k B (a l))
        (i.t.scale * (density A * B.mass)) (fun t => (o.field (A,w) i j).r (x t i j)) b ∧
      ∀ t, (o.field (A,w) i j).AtMost (x t i j) (b t) := by
    filter_upwards [o.indexed hb.live.allowed, eventually_all.mpr (fun i => o.probe (hv i))]
      with i hi hp j
    have g := ((o.ripe i).here ((hi j).live hb.live)).grid v hp
    rw [show (fun l => i.t.span _ (v l)) = a from
      funext (fun l => (hi j).span hb.live (hp l)), ← o.field_eq (hi j)] at g
    rw [← _root_.mul_assoc]
    exact g k B β hk hh hβ hb.le (fun l => (ht l).le) hg
  obtain ⟨b, hgrant, hc⟩ := budget hb.live.allowed hs he
  rw [S.deck_rank ha, S.tape_eq ha, (S.holds_deck ha).obj]
  exact ⟨b, hgrant.toLaw, hc, hgrant.top, hgrant.row⟩

end OAI.NumberTheory.BSD.RADCOM.C04.FA.Orchard.Stock
