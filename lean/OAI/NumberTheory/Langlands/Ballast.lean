module
public import OAI.NumberTheory.Langlands.TriCat.Cuff
public import OAI.NumberTheory.Langlands.Sealed
public import OAI.NumberTheory.Langlands.Reservoir.Flotilla
public import OAI.NumberTheory.Langlands.Reservoir.Flood
public import OAI.NumberTheory.Langlands.Reservoir.River.Sync
public import OAI.NumberTheory.Langlands.Reservoir.Fed.AqueductSide
import OAI.NumberTheory.Langlands.TriCat.TriAPI
import OAI.NumberTheory.Langlands.TriCat.CuffCut
import OAI.NumberTheory.Langlands.TriCat.StableImage
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.PierLaw
import OAI.NumberTheory.Langlands.PriceCuts

/-! Induced panel attachment on Sound; uniformly tight tips. -/

public section
namespace OAI.NumberTheory.Langlands.Price.Fee
open _root_.CategoryTheory TriCat
variable {C : TriCat.{0}} {P : Price C}

lemma cuff {f : C → ℝ} (h : P.Fee f) {X Y : C} {p : X ⟶ X} {q : X ⟶ Y} (c : Cuff p q)
    {t} (x : P.Ioc t (t+1) X) : f Y ≤ 2 * f X := by
  have y := c.chain.ioc x
  obtain ⟨_, _, _, a, b, u, v, _, _⟩ := c
  obtain ⟨S, _, r⟩ := C.cone a
  have e := tri.susp u r
  obtain ⟨T, i, j⟩ := C.cone (a ≫ b)
  have k := r.oct_ext v j
  have cut : P.IsCut (t+1) S T Y := ⟨(P.high_susp e).mpr y.1, y.2, k⟩
  apply (h.cut cut).2.trans
  obtain ⟨_, _, d⟩ := C.cone i
  rw [two_mul]
  exact (h.ext d.ext).trans (by rw [h.susp (j.susp d)])

end OAI.NumberTheory.Langlands.Price.Fee
end

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.Reservoir
open scoped Ac
open LatticeModifications PIT Bench DG _root_.CategoryTheory Filter
open River

variable {I D : Type} [AddCommGroup D] {R : River I} {b : R.Boat}
  {H : Hedge b.M} {eff : D → Prop}
local notation "U" => H.st.U
local notation "G" => H.grove.seeds eff

variable {κ : Type} {L : Lab κ} {V : L.Venue} {w : Width}
 {s : Performance V.C H.thread} {y : (H.grove.seeds eff).Rep V.C.Obj}
 [Serre.Available.{0}] [Brew]
namespace Flotilla

variable (h : Flotilla w V s y) {z : κ → ℂ}
local notation "Q" => V.P.price z
local notation "B" => h.bay.veneer.C.triCat
local notation "P" => h.bay.veneer.P.price z

lemma seed_rivet : Rivet h.seed where
  same u := h.rivet.same u
  refl u := h.rivet.refl u
  seq u := h.rivet.seq u

lemma seed_sails : Sails w h.seed where
  good k x :=
    let e := h.sails.good k x
    { aid := e.aid
      seq := e.seq
      add := e.add
      respects := e.respects
      inv := by
        intro X f u
        obtain ⟨g, v⟩ := e.inv X f u
        exact ⟨g, v⟩ }

lemma island (hz : z ∈ L.tube) (x) : Island h.seed P x := by
  have i := h.deck.some.island (h.bay.sea hz).factor x
  have e := h.bay.skin.display hz
  refine ⟨fun a _ u => e.high_iff.mp (i.high a (e.high u)),
    fun a _ u => e.low_iff.mp (i.low a (e.low u)), fun a => ?_⟩
  rw [← e.charge, ← e.charge]
  exact i.charge a

include h
variable {d : ℝ} {x : (H.grove.seeds eff).Obj}

open TriCat

lemma sound_cuff {T : V.C.Obj} {p : y.obj x ⟶ y.obj x} {q : y.obj x ⟶ T}
    (c : Cuff (C := V.C.triCat) p q) : Sound V s T := by
  obtain ⟨z, hz, a⟩ := h.little x
  obtain ⟨k, f⟩ := h.sound x hz
  refine h.bay.sound hz ⟨2*k, fun r => ?_⟩
  rw [mul_assoc]
  exact (((h.bay.sea hz).loom.fee r).cuff c a).trans
    (mul_le_mul_of_nonneg_left (f r) (by norm_num))

lemma sound_pier {T} {q : y.obj x ⟶ T}
    (c : Pier (C := V.C.triCat) y w d x q) : Sound V s T :=
  let ⟨_, r⟩ := anchor_exists h.oar.some x d
  h.sound_cuff (c.cuff h.oar.some r)

lemma seed_pier {T : B} {q : h.seed.obj x ⟶ T}
    (c : Pier (C := V.C.triCat) y w d x (h.bay.skin.inc.map q)) :
    Pier (C := B) h.seed w d x q := by
  intro f g u v
  obtain ⟨r, Z, a, b, k, l, m, n⟩ := c f g u v
  obtain ⟨_, hz, _⟩ := h.little x
  have ex := (h.bay.skin.display hz).exact
  have hz : Sound V s Z := h.sound_cuff (q := a)
    (p := y.map g) ⟨y.map f, b, _, _, r, l, k, n, m⟩
  exact ⟨r, ⟨Z, hz⟩, a, b, ex.reflect_tri k, ex.reflect_tri l, m, n⟩

lemma seed_breakwater : Breakwater (C := B) h.seed w := by
  intro d u v x
  obtain ⟨T, q, c⟩ := h.breakwater d u v x
  exact ⟨⟨T, h.sound_pier c⟩, q, h.seed_pier c⟩

open Topology in
lemma fed (hz : z ∈ L.tube) (k : H.Oar) (p : ℝ)
    (n : ∀ᶠ t in 𝓝 p, (P).Ioc t (t+1) (h.seed.obj x)) :
    Fed (h.seed_sails.feed k x) P p ((P).Z (h.seed.obj x)) :=
  h.seed_sails.flood h.seed_rivet k x h.seed_breakwater (h.island hz x) p n

end Flotilla
end OAI.NumberTheory.Langlands.Reservoir
end

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.Reservoir
open scoped Ac
open LatticeModifications PIT Bench DG _root_.CategoryTheory Filter
open River

variable {I D : Type} [AddCommGroup D] {R : River I} {b : R.Boat}
  {H : Hedge b.M} {eff : D → Prop}
local notation "U" => H.st.U
local notation "G" => H.grove.seeds eff

variable {κ : Type} {L : Lab κ} {V : L.Venue} {w : Width}
 {s : Performance V.C H.thread} {y : (H.grove.seeds eff).Rep V.C.Obj}
 [Serre.Available.{0}] [Brew]

open ArithmeticShtukas.Sleeve

section
variable {A : DGCat.{0}} [Stable A]
omit [Serre.Available] [Brew]

def Muffled {U' : UFrame I} (t : Performance A (R.thread U')) (d : Width) (X : A.Obj) :=
  ∀ (e : Width) (n : ℕ), d.val ≤ n * e.val →
    power (t.ripple (R.bell U' e).g X) n = 0

lemma Muffled.wide {U' : UFrame I}
    {t : Performance A (R.thread U')} {d} (a : Still t d)
    {E : DGCat.{0}} [Stable E] {u : Performance E (R.thread U')}
    (F : A.Obj ⥤ E.Obj) [F.Additive]
    (r : Sync t u F) (X) : Muffled u d (F.obj X) := by
  intro e n h
  apply ((r e X).pow n).zero
  rw [← map_power, a.nil _ _ h, F.map_zero]
end

/-- Smaller-width availablility with period death, as supplied by width extension. -/
def Wet (w : Width) (V : L.Venue) (s : Performance V.C H.thread) (y : (G).Rep V.C.Obj) :=
  ∀ d : Width, d ≤ w → ∀ x, ∃ (T : V.C.Obj) (q : y.obj x ⟶ T),
    Pier (C := V.C.triCat) y w d x q ∧ Muffled s d T

end OAI.NumberTheory.Langlands.Reservoir
end

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.Reservoir
open scoped Ac
open LatticeModifications PIT Bench DG _root_.CategoryTheory Filter
open River

variable {I D : Type} [AddCommGroup D] {R : River I} {b : R.Boat}
  {H : Hedge b.M} {eff : D → Prop}
local notation "U" => H.st.U
local notation "G" => H.grove.seeds eff

variable {κ : Type} {L : Lab κ} {V : L.Venue} {w : Width}
 {s : Performance V.C H.thread} {y : (H.grove.seeds eff).Rep V.C.Obj}
 [Serre.Available.{0}] [Brew]
namespace Flotilla

variable (h : Flotilla w V s y) {z : κ → ℂ}
local notation "Q" => V.P.price z
local notation "B" => h.bay.veneer.C.triCat
local notation "P" => h.bay.veneer.P.price z

open ArithmeticShtukas.Sleeve

lemma raw_tight (hz : z ∈ L.tube) (x : (G).Obj) (r : ℝ) :
    ∃ n : ℕ, ∀ (d e : Width), d.val ≤ r * e.val →
      ∀ (T : V.C.Obj) (q : y.obj x ⟶ T), Pier (C := V.C.triCat) y w d x q → Muffled s d T →
        (h.bay.sea hz).loom.Tight e n T := by
  obtain ⟨z', hz', hx⟩ := h.little x
  obtain ⟨c, k⟩ := h.sound x hz'
  obtain ⟨a, pos, bound⟩ := h.bay.tidal hz' hz
  obtain ⟨t, u, _, loc⟩ := (Q).bounded_lt (y.obj x)
  obtain ⟨n, hn⟩ := exists_nat_gt (max (max (-t) u) (max r (a * (2*c))))
  rw [max_lt_iff, max_lt_iff, max_lt_iff] at hn
  refine ⟨n, ?_⟩
  intro d e ds T q cuf muff
  obtain ⟨_, v⟩ := anchor_exists h.oar.some x d.val
  have cw := cuf.cuff h.oar.some v
  refine ⟨?_, muff e n (ds.trans (mul_le_mul_of_nonneg_right hn.2.1.le e.property.le)),
    cw.chain.icc ⟨fun _ l => (Q).high_mono loc.1 (l.le.trans (neg_le.mp hn.1.1.le)),
      (Q).low_mono loc.2 hn.1.2.le⟩⟩
  intro δ
  apply le_trans _ (mul_le_mul_of_nonneg_right hn.2.2.le δ.property.le)
  have b₁ : (h.bay.sea hz).loom.K δ T ≤ a * (h.bay.sea hz').loom.K δ T := bound _
  rw [mul_assoc, mul_assoc]
  exact b₁.trans (mul_le_mul_of_nonneg_left
    ((((h.bay.sea hz').loom.fee δ).cuff cw hx).trans
      (mul_le_mul_of_nonneg_left (k δ) (by norm_num))) pos)

lemma tip_tight [Db.Law] (wet : Wet w V s y) (hz : z ∈ L.tube)
    {k : H.Oar} {x} {Q' : Price B} {p ζ}
    (f : Fed (h.seed_sails.feed k x) Q' p ζ) (a : H.thread) (r : ℝ) :
    ∃ n : ℕ, ∀ (d e : Width), d.val ≤ r * e.val → ∀ b : d.val ≤ w,
      (h.bay.loom hz).Tight e n (f.L.obj (tip U R.P w b a)) := by
  obtain ⟨n, hn⟩ := h.raw_tight hz (Hedge.loaded x a) r
  refine ⟨n, fun d e ds b => ?_⟩
  obtain ⟨T, q, c, m⟩ := wet d b (Hedge.loaded x a)
  let X : B := ⟨T, h.sound_pier c⟩
  let r' : h.seed.obj (Hedge.loaded x a) ⟶ X := q
  have t := (h.bay.tight hz _ _ X).mpr (hn d e ds T q c m)
  exact tight_move t (f.lip b
    (h.seed_sails.flows k x a ((h.seed_pier (q := r') c).slot k Q')))

end Flotilla
end OAI.NumberTheory.Langlands.Reservoir
end
