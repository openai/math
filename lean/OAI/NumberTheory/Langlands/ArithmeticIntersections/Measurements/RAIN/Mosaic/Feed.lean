module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.MosaicAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Mosaic.Bus
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Mosaic.Deck
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.GateAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Salon.Combinators

/-!
# Mosaic: fresh oscillator and kit supply

For the bus calculation, we first insert a fresh oscillator,
raising the bill by a constant, and having zero transition and
base grade zero. We feed all the interpolated legs. Verify:

* supply of the fresh variable at every kiosk;
* each added leg available by gate estimates (up to a constant);
* joint stamp cost and legality;
* specialization of the padded stamp polynomial in the fresh variable.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Mosaic

open OC Oscillator Literal

set_option autoImplicit false

open Vertical Salon

variable {p : ℕ} [Fact p.Prime] {N L : Type} {s t u : ℝ}

def cablePort (s t : ℝ) : Port := ⟨t, s, (s+t)/2, 3, 2, 0, 0⟩

lemma lo (h : s < t) : (cablePort s t).lo = s := min_eq_right h.le

lemma hi (h : s < t) : (cablePort s t).hi = t := max_eq_left h.le

lemma active (hs : s < u) (ht : u < t) : (cablePort s t).Active u := by
  rw [Port.Active, lo (hs.trans ht), hi (hs.trans ht)]
  exact ⟨hs, ht⟩

lemma good (h : s < t) : (cablePort s t).Good where
  active := active (by simp [cablePort]; linarith) (by simp [cablePort]; linarith)
  row := by norm_num [cablePort]
  power := by norm_num [cablePort]

lemma rowFirst (h : s < t) : (cablePort s t).rowFirst = false :=
  decide_eq_false h.not_ge

variable {o : Var} {c : LocalScene p N} {K : Kit c.s p N L}

abbrev pad (K : Kit c.s p N L) (s t : ℝ) (o : Var) :=
  K.insert o (cablePort s t) 0

lemma pad_good (h : s < t) (hK : K.Good) (ho : o ∉ K.osc.dom) :
    (pad K s t o).Good :=
  hK.insert ho (Kit.ready_zero (good h))

section
variable [GateAPI] [Nontrivial N] [Finite L]

lemma pad_bill (h : s < t) (hK : K.Good) (ho : o ∉ K.osc.dom)
    {T : Stamp c.s p N L} (ht : T.Legal K.osc) :
    bill c (pad K s t o) T ≤ (bill c K T).shift (cutPrice c.frame (cablePort s t)) := by
  have law := GateAPI.law c 1 K
  have bound := law.cut hK ho (by norm_num [cablePort]) Kit.live_zero (pad_good h hK ho)
    (law.supply_default hK Kit.live_zero fun _ => gauss_zero)
  simpa only [total, one_mul] using (bound.local_bounds ht).2

open MvPolynomial

lemma pad_power (hK : K.Good) (ho : o ∉ K.osc.dom) (hs : s < u) (ht : u < t) :
    (pad K s t o).Live u (fun _ => X o) ∧
    Supply c 1 (pad K s t o) (0, u) (fun _ => X o) 0 := by
  let H := pad K s t o
  have hh : H.Good := pad_good (hs.trans ht) hK ho
  have hp : H.osc.port o = cablePort s t := Osc.insert_port ho
  have hz : H.osc.delta o = 0 := Osc.insert_delta ho
  have ha : o ∈ H.osc.active u := by
    refine ⟨?_, hp.symm ▸ active hs ht⟩
    change o ∈ (K.osc.insert o (cablePort s t) 0).dom
    simp
  have live : H.Live u (fun _ => X o) := by
    have e : H.osc.coord u false o = (fun _ => X o) := by
      ext l : 1
      simp [Osc.coord, Osc.row, Osc.power, hz]
    rw [← e]
    exact hh.toValid.live_coord ha
  refine ⟨live, (GateAPI.law c 1 H).supply_default hh live (fun _ => ?_)⟩
  have e : H.osc.base o = 0 := by rw [Osc.base, hp]; rfl
  rw [← e]
  exact gauss_X _

end

namespace Kiosk

variable (g : Grid p) (o : Var) (q : Kiosk c.s p L)

def diagonal (v : q.I) (i : c.s.ι) (k) := q.piece v i k k

def write (y : Option q.X) (l : L) : Poly p Var :=
  y.elim (.X o) (fun x => q.z x l)

def ink (v : q.I) (i) := g.channel (q.diagonal v i)

def tray : Tray c.s p L where
  I := q.I
  score := q.score
  val v l i := MvPolynomial.bind₁ (fun y => q.write o y l) (q.ink g v i)

def point : Book N := (0, q.time)

variable {o q} [Finite L] {rent : ℝ}

lemma ready [GateAPI] [Nontrivial N] (hK : K.Good)
    (ho : o ∉ K.osc.dom) (hq : q.OK K s t rent) :
    ReadyTray c 1 (pad K s t o) q.point
      ((q.tray g o).shift (-(rent + g.fee c.frame))) := by
  obtain ⟨l, sp⟩ := pad_power hK ho hq.low hq.high
  have hh := pad_good (hq.low.trans hq.high) hK ho
  refine ⟨hh, fun v =>
    (GateAPI.law c 1 (pad K s t o)).available_poly
      (Z := q.write o) (d := (Option.elim · 0 q.weight)) (Q := fun _ => q.ink g v)
      hh ?_ ?_ ?_ ?_ ?_⟩
  · rintro (_ | y)
    · exact l
    · exact (hq.live y).extend Kit.sub_insert hK hh
  · rintro (_ | y)
    · exact sp
    · exact Charge.extend (hq.supply y) Kit.sub_insert hh
  · intro _ _ _; rfl
  · exact fun _ => g.channel_tame _ ((hq.safe v).tame.subset (by
      rintro _ _ ⟨k, rfl⟩
      exact ⟨k, k, rfl⟩))
  · intro _
    change ∀ r < q.score v + -(rent + g.fee c.frame), _
    rw [← sub_eq_add_neg, ← sub_sub]
    refine g.channel_gauss _ _ _ _ fun r hr => ?_
    have hc := (hq.safe v).cost _ (sub_pos.mpr hr)
    rw [sub_sub_cancel] at hc
    exact hc.mono fun _ he k => he k k

lemma pipe (hK : K.Good) (hq : q.OK K s t rent) (v l i k) :
    Pipe K.osc.dom o (g.point k) (c.s.K i)
      ((q.tray g o).val v l i) (q.val l v i k) := by
  refine g.channel_pass o (q.diagonal v i) (fun x => q.z x l) ?_ k
  intro j
  exact (uses_vars _).bind (fun x _ => ((hq.live x).here l).dom hK.toValid)

end Kiosk

lemma Pipe.prod {S : Set Var} {z : QpBar p} {d : ℕ}
    {J : Type} (w : Finset J) (f g : J → Poly p Var)
    (h : ∀ j, Pipe S o z d (f j) (g j)) :
    Pipe S o z (w.card * d) (∏ j ∈ w, f j) (∏ j ∈ w, g j) := by
  classical
  induction w using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty]
    exact .const (by simp)
  | insert j w hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj,
      add_mul, one_mul, add_comm]
    exact (h j).mul ih

variable {J : Type} [Fintype J] (g : Grid p)

/-- Stamp with all legs attached at the fresh oscillator. -/
def panelStamp (o : Var) (q : J → Kiosk c.s p L) (T : Stamp c.s p N L) :
    Stamp c.s p N L :=
  attach T (fun j => (q j).tray g o) (fun j => (q j).point)

variable [Finite L] {q : J → Kiosk c.s p L} {T : Stamp c.s p N L} {rent : ℝ}

lemma stamp_pipe (hK : K.Good) (ht : T.Legal K.osc)
    (ok : ∀ j, (q j).OK K s t rent) (l v i k y x) :
    Pipe K.osc.dom o (g.point k) (Fintype.card J * c.s.K i)
      ((panelStamp g o q T).tile l v i y x)
      (T.tile l v.1 i y x * ∏ j, (q j).val l (v.2 j) i k) := by
  rw [← zero_add (Fintype.card J * _)]
  change Pipe _ _ _ _ ((T.val l v.1 i * ∏ j, ((q j).tray g o).val (v.2 j) l i) * _) _
  rw [mul_right_comm]
  exact (Pipe.const (ht.tile_dom hK.toValid l v.1 i y x)).mul
    (Pipe.prod _ _ _ fun j => (q j).pipe g hK (ok j) (v.2 j) l i k)

def setup (c : LocalScene p N) (s t rent : ℝ) (J : Type) [Fintype J] : ℝ :=
  cutPrice c.frame (cablePort s t) + Fintype.card J * (rent + g.fee c.frame)

lemma stamp_bill [GateAPI] [Nontrivial N] [Process] [Helpers]
    (h : s < t) (hK : K.Good) (ho : o ∉ K.osc.dom) (ht : T.Legal K.osc)
    (ok : ∀ j, (q j).OK K s t rent) :
    (panelStamp g o q T).Legal (pad K s t o).osc ∧
      bill c (pad K s t o) (panelStamp g o q T) ≤
        (bill c K T).shift (setup g c s t rent J) := by
  have hp := pad_good h hK ho
  obtain ⟨hl, le⟩ := attach_bill hp (Kit.sub_insert.legal_stamp hK hp ht)
    _ _ _ (fun j => (q j).ready g hK ho (ok j))
  refine ⟨hl, le.trans ?_⟩
  rw [setup, EReal.coe_add, ← Probe.shift_shift]
  exact Probe.shift_mono (pad_bill h hK ho ht) le_rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Mosaic
