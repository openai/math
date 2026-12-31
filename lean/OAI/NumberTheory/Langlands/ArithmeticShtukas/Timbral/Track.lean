module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Echo
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Reel
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Shutter
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Frame
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Saturation
import OAI.CategoryTheory.Langlands.ReductionTail

/-!
# BP: Reply from rational windows
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open scoped Ac

open EN LatticeModifications Display Showroom Gauss Filter
open scoped _root_.Topology

namespace Timbral

open CategoryTheory.Langlands

variable [Wires.ExtensionKit.{0,0}] [GenericKit.{0}] [Serre.Available.{0}] [Brew] [Blend]
variable {B : Backdrop} {p : Nat.Primes}
variable {d : Place.Actual B p} (t : Timbral d) (a : Band (chart p)) (m : Cabin)

open Low
variable {A D : Lab B.K} {e c : ℝ}
local notation "T" => t.scene a m
local notation "L" => Stage.door (Scene.act T)

variable {t a m} {Y : Flow d a m A} {r cost : ℝ}

/-- A simultaneous candidate at positive rational windows. -/
structure Track (t : Timbral d) (a : Band (chart p)) (m : Cabin)
    (Y : Flow d a m A) (r cost : ℝ) where
  still (q : Stop) : t.Act a m A q.width
  on (q) : (t.scene a m).act.door.On q.pos (still q)
  ep (q) (z) (h : t.Valid) :
    gap (t.present a m Y q.width z) (rinse a m h z q.pos (still q)) ≤ q.width * cost
  size (q) : rk (still q) = q.width * r
  reel {q b : Stop} (le : q.width ≤ b.width) :
    (down _ le).push (still b) = still q

lemma uniform_ep (h : t.Valid) (he : 0 < e)
    {lic} (s : (t.theater a).Saturated (h.valid a) he lic)
    {x : Showroom.Reel (chart p) d.R e (U := m.V) (t.baton a m A)}
    (hx : Approved lic x)
    (ep : ∀ z, gap (t.present a m Y e z)
      (rinse a m h z he ((T).double.stitch x)) ≤ cost)
    {b : ℝ} (hb : cost < b) :
    ∀ᶠ i in m.V.f, ∀ z, gap (genRed e (Y i z)) (x (i,z.val)) < b := by
  have : Nonempty a.End := Band.instNonemptyEnd a
  refine m.V.eventually_forall.mpr fun z => ?_
  have e := (ep z).trans_lt hb
  rw [rinse, washer, s.ep hx z] at e
  exact ((T).single.gap_lim _ _).eventually (gt_mem_nhds e)

lemma ambient_of_ep (h : t.Valid) (he : 0 < e)
    {x : t.Act a m A e} (hx : (L).On he x)
    (ep : ∀ z, gap (t.present a m Y e z) (rinse a m h z he x) ≤ cost) :
    gap (t.replicate a m Y e) x ≤ cost := by
  obtain ⟨_, s⟩ := (t.theater a).saturation (h.valid a) he
  obtain ⟨f, hf, rfl⟩ := s.of_cut hx
  refine le_of_forall_gt_imp_ge_of_dense fun b hb => le_of_tendsto ((T).double.gap_lim _ _) ?_
  change ∀ᶠ i in m.V.f, ∀ᶠ z in a.g.f, gap (genRed e (Y i (a.trim z))) (f (i,z)) ≤ b
  filter_upwards [uniform_ep h he s hf ep hb] with i hi
  filter_upwards [a.trim_ae] with z hz
  have k := (hi (a.trim z)).le
  rw [hz] at k
  exact k

namespace Track

variable (u : t.Track a m Y r cost)

def shutter : Shutter ((t.Drep a m).wire A) r where
  still := u.still
  reel := u.reel
  profile := u.size

lemma openCut : t.OpenCut a m u.shutter.cut := by
  intro e he
  rw [u.shutter.cut_red]
  exact (u.on _).down_push he _

omit [Wires.ExtensionKit] [GenericKit] [Serre.Available] [Brew] [Blend] in
private lemma close_mul {x y e : ℝ} (he : 0 < e)
    (h : ∀ q : Stop, e ≤ q.width → x ≤ q.width * y) :
    x ≤ e * y := by
  by_contra! k
  have h' : ∀ᶠ d in 𝓝 e, d * y < x :=
    (tendsto_id.mul tendsto_const_nhds).eventually (gt_mem_nhds k)
  obtain ⟨r, hr, t⟩ := exists_Ico_subset_of_mem_nhds h' (exists_gt _)
  obtain ⟨q, hq, qr⟩ := Stop.between he.le hr
  exact (h q hq.le).not_gt (t ⟨hq.le, qr⟩)

lemma all_ep (e) (he : 0 < e) (z) (h : t.Valid) :
    gap (t.present a m Y e z) (rinse a m h z he (genRed e u.shutter.cut)) ≤ e * cost := by
  refine close_mul he fun q le => ?_
  rw [u.shutter.cut_red, u.shutter.roll le]
  have w := (washer a m h z).down_push_le (u.on q) he le
  have j : (down _ le).push (t.present a m Y _ z) = t.present a m Y _ z := by
    unfold present
    rw [← (T).single.down_push]
    exact congrArg _ (funext fun i => genRed_down _ le)
  rw [← j]
  exact (gap_anti_right w _).trans (((down _ le).gap_push _ _).trans (u.ep q z h))

lemma reply (h : t.Valid) : t.Reply a m Y cost u.shutter.cut where
  on := u.openCut
  ep := u.all_ep
  ambient e he := ambient_of_ep h he (u.openCut e he) (fun z => u.all_ep e he z h)

lemma rank : rk u.shutter.cut = r := by
  have h : rk (genRed 1 u.shutter.cut) = max 1 0 * r :=
    (congrArg rk (u.shutter.cut_red 1)).trans (u.shutter.length_plate 1)
  simpa [rk_genRed] using h

end Track
end Timbral
end OAI.NumberTheory.Langlands.ArithmeticShtukas
