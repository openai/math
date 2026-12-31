module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Track
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Frame
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Saturation
import OAI.NumberTheory.Langlands.UFrame.Saturation

/-!
# Countable diagonal argument for tracks

Track candidates have only countably many internal tests on
single components: rational stops, pairs of stops, tolerance
(also chosen positive rational). Use this to diagonalize tracks
when the source family varies.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open scoped Ac

open EN LatticeModifications Display Showroom Gauss Filter
open scoped _root_.Topology

namespace Timbral

variable [Wires.ExtensionKit.{0,0}] [GenericKit.{0}] [Serre.Available.{0}] [Brew] [Blend]
variable {B : Backdrop} {p : Nat.Primes}
variable {d : Place.Actual B p} (t : Timbral d) (a : Band (chart p)) (m : Cabin)

open Low
variable {A D : Lab B.K} {e c : ℝ}
local notation "T" => t.scene a m

variable {t a m} {Y : Flow d a m A} {r cost : ℝ}

namespace Track

open CategoryTheory.Langlands

abbrev Permits (d : Place.Actual B p) :=
  ∀ q : Stop, ReelLicense (chart p) d.R q.width

abbrev One (d : Place.Actual B p) (a : Band (chart p)) (A : Lab B.K) :=
  a.End → Sb (d.outpost.rep.fiber.wire A)

/-- Row of rational-window data. -/
abbrev Row (d : Place.Actual B p) (A : Lab B.K) :=
  ∀ q : Stop, ℝ × ((chart p).Pt → d.R.Cut q.width (d.emb (B.rep.wire A)))

structure Fresh (lic : Permits d) (y : One d a A) (r cost : ℝ) (n : Row d A)
    (q b ε : Stop) : Prop where
  pass : lic q _ (n q).2 (n q).1
  error : dist (n q).1 0 < ε.width
  ep (z : a.End) : gap (genRed q.width (y z)) ((n q).2 z.val) < q.width * cost + ε.width
  size : ∀ᶠ z in a.g.f, dist (rk ((n q).2 z)) (q.width * r) < ε.width
  reel (le : q.width ≤ b.width) :
    ∀ᶠ z in a.g.f, dist ((down _ le).push ((n b).2 z)) ((n q).2 z) < ε.width

def Rows (lic : Permits d) (Y : Flow d a m A) (r cost : ℝ) : Prop :=
  ∃ n : m.J → Row d A, ∀ q b ε, ∀ᶠ i in m.V.f, Fresh lic (Y i) r cost (n i) q b ε

variable {lic : Permits d} (h : t.Valid)
variable (hs : ∀ q : Stop, (t.theater a).Saturated (h.valid a) q.pos (lic q))
include hs

lemma toRows (u : t.Track a m Y r cost) : Rows lic Y r cost := by
  choose f hf he using (fun q => (hs q).of_cut (u.on q))
  choose δ lim ok using (fun q => hf q)
  refine ⟨fun i q => (δ q i, fun z => f q (i,z)), fun q b ε => ?_⟩
  have size := (T).double.length (f q)
  change Tendsto _ _ (𝓝 (rk ((T).double.stitch (f q)))) at size
  rw [he, u.size] at size
  have w : ∀ᶠ i in m.V.f, ∀ᶠ z in a.g.f, dist (rk (f q (i,z))) (q.width*r) < ε.width :=
    size.eventually (Metric.ball_mem_nhds _ ε.pos)
  have ep := uniform_ep h q.pos (hs q) (hf q)
    (by intro z; rw [he]; exact u.ep q z h)
    (lt_add_of_pos_right _ ε.pos)
  have reel : ∀ᶠ i in m.V.f, ∀ le : q.width ≤ b.width,
      ∀ᶠ z in a.g.f, dist ((down _ le).push (f b (i,z))) (f q (i,z)) < ε.width := by
    by_cases le : q.width ≤ b.width
    · simp only [le, forall_true_left]
      have j := ((T).double.eq_iff (fun i => (down _ le).push (f b i)) (f q)).mp
        (by rw [(T).double.down_push, he, he, u.reel])
      exact j.eventually (gt_mem_nhds ε.pos)
    · simp [le]
  filter_upwards [ok q, (lim q).eventually (Metric.ball_mem_nhds _ ε.pos), ep, w, reel]
    using fun _ o l e h r => ⟨o,l,e,h,r⟩

lemma toTrack (rows : Rows lic Y r cost) : Nonempty (t.Track a m Y r cost) := by
  obtain ⟨n, k⟩ := rows
  let f (q : Stop) : Showroom.Reel (chart p) d.R q.width (U := m.V) (t.baton a m A) :=
    fun j => (n j.1 q).2 j.2
  have app (q) : Approved (lic q) (f q) := by
    refine ⟨fun i => (n i q).1, Metric.tendsto_nhds.mpr ?_,
      (k q q q).mono fun i ki => ki.pass⟩
    intro _ hε
    obtain ⟨b, _, hb⟩ := Stop.between le_rfl hε
    exact (k q q b).mono fun i ki => ki.error.trans hb
  refine ⟨⟨fun q => (T).double.stitch (f q), fun q => (hs q).on (app q),
    ?_, ?_, ?_⟩⟩
  · intro q z _
    rw [rinse, washer, (hs q).ep (app q)]
    apply le_of_forall_pos_le_add
    intro _ hε
    obtain ⟨b, _, hb⟩ := Stop.between le_rfl hε
    refine le_of_tendsto ((T).single.gap_lim _ _) ((k q q b).mono fun i ki => ?_)
    exact ((ki.ep (z i)).trans (by gcongr)).le
  · intro q
    refine tendsto_nhds_unique ((T).double.length (f q)) (Metric.tendsto_nhds.mpr ?_)
    intro ε hε
    obtain ⟨b, _, hb⟩ := Stop.between le_rfl hε
    change ∀ᶠ i in m.V.f, ∀ᶠ z in a.g.f, _
    filter_upwards [k q q b] with i ki
    exact ki.size.mono fun _ hz => hz.trans hb
  · intro q p le
    rw [← (T).double.down_push, Frame.eq_iff]
    apply tendsto_order.mpr
    refine ⟨fun _ h => Eventually.of_forall fun _ => h.trans_le dist_nonneg, fun ε hε => ?_⟩
    obtain ⟨b, _, hb⟩ := Stop.between le_rfl hε
    change ∀ᶠ i in m.V.f, ∀ᶠ z in a.g.f, _
    filter_upwards [k q p b] with i ki
    exact (ki.reel le).mono fun _ hz => hz.trans hb

end Track

open Track

lemma track_diagonal (h : t.Valid)
    (k : ∀ᶠ i in m.V.f, Nonempty (t.Track a m (fun _ => Y i) r cost)) :
    Nonempty (t.Track a m Y r cost) := by
  choose lic s using (fun q : Stop => (t.theater a).saturation (h.valid a) q.pos)
  apply toTrack h s
  let P i (j : Stop × Stop × Stop) (n : Row d A) :=
    Fresh lic (Y i) r cost n j.1 j.2.1 j.2.2
  obtain ⟨n, hn⟩ := m.V.saturation (P := P) (by
    intro test
    filter_upwards [k] with i hi
    obtain ⟨n, hn⟩ := toRows h s hi.some
    have e : ∀ᶠ j in m.V.f, ∀ u ∈ test, P i u (n j) :=
      (eventually_all_finset _).mpr fun u _ => hn _ _ _
    exact e.exists.imp' n fun _ => id)
  exact ⟨n, fun q p b => hn (q,p,b)⟩

end Timbral
end OAI.NumberTheory.Langlands.ArithmeticShtukas
