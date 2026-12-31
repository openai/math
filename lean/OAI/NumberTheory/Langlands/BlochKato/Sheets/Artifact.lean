module

public import OAI.NumberTheory.Langlands.BlochKato.Sheets.Atlas
public import OAI.NumberTheory.Langlands.BlochKato.Sheets.Soft
import OAI.NumberTheory.Langlands.BlochKato.Sheets.Permit.Receipt

/-!
# Local exhibits and finance
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Sheets

open Section _root_.MeasureTheory _root_.Topology Filter
open Transverse
open scoped ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {p : Nat.Primes}
  {m : Mesh} {E : Type} [CompleteLattice E] [Ranked E]
  {P Q : Part E}
  {F : Fam B.D} {R : Radar F} {M : F.Model}

lemma Light.patch {I : Type} [Finite I] (pce : SimpleFunc (PhasePair G p) I)
    {f : I → PhasePair G p → ℝ} (h : ∀ i, Light (f i)) :
    Light (fun z => f (pce z) z) := by
  choose s cs hs using fun i => (h i).bounded
  exact Light.of_compact _ (isCompact_iUnion cs)
    (fun z => Set.mem_iUnion.mpr ⟨_, hs _ (Set.mem_range_self z)⟩)
    (Soft.bind_meas pce (fun i => (h i).meas))

lemma Tale.Built.light {H} {T : Tale B p m P} (h : T.Built H) :
    Light T.twice := by
  induction h with
  | diag _ _ v => exact Light.avg (fun i => Light.energy (v.light i))
  | relay v => exact Light.avg (fun i => Light.energy (v.even.light i))
  | prod _ _ _ a b => exact a.add b

namespace Tilt
variable {A : Set (PhasePair G p)}

lemma rate_light : (e : Piece M p m A) → Light (rate e)
  | none => Light.const _
  | some e => e.built.light

lemma Plan.light (t : Plan M p m) : Light t.rate :=
  Light.patch t.patch (fun i => rate_light (t.piece i))

abbrev PanelFn (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (p : Nat.Primes) (m : Mesh) :=
  SimpleFunc (PhasePair G p) (Curve m)

def grow (v : Panel G m p) (n : ℝ) : PanelFn G p m :=
  v.shape.map (n • ·)

structure OnView (R : Radar F) (e : Piece M p m A) (c : ℝ) (Y : Trajectories F p m) :
    Prop where
  soft (s t) : Soft R (fun z => Y z s t)
  ok : ∀ᵐ z ∂legMeasure G p, z ∈ A → ∀ s : m.Index,
    Housed M p s.val c (Y z s) ∧ (shadow R M p z).Floats s.val (Y z s) 0
  holds : Holds R Y e

def Exhibit (R : Radar F) (e : Piece M p m A) :=
  ∀ᶠ c in atTop, ∃ Y, OnView R e c Y

def Lands (j : Gap F) (p : Nat.Primes) (Y : m.Index → ℝ → F) (v : Curve m) (k : F) :=
  ∀ s : m.Index, Thin s.val j (fun t => F.triangle p s.val t k)
    (fun t => Y s (t+v.eval s.val))

structure Coin (R : Radar F) (e : Piece M p m A) (Y : Trajectories F p m)
    (v : PanelFn G p m) (c : ℝ) (k : PhasePair G p → F) : Prop where
  soft : Soft R k
  ok : ∀ᵐ z ∂legMeasure G p, z ∈ A →
    F.rect p c c M.val ≤ k z ∧ k z ≤ M.val ∧
    Lands (R.j p z) p (Y z) (v z) (k z) ∧
    2 * (R.j p z M.val (k z)).toReal ≤ ‖v z‖^2 + rate e z

def Finance (R : Radar F) (e : Piece M p m A) :=
  ∀ Y, Holds R Y e → ∀ v, ∀ᶠ n in atTop, ∀ᶠ c in atTop,
    ∃ k, Coin R e Y (grow v n) c k

lemma Holds.congr {Y Y' : Trajectories F p m} (eq : ∀ z ∈ A, Y z = Y' z) :
    ∀ {e : Piece M p m A}, Holds R Y e → Holds R Y' e
  | none, h => h.mono (fun z k hz s => by rw [← eq z hz]; exact k hz s)
  | some _, h => fun u l =>
      (h u l).mono (fun z k hz s => by rw [← eq z hz]; exact k hz s)

theorem represents (t : Plan M p m) (showing : ∀ i, Exhibit R (t.piece i)) :
    ∃ Y, Represents R t Y := by
  obtain ⟨c,h⟩ := (eventually_all.mpr showing).exists
  choose Y y using h
  have ok := eventually_all.mpr fun i => (y i).ok
  refine ⟨fun z => Y (t.patch z) z, {
    bounded := ⟨c,ok.mono fun z k s => (k (t.patch z) rfl s).1⟩
    floats := ok.mono fun z k s => (k (t.patch z) rfl s).2
    soft s d := Soft.bind t.patch (x := fun i z => Y i z s d) (fun i => (y i).soft s d)
  }, ?_⟩
  intro i
  refine Holds.congr (Y := Y i) ?_ (y i).holds
  intro z hz
  rw [show t.patch z = i from hz]

open Fam
variable [F.Sound] [RRAPI] [AxisAPI] [BasicAPI]

theorem funded (w : Atlas R M p) {t : Plan M p m} {Y} (h : Represents R t Y)
    (f : ∀ i, Finance R (t.piece i)) :
    Permit.Funded R M ⟨m,Y⟩ t.twice := by
  intro v
  filter_upwards [eventually_all.mpr (fun i => f i Y (h.2 i) v)] with n paid
  obtain ⟨c,pay,nn⟩ := ((eventually_all.mpr paid).and (eventually_ge_atTop 0)).exists
  choose k a using pay
  have ok := eventually_all.mpr fun i => (a i).ok
  let x z := k (t.patch z) z
  have b : Permit.Allowed R M x := {
    soft := Soft.bind t.patch (x := k) (fun i => (a i).soft)
    rectangle := ⟨c, nn, ok.mono (fun z u =>
      ⟨(u (t.patch z) rfl).1,(u (t.patch z) rfl).2.1⟩)⟩
  }
  have lands : Permit.Full R ⟨m,Y⟩ (grow v n) x :=
    ok.mono fun z u => (u (t.patch z) rfl).2.2.1
  refine ⟨x, b, Permit.read (P := grow v n) w.jet w.good w.adm h.1 b lands,
    integral_mono_ae (Permit.excess_int (b := ⟨m,Y⟩) (P := grow v n) w.jet w.good w.adm b)
      t.light.integrable ?_⟩
  exact ok.mono fun z u => sub_le_iff_le_add'.mpr (u (t.patch z) rfl).2.2.2

end Tilt

end OAI.NumberTheory.Langlands.BlochKato.Sheets
