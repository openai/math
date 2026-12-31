module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Orchestra.Stand
public import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.Sounding
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Shapes

/-!
# Flexing digits
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP

variable {epochIndex : Unit} [epoch : Epoch epochIndex]

open Set Filter Scale Amp Gait Studio Concerto

namespace Gait.Orchestra

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {E : Point}
variable {T : Zoom E} {I : Batch}

variable (O : Orchestra K E)

abbrev glove (b : Band) (x) := (O.standard.atRate b).tune x

/-- Shape-changing at probes, given extended agreement. -/
structure Flex (d : Desk K) (F : Cascade O.standard T I) : Prop
    extends F.Flowing (O.tactus d) where
  shrink {x y} (ne : x ≠ y) {l s : Label K}
    (l' : l.Valid) (s' : s.Valid) (le : s.e ≤ l.e)
    (b : Band) {r u v} (hu : u ∈ (O.glove b x).ball r) (hv : v ∈ (O.glove b y).ball r)
    {k} (p : Probe k) :
    F.Beep l (extended k) u v → F.Beep s k u v
  reverse {x y} (ne : x ≠ y) {l s : Label K}
    (l' : l.Valid) (s' : s.Valid) (eq : s.e = l.e.flip)
    (b : Band) {r u v} (hu : u ∈ (O.glove b x).ball r) (hv : v ∈ (O.glove b y).ball r)
    {k} (p : Probe k) :
    F.Beep l (extended k) u v → F.Beep s k v u

variable (d : Desk K)
  {J : Type} [Fintype J] {F : Fabric T.target.R (HD I K)} (M : CX.Roll F J)
  (digit : ∀ x k, O.standard.Pulse T I x k → d.Mark F J x k)

private lemma digit_lower
    (a : (O.pedal d M digit).Flowing (O.tactus d))
    (m : Fork T I) {b : Band} {r x u} (hu : u ∈ (O.glove b x).ball r)
    {j k} (low : b.V k ≤ hush) (fin : Fine k) (le : j ≤ᶠ[uf.f] k) :
    d.lower x k j (digit x k (blow m u k).val) = digit x j (blow m u j).val :=
  a.digit_lower_blow m b hu low fin le

private lemma resonant_iff (l : Label K) (k) (m : Fork T I) {x y}
    (u : O.standard.Stream x) (v : O.standard.Stream y) :
    (O.pedal d M digit).Resonates (fun _ => l) k (blow m u k).val (blow m v _).val ↔
      d.Match M x y (fun _ => l) k
        (digit x k (blow m u _).val)
        (digit y _ (blow m v _).val) :=
  Iff.rfl

lemma pedal_flex (bend : d.Bends M) (g : (O.tactus d).Steady)
    (a : (O.pedal d M digit).Flowing (O.tactus d)) :
    O.Flex d (O.pedal d M digit) where
  toFlowing := a
  shrink {x y} ne {l s} l' s' le b {r u v} hu hv {k} p h m := by
    have rt := Tactus.extended_le k
    have lf : following (fun _ => s) k ≤ᶠ[uf.f] following (fun _ => l) (extended k) := by
      filter_upwards [p.tendsto.eventually (eventually_ge_atTop s.lag)] with n h
      change k n + s.lag - 1 ≤ 6*k n + l.lag - 1
      omega
    have c := g.covered_ext b (O.ok d ne l') p
    have old := ((O.drive_iff d).mp c.drive).2
    have fresh := ((O.drive_iff d).mp (g.probe (O.ok d ne s') p)).2
    have start := (resonant_iff ..).mp (h m)
    refine (resonant_iff ..).mpr ?_
    rw [← digit_lower O d M digit a m hu c.root c.drive.fine rt,
      ← digit_lower O d M digit a m hv (k := following _ _) c.leaf (g.later_fine c.drive) lf]
    exact bend.shrink ne old fresh (.of_forall fun _ => le) rt lf start
  reverse {x y} ne {l s} l' s' eq b {r u v} hu hv {k} p h m := by
    have rt : following (fun _ => s) k ≤ᶠ[uf.f] extended k := by
      filter_upwards [p.tendsto.eventually (eventually_ge_atTop s.lag)] with n h
      change k n + s.lag - 1 ≤ 6*k n
      omega
    have lf : k ≤ᶠ[uf.f] following (fun _ => l) (extended k) := .of_forall fun n => by
      change k n ≤ 6*k n + l.lag - 1
      omega
    have c := g.covered_ext b (O.ok d ne l') p
    have old := ((O.drive_iff d).mp c.drive).2
    have fresh := ((O.drive_iff d).mp (g.probe (O.ok d ne.symm s') p)).2
    have start := (resonant_iff ..).mp (h m)
    refine (resonant_iff ..).mpr ?_
    rw [← digit_lower O d M digit a m hu c.root c.drive.fine rt,
      ← digit_lower O d M digit a m hv (k := following _ _) c.leaf (g.later_fine c.drive) lf]
    exact bend.turn ne old fresh (.of_forall fun _ => eq.symm) lf rt start
