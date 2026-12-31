module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.OTrial.Away
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.Wind

/-!
# Direct motion including post-lag offsets

Use exact direct probes with varying offsets.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.OTrial

open ArithmeticIntersections

open LatticeModifications Supply AssayRun
open Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
    [Arith.HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
    {s : Stage g.d.N} {I : Type}

open Hall
variable (W : Pallas g) {S : Finset Nat.Primes} {k : Sweep I s.Packet} {U : UFrame I}
variable (S) (τ : Fold W.T s.Axis)
    (x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I) {e : Excursion g W.T.K s k.Times}
    (hd : e.d.p ∉ g.S₀)

open WireSys

variable (e) in
def varprobe :
    Mission.Run (fun _ : I => W.gsys S s) (W.o e.d hd)
      (W.scope e.d hd) (fun _ => g.slot (W.scope e.d hd)) :=
  fun i => W.raceAt τ e.d hd (k.frame i) (k.turns i)
    (fun j => e.roll ⟨i,j⟩ (k.turns i j))
    (fun j c => e.hue ⟨i,j⟩ (x.colors i c))

lemma varprobe_works [W.T.SecantLaws] [RankQuotients.{0}]
    (he : e.OK S (k.during U)) (hk : k.Escapes U) :
    (varprobe W S τ x e hd).Works U := by
  refine (escapes_after W he hk).mono fun i esc => Crystal.valid ?_
  intro X u v
  exact (τ.clear_fspec (W.lock S) esc u v).congr
    (fun _ => (Emb.dist_app (W.visitEmb e.d hd) _ _).symm)

omit [Arith.HaveSun] [GenericKit] [Wires.ExtensionKit] in
private lemma reclose {X : Type} [PseudoMetricSpace X]
    {a b c : I → X}
    (h : Tendsto (fun i => dist (a i) (b i)) U.f (𝓝 0))
    (f : Tendsto (fun i => dist (a i) (c i)) U.f (𝓝 0)) :
    Tendsto (fun i => dist (b i) (c i)) U.f (𝓝 0) :=
  squeeze_zero (fun _ => dist_nonneg)
    (fun _ => (dist_triangle _ _ _).trans_eq (congrArg (· + _) (dist_comm _ _)))
    (by simpa only [add_zero] using h.add f)

lemma takes_frozen [W.T.ProductLaws] (he : e.OK S (k.during U)) {w : I → Sigils}
    {p : ∀ i, W.bg.Cuts g.setup (W.gsys S s) (w i)} {z}
    (a : (varprobe W S τ x e hd).Takes U p z) :
    (direct W S τ x (frozen e) hd k).Takes U p z := by
  filter_upwards [fiber_roll he, a] with i near hi
  refine reclose ?_ hi
  exact (τ.fspec_near (W.lock S) near (p i)).congr fun _ =>
    (Emb.dist_app (W.visitEmb e.d hd) _ _).symm

end OAI.NumberTheory.Langlands.ArithmeticShtukas.OTrial
