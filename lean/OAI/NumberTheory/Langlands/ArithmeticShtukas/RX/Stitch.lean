module

public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Dial
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RX.Visor

/-!
# Ink and output are the annual Costume formulas

Both on D and at an actual pitch specializing generic cuts, our stock-cut
responses equal precisely the negative lift through `Shine`. In particular
they take blanks to the specialization of that year's Wear fibre,
the marker convention as-is.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RX
open scoped Ac
open LatticeModifications WireSys Diagonal
variable [Wires.ExtensionKit.{0,0}] [GenericKit.{0}]
variable {B : Backdrop} [QLinear B.N]
variable {S : Store.{0}} {J : ChartBook S} {M : PackOn J B.N}
variable {G : WireSys B.N} {A : Stock B.N.op S}
variable {d : Place.Podium B}
section
variable (t : Place.Issuer d) (w : Place.Size) (k : d.Knob M)
  (g : Console M.op G.op A) (σ : G.Spec t.sys)

/-- Annual lift with amplification. -/
abbrev stitch : A.sys.Spec (shields d w) :=
  g.full.liftSpec (t.shine k w).amp ((t.shine k w).step.comp σ.op)

theorem stitch_blank {X} (p : G.pred X) :
    (stitch t w k g σ).sp (blank g p) =
      (t.tailor.special w).sp (t.sys.toOp X (σ.sp p)) := by
  unfold stitch blank
  erw [Amplifier.liftSpec_base]
  exact (t.shine k w).path _

theorem gird_answer {X} (x : A.sys.pred X) :
    gird d w ((answerSpec k g (t.filed.spec.comp σ) w.property).sp x) =
      (stitch t w k g σ).sp x := by
  obtain ⟨i,p,rfl⟩ := g.full x
  unfold stitch answerSpec
  erw [Amplifier.liftSpec_close, Amplifier.liftSpec_close]
  rfl

theorem output_eq_stitch (h : d.R.Full) (hk : k.Firm) (f : Pickup d G)
    (he : ∀ {Y} (p : G.pred Y),
      f p = unveil d.R d.emb (t.filed (σ.sp p))) {X} (x : A.sys.pred X) :
    output d w h k g f x = (stitch t w k g σ).sp x :=
  (output_eq_answer d w h k g f hk (t.filed.spec.comp σ) he x).trans
    (gird_answer t w k g σ x)
end

theorem output_actual (d : Place.Podium B) (w : Place.Size) (h : d.R.Full)
    (k : d.Knob M) (hk : k.Firm)
    (g : Console M.op G.op A) (σ : G.Spec d.ambient) {X} (x : A.sys.pred X) :
    output d w h k g (fun p => d.toThrough (σ.sp p)) x =
      (stitch (d.fullIssuer h) w k g σ).sp x :=
  output_eq_stitch (d.fullIssuer h) w k g σ h hk (fun p => d.toThrough (σ.sp p)) (fun _ => rfl) x

variable [Serre.Available.{0}] [Brew] [Blend]
variable {p : Nat.Primes} {m : Place.Actual B p} {t : Timbral m}
variable (r : Receiver t M) (g : Console M.op G.op A) (n : Mark p)
  (f : Hatch t G n.a) (C : Cabin)

theorem Receiver.ink_stitch {X} (x : A.sys.pred X) :
    (r.ink g n f C).sp x =
      (stitch (seat t n C).issuer n.w (r.cabinKnob n.a C) g (f C)).sp x :=
  gird_answer (seat t n C).issuer _ _ _ _ x

theorem Receiver.ink_marker {X} (x : G.pred X) :
    (r.ink g n f C).sp (blank g x) =
      ((seat t n C).issuer.tailor.special n.w).sp
        ((port t n.a C).toOp X ((f C).sp x)) :=
  (r.ink_stitch g n f C _).trans (stitch_blank _ _ _ _ _ x)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RX
