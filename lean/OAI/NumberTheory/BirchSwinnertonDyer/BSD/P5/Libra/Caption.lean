module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Libra.Caption
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Action
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Lights
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Feather
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoHigh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Stick
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Pullet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Hop


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P5.Libra

open Common Hodge P4 Landing P6.SampleSpec BSDSpec.Libra

private lemma drop_rep (V : Primary) (h : V.obj.DRWeights 0 1)
    (p : Nat.Primes) (v : Matrix Unit V.obj.ι ℤ) (x : V.dR p) :
    Sky.Rep
      (Drop (sky p) (profile V.obj) (profile double.obj) () v (Periods.col p x.val))
      (rain V h p v x) := by
  intro g
  refine ⟨rainfall V h p v x g, ?_, rfl⟩
  have sc (a : ℤ_[p]) : algebraMap _ (BDR p) a = (sky p).scalar a := by
    rw [IsScalarTower.algebraMap_apply _ ℚ_[p], IsScalarTower.algebraMap_apply _ (PadicAlgCl p)]
    rfl
  rw [rainfall_eq, runoff]
  simp only [sc]
  rfl

variable {C : Context} (B : Bead C)

def jetAction (p : Nat.Primes) : JetAction (sky p) (lamp B).s (lamp B).α :=
  Sky.action B p

-- Package the equations so the transfer crosses definitional
-- equalities cheaply (even with the span/lamp wrappers).
section

open BSDSpec Laurent Ports Samples

variable {P : Plaza} {K : Alphabet P} {R : Board K ℝ} {p : Nat.Primes}
  {ι : Type} [Fintype ι]

private def Query {Y X Z L : Grain R} (t : Tower p Y X → Prop)
    (u : QTw p L Z) (w : ι → QTw p Z Z)
    (q : QMap X Z) (π : ι → QMap Y L) : Prop :=
  ∃ β, t β ∧ QTw.comp (Tower.q β) (q.fin p) =
    ∑ i, QTw.comp ((π i).fin p) (QTw.comp u (w i))

private def SectionOf {Z L : Grain R} (s : QMap Z L) (u : QTw p L Z) : Prop :=
  QTw.comp u (s.fin p) = QTw.id p L

private lemma issue {Y X : Span R} {V W : Profile} {k : W.ι} {l : Lamp X}
    {y : Lyra l Y ι} {r : JetAction (sky p) l.s l.α}
    {d : ι → V.ι → BDR p} {test : FinTest p V W Y X}
    (smooth : ∀ v i, Smooth (sky p) (Drop (sky p) V W k v (d i)))
    {u : QTw p l.L l.B} (section_eq : SectionOf l.s u)
    (h : ∀ v n hy hx, Query (test v n hy hx) u
      (fun i => r.act (Drop (sky p) V W k v (d i))) (l.q hx) (y.π hy)) :
    Caption V W k y r d test :=
  ⟨smooth, u, section_eq, h⟩

end

private lemma relay {ι : Type} [Fintype ι] {Y X : Log.Raw C.R.A} (p : Nat.Primes)
    (f : bell p Y ⟶ bell p X)
    (t : Tower p (Spec.sand C Y) (Spec.sand C X) → Prop) (hf : t (liftFi C p f))
    (q : X.rational ⟶ (B.S 2).rational) (π : ι → (Y.rational ⟶ (B.S 1).rational))
    (z : ι → GJet p 2) (x : ι → GalAbs ℚ → BDR p) (hx : ∀ i, Sky.Rep (x i) (z i))
    (h : peal p f ≫ q.toFinite p =
      ∑ i, (π i).toFinite p ≫ B.liftS.finite p ≫ (B.jet p 2 (z i)).coeHom) :
    Query t (liftF C p (B.liftS.finite p))
      (fun i => (Sky.action B p).act (x i))
      (qDust C q) (fun i => qDust C (π i)) := by
  refine ⟨_, hf, ?_⟩
  delta qDust
  dsimp only
  rw [← liftF_peal, ← liftF_comp, h, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [liftF_comp, liftF_comp, Sky.act_eq B p (hx i)]

private lemma section_eq (p : Nat.Primes) :
    SectionOf (qDust C B.shortS.rational) (liftF C p (B.liftS.finite p)) := by
  delta SectionOf qDust
  dsimp only
  exact Sky.section_eq B p

lemma caption (Y : GS ℚ) [Y.IsSplitSemiAV] {ι : Type} [Fintype ι] (b : Module.Basis ι ℚ Y.Lie)
    (p : Nat.Primes) (d : ι → Y.primary.dR p)
    (hd : ∀ i, Y.primary.tan p (d i) = Y.emptyMotive.tangentBasis p b i)
    (test : FinTest p (profile Y.cof) (profile double.obj)
      ((sill B).span Y.primary) ((sill B).span double))
    (htest : ∀ v n hy hx β,
      Quilled C Y.primary double B.scene B.hi (width n)
        ((sill B).high_hi Y.primary hy) ((sill B).high_hi double hx) p v β → test v n hy hx β) :
    Caption (profile Y.cof) (profile double.obj) () (lyra B Y b) (jetAction B p)
      (fun i => Periods.col p (d i).val) test := by
  have h : Y.primary.obj.DRWeights 0 1 := Y.low_primary.drWeights
  refine issue (fun v i => (drop_rep Y.primary h p v (d i)).smooth) (section_eq B p) ?_
  intro v n hy hx
  have sy := (sill B).high_hi Y.primary hy
  obtain ⟨f, pk⟩ := pick_quilled B Y.primary h p v (width n) sy ((sill B).high_hi double hx)
  exact relay B p f (test v n hy hx) (htest v n hy hx _ pk.2)
    (B.flame (width n)) (B.spark Y b (width n)) _ _ (fun i => drop_rep Y.primary h p v (d i))
    (hop B Y b h p v (width_nonneg n) sy pk.1 d hd)

end BSD.P5.Libra

end OAI.NumberTheory.BirchSwinnertonDyer
