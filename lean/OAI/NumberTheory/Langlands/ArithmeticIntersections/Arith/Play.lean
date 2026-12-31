module

public import OAI.NumberTheory.Langlands.WireSys.DoubleSpec
public import OAI.NumberTheory.Langlands.WireSys.WireFlag
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Spectator
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Flag
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.FlagPass
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps
import OAI.NumberTheory.Langlands.RankLimit.HasScore.ScoreLimitOps
import OAI.NumberTheory.Langlands.RankLimit.ScorePassLift

/-!
# Arithmetic limit flag operations
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open Filter
open scoped Ac

abbrev BFlag {R : Arith} [Coherent R] (X : R.Bundle) :=
  R.wireSys.Silk X.gen

namespace Bridge

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}
  [∀ i, Coherent (R i)] [Coherent S]
  {p : Passage U R S} {A : ∀ i, (R i).Bundle} {B : S.Bundle}

/-- Weak convergence of L² flags through a bridge (no tail condition). -/
def Play (b : Bridge p A B) (x : ∀ i, BFlag (A i)) (y : BFlag B) : Prop :=
  b.HasScore (fun i => x i) y

namespace Play

attribute [local instance] cohMid cohWide

variable {b : Bridge p A B} {x : ∀ i, BFlag (A i)} {y : BFlag B}

theorem unique (h : b.Play x y) {y'} (h' : b.Play x y') : y = y' :=
  Score2.toScore_injective (HasScore.unique h h')

theorem add (h : b.Play x y) {x' y'} (h' : b.Play x' y') :
    b.Play (fun i => x i + x' i) (y + y') := by
  obtain ⟨z,hz,ez⟩ := hasScore_span.mp h
  obtain ⟨z',hz',ez'⟩ := hasScore_span.mp h'
  refine hasScore_span.mpr ⟨z + z', ?_, ?_⟩
  · rw [RankHom.mapScore_add]
    exact hz.add hz'
  · rw [RankHom.mapScore_add, ez, ez']
    rfl

theorem scale (h : b.Play x y) (r : ℝ) :
    b.Play (fun i => (x i).scale r) (y.scale r) := by
  obtain ⟨z,hz,ez⟩ := hasScore_span.mp h
  refine hasScore_span.mpr ⟨z.scale r, ?_, ?_⟩
  · rw [RankHom.mapScore_scale]
    exact hz.scale tendsto_const_nhds
  · rw [RankHom.mapScore_scale, ez]
    rfl

theorem lift {L : Arith} {s : Map S L} {l : ALim U R s}
    (b : Bridge l.pass A B) (y : BFlag B) : ∃ x, b.Play x y := by
  have ran (t : ℝ) : y.ge t ∈ Set.range ⇑b.toEnd.toBoundedLatticeHom := by
    obtain ⟨x,hx⟩ := b.exists_Cut (y.ge t)
    obtain ⟨z,_,hz⟩ := b.Cut_span.mp hx
    exact ⟨z,hz⟩
  obtain ⟨z,hz⟩ := b.toEnd.exists_mapScore one_pos
    (F := y.toScore) (dense_univ.mono (fun t _ => ran t))
  have z2 : z.L2 := (b.toEnd.l2_mapScore_iff one_pos z).mp (hz.symm ▸ y.l2)
  obtain ⟨x,hx⟩ := (l.pass.core.wideRankLimit b.ui).lift_rep
    (l.pass.core.wide_surjective b.ui) (b.fromMid.mapScore2 ⟨z,z2⟩)
  exact ⟨x,hasScore_span.mpr ⟨z,hx.hasScore,hz⟩⟩

end Play

variable {C : ∀ i, (R i).Bundle} {D : S.Bundle} {K : ∀ i, (R i).Bundle} {H : S.Bundle}

def Lines (b : Bridge p A B) (d : Bridge p C D)
    (f : ∀ i, RankHom (A i).Cut (C i).Cut) (g : RankHom B.Cut D.Cut) : Prop :=
  ∀ ⦃x y⦄, b.Cut x y → d.Cut (fun i => f i (x i)) (g y)

variable {b : Bridge p A B} {d : Bridge p C D}
  {f : ∀ i, RankHom (A i).Cut (C i).Cut} {g : RankHom B.Cut D.Cut}

theorem Play.map {x y} (h : b.Play x y) (e : b.Lines d f g) :
    d.Play (fun i => (f i).mapScore2 (x i)) (g.mapScore2 y) :=
  Dense.mono (fun _ hx => e hx) h

namespace Lines

omit [∀ i, Coherent (R i)] [Coherent S]

theorem comp {k : Bridge p K H} {f' g'} (e' : d.Lines k f' g') (e : b.Lines d f g) :
    b.Lines k (fun i => (f' i).comp (f i)) (g'.comp g) :=
  fun _ _ h => e' (e h)

theorem iso {f : ∀ i, IsoA (A i).gen (C i).gen} {g : IsoA B.gen D.gen}
    (e : b.GenMor d (fun i => (f i).hom) g.hom) :
    b.Lines d (fun i => (R i).wireSys.rankIso (f i)) (S.wireSys.rankIso g) :=
  fun _ _ h => e.push h

theorem symm_iso {f : ∀ i, IsoA (A i).gen (C i).gen} {g : IsoA B.gen D.gen}
    (e : b.GenMor d (fun i => (f i).hom) g.hom) :
    d.Lines b (fun i => (R i).wireSys.rankIso (f i).symm) (S.wireSys.rankIso g.symm) :=
  iso (b := d) (d := b) (f := fun i => (f i).symm) (g := g.symm) e.iso_inv

theorem iso_left {f : ∀ i, IsoA (A i).gen (C i).gen} {g : IsoA B.gen D.gen}
    (k : Bridge p K H) (e : b.GenMor d (fun i => (f i).hom) g.hom) :
    (k.tensor b).Lines (k.tensor d)
      (fun i => (R i).wireSys.rankIso ((IsoA.refl _).tensor (f i)))
      (S.wireSys.rankIso ((IsoA.refl _).tensor g)) :=
  iso (b := k.tensor b) (d := k.tensor d)
    (f := fun i => (IsoA.refl _).tensor (f i)) (g := (IsoA.refl _).tensor g)
    (k.GenMor_aid.tMap e)

variable (k : Bridge p K H) (b : Bridge p A B) (d : Bridge p C D)

theorem fst :
    b.Lines (b.tensor d) (fun i => (R i).wireSys.rankCyl (C i).gen) (S.wireSys.rankCyl D.gen) := by
  intro x y h
  have e := h.tensor d.Cut_top
  simp only [Sb.tensor_top] at e
  exact e

theorem snd :
    b.Lines (d.tensor b) (fun i => (R i).wireSys.rankLCyl (C i).gen) (S.wireSys.rankLCyl D.gen) :=
  fun _ _ h => (b.GenMor_tBraid d).push (fst b d h)

theorem cyl12 :
    (k.tensor b).Lines (k.tensor (b.tensor d))
      (fun i => (R i).wireSys.rkCyl12 (C i).gen)
      (S.wireSys.rkCyl12 D.gen) :=
  (iso (k.GenMor_tAssoc b d)).comp (fst (k.tensor b) d)

theorem cyl13 :
    (k.tensor b).Lines (k.tensor (d.tensor b))
      (fun i => (R i).wireSys.rkCyl13 (C i).gen)
      (S.wireSys.rkCyl13 D.gen) :=
  (iso_left k (b.GenMor_tBraid d)).comp (cyl12 k b d)

theorem fore :
    (k.tensor b).Lines ((d.tensor k).tensor b)
      (fun i => (R i).wireSys.fore (C i).gen)
      (S.wireSys.fore D.gen) :=
  (symm_iso (d.GenMor_tAssoc k b)).comp (snd (k.tensor b) d)

theorem aft :
    (k.tensor b).Lines ((k.tensor d).tensor b)
      (fun i => (R i).wireSys.aft (C i).gen)
      (S.wireSys.aft D.gen) :=
  (symm_iso (k.GenMor_tAssoc d b)).comp (cyl13 k b d)

end Lines
end Bridge
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
