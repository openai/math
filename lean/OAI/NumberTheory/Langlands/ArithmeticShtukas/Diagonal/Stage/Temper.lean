module

public import OAI.NumberTheory.Langlands.LatticeModifications.Flint
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Rayed
public import OAI.NumberTheory.Langlands.Cloud.CloudArmor
public import OAI.NumberTheory.Langlands.Stock.RankArmor
import OAI.NumberTheory.Langlands.SplitExact
import OAI.NumberTheory.Langlands.SbFactor

/-!
# Blade over the thin lens: active pairing
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Stage
open Confluence Filter LatticeModifications Depths
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
    {s : Stage σ S} [QLinear s.D.C]
    [Wires.ExtensionKit.{0,0}]

abbrev centeredRoot (s : Stage σ S) [QLinear s.D.C] : TFun K s.D.bench.N :=
  s.root.seq s.D.R.stored.into

section Day

variable {t : {x : ℝ // 0 < x}} {d : ℝ} {j : s.Day t} (w : Shuttle s.D j.big)

omit [QLinear s.D.C] [Wires.ExtensionKit] in
private theorem unscale (t : {x : ℝ // 0 < x}) {X Y : Aperture s.D.C t} (f : Mor X Y) :
    (len _).rk f = (len s.D.C).rk (Aperture.incl.map f) / t := by
  change (len _).sb f.range = _
  rw [Aperture.sb_eq, (Aperture.exact _ _).sub_range]
  rfl

omit [Wires.ExtensionKit] in
theorem centeredRoot_mul (X Y) : (s.centeredRoot.mul X Y) = IsoA.refl _ := by
  apply IsoA.ext
  change aid _ ≫ₐ s.D.R.stored.into.map (aid _) = aid _
  erw [Mor.aid_seq, AF.map_aid]

theorem bright (h : j.Laws d) :
    s.D.bench.Bright (G := centeredRoot s) (s.D.armor.eye t) (fun _ _ => j.Rayed w) := by
  refine ⟨fun hf hf' => Day.Rayed.seq h hf hf',fun hf hf' => Day.Rayed.add h hf hf', ?_,?_⟩
  · intro Z X Y f g hf
    unfold Bench.wrapLeft
    simp only [centeredRoot_mul, IsoA.refl_hom, IsoA.refl_inv]
    erw [AF.map_aid, AF.map_aid, Mor.aid_seq, Mor.aid_seq, Mor.seq_aid, Mor.seq_aid]
    exact Day.Rayed.left h hf Z
  · intro X Y f g hf
    erw [unscale (s:=s) t, unscale (s:=s) t]
    exact congrArg (· / t.1) (Day.Rayed.rank h hf)
end Day

variable {N : Ac.{0}} [Tensor N] [QLinear N] {W : Stock N S}
    [W.Sound] {hw : W.Prepared} {G : TFun K N}
    [Serre.Available.{0}] {I : Type} {U : UFrame I}
    {t : I → {x : ℝ // 0 < x}}
    {L : Lens ((W.armor hw).eye ()) U (fun i => s.D.armor.eye (t i))}
    {d : I → ℝ} {j : ∀ i, s.Day (t i)}

theorem temper (onto : Function.Surjective G.toAF.obj)
    (k : L.From G (fun _ => centeredRoot s))
    (b : s.Floor (G.toAF.seq W.F))
    (w : ∀ i, Shuttle s.D (j i).big)
    (day : ∀ᶠ i in U.f, (j i).Laws (d i) ∧ (j i).Horizontal b)
    (fixed : ∀ X Y a, L.Rel (k.cross X) (k.cross Y) a (fun _ => b.fixed a))
    (fresh : ∀ ⦃X Y⦄ (a : W.arr (G X) (G Y)), ∀ᶠ i in U.f,
      s.D.R.active.Commute (b.fixed a) (w i).u.hom) :
    Lens.Alight k (fun i _ _ => (j i).Rayed (w i)) := by
  refine ⟨⟨?_,?_⟩,day.mono (fun i h => bright _ h.1),?_⟩
  · intro X
    obtain ⟨Z, ⟨e⟩⟩ := W.essSurj X
    obtain ⟨Y,rfl⟩ := onto Z
    exact ⟨Y,e.inv,e.hom,e.inv_hom⟩
  · intro X
    obtain ⟨Y,rfl⟩ := onto X
    exact ⟨Y,aid _,aid _,Mor.aid_seq _,Stored.supports_aid ..⟩
  · intro X Y a
    refine ⟨_, (fixed X Y a).clasp.dawn, ?_⟩
    filter_upwards [fresh (X:=X) (Y:=Y) a,day] with i hi h
    exact h.2.rayed _ hi

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Stage

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Stage
open scoped Ac

theorem clear {N : Ac.{0}} [Tensor N] {S : Store.{0}} (W : Stock N S)
    [W.Sound] {X Y : W.C} (f : Mor X Y) : f.Regular := by
  obtain ⟨g,hg⟩ := Stock.Sound.split (W := W) _ f.factor_epic
  obtain ⟨s,hs⟩ := Stock.Sound.split (W := W) _ f.range.proj_epic
  obtain ⟨r,hr,_⟩ := f.range.short.left_of_right_split s hs
  refine ⟨r ≫ₐ g,?_⟩
  conv => lhs; arg 1; rw [← f.factor_incl]
  conv => lhs; arg 2; arg 2; rw [← f.factor_incl]
  rw [Mor.seq_assoc, Mor.seq_assoc, ← Mor.seq_assoc _ r, hr, Mor.aid_seq,
    ← Mor.seq_assoc g, hg, Mor.aid_seq, Mor.factor_incl]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Stage
