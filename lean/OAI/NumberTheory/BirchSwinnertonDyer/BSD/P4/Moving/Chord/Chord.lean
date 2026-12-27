module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Moving.Harp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Stair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Slice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Zone

/-!
# The leg relation and its finite movement

The two-term presentation on charts; the movement descends through
the relation by the *finite square* from transport, since the
relation word moves too and the matrix is the same on both sides.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Moving
open _root_.CategoryTheory CategoryTheory Limits P2 P3 Probe SharedCat Log
open SliceR Mask.Test Bead Active
open scoped SharedCat.Cut


open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
namespace Chord

variable {C : Context} {i : C.model.axes}
  {U : C.R.sat.C} {A : Finset ℝ} {t : Mask.Test C.R A U}
  {s s' : Spec} {x y : Wrd Unit}

/-- The relation term; a pair of Tate letters at the endpoints. -/
abbrev ante (s : Spec) (x : Wrd Unit) :=
  x * Leg.tpair () s.hi s.lo

lemma mate {J : Slope} (h : Fits J s s') (m : WW.Matched J x y) :
    WW.Matched J (ante s x) (ante s' y) :=
  .mul m (.mul (.ins h.2.le) (.ins h.1.le))

section

variable (C s)

abbrev stair : (hub C).Stair where
  x := ()
  q _ := s.lo
  r _ := s.hi
  light := hub_light C
  lq := Lin.const _ _
  lr := Lin.const _ _
  le _ := s.lt.le

lemma fee : (stair C s).coat.fee = -(hubCut C s).val := by
  rw [(stair C s).coat_fee]
  unfold hubCut
  rw [WX.coe_beadCut_one]
  rfl

variable (x)

abbrev op : (hub C).Recipe (word C (ante s x)) (word C x) :=
  (stair C s).coat.peel (word C x)

abbrev rev : (hub C).Recipe (word C x) (word C (ante s x)) :=
  (stair C s).coat.wrap (word C x)

lemma exchange :
    (hub C).Exchange (-(hubCut C s).val) (hubCut C s).val (op C s x) (rev C s x) := by
  have h := WX.exchange_peel (stair C s).coat (hub_valid C x)
  rw [fee,neg_neg] at h
  exact h

/-- Fully priced relation. -/
abbrev rel :=
  (hub C).station.evalX (-(hubCut C s).val) (op C s x)

/-- This is exactly multiplication by the leg, up to the isomorphism
of relation terms provided by peeling. -/
lemma wraps :
    ((rel C s x).relax (neg_nonpos.mpr (hubCut C s).property)).Wraps (hubCut C s) :=
  ⟨_,rfl,_,(exchange C s x).inverted⟩

end

section

private abbrev peelMatrix (p : Nat.Primes) (ι κ : Shape) :
    Matrix ι (ι × κ) ℤ_[p] :=
  Matrix.of fun j k => if j = k.1 then 1 else 0

private lemma same_aux (p : Nat.Primes) {ι ι' : Shape} (h : ι = ι') (κ : Shape) :
    HEq (peelMatrix p ι κ) (peelMatrix p ι' κ) := by subst ι'; rfl

private lemma mat (i : C.model.axes) (s : Spec) (x : Wrd Unit) (p : Nat.Primes) g :
    (op C s x i).mat p g = peelMatrix p x.ι (Leg.tpair () s.hi s.lo).ι := by
  ext j k
  exact Leg.Satin.perm_apply _ _ _ _

lemma same (i : C.model.axes) (m : x.ι = y.ι) (p : Nat.Primes) (g) :
    HEq ((op C s x i).mat p g) ((op C s' y i).mat p g) := by
  rw [mat,mat]
  exact same_aux p m (Leg.tpair () s.hi s.lo).ι

end

section

variable {R : Realization} [R.World] {p : Nat.Primes} {S : Sense R p Unit}

private lemma cancel {f : WOp x y} {g : WOp y x}
    (sf : f.Single .glob) (sg : g.Single .glob)
    (rf : f.Admits S []) (rg : g.Admits S [])
    (inv : ∀ u, g.mat p u * f.mat p u = 1)
    (nn : 0 ≤ STw.ofTT p f.cost + STw.ofTT p g.cost) :
    (f.evalX S).comp (g.evalX S) = (Sat.id _).relax nn := by
  have fc : (f.comp g).Single .glob := by simp [sf,sg]
  exact fc.eval_eq (WOp.single_id _ _) (WKey.wfAt_glob _)
    (rf.comp rg).ready (by simp)
    (d := STw.ofTT p f.cost + STw.ofTT p g.cost)
    (by simp) (by simpa)
    (by intro u _; unfold WOp.testMat; rw [WOp.mat_id,WOp.mat_comp,inv])

end

section

variable (i s x) (b : Power)

abbrev mark := (tw (hub C) i b).cut (hubCut C s)

abbrev flash := (op C s x i).evalX (watch i b)

lemma cost : STw.ofTT b.p (op C s x i).cost = -(mark i s b).val := by
  change STw.ofTT b.p ((stair C s).coat.peel (word C x) i).cost = _
  rw [Leg.Coat.cost_peel,fee]
  exact map_neg (tw (hub C) i b).lin _

lemma free : STw.ofTT b.p (op C s x i).cost ≤ 0 := by
  exact (cost ..).le.trans (neg_nonpos.mpr (mark i s b).prop)

lemma single : (op C s x i).Single .glob :=
  (exchange C s x).works.single i

lemma admits : (op C s x i).Admits (watch i b) [] :=
  (exchange C s x).works.has.admits (Active.s (hub C) i b)

lemma flash_wraps :
    ((flash i s x b).relax (free i s x b)).Wraps (mark i s b) := by
  have sf := single i s x
  have sg : (rev C s x i).Single .glob := (exchange C s x).rev.single i
  have rf := admits i s x b
  have rg : (rev C s x i).Admits (watch i b) [] :=
    (exchange C s x).rev.has.admits (Active.s (hub C) i b)
  have k : STw.ofTT b.p (rev C s x i).cost = (mark i s b).val := by
    change STw.ofTT b.p ((stair C s).coat.wrap (word C x) i).cost = _
    rw [Leg.Coat.cost_wrap,fee]
    simp
    rfl
  have inv : (flash i s x b).InvertedBy ((rev C s x i).evalX (watch i b)) :=
    ⟨by erw [cost i s x b,k,neg_add_cancel],
      cancel sf sg rf rg ((exchange C s x).left_id i _) _,
      cancel sg sf rg rf ((exchange C s x).right_id i _) _⟩
  exact ⟨_, rfl, _, inv.relax (cost i s x b).le k.le⟩

end

variable (a : Beam t (hub C) i)
  (h : Fits t.band.slope s s') (m : t.WMatch x y)
  (b : Power)

/-- Motion at a sensor. -/
abbrev call := a.air (x := word C x) (y := word C y) m b

open Across

/-- The relation square on sensor charts. -/
lemma square {d e} (l : t.OMatch (watch i b) d e) :
    (gauges U (watch i b)).map (((flash i s x b).relax (free ..)).now d) ≫
        (call a m b).app d e l =
      (call a (mate h m) b).app d e l ≫
        (gauges U (watch i b)).map (((flash i s' y b).relax (free ..)).now e) :=
  t.globe (watch i b) (a.lit b) (single i _ _) (single i _ _)
    (same i m.ι _) (admits ..) (admits ..) (mate h m) m l l _ _

open QSlot

private lemma pass_aux {T : Type} {D E : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    [Category* D] [Abelian D] [Category* E] [Abelian E]
    (F : D ⥤ E) [F.Additive] {X Y X' Y' : T ⥤ D}
    {p q : Cut T} {u : Sat X' X 0} {v : Sat Y' Y 0}
    (hu : u.Wraps p) (hv : v.Wraps q) {r : T → T → Prop}
    {f : Across.One F X Y r} (g : Across.One F X' Y' r)
    (sq : ∀ d e l, F.map (u.now d) ≫ f.app d e l =
      g.app d e l ≫ F.map (v.now e)) :
    f.Passes [p] [q] := by
  intro d e l p' hp
  obtain rfl : p' = p := List.mem_singleton.mp hp
  obtain ⟨i,hi⟩ := hu.cut d
  obtain ⟨j,hj⟩ := hv.cut e
  change F.map (inc X _ d) ≫ _ = _
  have k : inc Y q e ≫ (π Y [q]).app e = 0 := π_kills Y _ e q (by simp)
  rw [← cancel_epi (F.map i.hom), ← F.map_comp_assoc, hi,
    ← Category.assoc, sq, Category.assoc, ← F.map_comp, ← hj, Category.assoc,
    k, comp_zero, Functor.map_zero, comp_zero, comp_zero]

include h in
/-- Hence motion descends to the leg. -/
lemma passes : (call a m b).Passes (keys i b s) (keys i b s') :=
  pass_aux _ (flash_wraps ..) (flash_wraps ..) (call a (mate h m) b)
    (fun _ _ => square a h m b)

end Chord
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Moving
