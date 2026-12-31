module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Fretwork
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stage.Primed.Brewery
public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Coat.Deckhouse
import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Climate
import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Coat.Crew.RaiseLace
import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.TuneClean
import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Altimeter

/-!
# Shaved to unshaved

Our determination criterion primarily concerns peeled
projection. We upgrade to unpeeled by this diamond:

* if VC drops to zero, its output in the (C,C) patch vanishes
  on raising to (C,0);
* raising here and shaving into the day slot are jointly
  injective on H¹, at deep prices.

This is in a square: raising detected at the p cap; shaving
there is an iso. Primitives through both paths meet
unambiguously at the top (day) slot.
-/

@[expose] public section

noncomputable section

open Filter Function
open OAI.NumberTheory.Langlands.BlochKato.TP

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection

open scoped DC

section
variable {R : Type} [Ring R] {A B X Y : DC R}

private lemma pull_prim {f : X ⟶d Y} {x : X} (p : X.p 1 x = x) (d : X.d x = 0)
    (z : f.H 1 (X.cls 1 x) = 0) :
    ∃ y, Y.p 0 y = y ∧ Y.d y = f.f x :=
  Y.exists_primitive 0 (show (0:ℤ)+1 = 1 by rfl) (by rw [f.p_f,p]) (by rw [f.d_f,d,map_zero])
    ((f.H_cls 1 d).symm.trans z)

private lemma joint (u : X ⟶d A) (v : Y ⟶d B) {f : X ⟶d Y} (g : A ⟶d B)
    (comm : ∀ x, v.f (f.f x) = g.f (u.f x)) (cold : Subsingleton (B.cycles 0))
    (inj : Injective f.f)
    (lift : ∀ y a, v.f y = g.f a → ∃ x, f.f x = y)
    {x} (z : u.H 1 x = 0) (z' : f.H 1 x = 0) : x = 0 := by
  obtain ⟨x,p,d,rfl⟩ := X.exists_cls x
  obtain ⟨a,pa,da⟩ := pull_prim p d z
  obtain ⟨y,py,dy⟩ := pull_prim p d z'
  have ok : v.f y = g.f a := by
    have cycle : v.f y - g.f a ∈ B.cycles 0 := DC.mem_cycles.mpr
      ⟨by rw [map_sub,v.p_f,g.p_f,py,pa],by rw [map_sub,v.d_f,g.d_f,dy,da,comm,sub_self]⟩
    exact sub_eq_zero.mp (congrArg Subtype.val (cold.elim ⟨_,cycle⟩ 0))
  obtain ⟨s,rfl⟩ := lift y a ok
  rw [f.d_f] at dy
  rw [← inj dy,X.cls_d]
end

open Studio Fabric Scale CMP FIN CX.Arc ENV
open scoped NNReal

private lemma tested {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D]
    [IsOrderedAddMonoid D] {L : Set D} {F G : Fabric R D}
    {f : F.Op G L 0} {d s} (h : d ≤ s) {S : List (ℝ →+o D)}
    (lace : DC.Lace (f.diag d) (f.capDiag S d) (F.slotCap S L d) (G.slotCap S L d))
    (a : Bijective (F.capUp S L h).f) (b : Bijective (G.capUp S L h).f)
    (cold : Subsingleton ((G.slot L s).cycles 0))
    {x} (z : (F.up L h).H 1 x = 0) (z' : (f.diag d).H 1 x = 0) : x = 0 := by
  refine joint _ (G.up L h) (f.diag s) ?_ cold lace.top ?_ z z'
  · have eq : (G.up L h).comp (f.diag d) = (f.diag s).comp (F.up L h) :=
      (f.post _ h).trans (f.pre h _).symm
    exact fun x => congrArg (fun k : _ ⟶d _ => k.f x) eq
  · intro y t e
    refine (lace.trans (.of_bij (g := f.capDiag S s) lace.bot a b ?_)).lift
      (x' := (F.slotCap S L s).f t) ?_
    · intro x
      exact (f.capMap_post S _ h _).trans (f.capMap_pre S h _ x).symm
    · rw [DC.Hom.comp_f,LinearMap.comp_apply, ← G.slotCap_up_step,e]
      exact (f.capMap_slot S _ _).symm

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K] {p : ℕ} [Fact p.Prime]
    {A : Stage K} {I : Type} [Fintype I] [DecidableEq I]

open Local
open scoped Classical

private theorem cap (Q : FIN.Route) (x : ℕ) {F : Fabric A.E.R (Paint K)}
    (h : F.Covered) :
    Bijective (F.capUp [timer p (tack K x)] ∅ (neg_le_neg
      (drip_mono K x Q.day_le_cold))).f := by
  refine off_place h (x := x) (tuner p) _
    (d := Finsupp.single FIN.arch (Q.D:ℝ)) (Finsupp.single_nonneg.mpr Q.D.2) ?_ ?_
  · apply Finsupp.single_eq_of_ne
    intro eq; cases eq
  · rw [FIN.Route.day,map_sub]
    abel

variable {Q : Bench A p I}
    {S : Shader p I} {O : Coat S Q.tier}
    {ρ : AbsGal ℚ →* Matrix I I ℤ_[p]} (c : O.Crew ρ Q.S)

private abbrev go (Q : Bench A p I) (x : ℕ) (n : ℕ) (a b a' b' : ℝ) :=
  (((Q.tier.raise x a b a' b').op n).diag (-drip K x Q.cold)).H 1

private lemma evening {t : Season K} {W : Warp A.E.R (Paint K)}
    (home : House W p t) (width : ∀ q, t.pole q = Pole.width q) (x : ℕ)
    {V : Finset VPlace} (wet : (V.erase archPin).Nonempty) :
    ∀ᶠ d in atTop, ∀ n, Subsingleton (((W.F n).slot ∅ (slipway V x d 0)).cycles 0) := by
  refine slipway_deep wet x 0 width
    (P := fun s => ∀ n, Subsingleton (((W.F n).slot ∅ s).cycles 0)) ?_
  refine ⟨-t.rug x - t.b x,fun q hq n => ?_⟩
  have pos := (home.loom n).pos.slot ∅ (mark x q)
  have lo : ((W.F n).slot ∅ (mark x q)).AtLeast ({x} : Finset ℕ).card := by
    refine (home.boost n).lower (l := .nil) trivial _ (by simp) ?_
    refine ⟨0, ⟨le_rfl, fun _ _ => (home.loom n).ok.free⟩, ?_⟩
    simpa [Bed.w] using (le_sub_iff_add_le'.mp hq)
  have zero := pos.cycle_zero (lo 0 (by simp))
  exact ⟨fun a b => (zero a).trans (zero b).symm⟩

include c

private lemma go_go {a b a' b' a'' b'' : ℝ} (x n)
    (s : S.Step a b a' b') (t : S.Step a' b' a'' b'') (z) :
    go Q x n a' b' a'' b'' (go Q x n a b a' b' z) = go Q x n a b a'' b'' z := by
  unfold go
  rw [← c.raise_comp x s t]
  rw [← LinearMap.comp_apply, ← DC.Hom.comp_H, ← Op.putL_diag]
  rfl

omit c in
/-- At every level: for each VC element with zero drop, vanishing
upon rising, restoring, shaving implies vanishing already after
restoring. -/
def Diamond (Q : Bench A p I) : Prop :=
  ∀ n x v, ((vcFall Q x).slot.f n).H 1 v = 0 →
    let y := ((Q.rawTest.out x).f n).H 1 (((vcRise Q x).slot.f n).H 1 v)
    ((((Q.vx x).up Q.day_le_cold).slot.f n).H 1 y = 0 → y = 0)

private lemma cross (home : House (A.spools.warp p) p A.bed) (lo : 0 ≤ Q.b.a)
    (hi : Q.b.a ≤ Q.b.C) (n : ℕ) (x : ↥Q.J)
    (cold : Subsingleton
      ((((Q.tier.patch x Q.b.C 0).F n).slot ∅ (-drip K x Q.day)).cycles 0))
    (v) (zero : go Q x n 0 Q.b.C 0 0 v = 0) :
    let y := go Q x n Q.b.a Q.b.C Q.b.C Q.b.C (go Q x n 0 Q.b.C Q.b.a Q.b.C v)
    ((((Q.vx x).up Q.day_le_cold).slot.f n).H 1 y = 0 → y = 0) := by
  let a := Q.b.a
  let b := Q.b.C
  have h0 := c.house home x b b
  have h1 := c.house home x b 0
  have s : S.Step b b b 0 := ⟨fun _ => le_rfl, fun _ => lo.trans hi⟩
  have lace := c.raise_lace x s n
    ((h0.silent (.nil x) n).radReg p x) ((h1.silent (.nil x) n).radReg p x)
    (-drip K x Q.cold)
  rw [Op.cut, Op.restrict_refl] at lace

  intro y z
  refine tested (neg_le_neg (drip_mono K x Q.day_le_cold)) lace
    (cap Q.toRoute x (h0.loom n).covered) (cap Q.toRoute x (h1.loom n).covered) cold z ?_
  change go Q x n b b b 0 (go Q x n a b b b (go Q x n 0 b a b v)) = 0
  have s' : S.Step 0 b 0 0 := ⟨fun _ => le_rfl, fun _ => lo.trans hi⟩
  have t : S.Step 0 0 b 0 := ⟨fun _ => lo.trans hi, fun _ => le_rfl⟩
  have eq : go Q x n 0 b 0 0 v = 0 := zero
  rw [go_go c (a' := a), go_go c _ _ _ s, ← go_go c _ _ s' t,eq,map_zero]
  · exact ⟨fun _ => lo.trans hi, fun _ => le_rfl⟩
  · exact ⟨fun _ => lo, fun _ => le_rfl⟩
  · exact ⟨fun _ => hi, fun _ => le_rfl⟩

theorem diamond (prim : A.Primed) (ch : ∀ U, (A.F U).Chord)
    (lo : 0 ≤ Q.b.a) (hi : Q.b.a ≤ Q.b.C)
    (arch : FIN.arch ∈ Q.S) (wet : (Q.S.erase FIN.arch).Nonempty) :
    ∀ᶠ d in atTop, Diamond (deeper Q d) := by
  have home := prim.house p ch
  have ev (x : ↥Q.J) := evening (c.house home x Q.b.C 0) (fun _ => rfl) x wet
  filter_upwards [(NNReal.tendsto_coe_atTop.mpr tendsto_id).eventually
    (eventually_all.mpr ev)] with d h
  intro n x v z
  refine cross (Q := deeper Q d) c home lo hi n x ?_ v z
  rw [drip_day _ (deeper Q d).toRoute arch]
  exact h x n

end OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection
