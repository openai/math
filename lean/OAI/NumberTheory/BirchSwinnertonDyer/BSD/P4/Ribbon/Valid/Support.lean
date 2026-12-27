module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Coast
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rational
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore.Deck
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TransferGauge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Finite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Over
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Columns

/-!
# Support of step gauges

On valid ribbons, any pilot has its upper-end reading supported
on the footprint; likewise, the canonical integral layer and a
choice of splitting on each pair of section objects. This follows
by repeating the fixed-cutoff estimates with support in place of
price.
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Valid

open _root_.CategoryTheory CategoryTheory P2 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Wide Depth

variable {C : Context} {X : Ribbon} (hx : X.Valid C) (Y : Primary)

private abbrev T (X : Ribbon) (C : Context) := Raw.supportSys (C.inBlock (X.axes C))
private abbrev S (X : Ribbon) (C : Context) := Raw.supportSys (C.inBlockQ (X.axes C))

private lemma supported :
    XTide.Tame (T X C) Place.sizeR (0 : Unit → ℝ) (fun _ => hx.tide Y) := by
  intro J w r e
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro q mq
    have g := ((hx.shore Y).tame r e).frame mq
    have fr (i : J) : ((hx.tide Y).frame (q i)).Over (C.inBlock (X.axes C)) :=
      Valid.frame_over (r := X.prim Y (q i)) (C:=C) (hx.tag _)
    exact (Frame.Tame.of_over fr g.obj.ceil g.obj.floor).here
  · intro q t _ _ h
    exact (MapTame.of_over (fun i => primary_le_over hx (h i) Y)).here
  · exact ((Valid.frame_over (C:=C) (r := X.betti Y.obj) (hx.tag _)).band _).tame.here
  · intro q _
    exact (Band.MapTame.of_over (fun i => bettiOut_over hx Y (q i))).here
  · intro q k l _ _ _ _ i
    dsimp only [Function.comp_apply]
    rw [inv_betaBand]
    exact (bettiIn_over hx Y _).app _ _

private lemma snug :
    XTide.Tight (0 : Unit → ℝ) (fun _ => hx.tide Y) :=
  ⟨fun _ => .const .., fun _ => .const ..⟩

lemma step_over (q r : ℝ) : ((hx.shore Y).step q r).over (C.inBlock (X.axes C)) :=
  (hx.supported Y).here.layer (Raw.pack _) (hx.snug Y) q r ()

variable {q r : ℝ}

lemma berth_over (h : q ≤ r) :
    ((hx.tide Y).berth' (Raw.pack _) h).π.over (C.inBlock (X.axes C)) :=
  ((hx.supported Y).here.berth (hx.snug Y) (Raw.pack _) (min_le_right q r)).2.1 ()

private lemma pays (X : Ribbon) (C : Context) :
    (T X C).Preserves (S X C) (Shore.rat C.R) :=
  ⟨fun a => a, fun _ _ a => a⟩

private lemma back_finite_over (h : q ≤ r) (p : Nat.Primes) (k l : ℝ) :
    (Tide.Regular.back (hx.regular Y) h (.finite p) k l).over (C.inBlockQ (X.axes C)) := by
  let v : Place ℚ := .finite p
  let n := p.val ^ (repay p q r (max (l - k) 0) * Y.height)
  have hn : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ p.2.ne_zero)
  obtain ⟨g,eg,_,hg⟩ := primary_le_finite hx h Y p k l
  change (hx.tide Y).alphaBand h v k l ≫ g = n • 𝟙 _ at eg
  have := hx.regular Y h v k l
  have e : Tide.Regular.back (hx.regular Y) h v k l = (n : ℚ)⁻¹ • (Shore.rat C.R).map g := by
    rw [← cancel_epi (((hx.tide Y).toTide.push (Shore.rat C.R)).alphaBand h v k l),
        Tide.Regular.alphaBand_back, Linear.comp_smul, Tide.push_alphaBand]
    erw [← Functor.map_comp, eg, Functor.map_nsmul, (Shore.rat C.R).map_id,
      ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ hn]
    rfl
  rw [e]
  have over : ((Shore.rat C.R).map g).over (C.inBlockQ (X.axes C)) := hg
  intro i j
  rw [Proj.Hom.matrix_smul, Matrix.smul_apply]
  exact (C.R.aqSupport (physical (C.model.spread (X.axes C)))).smul_mem (over i j) _

lemma finite_retraction_over (h : q ≤ r) (p : Nat.Primes) (k l : ℝ) :
    ∃ g, ((hx.tide Y).toTide.push (Shore.rat C.R)).alphaBand h (.finite p) k l ≫ g = 𝟙 _
      ∧ g.over (C.inBlockQ (X.axes C)) :=
  ⟨_, Tide.Regular.alphaBand_back _ _ _ _ _, hx.back_finite_over Y h p k l⟩

variable (p : (hx.shore Y).QPilot)

private lemma arrives :
    XTide.Arrival (S X C) Place.sizeR (0 : Unit → ℝ)
      (X:=fun _ => (hx.tide Y).push (Shore.rat C.R)) (fun _ => p.atlas) where
  regular _ := hx.regular Y
  tame := (hx.supported Y).push (pays ..)
  tight := ⟨fun _ => .const .., fun _ => .const ..⟩
  band := by
    intro _ _ _ _ _ _ h w hw _ _ _ _ i
    cases w with
    | infinite z => cases z; exact (hw rfl).elim
    | finite p => exact hx.back_finite_over Y h p _ _
  anchored := XTide.Pilot.anchored (pays ..) (hx.supported Y).here (hx.snug Y) _

lemma upper_over (h : q ≤ r) {a} (hr : ((hx.shore Y).X r).High a) :
    ((p.read h).atE r hr).over (C.inBlockQ (X.axes C)) :=
  (hx.arrives Y p).upper h (.const ..) (fun _ => hr) ()

lemma upper_splits_over (h : q ≤ r) {a}
    (hq : ((hx.shore Y).X q).High a) (hr : ((hx.shore Y).X r).High a) :
    ∃ s : Splitting ((Shore.rat C.R).map ((hx.shore Y).alpha h hq hr)) ((p.read h).atE r hr),
      s.Over (C.inBlockQ (X.axes C)) := by
  rw [← Tide.push_alpha]
  have g := (hx.arrives Y p).sectionSplitting h (.const ..) (fun _ => hq) (fun _ => hr)
  exact ⟨_, g.r (), g.s ()⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Valid
