module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tone
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Gear.Signal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Wallet

/-!
# Calibration into finite slots

A `Console` is the setup: full-depth signal and cabin, both already
available. This file calibrates on any short star, producing finite
readings with the tone identity. Subsequent files verify transfer,
vanishing and estimates.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Gear

open _root_.CategoryTheory CategoryTheory Limits Common Raw SharedCat FM P4 P2 Stars

structure Console (g : Gear) where
  s : g.Signal
  h : s.Current
  B : Cabin g.C
  room : B.Room g.D
  axes : (g.V : Set ℝ) ⊆ B.range

namespace Console

variable {g : Gear} (c : g.Console)

theorem exists_of {s : g.Signal} (h : s.Current) :
    ∃ c : g.Console, c.s = s := by
  obtain ⟨B,r,f⟩ := ((Cabin.eventually_room g.D).and
    (Cabin.eventually_contains ⟨g.V.finite_toSet,g.axes⟩)).exists
  exact ⟨⟨s,h,B,r,f⟩,rfl⟩

abbrev Cased (a : g.slot) := c.B.Covers g.D a.val

variable {T U : Shape}

theorem caseOf (h : g.Sharp T) : c.Cased h.slot :=
  ⟨c.room,fun _ m => c.axes (h.sub m),fun _ m => g.axes (h.sub m), fun _ => IsLocallyConstant.const _⟩

theorem supp (g : Gear) (d : ℝ) : Wide.Supported g.places (ticket g.S d) :=
  fun _ => ticket_supp d

abbrev upper (a : g.slot) (d : ℝ) := c.B.upper g.D a.val (ticket g.S d)
abbrev air := c.B.X g.M.ab
abbrev box (a : g.slot) (d : ℝ) := (firstCo ..).obj ((c.upper a d).page c.air)

variable {a : g.slot}

abbrev horn (h : c.Cased a) (d : ℝ) : g.principal a ⟶ c.box a d :=
  h.tone g.M.ab (supp g d)

theorem loud (h : c.Cased a) (d : ℝ) : Function.Surjective (pap (c.horn h d)) :=
  surjective_pap _

theorem quiet (h : c.Cased a) (d : ℝ) (y : PEl (g.principal a)) :
    pap (c.horn h d) y = 0 ↔ y ∈ asP (g.stage a d) := by
  have t := h.exact_tone g.M.ab (supp g d)
  have e : Wide.depths g.places (ticket g.S d) = fun _ => d := by
    funext v
    exact (congrArg Neg.neg (ticket_eq d v.property)).trans (neg_neg _)
  rw [e] at t
  exact (t.pel y).trans (asP_image _ _).symm

private def Good (T : Shape) (d : ℝ) (p : c.s.Probe T) : Prop :=
  ∀ h : g.Sharp T, ∃ i : p.y ≅ Pro.const.obj (c.box h.slot d),
    ∀ x y, c.s.Reads h x y →
      ap i.hom (ap p.p x) = pap (c.horn (c.caseOf h) d) y

private lemma exists_probe (T : Shape) (d : ℝ) : ∃ p, c.Good T d p := by
  by_cases h : g.Sharp T
  swap
  · exact ⟨c.s.probe T,fun f => (h f).elim⟩
  let f := c.s.project h
  have : Epi f := c.h.epi h
  let m := Pro.const.map (c.horn (c.caseOf h) d)
  have z : kernel.ι f ≫ m = 0 := by
    refine ap_ext fun x => ?_
    rw [ap_comp,ap_zero]
    refine (c.quiet _ _ _).mpr ((c.h.ker h _).mp ?_ d)
    change ap f _ = _
    rw [← ap_comp,kernel.condition,ap_zero]
  refine ⟨⟨_,c.s.π T ≫ Abelian.epiDesc f m z⟩,fun _ => ⟨Iso.refl _,fun x y e => ?_⟩⟩
  change ap (𝟙 _) (ap (_ ≫ Abelian.epiDesc f m z) x) = ap m y
  rw [ap_id,ap_comp,show ap (c.s.π T) x = ap f y from e,← ap_comp,Abelian.comp_epiDesc]

@[no_expose] def low (T : Shape) (d : ℝ) : c.s.Probe T := (c.exists_probe T d).choose

abbrev A := c.s.vox c.low

private theorem good (T : Shape) (d : ℝ) : c.Good T d (c.low T d) :=
  (c.exists_probe T d).choose_spec

/-- Finite read agrees with H¹ of the chart slot. -/
@[no_expose] def hears (h : g.Sharp T) (d : ℝ) :
    c.A.Q T d ≅ Pro.const.obj (c.box h.slot d) :=
  (c.good T d h).choose

variable {h : g.Sharp T} {d : ℝ} {x : c.A.E T.face} {y : PEl (g.principal h.slot)}

theorem full (fee pool) : c.A.Full (g.field fee pool) :=
  c.h.full ..

theorem calibrate (w : c.s.Reads h x y) (d : ℝ) :
    ap (c.hears h d).hom (c.A.read T d x) = pap (c.horn (c.caseOf h) d) y :=
  (c.good _ _ h).choose_spec x y w

theorem represent (h : g.Sharp T) (x : c.A.E T.face) :
    ∃ y, c.s.Reads h x y := by
  have := c.h.epi h
  obtain ⟨y,e⟩ := surjective_ap (c.s.project h) (c.A.read T ⊤ x)
  exact ⟨y,e.symm⟩

/-- Every calibrated slot element occurs from ambient. -/
theorem hear_epi (h : g.Sharp T) (d : ℝ) :
    Function.Surjective (c.A.read T d) := by
  intro z
  obtain ⟨y,e⟩ := c.loud (c.caseOf h) d (ap (c.hears h d).hom z)
  obtain ⟨x,w⟩ := (c.full 0 ∅).epi (T := T) ⟨h.sub,h.root⟩ (ap (c.s.project h) y)
  exact ⟨x,injective_ap (c.hears h d).hom ((c.calibrate w d).trans e)⟩

theorem silent (w : c.s.Reads h x y) :
    c.A.read T d x = 0 ↔ pap (c.horn (c.caseOf h) d) y = 0 := by
  rw [← c.calibrate w, ← (ap (c.hears h d).hom).map_zero]
  exact (injective_ap _).eq_iff.symm

theorem coarse (h : g.Sharp T) (z : c.A.read T ⊤ x = 0) :
    c.A.read T d x = 0 := by
  have w : c.s.Reads h x 0 := z.trans ((ap (c.s.project h)).map_zero).symm
  rw [c.silent w,map_zero]

theorem detect (h : g.Sharp T) (z : ∀ e : ℝ, d ≤ e → c.A.read T e x = 0) :
    c.A.read T ⊤ x = 0 := by
  obtain ⟨v,w⟩ := c.represent h x
  refine w.trans ((c.h.ker h v).mpr fun e => (c.quiet (c.caseOf h) _ _).mp ?_)
  have t := (c.caseOf h).tone_mono g.M.ab (supp g (max d e)) (supp g e)
    (ticket_le _ (le_max_right d e))
  have b := (c.silent w).mp (z _ (le_max_left d e))
  rw [horn, ← t,pap_comp,show pap _ v = 0 from b,map_zero]

abbrev relink (a b : g.slot) (l : a.val ≤ b.val) :=
  pap (g.actual.map (show a ⟶ b from homOfLE l))

lemma relink_self (v : PEl (g.principal a)) : relink a a le_rfl v = v := by
  change pap (g.actual.map (𝟙 a)) _ = _
  rw [CategoryTheory.Functor.map_id,pap_id]

lemma relink_comp {b e : g.slot} (l : a.val ≤ b.val) (m : b.val ≤ e.val)
    (v : PEl (g.principal a)) :
    relink b e m (relink a b l v) = relink a e (l.trans m) v := by
  unfold relink
  rw [← pap_comp,← Functor.map_comp]; rfl

theorem through (w : c.s.Reads h x y) (k : g.Sharp U) (p : T.Path U) :
    c.s.Reads k (c.A.via p.sub x) (relink h.slot k.slot p.le y) :=
  c.h.path _ _ p w

theorem slim (w : c.s.Reads h x y) {u} (l : T.Over u) (k : g.Sharp (T.atW u)) :
    c.s.Reads k x (relink h.slot k.slot (Shape.Path.shrink l).le y) := by
  have z := c.through w k (Shape.Path.shrink l)
  change c.s.Reads k (ap (c.A.F.map (𝟙 _)) x) _ at z
  rwa [CategoryTheory.Functor.map_id,ap_id] at z

end Console
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Gear
