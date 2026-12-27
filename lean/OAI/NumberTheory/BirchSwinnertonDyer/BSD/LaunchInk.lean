module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.Ink
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPortWave
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.AtlanticSplit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.Withdrawal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Valid.Compass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.GuardAPI

/-!
# Supported local stars

`pondL_ink` proves support for the action on local Laurent slots
before adjoining exponential delay.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant

open _root_.CategoryTheory CategoryTheory Depth P2 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Wide Shore OpenPort P3.Vol

variable {B : Basin} (c : Cove B) (U : Primary) (v : Place ℚ)

abbrev deckL (a : c.Test) := ((B.buoy U (c.bay a)).sea 0).LA v

theorem deckL_over (a) : selvage B.toContext (deckL c U v a) :=
  selvage_LA _ _ (frame_over _ _ _ _) _

open Laurent

open Filter
section
variable (C : Context) {a b : C.Coast}

lemma local_over {A D : Sea C.R} (hA : A.frame.Over (block C))
    (hD : D.frame.Over (block C))
    {m : A.wide ⟶ D.wide} (h : A.Lifts D m) (hm : m.Over (block C)) :
    hem C ((A.ofSmooth D m h).localMap v) := by
  intro j i
  obtain ⟨k,s⟩ := (m.localMap v).low (i : ℤ)
  obtain ⟨l,t⟩ := (m.localMap v).high ((j+1 : ℤ) : ℝ)
  rw [Atlantic.ofSmooth_local,Band.Hom.laurent_apply _ _ _
    (s.mono le_rfl (Int.floor_le _)) (t.mono (Int.le_ceil _) le_rfl) le_rfl (lt_add_one _)]
  exact (bandProj_over C A hA v _ _ () i).comp
    (((hm.localMap v).app _ _).comp (bandIncl_over C D hD v _ _ j ()))

private lemma carried {r} (hr : 0 ≤ r)
    {f : (C.buoy U a).toShore ⟶ (C.buoy U b).toShore}
    {m : (C.buoy U a).X 0 ⟶ (C.buoy U b).X r} {h : Wet m}
    (eq : f.Rep (smooth m h)) (hm : m.Over (block C)) :
    Ink C (((C.buoy U a).sea 0).LA v) (((C.buoy U b).sea 0).LA v) (archLMap v f) := by
  have := (C.good_buoy U b).riseL_iso v le_rfl hr
  let j := riseL (C.buoy U b).toShore v hr
  rw [← Category.comp_id (archLMap v f), ← IsIso.hom_inv_id j, ← Category.assoc,
    archL_rule' v (C.good_buoy U b) hr eq]
  exact Ink.comp (.litMap (local_over v C (A := (C.buoy U a).sea 0)
    (D := (C.buoy U b).sea r) (m := m) (frame_over _ _ _ _) (frame_over _ _ _ _) h hm))
    (withdrawal U b hr v (IsIso.hom_inv_id j))

private lemma route (h : a ≤ b) :
    Ink C (((C.buoy U a).sea 0).LA v) (((C.buoy U b).sea 0).LA v)
      (archLMap v ((C.pond U).arr h)) := by
  obtain ⟨r,e,hr⟩ := (((C.rock_valid b).arithmetic.switch_eventually
    (C.rock_star h) 0).and (eventually_ge_atTop 0)).exists
  exact carried U v C hr ((C.rock_valid a).rep_ferry (C.rock_valid b)
    (C.rock_via h) (A := U) (.inl e)) (switch_over C U h e)

end

variable {a b : c.Test}

lemma pondL_cut_ink (a : c.Test) (s) :
    Ink B.toContext (deckL c U v a) (deckL c U v a) ((c.pondL U v).cut a s) := by
  let hx := B.rock_valid (c.bay a)
  change Ink _ _ _ (archLMap v (hx.cut U s))
  rw [archL_eq v (c.good U a) (hx.rep_prism U s 0)]
  exact Ink.litMap (fun y x i j =>
    axis_le _ (c.bay a) ((hx.asPrim U 0).prismAt_over s v y x i j))

private theorem calm_split (C : Context) {X Y : Calm C.R}
    (hx : (X.frame 0).Over (block C)) (hy : (Y.frame 0).Over (block C))
    (f : X ⟶ Y) (hf : (f.app 0).Over (block C))
    {e : Epic (f.app 0)}
    (h₀ : Epic.Tame C.tame Place.sizeR (0 : Unit → ℝ) (fun _ => e))
    (h₁ : Epic.Tame (seam C) Place.sizeR (0 : Unit → ℝ) (fun _ => e))
    (v) :
    ∃ e : SplitEpi ((f.sea 0).localMap v), hem C e.section_ ∧ e.section_.mat.Nondec :=
  ⟨Atlantic.ofSmooth_local_split (hf := (f.wet 0).lifts) h₀
      (f.steady.app (.const ..)) v,
    hem_of_tame C (h₁.laurent hx.tame hy.tame hx.tame.coords hy.tame.coords hf.tame (.const ..)),
    Mat.drop_zero_iff.mp (e.laurent_drop (X.frame 0) (Y.frame 0) (X.sea 0).coords (Y.sea 0).coords v)⟩

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Mat.Nondec.send
    {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    {X Y : DSeq C} {f : Mat X Y} (h : f.Nondec)
    (F : C ⥤ D) [F.Additive] :
    (f.map F).Nondec := by
  intro y x g
  apply h (i:=y) (j:=x)
  intro e
  apply g
  rw [Mat.map_apply,e,F.map_zero]

private theorem pondL_shrink (h : a.Shrink b) :
    ∃ e : SplitEpi ((c.pondL U v).arr h.le),
      Ink B.toContext (deckL c U v b) (deckL c U v a) e.section_ ∧
      e.section_.mat.Nondec := by
  let sh := h.incl c.domain_le
  let f := B.cArr U sh.le sh.center
  have eq : (c.pondL U v).arr h.le =
      (lit _).map ((f.sea 0).localMap v) := by
    change archLMap v ((B.pond U).arr sh.le) = _
    rw [B.pond_arr_fixed _ _ sh.center,archL_eq _ (c.good U b) (f.rep 0)]
    rfl
  rw [eq]
  obtain ⟨_,h₀,h₁⟩ := swell B.toContext U sh 0
  obtain ⟨e,r,s⟩ := calm_split B.toContext (frame_over _ _ _ _) (frame_over _ _ _ _) f
    (cArr_over _ _ _ _ _) h₀ h₁ v
  exact ⟨e.map (lit _),.litMap r,s.send (Ban.evalRaw B.R.W.actArchA)⟩

theorem pondL_ink (e : c.Step a b) :
    Ink B.toContext (deckL c U v a) (deckL c U v b) ((c.pondL U v).step e) := by
  cases e with
  | cut s _ => exact pondL_cut_ink c U v a s
  | arr h => exact route U v B.toContext (a := c.bay a) (b := c.bay b) h
  | inv s h =>
    obtain ⟨e,he,_⟩ := pondL_shrink c U v h.toShrink
    rw [Pond.step, ← Category.id_comp ((c.pondL U v).inv h),
      ← e.id, Category.assoc, (c.pondL_laws U v).arr_inv h]
    exact he.comp (pondL_cut_ink c U v _ _)
  | remove m j r h =>
    let f := B.cRemove U (c.paddle m) (h.incl c.domain_le)
    exact carried U v B.toContext le_rfl (f.rep 0)
      (cRemove_over _ U (c.paddle m) (h.incl c.domain_le) _)

theorem pmL_ink (e : c.Step a b) :
    PMInk B.toContext (deckL c U v a) (deckL c U v b) ((c.pmL U v).step e) := by
  rw [c.pmL_step]
  exact (PMInk.staticMap (pondL_ink c U v e)).comp
    (PMInk.exp _ (deckL_over c U v b) (fun _ => pondL_cut_ink c U v b _))

theorem pmL_cut_ink (a : c.Test) (s) :
    PMInk B.toContext (deckL c U v a) (deckL c U v a) ((c.pmL U v).cut a s) :=
  PMInk.staticMap (pondL_cut_ink c U v a s)

theorem pmL_shrink (h : a.Shrink b) :
    ∃ e : SplitEpi ((c.pmL U v).arr h.le),
      PMInk B.toContext (deckL c U v b) (deckL c U v a) e.section_ ∧
      e.section_.mat.Nondec := by
  obtain ⟨e,r,s⟩ := pondL_shrink c U v h
  erw [(c.keepL _ _).twist_arr_same _ h.center]
  exact ⟨e.map (mist _),PMInk.staticMap r,s.send (Formal.embed _)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant
