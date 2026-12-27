module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ZoneLimb
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Active
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Still
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Match

/-!
# Chamber of placements on a covered block

* windows `h.wx u`
* nominal twist scaling `h.tm u`
* reindex along rows
* splitting of zones
* scaled trays
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers
open P6 Motion P2 SharedCat Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {C : Context} {k} {G : EdgeKit C.R.W.arch (Cab k)}
variable {s t z : Finset ℝ} {I J : Type} {v : J → ℝ}
variable (h : C.Covers G s) (u : I → ℝ)

abbrev wx := h.zone.wx (mag u k)

/-- Scale nominal plain twists to physical (leg) twists. -/
abbrev tm : TMap (NT u s) (h.wx u).T :=
  (Scale.cab u k).actual C.R s

lemma aligned :
    (h.tm u).Aligned (nominalRays u s) (actualRays (h.wx u).b s) :=
  (Scale.proper_cab u k).aligned_actual C.R

lemma tm_reference :
    h.tm u (reference C.R u s) =
      h.zone.anchor _ (fun p => p.2.val.dock) :=
  h.zone.actual_reference _ _

lemma tm_apply (x : NT u s) :
    h.tm u x = LegTwist.plain ((Scale.cab u k).tau C.R s x) := rfl

lemma tm_lin (x : NT u s) :
    (h.tm u).lin x = LegTwist.plain (((Scale.cab u k).tau C.R s).lin x) := rfl

variable {u}

/-- Row reindexing. -/
abbrev step (r : J → I) (hr : Lin v (u ∘ r)) :
    (h.wx u).Step (h.wx v) :=
  h.zone.step (row r) (hr.comp Prod.fst)

section
variable (r : J → I) (hr : Lin v (u ∘ r))

lemma step_word (x : I × Cab k → Wrd ↥s) :
    (h.step r hr).word x = x ∘ row r :=
  h.zone.step_word ..

lemma step_tm (x) :
    (h.step r hr).tm (h.tm u x) = h.tm v (reindexNT s r hr x) := by
  rw [Zone.step_tm]
  exact (Scale.Lift.cabRow r hr k).actual_reindex ..

lemma step_scale :
    (h.tm u).trans (h.step r hr).tm =
      (reindexNT s r hr).trans (h.tm v) :=
  TMap.ext (h.step_tm r hr)

lemma step_cut (p) :
    (h.step r hr).tm.cut ((h.tm u).cut p) =
      (h.tm v).cut ((reindexNT s r hr).cut p) :=
  congrArg (fun f : TMap _ _ => f.cut p) (h.step_scale r hr)
end

section
variable (hz : C.Covers G z) (d : SplitZone s t z)

lemma left (hz : C.Covers G z) (d : SplitZone s t z) : C.Covers G s := hz.mono d.sub_left
lemma right (hz : C.Covers G z) (d : SplitZone s t z) : C.Covers G t := hz.mono d.sub_right

abbrev limbL (hz : C.Covers G z) (d : SplitZone s t z) (u : I → ℝ) : (hz.wx u).Limb :=
  d.limbL hz.zone (mag u k)

abbrev limbR (hz : C.Covers G z) (d : SplitZone s t z) (u : I → ℝ) : (hz.wx u).Limb :=
  d.limbR hz.zone (mag u k)

lemma apart (hz : C.Covers G z) (d : SplitZone s t z) (u : I → ℝ) :
    (hz.limbL d u).Apart (hz.limbR d u) :=
  d.apart _ _

abbrev join (hz : C.Covers G z) (d : SplitZone s t z) (u : I → ℝ) :
    TMap₂ ((hz.left d).wx u).T ((hz.right d).wx u).T (hz.wx u).T :=
  d.tm hz.zone (mag u k)

lemma join_tm (x y) :
    hz.join d u ((hz.left d).tm u x) ((hz.right d).tm u y) =
      hz.tm u (d.stackNT u x y) :=
  d.tm_actual ..

end

/-- Physical cut comes from a nominal cut. -/
def CutOK (p : Cut (h.wx u).T) : Prop := p ∈ Set.range (h.tm u).cut

def CutsOK (ps : List (Cut (h.wx u).T)) : Prop := ∀ p ∈ ps, h.CutOK p

structure TrayOK (x : (h.wx u).Tray) : Prop where
  word : Still x.w
  cuts : h.CutsOK x.ps

lemma cutOK (p) : h.CutOK ((h.tm u).cut p) := ⟨_,rfl⟩

@[simp] lemma cutsOK_nil : h.CutsOK (u := u) [] := by simp [CutsOK]

@[simp] lemma cutsOK_cons (p : Cut (h.wx u).T) (ps) :
    h.CutsOK (p::ps) ↔ h.CutOK p ∧ h.CutsOK ps := by simp [CutsOK]

@[simp] lemma cutsOK_append (ps qs : List (Cut (h.wx u).T)) :
    h.CutsOK (ps ++ qs) ↔ h.CutsOK ps ∧ h.CutsOK qs := by simp [CutsOK, or_imp, forall_and]

lemma cutsOK (ps : List _) : h.CutsOK (ps.map (h.tm u).cut) := by
  intro p hp
  obtain ⟨q, -, rfl⟩ := List.mem_map.mp hp
  exact h.cutOK _

variable {h}

lemma CutsOK.exists_map {qs : List (Cut (h.wx u).T)} (hq : h.CutsOK qs) :
    ∃ ps : List _, ps.map (h.tm u).cut = qs := by
  induction qs with
  | nil => exact ⟨[],rfl⟩
  | cons q qs ih =>
    obtain ⟨⟨p,rfl⟩,hqs⟩ := (cutsOK_cons ..).mp hq
    obtain ⟨ps,rfl⟩ := ih hqs
    exact ⟨p::ps,rfl⟩

lemma CutOK.step {p : Cut (h.wx u).T} (hp : h.CutOK p)
    (r : J → I) (hr : Lin v (u ∘ r)) :
    h.CutOK ((h.step r hr).tm.cut p) := by
  obtain ⟨a,rfl⟩ := hp
  rw [h.step_cut]
  exact h.cutOK _

lemma TrayOK.step_mk {x : (h.wx u).Tray} (hx : h.TrayOK x)
    {r : J → I} {hr : Lin v (u ∘ r)}
    {y : (h.wx v).Tray} (e : (h.step r hr).MatchTray x y) :
    h.TrayOK y := by
  refine ⟨?_,fun p hp => ?_⟩
  · rw [← e.w,h.step_word]
    exact hx.word.pull r
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (e.ps.mem_iff.mpr hp)
    exact (hx.cuts _ hq).step r hr

lemma TrayOK.step {x : (h.wx u).Tray} (hx : h.TrayOK x)
    (r : J → I) (hr : Lin v (u ∘ r)) :
    h.TrayOK ((h.step r hr).tray x) :=
  hx.step_mk ((h.step r hr).match_tray x)

variable (hz : C.Covers G z) (d : SplitZone s t z)

lemma cutOK_left {p} (hp : (hz.left d).CutOK (u := u) p) :
    hz.CutOK ((hz.limbL d u).step.tm.cut p) := by
  obtain ⟨q,rfl⟩ := hp
  have e : ((hz.left d).tm u).trans ((hz.join d u).right ((hz.right d).tm u 0)) =
      ((d.stackNT u).right 0).trans (hz.tm u) :=
    TMap.ext fun _ => hz.join_tm ..
  exact ⟨((d.stackNT u).right 0).cut q,(congrArg (fun f : TMap _ _ => f.cut q) e).symm⟩

lemma cutOK_right {p} (hp : (hz.right d).CutOK (u := u) p) :
    hz.CutOK ((hz.limbR d u).step.tm.cut p) :=
  hz.cutOK_left d.symm hp

lemma cutsOK_join {ps qs rs}
    (hp : (hz.left d).CutsOK (u := u) ps)
    (hq : (hz.right d).CutsOK (u := u) qs)
    (e : ∀ p, p ∈ rs ↔ p ∈ ps.map (hz.limbL d u).step.tm.cut ∨
      p ∈ qs.map (hz.limbR d u).step.tm.cut) :
    hz.CutsOK rs := by
  intro p h'
  rcases (e p).mp h' with l|r
  · obtain ⟨q,h,rfl⟩ := List.mem_map.mp l
    exact hz.cutOK_left d (hp _ h)
  · obtain ⟨q,h,rfl⟩ := List.mem_map.mp r
    exact hz.cutOK_right d (hq _ h)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers
