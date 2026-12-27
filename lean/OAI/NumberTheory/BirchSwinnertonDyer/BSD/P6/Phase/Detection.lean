module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Phase.Ready
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FrameG
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameGrid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.CRT
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SatHigh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sky
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.SunIso

/-!
# Completing a seam forest by markings

Detection of sections at a fixed twist by restriction to a marked slot. In
light windows the exact clock calculus on that slot runs on every axis.
-/

@[expose] public noncomputable section
set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Phase
open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 P3.Vol P4 Time BSD.Bound
open scoped Cut

variable {C : Context} {s : Finset ℝ} {hs : C.Zone s}
  {I J : Type} {u : I → ℝ} {v : J → ℝ} {P : Rail u}

open WX

variable {W : WX C} {ps : List (Cut W.T)} {vs : List W.I}

/-- Rooted seam forest with possible markers. -/
def TracksAxes (W : WX C) : List (Cut W.T) → List W.I → Prop :=
  P2.Rooted
    (fun i p => ∃ a : Marker W.b.u, a.atCut i = p)
    (LegTwist.Edge fun q => Seam.Short W.b.u q.val)

/-- Complete: every axis belongs to a marked tree. -/
def Complete (W : WX C) (ps : List (Cut W.T)) : Prop :=
  ∃ vs, TracksAxes W ps vs ∧ ∀ i, i ∈ vs

lemma Free.start (fr : Free W ps) : ∃ vs, TracksAxes W ps vs :=
  let ⟨vs,h⟩ := fr
  ⟨vs,h.mono bot_le le_rfl⟩

lemma TracksAxes.rooted (h : TracksAxes W ps vs) : W.Rooted false ps vs :=
  Rooted.mono h (fun _ _ ⟨_,e⟩ => e ▸ .pin _)
    (fun _ _ _ g => LegTwist.Edge.mono g (fun _ => Ctrl.Capped.of_edge))

lemma Free.forest (fr : Free W ps) : W.Forest false ps :=
  let ⟨_,h⟩ := fr.start
  h.rooted.forest

lemma Complete.forest (h : Complete W ps) : W.Forest false ps :=
  let ⟨_,q,_⟩ := h
  q.rooted.forest

lemma TracksAxes.mark (h : TracksAxes W ps vs) {i : W.I} (hi : i ∉ vs) (a : Marker W.b.u) :
    TracksAxes W (a.atCut i :: ps) (i :: vs) :=
  Rooted.cons_mark h ⟨a,rfl⟩ hi

private lemma find_rel {A B : Type} {R : A → B → Prop} {xs ys}
    (rel : List.Forall₂ R xs ys) {x : A} (hx : x ∈ xs) :
    ∃ y ∈ ys, R x y := by
  induction rel with
  | nil => cases hx
  | cons r _ ih =>
    rcases List.mem_cons.mp hx with rfl|hx
    · exact ⟨_,List.mem_cons_self,r⟩
    obtain ⟨_,hy,q⟩ := ih hx
    exact ⟨_,List.mem_cons_of_mem _ hy,q⟩

lemma Complete.marked (h : Complete W ps) {X : Daylit W} (s : Sunlit X)
    (k : ∀ p ∈ ps, QSlot.Killed X p) (i : W.I) :
    Marked X i := by
  obtain ⟨axes, ⟨r, _, rel⟩, all⟩ := h
  induction i using (measure r).wf.induction with
  | h i ih =>
    obtain ⟨p,hp,g⟩ := find_rel rel (all i)
    cases g with
    | mark h =>
      obtain ⟨a,rfl⟩ := h
      exact ⟨a,k _ hp⟩
    | edge j lt edge =>
      obtain ⟨p,short⟩ := edge
      let e : Crossing W := ⟨i,j,ne_of_apply_ne _ lt.ne',p.val,p.property,short⟩
      exact (s.marked_iff e (k _ hp)).mpr (ih j lt)

variable (g : Glass C.R) {w : W.α → Wrd W.I} (hw : W.Valid w)

include hw
lemma TracksAxes.deep (h : TracksAxes W ps vs) {i : W.I} (hi : i ∉ vs) (d : W.T) :
    ∀ᶠ a in Marker.far W.b.u, Mono
      (gridRes (W.XG g w) d ps (a.atCut i :: ps) (by simp)) := by
  have b := W.flex_ord g hw
  obtain ⟨c,det⟩ := b.eventual.lowerBand b.allows h.rooted d
  refine Marker.eventually_far.mpr ⟨c i, fun a le => ?_⟩
  have m := (h.mark hi a).rooted
  exact det.detect ⟨Set.mem_univ i,_,rfl,le⟩ m.nodup ((W.loose_ord g).regular hw m.forest)

private lemma complete_aux (h : TracksAxes W ps vs) (d : W.T)
    (rest : List W.I) (all : ∀ i, i ∈ vs ∨ i ∈ rest) :
    ∃ qs, Complete W qs ∧ ∃ l : ps ⊆ qs, Mono (gridRes (W.XG g w) d ps qs l) := by
  induction rest generalizing ps vs with
  | nil =>
    refine ⟨ps, ⟨vs,h,by simpa using all⟩, .refl _, ?_⟩
    rw [gridRes_self]; infer_instance
  | cons i _ ih =>
    by_cases hi : i ∈ vs
    · exact ih h (fun j => by
        rcases all j with hj|hj
        · exact .inl hj
        rcases List.mem_cons.mp hj with rfl|hj
        · exact .inl hi
        · exact .inr hj)
    obtain ⟨a,mono⟩ := (h.deep g hw hi d).exists
    obtain ⟨qs,c,l,mono'⟩ := ih (h.mark hi a) (fun j => by
      rw [List.mem_cons,or_assoc]
      rcases all j with hj|hj
      · exact .inr (.inl hj)
      exact (List.mem_cons.mp hj).imp_right Or.inr)
    refine ⟨qs,c,(fun _ hx => l (List.mem_cons_of_mem _ hx)),?_⟩
    rw [← gridRes_trans _ _ (by simp) l]
    infer_instance

lemma Free.detect (fr : Free W ps) (d : W.T) :
    ∃ qs, Complete W qs ∧ ∃ l : ps ⊆ qs, Mono (gridRes (W.XG g w) d ps qs l) := by
  obtain ⟨vs,h⟩ := fr.start
  let := Fintype.ofFinite W.I
  exact complete_aux g hw h d Finset.univ.toList (fun _ => .inr (by simp))

omit hw

variable {D : Type*} [Category.{0} D] [Preadditive D]

lemma paint_mono (p : W.Paint D) {qs} (l : ps ⊆ qs) (d)
    (m : Mono (gridRes (W.XG (.clear _) w) d ps qs l)) :
    Mono (gridRes (p.pa w) d ps qs l) := by
  have s := (p.natRel (QSlot.res _ ps qs (QSlot.killed_of_subset (W.XG (.clear _) w) l))).comm d
  rw [WX.Paint.pushMap_res] at s
  change p.obs.map (gridRes _ d ps qs l) ≫ ((p.txn w qs).app d).hom =
    ((p.txn w ps).app d).hom ≫ gridRes _ d ps qs l at s
  rw [← Iso.inv_hom_id_assoc ((p.txn w ps).app d) (gridRes (p.pa w) d ps qs l), ← s]
  have : Mono (p.obs.map (gridRes (W.XG (.clear _) w) d ps qs l)) := by infer_instance
  exact mono_comp' (inferInstanceAs (Mono ((p.txn w ps).app d).inv))
    (mono_comp' this (inferInstanceAs (Mono ((p.txn w qs).app d).hom)))

include hw in
lemma Free.pm (fr : Free W ps) (p : W.Paint D) :
    IsPMat W.rays (p.slot w ps) :=
  p.trayPM (x := ⟨w,ps⟩) ((W.loose_ord _).blankG hw fr.forest)

abbrev restriction (p : W.Paint D) (w) {qs} (l : ps ⊆ qs) :
    p.slot w ps ⟶ p.slot w qs :=
  QSlot.res _ _ _ (QSlot.killed_of_subset _ l)

include hw in
lemma Free.sat_ext (fr : Free W ps) (p : W.Paint D)
    {v : W.α → Wrd W.I} (hv : W.Valid v) {rs} {d}
    {a b : Sat (p.slot v rs) (p.slot w ps) d}
    (k : ∀ qs, Complete W qs → ∀ l : ps ⊆ qs,
      a.append (restriction p w l) = b.append (restriction p w l)) :
    a = b := by
  suffices s : a.prepend (QSlot.π (p.pa v) rs) = b.prepend (QSlot.π (p.pa v) rs) by
    apply Sat.ext
    intro x y h
    rw [← cancel_epi ((QSlot.π (p.pa v) rs).app x),← Sat.prepend_app, ← Sat.prepend_app,s]
  apply Sat.ext_Γ_high (p.isPMat hv).toIsSheaf (fr.pm hw p).toIsSheaf
  refine Filter.Eventually.of_forall fun x => ?_
  rw [Sat.Γ_prepend, Sat.Γ_prepend, Sat.prepend_app, Sat.prepend_app]
  congr 1
  obtain ⟨qs,H,l,m⟩ := fr.detect (.clear _) hw (x+d)
  have : Mono ((Γmap (restriction p w l)).app (x+d)) := paint_mono p l _ m
  rw [← cancel_mono ((Γmap (restriction p w l)).app (x+d)), ← Sat.append_app,
    ← Sat.append_app, ← Sat.Γ_append, ← Sat.Γ_append, k qs H l]

/-! ### Slots in ink -/

abbrev mark (p : W.Paint D) (e : Crossing W) (w) (a : Marker W.b.u) :
    p.slot w [e.cut] ⟶ p.slot w [a.atCut e.x,e.cut] :=
  restriction p w (List.subset_cons_of_subset _ (.refl _))

variable (light : W.b.Light) (e : Crossing W)
include light

lemma ink_sunlit (t : W.Tray) (h : t.BlankG (.rat _)) :
    Sunlit (W.ink.tray t) :=
  (h.sunlit light).of_iso (W.ink_via.da t.w t.ps).iso

include hw in
lemma ink_sounding (f : Cut W.P) :
    ∀ᶠ d in W.rays.high, ∀ᶠ a in Marker.far W.b.u,
      Sounding (mark W.ink e w a) e f d := by
  refine (e.high_sounding light hw f).mono fun _ hd => hd.mono fun a h => ?_
  refine h.of_iso (W.ink_via.da w [e.cut]).iso
    (W.ink_via.da w [a.atCut e.x,e.cut]).iso ?_
  apply (Dab.map_eq _ _ (e.markG w (.rat _) a) _).mp
  let D := Dab.canon (W.ink_via.pa w)
  have r : QSlot.Restr (W.XG (.rat _) w) [e.cut] [a.atCut e.x,e.cut] :=
    QSlot.killed_of_subset _ (List.subset_cons_of_subset _ (.refl _))
  exact (congrArg ((D.slot [e.cut]).map (D.slot [a.atCut e.x,e.cut]))
    (QSlot.res_cons_pi (W.XG (.rat _) w) [e.cut] (a.atCut e.x)).symm).trans
    (D.map_res r)

omit light
lemma ink_watches (h : Sunlit (W.ink.slot w ps)) (m : Marked (W.ink.slot w ps) e.x)
    (k : Forced e w ps) :
    Watches (W.ink.slot w ps) e.x e.y :=
  h.watches e (W.ink.restrict k _ (by simp)) m

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Phase
