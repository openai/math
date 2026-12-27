module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask.Trace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask.Compose

/-!
# Active-box estimates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory P2 Probe Vol Real

variable {R : Realization} {U V : R.sat.C} {X Y N D E : R.Rect}
  {A : Finset ℝ} {B B' : Band} {C C' : ℝ}

/-- Active upper bound box for D. -/
def roof (A : Finset ℝ) (D : R.Rect) : R.Rect :=
  fill A .base D ⊔ .base

/-- Boxes containing O differing only along active axes. -/
def Roof (A : Finset ℝ) (P : R.Rect) : Prop :=
  On A .base P ∧ .base ≤ P

variable {P : R.Rect}

theorem roof_good : Roof A (roof A D) :=
  ⟨(on_fill _ _ _).sup (.refl _ _), le_sup_right⟩

theorem Roof.roof_fill (h : Roof A P) (X) : roof A (fill A X P) = P := by
  have e : fill A .base (fill A X P) = P := by
    refine Box.ext fun i => ?_
    by_cases hi : i ∈ A
    · simp [hi]
    · rw [fill_out hi,h.1 i hi]
  rw [roof,e,sup_eq_left.mpr h.2]

theorem On.le_roof (h : On A X D) : D ≤ fill A X (roof A D) :=
  h.le (on_fill _ _ _) fun i hi => by simp [roof,hi]

theorem Roof.matched (h : Roof A P) (B : Band) (X Y : R.Rect) :
    B.Match A X Y (fill A X P) (fill A Y P) := by
  refine ⟨on_fill _ _ _,on_fill _ _ _,fun i hi => ?_⟩
  rw [fill_in hi,fill_in hi]
  exact B.match_of_above ((B.baseline_le R.b_pos.le i).trans (h.2 i)) le_rfl

/-- Background agrees with O on active axes. -/
def Idle (A : Finset ℝ) (X : R.Rect) : Prop := ∀ i ∈ A, X i = R.ref

theorem Idle.fill_base (h : Idle A X) : fill A X (Box.base (r := R.ref)) = X := by
  refine Box.ext fun i => ?_
  by_cases hi : i ∈ A
  · rw [fill_in hi,h i hi]; rfl
  · exact fill_out hi ..

theorem Idle.le_fill (h : Idle A X) (p : Roof A P) : X ≤ fill A X P :=
  h.fill_base.ge.trans (fill_mono le_rfl (fun i _ => p.2 i))

theorem Idle.volume (h : Idle A X) (p : Roof A P) :
    Box.volume (show R.Rect from fill A X P) = X.volume * P.volume := by
  let Q : R.Rect := fill A X P
  let s := X.finite_live.toFinset ∪ P.finite_live.toFinset ∪ Q.finite_live.toFinset
  change Q.volume = _
  rw [Box.volume_eq _ s (by intro i hi; simp [s,hi]),Box.volume_eq X s (by intro i hi; simp [s,hi]),
    Box.volume_eq P s (by intro i hi; simp [s,hi]),← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ A
  · rw [show Q i = P i from fill_in hi ..,h i hi, Box.ratio_ref,one_mul]
  · rw [show Q i = X i from fill_out hi ..,show P i = R.ref from p.1 i hi,
      Box.ratio_ref,mul_one]

def Budgeted (C : ℝ) (P : R.Rect) (f : RealMove R U D E) : Prop :=
  ∀ ⦃v : ℝ⦄, 0 ≤ v → P.volume ≤ exp v → ∀ t, 0 ≤ t →
    ocost f (C*(1+v+t)) ≤ decay t

/-- Extension and estimate simultaneously on all matching rectangles.
Traces are unique, commute with inclusions (`Traces.natural`) and match sums. -/
def Active (C : ℝ) (B : Band) (g : Op R A U X Y) : Prop :=
  ∀ ⦃D E : R.Rect⦄, B.Match A X Y D E →
    ∃ f : RealMove R U D E, Traces f g ∧ Budgeted C (roof A D) f

variable {g : Op R A U X Y}

theorem Active.carries (h : Active C B g) : Carries B g := by
  intro D E m V a x hx
  obtain ⟨f,t,_⟩ := h m
  obtain ⟨_,e⟩ := ((rGroup R D).part_apply _).mp (through.realize hx)
  exact (t a hx e).1

theorem Active.res (h : Active C B g) (a : V ⟶ U) :
    Active C B ((overMap a).map g) := by
  intro D E m
  obtain ⟨f,t,c⟩ := h m
  exact ⟨_,t.res a,fun _ hv e t ht => (BanSlice.ocost_res _ _ _).trans (c hv e t ht)⟩

/-- It suffices to construct on upper boxes.
Descend by inclusions (which have left inverses);
the key square is checked on integrals and then by continuity/density. -/
theorem active_of_roof (j : Carries B g)
    (h : ∀ P, Roof A P → ∃ f : RealMove R U (fill A X P) (fill A Y P),
      Traces f g ∧ Budgeted C P f) :
    Active C B g := by
  intro D E m
  let P := roof A D
  have r : Roof A P := roof_good
  have d : D ≤ fill A X P := m.src.le_roof
  have e := ((r.matched B X Y).weaken m.src (on_fill _ _ _) d le_rfl).target_le
  obtain ⟨f,t,c⟩ := h P r
  obtain ⟨u,v,k⟩ := (t.rise_pre d).lower e (j (B.match_target m.src _))
  refine ⟨_,v.rise_post m.target_le,fun w hw vol t ht => ?_⟩
  rw [ocost_rise_post,← ocost_rise_post e,k]
  exact (ocost_rise_pre ..).trans (c hw vol t ht)

theorem Active.comp (h : Active C B g) {g' : Op R A U Y N}
    (j : Active C' B' g') (p : 0 ≤ C) (q : 0 ≤ C') :
    Active (4*(C+C')) (B.comp B') (g ≫ g') := by
  refine active_of_roof (h.carries.comp j.carries) (fun P r => ?_)
  obtain ⟨f,t,c⟩ := h (r.matched _ _ _)
  obtain ⟨f',t',c'⟩ := j (r.matched _ _ _)
  rw [r.roof_fill] at c c'
  refine ⟨_,t.comp t',fun w hw vol t ht => le_trans (ocost_mono _ ?_) ((ocost_comp ..).trans
    ((add_le_add (c hw vol (t+1) (by positivity))
      (c' hw vol (t+1) (by positivity))).trans (decay_twice t)))⟩
  apply sub_nonneg.mp; ring_nf; positivity

theorem roof_base : roof A (.base : R.Rect) = .base := by rw [roof,fill_self,sup_idem]

theorem Idle.matched (h : Idle A X) (k : Idle A Y) (B : Band) :
    B.Match A X Y X Y :=
  ⟨.refl _ _, .refl _ _, fun i hi => by
    rw [h i hi,k i hi]; exact B.match_ref R.b_pos.le _⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask
