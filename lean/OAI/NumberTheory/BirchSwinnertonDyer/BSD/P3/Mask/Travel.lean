module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask.Ambient

/-!
# Inclusions and binary projections act on the integral active groups
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask
open _root_.CategoryTheory CategoryTheory P2 Probe

variable {R : Realization} {X Y N D E : R.Rect} {U V : R.sat.C} {i : ℝ}
  {A : Finset ℝ} {x y : G R U}

theorem area_mono (A : Finset ℝ) (h : X ≤ Y) : Area R A X ≤ Area R A Y := by
  refine iSup_le ?_
  rintro ⟨D,s⟩
  have d : D ≤ fill A Y D := s.fill_eq.ge.trans (fill_mono h (fun _ _ => le_rfl))
  exact (R.labels_mono d).trans (le_area R (on_fill _ _ _))

def ascend (A : Finset ℝ) (U : R.sat.C) (h : X ≤ Y) : Op R A U X Y :=
  emb U (area_mono A h)

theorem run_ascend (h : X ≤ Y) (s : On A X D) (hx : through D x)
    (a : U ⟶ V) : run (ascend A V h) a x = x := run_emb _ _ (hx.area s)

theorem Band.Match.fill_le (m : (1 : Band).Match A X Y D E) : fill A Y D ≤ E :=
  (on_fill _ _ _).le m.tgt (fun i hi => by simpa [hi] using m.matchesAxis i hi)

theorem carries_ascend (A : Finset ℝ) (U : R.sat.C) (h : X ≤ Y) :
    Carries 1 (ascend A U h) := by
  intro D E m V a x hx
  rw [run_ascend h m.src hx]
  exact through.mono hx
    ((m.src.fill_eq.ge.trans (fill_mono h (fun _ _ => le_rfl))).trans m.fill_le)

/-- A split away from the active axes. -/
structure Fork (A : Finset ℝ) (i : ℝ) (X Y N : R.Rect) : Prop where
  split : Box.Split i X Y N
  off : i ∉ A

namespace Fork
variable (p : Fork A i X Y N)

include p in
theorem split_fill (P : R.Rect) :
    Box.Split i (fill A X P) (fill A Y P) (fill A N P) :=
  ⟨by rw [fill_out p.off,fill_out p.off,fill_out p.off]; exact p.split.unary,
    fun j h => by by_cases g : j ∈ A <;> simp [g,p.split.left_off j h],
    fun j h => by by_cases g : j ∈ A <;> simp [g,p.split.right_off j h]⟩

def pair (_p : Fork A i X Y N) (P : R.Rect) (x y : G R U) : Prop :=
  through (fill A Y P) y ∧ through (fill A N P) (x-y)

theorem pair_up (l : D ≤ E) (h : p.pair D x y) : p.pair E x y :=
  ⟨h.1.mono (fill_mono le_rfl (fun j _ => l j)),
    h.2.mono (fill_mono le_rfl (fun j _ => l j))⟩

theorem pair_ex (h : On A X D) (hx : through D x) : ∃! y, p.pair D x y :=
  (sp R).split (p.split_fill D) (by rwa [h.fill_eq])

def chart (U : R.sat.C) : Chart U (Area R A X) (Area R A Y) where
  graph _ x y := ∃ D, On A X D ∧ through D x ∧ p.pair D x y
  src := by rintro _ _ _ _ ⟨_,h,hx,_⟩; exact hx.area h
  tgt := by rintro _ _ _ _ ⟨_,h,_,r⟩; exact r.1.area (on_fill _ _ _)
  res := by
    rintro _ _ _ _ _ ⟨_,h,hx,r⟩ b
    exact ⟨_,h,hx.res b,r.1.res b,by rw [← PreAb.res_sub]; exact r.2.res b⟩
  uniq := by
    rintro _ _ _ _ _ ⟨_,h,hx,r⟩ ⟨_,k,_,s⟩
    exact (p.pair_ex (h.sup k) (hx.mono le_sup_left)).unique
      (p.pair_up le_sup_left r) (p.pair_up le_sup_right s)
  add := by
    rintro _ _ _ _ _ _ ⟨D,h,hx,r⟩ ⟨E,k,hy,s⟩
    have r := p.pair_up (E := D ⊔ E) le_sup_left r
    have s := p.pair_up (E := D ⊔ E) le_sup_right s
    exact ⟨_,h.sup k,(hx.mono le_sup_left).add (hy.mono le_sup_right),r.1.add s.1,
      by rw [add_sub_add_comm]; exact r.2.add s.2⟩
  loc _ _ hx := (loc_area hx).mono fun _ ⟨_,h,k⟩ =>
    (p.pair_ex h k).exists.imp fun _ r => ⟨_,h,k,r⟩

def op (U : R.sat.C) : Op R A U X Y := (p.chart U).hom

theorem run_pair {V} (a : U ⟶ V) (h : On A X D) (hx : through D x) :
    p.pair D x (run (p.op V) a x) := by
  obtain ⟨y,r⟩ := (p.pair_ex h hx).exists
  rw [op,(p.chart V).run_hom (a:=a) (x:=x) (y:=y) ⟨_,h,hx,r⟩]
  exact r

theorem carries (U) : Carries 1 (p.op U) :=
  fun _ _ m _ a _ hx => (p.run_pair a m.src hx).1.mono m.fill_le

theorem run_fill (P : R.Rect) (a : U ⟶ V) (hx : through (fill A X P) x) :
    p.pair P x (run (p.op V) a x) := by
  have e (Y : R.Rect) : fill A Y (fill A X P) = fill A Y P :=
    Box.ext fun j => by by_cases g : j ∈ A <;> simp [g]
  simpa [pair,e] using p.run_pair a (on_fill _ _ _) hx

theorem run_here (a : U ⟶ V) (hx : through X x) :
    through Y (run (p.op V) a x) ∧ through N (x - run (p.op V) a x) := by
  have e {Y : R.Rect} (h : ∀ j, j ≠ i → Y j = X j) : fill A Y X = Y :=
    Box.ext fun j => by
      by_cases g : j ∈ A
      · rw [fill_in g, h j (ne_of_mem_of_not_mem g p.off)]
      · exact fill_out g ..
  have t := p.run_pair a (.refl _ _) hx
  rwa [pair,e p.split.left_off,e p.split.right_off] at t

end Fork
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask
