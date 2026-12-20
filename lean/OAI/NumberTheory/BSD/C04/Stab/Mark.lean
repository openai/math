module

public import OAI.NumberTheory.BSD.C04.Stab.Desk
public import OAI.NumberTheory.BSD.C04.Wall.Marker
import OAI.NumberTheory.BSD.C04.Stab.Choose
import OAI.NumberTheory.BSD.C04.Wall.MarkerRay
import OAI.NumberTheory.BSD.C04.Herm.Order
import OAI.NumberTheory.BSD.C04.Face.Eff

/-!
# Descent of marker actions
-/

public noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj
open Function Filter

namespace OAI.NumberTheory.BSD.WallSys.Desk

open scoped GOp

variable {ι R : Type} [Finite ι] [Field R] [LinearOrder R] [StarRing R]
    [TrivialStar R] [StarOrderedRing R] [Algebra R ℝ]
    {C : Stage} [C.Strict] {c : ℝ} {W : WallSys ι R C c} {F G : Face ι R}

omit [C.Strict] [Algebra R ℝ] [Finite ι] [TrivialStar R] in
theorem Jump.nsmul {p} (hp : Jump F p) (n : ℕ) : Jump F (n • p) := by
  induction n with
  | zero => rw [zero_nsmul]; exact .zero
  | succ n ih => rw [succ_nsmul]; exact ih.add hp

omit [C.Strict] in
theorem eventually_ready (A : Herm ι R) :
    ∀ᶠ n : ℕ in atTop, F.PD (A + n • F.cost) → (A + n • F.cost - F.cost).PD := by
  by_cases h : F.PD A
  · exact (eventually_high h).mono (fun _ hn _ => hn)
  · exact Eventually.of_forall (fun n hn => (h ((pd_shift n).mp hn)).elim)

variable {κ : Type} [Finite κ] {M : MarkAlg} {inc : Herm κ ℚ →+ Herm ι R}
    (E : Desk W F) (E' : Desk W G)

section

variable {m : MarkerAct M inc W.obj} (hm : m.Commutes W.D)
include hm

theorem mark_exists :
    ∃ μ : MarkerAct M inc E.obj, μ.Commutes E.D ∧ m.Intertwine μ E.r := by
  choose g hd hc he using fun a => E.desc E le_rfl (E.nat.comp (hm a))
  refine ⟨⟨g, ?_, ?_, ?_, ?_⟩, fun a => hc a, fun a => (he a).symm⟩
  · intro a
    rw [hd]; simp
  · refine E.uniq E le_rfl (hc 1) E.D.intertwine_one ?_
    rw [he, m.one, GOp.comp_one, GOp.one_comp]
  · intro a b
    rw [GOp.mul_eq_comp]
    refine E.uniq E le_rfl (hc _) ((hc a).comp (hc b)) ?_
    rw [he, m.mul, GOp.mul_eq_comp, GOp.assoc, he, ← GOp.assoc (g a), he, GOp.assoc]
  · obtain ⟨p,hp,hq⟩ := jump_cost F
    intro a b c h
    refine GOp.run_add_of_comp (hc a p) (hc b p) (hc c p) (E.iso hp).1
      (r := E.enter) (by rw [WallAct.deg, hq]; exact E.often_epi) ?_
    intro A B
    simp only [Hom.add_comp, ← GOp.run_comp_lift, he, GOp.run_lift_comp, m.add h, Hom.comp_add]

/-- Descended markers. -/
def mark (hm : m.Commutes W.D) : MarkerAct M inc E.obj := (E.mark_exists hm).choose

theorem mark_comm : (E.mark hm).Commutes E.D :=
  (E.mark_exists hm).choose_spec.1

theorem mark_nat : m.Intertwine (E.mark hm) E.r :=
  (E.mark_exists hm).choose_spec.2

theorem mark_enter (a) (A B) :
    E.enter B ∘ₒ (m a).run A B = (E.mark hm a).run A B ∘ₒ E.enter A :=
  MarkerAct.intertwine_lift.mp (E.mark_nat hm) a A B

theorem mark_down (h : F ≤ G) :
    (E.mark hm).Intertwine (E'.mark hm) (E.down E' h) := by
  intro a
  refine E.uniq E' h ((E.down_nat E' h).comp (E.mark_comm hm a))
    (WallAct.Intertwine.comp (E'.mark_comm hm a) (E.down_nat E' h)) ?_
  rw [GOp.assoc, ← E.mark_nat hm a, ← GOp.assoc, down_r, E'.mark_nat hm a, GOp.assoc, down_r]

theorem mark_res (h : F ≤ G) (a) (A B) :
    E.res E' h B ∘ₒ (E.mark hm a).run A B =
      (E'.mark hm a).run A B ∘ₒ E.res E' h A :=
  MarkerAct.intertwine_lift.mp (by rw [lift_res]; exact E.mark_down E' hm h) a A B

theorem mark_linear {K : C.Scalars Kalg} (h : m.Linear K) :
    (E.mark hm).Linear K := by
  intro r A
  have e : E.mark hm (M.scalar κ r) = GOp.lift (fun A => K.map (E.obj A) r) := by
    refine E.uniq E le_rfl (E.mark_comm hm _) (WallAct.intertwine_lift.mpr
      (fun _ _ _ => (K.comm _ _).symm)) ?_
    rw [← E.mark_nat hm, Desk.r]
    refine GOp.ext_on (by simp) ?_
    intro A B e
    have e' : A = B := by simpa using e
    rw [e', GOp.run_lift_comp, GOp.run_comp_lift, GOp.run_lift, h, K.comm]
  rw [e, GOp.run_lift]

theorem mark_cover (hc : m.Cover) {a b : M.Lbl κ} (hab : a.Pencil b)
    (A : Herm ι R) (hp : F.PD (A - inc a.wt - inc b.wt)) :
    (E.mark hm a).Cover (E.mark hm b) A := by
  obtain ⟨p,hj,hq⟩ := jump_cost F
  obtain ⟨n, hn, hn'⟩ :=
    ((eventually_high hp).and (eventually_ready (F := F) A)).exists
  rw [sub_add_eq_add_sub, sub_add_eq_add_sub] at hn
  have h := (hc hab _ (hn.mono (sub_le_self _ F.cost_nonneg))).carries (j := A + n • F.cost)
    (E.mark_nat hm a) (E.mark_nat hm b) (by
      rw [Desk.r, GOp.run_lift]
      exact (E.ready _ hn').1)
  exact h.backward (E.mark_comm hm a _).symm (E.mark_comm hm b _).symm
    (E.iso (hj.nsmul n)) (by rw [WallAct.deg, map_nsmul, hq])


/-- Pencils are lexact after descent. Here we ask that a pencil is
still along a column after applying `inc`. -/
theorem mark_lex (hc : m.Cover) {x y : M.Lbl κ} (hp : x.Pencil y)
    (he : ∃ (t : R) (v : Col ι), 0 < t ∧ inc x.wt = t • v.sq R) :
    (E.mark hm x).Lex (E.mark hm y) := by
  obtain ⟨t,v,ht,e⟩ := he
  let a := v.wall 0
  have hd : (E.mark hm x).deg = (E.mark hm y).deg := by
    rw [MarkerAct.deg, MarkerAct.deg, hp.1.1]
  have hx : (E.mark hm x).deg = t • a.sq R :=
    ((E.mark hm).deg x).trans e
  have hc' : (E.mark hm x).PosCover (E.mark hm y) := by
    intro A h
    rw [MarkerAct.deg, MarkerAct.deg] at h
    exact E.mark_cover hm hc hp A (E.pd h)
  by_cases ha : F.Free a
  · obtain ⟨b,hb⟩ := a.exists_alt
    exact ((E.ray ha hb).pencil ht hx (hd.symm.trans hx)
      (fun _ => E.mark_comm hm x _) (fun _ => E.mark_comm hm y _)
      ((E.mark hm).commute x y) hc').2.2
  · have hv (A) : (E.obj (A + (E.mark hm x).deg)).vol = (E.obj A).vol := by
      rw [hx]
      exact E.constant ha t A
    exact GOp.lex_of_constant ((E.mark hm).commute x y) hd
      (hc'.cover_of_constant hv (by rw [← hd]; exact hv)) hv

end

theorem mark_lex_cast {m : MarkerAct M (Herm.castAdd R) W.obj}
    (hm : m.Commutes W.D) (hc : m.Cover) {x y : M.Lbl ι} (hp : x.Pencil y) :
    (E.mark hm x).Lex (E.mark hm y) :=
  E.mark_lex hm hc hp (hp.2.exists_cast_eq_smul_sq R)

end OAI.NumberTheory.BSD.WallSys.Desk
