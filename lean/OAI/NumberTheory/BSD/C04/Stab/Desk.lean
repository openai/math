module

public import OAI.NumberTheory.BSD.C04.Stab.FaceCutGap
public import OAI.NumberTheory.BSD.C04.Stab.Localize
import OAI.NumberTheory.BSD.C04.Face.Append
import OAI.NumberTheory.BSD.C04.Herm.Order
import OAI.NumberTheory.BSD.Cat.Zero
import OAI.NumberTheory.BSD.Cat.Exact
public import Mathlib.Order.Filter.AtTopBot.Archimedean

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj
open Function Filter

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.WallSys

open scoped GOp

variable {ι R : Type} [Finite ι] [Field R] [LinearOrder R] [StarRing R]
    [TrivialStar R] [StarOrderedRing R] [Algebra R ℝ]
    {C : Stage} {c : ℝ} {W : WallSys ι R C c} {F G : Face ι R}

/-- System associated to a face. -/
structure Desk (W : WallSys ι R C c) (F : Face ι R) where
  obj : Herm ι R → C.Obj
  D : WallAct WallPos.weight obj
  vol (A) : (obj A).vol = c * algebraMap R ℝ (F.cap A)
  cover {a b : Wall ι} (ha : a.Alt b) (s t : Thick R) {B}
      (hp : F.PD (B - (s.val + t.val) • a.sq R)) :
    (D.single a s).Cover (D.single b t) B
  zero {a} (ha : a ∈ F.support) (A B) :
    (D.single a (F.thickness a)).run A B = 0
  enter (A) : W.obj A ⟶ₒ obj A
  nat : W.D.Intertwine D (GOp.lift enter)
  high {A} (hp : (A - F.cost).PD) :
    Surjective (enter A) ∧ (enter A).ker = W.faceCut F A

namespace Desk

def empty (W : WallSys ι R C c) : Desk W ⊥ where
  obj := W.obj
  D := W.D
  vol := by simpa only [Face.cap_bot] using W.vol
  cover ha s t _ hp := by exact W.cover ha _ _ _ (Face.bot_pd_iff.mp hp)
  zero ha := by simp at ha
  enter A := (W.obj A).id
  nat := W.D.intertwine_one
  high := by
    intro A _
    refine ⟨surjective_id, ?_⟩
    rw [Hom.ker_eq_bot.mpr injective_id, faceCut, WallAct.faceCut, Face.support_bot,
      Finset.sup_empty]

variable (E : Desk W F) {A B : Herm ι R}

abbrev r : GOp W.obj E.obj := GOp.lift E.enter

theorem natural (p) (A B) :
    E.enter B ∘ₒ (W.D p).run A B = (E.D p).run A B ∘ₒ E.enter A :=
  WallAct.intertwine_lift.mp E.nat p A B

/-- Thicker than a listed wall. -/
theorem zero_thick {a} (ha : a ∈ F.support) {s : Thick R} (hs : F.thick a ≤ s.val)
    (A B) : (E.D.single a s).run A B = 0 := by
  let t : Thick R := ⟨_, sub_nonneg.mpr hs⟩
  have e : s = t + F.thickness a := Subtype.ext (sub_add_cancel ..).symm
  rw [e, WallAct.single_add, GOp.run_mul_right _ _ rfl, E.zero ha]
  ext; simp

/-- Intertwiner into larger desk kills listed walls. -/
theorem cut_le {F G : Face ι R} (E : Desk W G) (h : F ≤ G)
    {f : GOp W.obj E.obj} (hf : W.D.Intertwine E.D f) (A) :
    W.faceCut F A ≤ f.ker A := by
  refine Finset.sup_le ?_
  intro a ha
  rw [f.ker_eq rfl, ← Hom.comap_bot, ← Hom.gc]
  refine (GOp.range_sq (hf.single a (F.thickness a)) A _).trans ?_
  rw [GOp.range, E.zero_thick (h.1 ha) (h.2 _ ha)]
  exact le_of_eq (by simp)

variable [C.Strict]

/-- Off effective support everything vanishes. -/
theorem void (hn : ¬ F.PD A) :
    Subsingleton (W.obj A) ∧ Subsingleton (E.obj A) := by
  rw [← vol_eq_zero, ← vol_eq_zero, W.vol, E.vol, Face.cap_of_not hn,
    Herm.delta_of_not (fun ha => hn (F.pd_of_pd ha))]
  simp

theorem ready (A) (h : F.PD A → (A - F.cost).PD) :
    Surjective (E.enter A) ∧ (E.enter A).ker = W.faceCut F A := by
  by_cases hp : F.PD A
  · exact E.high (h hp)
  · obtain ⟨h₁,h₂⟩ := E.void hp
    refine ⟨fun _ => ⟨0, Subsingleton.elim ..⟩, ?_⟩
    exact le_antisymm
      (le_top.trans ((subsingleton_iff_top_eq_bot.mp h₁).le.trans bot_le))
      (le_top.trans ((subsingleton_iff_top_eq_bot.mp h₁).le.trans bot_le))

end Desk

open HeckeWeil.AR in
theorem bijective_of_vol [C.Strict] {X Y : C.Obj} {f : X ⟶ₒ Y}
    (he : Surjective f) (hv : X.vol = Y.vol) : Bijective f := by
  refine ⟨Hom.ker_eq_bot.mp (eq_of_len_eq bot_le ?_).symm,he⟩
  have h := (GOp.epi_iff_vol f).mp he
  rw [Cut.vol_quot, hv] at h
  rw [Cut.len_bot, sub_eq_self.mp h]

theorem cofinal_nat (R : Type) [Field R] [LinearOrder R] [StarRing R]
    [TrivialStar R] [StarOrderedRing R] [Algebra R ℝ] :
    Tendsto (Nat.cast : ℕ → R) atTop atTop := by
  have h := Herm.algebraMap_strictMono_of_trivial R ℝ
  exact tendsto_atTop.mpr fun b =>
    (tendsto_atTop.mp tendsto_natCast_atTop_atTop (algebraMap R ℝ b)).mono fun n hn =>
      h.le_iff_le.mp (by rw [map_natCast]; exact hn)

namespace Desk

variable (E : Desk W F) [C.Strict] {A B : Herm ι R}

/-- Alternate of listed wall acts by isomorphisms. -/
theorem iso_alt {a b : Wall ι} (ha : a ∈ F.support) (halt : a.Alt b) (s : Thick R) :
    (E.D.single b s).Iso := by
  have hr (B) : (E.D.single b s).range B = ⊤ := by
    by_cases h : F.PD B
    · have hp : F.PD (B - ((F.thickness a).val + s.val) • a.sq R) :=
        (Face.pd_congr (by
          rw [Face.eff_sub, Face.eff_smul, Face.eff_support ha, smul_zero, sub_zero])).mpr h
      have hc := E.cover halt _ s hp
      rw [GOp.Cover, GOp.range, E.zero ha, Hom.range_zero, bot_sup_eq] at hc
      exact hc
    · exact top_le_iff.mp ((subsingleton_iff_top_eq_bot.mp (E.void h).2).le.trans bot_le)
  have he := GOp.epi_iff.mpr hr
  refine ⟨?_, he⟩
  intro A B e
  refine (bijective_of_vol (he e) ?_).1
  have h : F.cap B = F.cap A :=
    Face.cap_congr (by
      rw [← e, WallAct.deg_single, WallPos.weight_single, ← halt.sq R, Face.eff_add,
        Face.eff_smul, Face.eff_support ha, smul_zero, add_zero])
  rw [E.vol, E.vol, h]

/-- A word of alternates. -/
inductive Jump (F : Face ι R) : WallPos ι R → Prop where
  | zero : Jump F 0
  | single {a b} (ha : a ∈ F.support) (halt : a.Alt b) (s : Thick R) :
      Jump F (WallPos.single b s)
  | add {p q} : Jump F p → Jump F q → Jump F (p+q)

theorem iso {p} (hp : Jump F p) : (E.D p).Iso := by
  induction hp with
  | zero => rw [WallAct.zero]; exact GOp.iso_one
  | single ha halt s => exact E.iso_alt ha halt s
  | add _ _ ih ij => rw [WallAct.add]; exact ih.comp ij

omit [C.Strict] [Algebra R ℝ] [Finite ι] [TrivialStar R] in
theorem Jump.mono {p} (h : F ≤ G) (hp : Jump F p) : Jump G p := by
  induction hp with
  | zero => exact .zero
  | single ha halt s => exact .single (h.1 ha) halt _
  | add _ _ ih ij => exact .add ih ij

omit [C.Strict] [Algebra R ℝ] [Finite ι] in
theorem jump_cost (F : Face ι R) : ∃ p, Jump F p ∧ p.weight = F.cost := by
  induction F using Face.induction with
  | empty => exact ⟨_,.zero,by rw [map_zero, Face.cost_bot]⟩
  | append F a s ih ha hs =>
    obtain ⟨p,hp,hc⟩ := ih
    obtain ⟨b,hb⟩ := a.exists_alt
    exact ⟨_, .add (hp.mono (F.le_add a s))
        (.single ((ha.mem_support_add hs).mpr (.inl rfl)) hb ⟨s,hs.le⟩), by
      rw [map_add, WallPos.weight_single, hc, ha.cost_add hs.le, hb.sq R]⟩

omit [C.Strict] [Algebra R ℝ] in
theorem pd_shift (n : ℕ) : F.PD (A + n • F.cost) ↔ F.PD A :=
  Face.pd_congr (by
    rw [Face.eff_add, ← Nat.cast_smul_eq_nsmul R n F.cost, Face.eff_smul,
      Face.eff_cost, smul_zero, add_zero])

omit [C.Strict] in
theorem eventually_high (h : F.PD A) :
    ∀ᶠ n : ℕ in atTop, (A + n • F.cost - F.cost).PD := by
  have h' : F.PD (A - F.cost) :=
    (Face.pd_congr (by rw [Face.eff_sub, Face.eff_cost, sub_zero])).mpr h
  refine ((cofinal_nat R).eventually h'.eventually_pd_cost).mono fun n hn => ?_
  simpa only [Nat.cast_smul_eq_nsmul, sub_add_eq_add_sub] using hn

theorem often : GOp.Often F.cost
    (fun A => Surjective (E.enter A) ∧ (E.enter A).ker = W.faceCut F A) := by
  intro A
  by_cases h : F.PD A
  · obtain ⟨n,hn⟩ := (eventually_high h).exists
    exact ⟨n, E.high hn⟩
  · exact ⟨0, E.ready _ (fun hp => (h ((pd_shift 0).mp hp)).elim)⟩

theorem often_epi : GOp.Often F.cost (fun A => Surjective (E.enter A)) :=
  E.often.mono (fun _ h => h.1)

/-! ## Descent -/

variable (E' : Desk W G)

/-- Universal property (uniqueness). -/
theorem uniq (h : F ≤ G) {g g' : GOp E.obj E'.obj}
    (hg : E.D.Intertwine E'.D g) (hg' : E.D.Intertwine E'.D g')
    (e : g ∘g E.r = g' ∘g E.r) : g = g' := by
  obtain ⟨p,hp,hc⟩ := jump_cost F
  exact GOp.eq_of_comp (hg p) (hg' p) (E'.iso (hp.mono h)).1
    (by rw [WallAct.deg, hc]; exact E.often_epi) e

/-- Universal property (existence). -/
theorem desc (h : F ≤ G) {f : GOp W.obj E'.obj}
    (hf : W.D.Intertwine E'.D f) :
    ∃ g : GOp E.obj E'.obj, g.deg = f.deg ∧ E.D.Intertwine E'.D g ∧ g ∘g E.r = f := by
  obtain ⟨p,hp,hc⟩ := jump_cost F
  have hi := E'.iso (hp.mono h)
  obtain ⟨g,hd,hg,e⟩ := GOp.carries_desc (E.nat p) (hf p) hi (by
    rw [WallAct.deg,hc]
    exact E.often.mono (fun A ha => ⟨ha.1, ha.2.le.trans (E'.cut_le h hf A)⟩))
  refine ⟨g,hd,?_,e⟩
  intro q
  refine GOp.eq_of_comp (r := E.enter) (hg.comp (E.D.commute q p))
    (GOp.Carries.comp (E'.D.commute q p) hg)
    hi.1 (by rw [WallAct.deg,hc]; exact E.often_epi) ?_
  rw [GOp.assoc, ← E.nat q, ← GOp.assoc, e, GOp.assoc, e]
  exact hf q

def down (h : F ≤ G) : GOp E.obj E'.obj :=
  (E.desc E' h E'.nat).choose

@[simp] theorem down_deg (h : F ≤ G) : (E.down E' h).deg = 0 :=
  (E.desc E' h E'.nat).choose_spec.1

theorem down_nat (h : F ≤ G) : E.D.Intertwine E'.D (E.down E' h) :=
  (E.desc E' h E'.nat).choose_spec.2.1

theorem down_r (h : F ≤ G) : E.down E' h ∘g E.r = E'.r :=
  (E.desc E' h E'.nat).choose_spec.2.2

theorem uniq_down (h : F ≤ G) {g : GOp E.obj E'.obj}
    (hg : E.D.Intertwine E'.D g) (e : g ∘g E.r = E'.r) : E.down E' h = g :=
  E.uniq E' h (E.down_nat E' h) hg ((E.down_r ..).trans e.symm)

theorem down_refl : E.down E le_rfl = 1 :=
  E.uniq_down E le_rfl E.D.intertwine_one (GOp.one_comp _)

variable {H : Face ι R} (E'' : Desk W H)

theorem down_trans (h : F ≤ G) (k : G ≤ H) :
    E.down E'' (h.trans k) = E'.down E'' k ∘g E.down E' h :=
  E.uniq_down E'' _ ((E'.down_nat E'' k).comp (E.down_nat E' h))
    (by rw [GOp.assoc, down_r, down_r])

theorem down_iso (E' : Desk W F) : (E.down E' le_rfl).Iso :=
  GOp.iso_of_inverse _ (E'.down E le_rfl)
    (by rw [← down_trans, down_refl])
    (by rw [← down_trans, down_refl])

/-- Canonical restriction. -/
def res (h : F ≤ G) (A : Herm ι R) : E.obj A ⟶ₒ E'.obj A :=
  (E.down E' h).run A A

theorem lift_res (h : F ≤ G) : GOp.lift (E.res E' h) = E.down E' h :=
  GOp.lift_eq _ (E.down_deg ..)

theorem res_enter (h : F ≤ G) (A) :
    E.res E' h A ∘ₒ E.enter A = E'.enter A := by
  rw [res, ← GOp.run_comp_lift, down_r, r, GOp.run_lift]

theorem res_nat (h : F ≤ G) (p) (A B) :
    E.res E' h B ∘ₒ (E.D p).run A B =
    (E'.D p).run A B ∘ₒ E.res E' h A :=
  WallAct.intertwine_lift.mp
    (by rw [E.lift_res]; exact E.down_nat E' h) p A B

theorem res_refl (A) : E.res E le_rfl A = (E.obj A).id := by
  rw [res, down_refl, GOp.run_one]

theorem res_trans (h : F ≤ G) (k : G ≤ H) (A) :
    E.res E'' (h.trans k) A = E'.res E'' k A ∘ₒ E.res E' h A := by
  rw [res, down_trans E E' E'' h k, res, res, GOp.run_comp_right]
  rw [down_deg, add_zero]

theorem res_bijective (E' : Desk W F) (A) : Bijective (E.res E' le_rfl A) :=
  (E.down_iso E').bijective (by rw [down_deg, add_zero])

theorem res_empty (A) : (empty W).res E bot_le A = E.enter A :=
  (empty W).res_enter E bot_le A

theorem enter_bijective (E : Desk W ⊥) (A) : Bijective (E.enter A) := by
  rw [← res_empty]
  exact (empty W).res_bijective E A

end Desk
end OAI.NumberTheory.BSD.WallSys
