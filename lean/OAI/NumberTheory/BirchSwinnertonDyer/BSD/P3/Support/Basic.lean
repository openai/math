module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Prec
public import OAI.NumberTheory.BirchSwinnertonDyer.ProbeSubobject


public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
open scoped ENNReal

namespace BSD.P3.Support

open Probe Probe.RAb Vol

variable {P : Probe.{u}} {X Y : P.RAb}

/-- Approximation tables. -/
structure Tables (B : Gauge X) where
  Good : X.Part → Prop
  zero : Good 0
  add ⦃S T⦄ : Good S → Good T → Good (S + T)
  near ⦃S T⦄ : Good S → Good T → ∀ r, Good (S ⊓ (T + B.ball r))
  dense {R r : ℝ} : 0 < R → 0 < r → ∃ T, Good T ∧ B.ball R ≤ T + B.ball r
  lc : B.IsLC

namespace Tables

variable {B : Gauge X} (t : Tables B)

@[expose] def Standard (A : X.Part) : Prop :=
  ∀ ⦃R r : ℝ⦄, 0 < R → 0 < r → ∃ T, t.Good T ∧
    B.Prec (A ⊓ B.ball R) T r ∧ B.Prec T A r

variable {A C S T : X.Part}

theorem standard_of_good (h : t.Good T) : t.Standard T :=
  fun _ _ _ hr ↦ ⟨_, h, .of_le hr.le inf_le_left, .of_le hr.le le_rfl⟩

theorem cut (h : t.Good T) (R : ℝ) : t.Good (T ⊓ B.ball R) := by
  simpa using t.near h t.zero R

theorem inf (hs : t.Good S) (ht : t.Good T) : t.Good (S ⊓ T) := by
  simpa using t.near hs ht 0

theorem standard_zero : t.Standard 0 := t.standard_of_good t.zero

theorem standard_top : t.Standard ⊤ := by
  intro R r hR hr
  obtain ⟨T,g,h⟩ := t.dense hR hr
  exact ⟨T,g,.of_le_ball hr.le (by simpa), .of_le hr.le le_top⟩

variable {t}

/-- Closure in the precision topology (test both directions at
arbitrarily large radii and arbitrarily small errors). -/
theorem standard_limit
    (h : ∀ R r, 0 < R → 0 < r → ∃ C, t.Standard C ∧
      B.Prec (A ⊓ B.ball R) C r ∧ B.Prec (C ⊓ B.ball R) A r) :
    t.Standard A := by
  intro R r hR hr
  let d := r/2
  have hd : 0 < d := half_pos hr
  obtain ⟨C,hC,p,q⟩ := h (R+d+d+d) d (by linarith) hd
  obtain ⟨T,g,u,v⟩ := hC (R := R+d) (by linarith) hd
  refine ⟨_, t.cut g (R+d+d), ?_, ?_⟩
  · have p' : B.Prec (A ⊓ B.ball R) C d :=
      p.mono (inf_le_inf_left _ (B.ball_mono (by linarith))) le_rfl
    have w := (p'.bound inf_le_right hR.le le_rfl).trans u
    exact (w.bound inf_le_right hR.le (by linarith)).weaken (by dsimp [d]; linarith)
  · exact ((v.cut (R := R+d+d) (by linarith) le_rfl).trans q).weaken (by dsimp [d]; linarith)

@[simp] theorem standard_cl : t.Standard (B.cl A) ↔ t.Standard A := by
  have pq (r) (hr : 0 < r) : B.Prec (B.cl A) A r := Balls.prec_all_iff.mpr le_rfl r hr
  have h : A ≤ B.cl A := Balls.prec_all_iff.mp fun _ hr ↦ .of_le hr.le le_rfl
  constructor
  · exact fun hA ↦ standard_limit fun _ r _ hr ↦
      ⟨_,hA,.of_le hr.le (inf_le_left.trans h), (pq r hr).mono inf_le_left le_rfl⟩
  · exact fun hA ↦ standard_limit fun _ r _ hr ↦
      ⟨_,hA,(pq r hr).mono inf_le_left le_rfl,.of_le hr.le (inf_le_left.trans h)⟩

/-- Criterion by a cover by pieces with table approximations. -/
theorem standard_exhaust {ι : Sort*} [Nonempty ι]
    (hA : A.IsGroup) (F : ι → X.Part) (hf : A ≤ B.cl (⨆ i, F i))
    (h : ∀ i r, 0 < r → ∃ T, t.Good T ∧ B.Prec (F i) T r ∧ B.Prec T A r) :
    t.Standard A := by
  intro R r hR hr
  obtain ⟨i,p⟩ := t.lc.prec_exhaust hA.sub_self.le F hf hR (half_pos hr)
  obtain ⟨_,g,u,v⟩ := h i _ (half_pos hr)
  exact ⟨_,g,(p.trans u).weaken (by linarith), v.weaken (by linarith)⟩

private theorem le_cl (h : A ≤ C) : A ≤ B.cl C :=
  Balls.prec_all_iff.mp fun _ hr ↦ .of_le hr.le h

theorem standard_iSup {ι : Sort*} (F : ι → X.Part) (hg : (⨆ i, F i).IsGroup)
    (h : ∀ i, t.Standard (F i)) : t.Standard (⨆ i, F i) := by
  cases isEmpty_or_nonempty ι
  · rw [iSup_of_empty]; exact t.standard_zero
  refine standard_limit fun R r hR hr ↦ ?_
  obtain ⟨i,p⟩ := t.lc.prec_cover hg.sub_self.le F le_rfl hR hr
  exact ⟨_,h i,p,.of_le hr.le (inf_le_left.trans (le_iSup F i))⟩

theorem cut_exhaust (B : Gauge X) (A : X.Part) :
    (⨆ r : Set.Ioi (0:ℝ), A ⊓ B.ball r) = A := by
  have : (⨆ r : Set.Ioi (0:ℝ), B.ball r) = ⊤ := by
    rw [← B.exhaust]
    refine le_antisymm (iSup_le fun r ↦ le_iSup B.ball r) (iSup_le fun r ↦ ?_)
    by_cases hr : 0 < r
    · exact le_iSup (fun r : Set.Ioi (0:ℝ) ↦ B.ball r) ⟨r,hr⟩
    · rw [B.ball_nonpos (not_lt.mp hr)]; exact bot_le
  rw [← inf_iSup_eq, this, inf_top_eq]

theorem Standard.add_of (hA : t.Standard A) (hC : t.Standard C)
    (hg : (A + C).IsGroup) : t.Standard (A + C) := by
  let I := Set.Ioi (0:ℝ)
  refine standard_exhaust hg
    (fun p : I × I ↦ (A ⊓ B.ball p.1) + (C ⊓ B.ball p.2)) ?_ ?_
  · apply le_cl
    rw [iSup_prod]
    simp only [I, ← Part.add_iSup, ← Part.iSup_add, cut_exhaust, le_refl]
  · rintro ⟨r,s⟩ u hu
    obtain ⟨_,g,p,q⟩ := hA r.property (half_pos hu)
    obtain ⟨_,h,p',q'⟩ := hC s.property (half_pos hu)
    exact ⟨_, t.add g h, (p.add p').weaken (by linarith), (q.add q').weaken (by linarith)⟩

theorem Standard.add (hA : t.Standard A) (hC : t.Standard C)
    (ga : A.IsGroup) (gc : C.IsGroup) : t.Standard (A + C) :=
  hA.add_of hC (ga.plus gc)

/-- In particular applies to coordinate projections. -/
theorem Standard.image (hA : t.Standard A) (ga : A.IsGroup) (f : X ⟶ Y)
    {D : Gauge Y} {t' : Tables D}
    (hf : ∀ T, t.Good T → t'.Good (T.image f))
    (hc : ∀ r, 0 < r → ∃ d, 0 < d ∧ d ≤ r ∧ (B.ball d).image f ≤ D.ball r) :
    t'.Standard (A.image f) := by
  refine standard_exhaust (ga.image f)
    (fun r : Set.Ioi (0:ℝ) ↦ (A ⊓ B.ball r).image f) ?_ ?_
  · apply le_cl
    rw [← Part.image_iSup, cut_exhaust]
  · intro R r hr
    obtain ⟨d,hd,le,b⟩ := hc r hr
    obtain ⟨T,g,p,q⟩ := hA R.property hd
    exact ⟨_,hf T g,p.image f b le,q.image f b le⟩

section Intersection

variable [P.Saturated]

private def thick (B : Gauge X) (A C : X.Part) (r : ℝ) : X.Part :=
  (A + B.ball r) ⊓ (C + B.ball r)

omit [P.Saturated] in
private lemma thick_sub {r : ℝ} (hr : 0 ≤ r) (ga : A.IsGroup) (gc : C.IsGroup) :
    thick B A C (r/2) - thick B A C (r/2) ≤ thick B A C r := by
  have sub {A : X.Part} (g : A.IsGroup) :
      (A + B.ball (r/2)) - (A + B.ball (r/2)) ≤ A + B.ball r := by
    rw [sub_eq_add_neg, neg_add, B.neg_ball, g.neg_eq, add_add_add_comm, g.add_self]
    exact add_le_add le_rfl (by simpa using B.add_ball (show 0 ≤ r/2 by positivity) (show 0 ≤ r/2 by positivity))
  exact le_inf ((Part.sub_mono inf_le_left inf_le_left).trans (sub ga))
    ((Part.sub_mono inf_le_right inf_le_right).trans (sub gc))

omit [P.Saturated] in
private lemma of_thick {W : X.Part}
    (hW : ∀ r, 0 < r → W ≤ B.cl (A + B.ball r)) : W ≤ B.cl A := by
  refine le_iInf fun r ↦ le_iInf fun hr ↦ ?_
  apply (hW (r/2) (half_pos hr)).trans
  refine iInf₂_le_of_le (r/2) (half_pos hr) ?_
  rw [add_assoc]
  exact add_le_add le_rfl (by simpa using B.add_ball (half_pos hr).le (half_pos hr).le)

omit [P.Saturated] in
private lemma cl_mono (h : A ≤ C) : B.cl A ≤ B.cl C :=
  iInf_mono fun _ ↦ iInf_mono fun _ ↦ add_le_add h le_rfl

private lemma thick_prec (lc : B.IsLC)
    (ga : A.IsGroup) (gc : C.IsGroup) (ca : B.cl A ≤ A) (cc : B.cl C ≤ C)
    {R r : ℝ} (hR : 0 < R) (hr : 0 < r) :
    ∃ d : ℝ, 0 < d ∧ B.Prec (thick B A C d ⊓ B.ball R) (A ⊓ C) r := by
  let F := fun d : Set.Ioi (0:ℝ) ↦ thick B A C d
  have hF : Monotone F := fun _ _ h ↦
    inf_le_inf (add_le_add le_rfl (B.ball_mono h)) (add_le_add le_rfl (B.ball_mono h))
  obtain ⟨d,p⟩ := lc.prec_inter F hF.directed_ge
    (fun i ↦ ⟨⟨i.val/2, show 0 < i.val/2 from half_pos i.property⟩, thick_sub (le_of_lt i.property) ga gc⟩)
    hR hr
  refine ⟨_,d.property,p.mono le_rfl (le_inf ?_ ?_)⟩
  · apply le_trans _ ca
    exact of_thick fun s hs ↦ iInf_le_of_le ⟨s,hs⟩ (cl_mono inf_le_left)
  · apply le_trans _ cc
    exact of_thick fun s hs ↦ iInf_le_of_le ⟨s,hs⟩ (cl_mono inf_le_right)

omit [P.Saturated] in
private lemma prec_near {W : X.Part} {e : ℝ}
    (p : B.Prec W S e) (q : B.Prec W T e) :
    B.Prec W (S ⊓ (T + B.ball (e+e))) (e+e) := by
  have i : B.Prec W (W ⊓ (T + B.ball e)) e :=
    Balls.Prec.of_h q.nonneg (by rw [h_inf_self]; exact q.le)
  apply i.trans
  apply (p.mono inf_le_left le_rfl).tighten
  apply inf_le_inf_left
  apply (add_le_add inf_le_right le_rfl).trans
  rw [add_assoc]
  exact add_le_add le_rfl (B.add_ball p.nonneg p.nonneg)

omit [P.Saturated] in
private lemma near_thick {e d : ℝ}
    (p : B.Prec S A e) (q : B.Prec T C e) (hle : (e+e)+e ≤ d) :
    h (S ⊓ (T + B.ball (e+e))) (thick B A C d) ≤ ENNReal.ofReal (4*e) := by
  have he := p.nonneg
  have q' : B.Prec (T + B.ball (e+e)) C ((e+e)+e) :=
    (Balls.Prec.of_le_ball (add_nonneg he he) le_rfl).trans q
  apply (h_inf_le ..).trans
  rw [show 4*e = e+((e+e)+e) by ring, ENNReal.ofReal_add he (by positivity)]
  exact add_le_add
    ((h_mono inf_le_left (add_le_add le_rfl (B.ball_mono (by linarith : e ≤ d)))).trans p.le)
    ((h_mono inf_le_right (add_le_add le_rfl (B.ball_mono hle))).trans q'.le)

theorem Standard.inf (hA : t.Standard A) (hC : t.Standard C)
    (ga : A.IsGroup) (gc : C.IsGroup) (ca : B.cl A ≤ A) (cc : B.cl C ≤ C) :
    t.Standard (A ⊓ C) := by
  intro R r hR hr
  obtain ⟨d,hd,k⟩ := thick_prec t.lc ga gc ca cc (add_pos hR hr) (half_pos hr)
  obtain ⟨e,he,hed,her⟩ : ∃ e : ℝ, 0 < e ∧ (e+e)+e ≤ d ∧ 4*e ≤ r/2 := by
    refine ⟨(min d r)/8, by positivity, ?_, ?_⟩ <;>
      linarith [min_le_left d r, min_le_right d r]
  obtain ⟨S,g,p,q⟩ := hA hR he
  obtain ⟨T,g',p',q'⟩ := hC hR he
  refine ⟨_, t.cut (t.near g g' (e+e)) (R+r), ?_, ?_⟩
  · have fwd := prec_near
      (p.mono (inf_le_inf_right _ (inf_le_left (b := C))) le_rfl)
      (p'.mono (inf_le_inf_right _ inf_le_right) le_rfl)
    exact (fwd.weaken (by linarith)).bound inf_le_right hR.le le_rfl
  · have bwd : B.Prec ((S ⊓ (T + B.ball (e+e))) ⊓ B.ball (R+r))
        (thick B A C d ⊓ B.ball (R+r)) (4*e) := by
      apply Balls.Prec.of_h (by positivity)
      rw [inf_comm (thick ..), h_inf_of_le inf_le_right]
      exact (h_mono_left inf_le_left _).trans (near_thick q q' hed)
    exact (bwd.trans k).weaken (by linarith)

/-- Arbitrary intersections of standard closed subgroups. -/
theorem standard_iInf {ι : Sort*} (f : ι → X.Part) (g : ∀ i, (f i).IsGroup)
    (c : ∀ i, B.cl (f i) ≤ f i) (h : ∀ i, t.Standard (f i)) :
    t.Standard (⨅ i, f i) := by
  let K := {A : X.Part | (⨅ i, f i) ≤ A ∧ A.IsGroup ∧ B.cl A ≤ A ∧ t.Standard A}
  let F : K → X.Part := fun k ↦ k.val
  have : Nonempty K := ⟨⟨⊤, le_top, .top, le_top, t.standard_top⟩⟩
  have hd : Directed (· ≥ ·) F := by
    rintro ⟨A,a,ga,ca,ha⟩ ⟨C,b,gc,cc,hc⟩
    exact ⟨⟨A ⊓ C, le_inf a b, ga.inf gc,
      le_inf ((cl_mono inf_le_left).trans ca) ((cl_mono inf_le_right).trans cc),
      ha.inf hc ga gc ca cc⟩, inf_le_left, inf_le_right⟩
  have le : (⨅ k, B.cl (F k)) ≤ ⨅ i, f i :=
    le_iInf fun i ↦ iInf_le_of_le ⟨_,iInf_le f i,g i,c i,h i⟩ (c i)
  refine standard_limit fun R r hR hr ↦ ?_
  obtain ⟨k,p⟩ := t.lc.prec_inter F hd (fun k ↦ ⟨k,k.property.2.1.sub_self.le⟩) hR hr
  exact ⟨_,k.property.2.2.2,.of_le hr.le (inf_le_left.trans k.property.1),p.mono le_rfl le⟩

end Intersection

theorem standard_subobject_sup {A C : Subobject X}
    (hA : t.Standard A.part) (hC : t.Standard C.part) :
    t.Standard (A ⊔ C).part := by
  rw [Subobject.part_sup]
  exact hA.add hC A.isGroup_part C.isGroup_part

theorem standard_subobject_iSup {ι : Sort*} (f : ι → Subobject X)
    (h : ∀ i, t.Standard (f i).part) : t.Standard (⨆ i, f i).part := by
  let K := {A : Subobject X | A ≤ (⨆ i, f i) ∧ t.Standard A.part}
  let F : K → Subobject X := fun k ↦ k.val
  have hd : Directed (· ≤ ·) F := by
    rintro ⟨A,a,ha⟩ ⟨C,b,hc⟩
    exact ⟨⟨A ⊔ C, sup_le a b, standard_subobject_sup ha hc⟩, le_sup_left, le_sup_right⟩
  have eq : (⨆ i, f i) = ⨆ k, F k :=
    le_antisymm (iSup_le fun i ↦ le_iSup F ⟨_,le_iSup f i,h i⟩) (iSup_le fun k ↦ k.property.1)
  rw [eq, Subobject.part_iSup F hd]
  refine standard_iSup _ ?_ (fun k ↦ k.property.2)
  rw [← Subobject.part_iSup F hd]
  exact Subobject.isGroup_part _

end Tables
end BSD.P3.Support

end OAI.NumberTheory.BirchSwinnertonDyer
