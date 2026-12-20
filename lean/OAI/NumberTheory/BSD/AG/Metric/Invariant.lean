module
public import OAI.NumberTheory.BSD.AG.Metric.Bounded
public import OAI.NumberTheory.BSD.AG.Unary.CurveDefs
import OAI.NumberTheory.BSD.AG.Metric.Sq
import OAI.NumberTheory.BSD.AG.VB.LineSection
import OAI.NumberTheory.ShaFiniteness.Section.Pencil

/-!
# Invariance of the metric

* Identify the duplication isomorphism on the curve as an isometry,
  by comparing addition-formula sections in the uniformization.
* Thus for a line with built metric there is an isometric duplication
  isomorphism.
* Isomorphisms of such lines, rigidified at the origin, are isometries:
  the distortion takes fourth powers on doubling, but is bounded,
  by our general section bound.

This finishes the metric API.
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.AG
open RankCircuits RankCircuits.EC ShaFiniteness

namespace Curve

/-! ## Duplication comparison -/

variable {E : Geo}

private def dup (E : Geo) (f : Pt → ℂ) (P : Pt) : ℂ :=
  chord E P P ^ 2 * f (P+P)

private lemma dup_mem {f} (hf : f ∈ Sects E 1 2) : dup E f ∈ Sects E 1 8 := by
  rw [mem_Sects] at *
  refine ((hf.pull 2).adjust (by norm_num) (smul_zero _)).congr fun x => ?_
  simp only [raiseS_apply, two_smul, one_smul, dup, chord_pr, sub_self, Theta.lead_zero, map_add]
  mon_eq

private lemma chord_zero (E : Geo) : chord E 0 0 = 1 := by
  simpa using chord_pr E 0 0

open Filter in
private lemma cof_constant (k : Pt → ℂ)
    (h : ∀ f ∈ Sects E 1 17, k*f ∈ Sects E 1 17) (P : Pt) :
    ∀ᶠ Q in cofinite, k Q = k P := by
  -- Multiplication by k - k(P) cannot be surjective.
  let S := Sects E 1 17
  let A : S →ₗ[ℂ] S := (LinearMap.mulLeft ℂ k).restrict h
  let B := A - k P • LinearMap.id
  have val (f : S) (Q : Pt) : (B f).val Q = (k Q - k P) * f.val Q :=
    (sub_mul _ _ _).symm
  have nh : ¬ Function.Surjective B := by
    obtain ⟨f,hf,hP⟩ := Sects.free E 1 17 (by decide) P
    intro hsurj
    obtain ⟨g,hg⟩ := hsurj ⟨f,hf⟩
    apply hP
    change (⟨f,hf⟩ : S).val P = 0
    rw [← hg, val, sub_self, zero_mul]
  rw [← B.injective_iff_surjective, injective_iff_map_eq_zero] at nh
  push Not at nh
  obtain ⟨f,hf,hne⟩ := nh
  have ne : f.val ≠ 0 := fun e => hne (Subtype.ext e)
  have hi : ∀ᶠ Q in cofinite, f.val Q ≠ 0 := by
    rw [eventually_cofinite]
    simpa using Sects.finite_zeros f.property ne
  filter_upwards [hi] with Q hQ
  have e : (k Q - k P) * f.val Q = 0 := by rw [← val,hf]; rfl
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right hQ)

private lemma via_pencil (k : Pt → ℂ)
    (h : ∀ f ∈ Sects E 1 2, k * dup E f ∈ Sects E 1 8) (P : Pt) :
    k P = k 0 := by
  have hs := Sects_sigmaS_pow E 2
  have hx := Sects_xS E
  have cover (Q : Pt) : dup E (sigmaS ^ 2) Q ≠ 0 ∨ dup E (xS E) Q ≠ 0 := by
    by_cases h : Q+Q = 0
    · exact Or.inr (by simp [dup, xS, h])
    · exact Or.inl (by simp [dup, sigmaS, h])
  have hh : ∀ f ∈ Sects E 1 17, k*f ∈ Sects E 1 17 := by
    intro f hf
    obtain ⟨a,ha,b,hb,rfl⟩ := Sects.pencil_pair (dup_mem hs) (dup_mem hx)
      cover (by decide) (by decide : 8 < 9) hf
    rw [mul_add, ← mul_assoc, ← mul_assoc]
    have wa := Sects.mul (h _ hs) ha
    have wb := Sects.mul (h _ hx) hb
    exact Submodule.add_mem _ wa wb
  obtain ⟨Q,h₁,h₂⟩ := ((cof_constant k hh P).and (cof_constant k hh 0)).exists
  exact h₁.symm.trans h₂

local notation "D" => (2 : ℤ) • Hom.id (Curve E)

variable (e : Line.Iso ((θ E).pull ((2 : ℤ) • Hom.id _)) (4 • θ E))
variable [ToSFAPI]

private lemma iso_mem {f} (hf : f ∈ Sects E 1 2) :
    (fun P => e.val (ofPt E P) ^ 2 * f (P+P)) ∈ Sects E 1 8 := by
  obtain ⟨s,hs,rfl⟩ := ToSFAPI.complex hf
  let q := Hom.snd (Spec ℂ) (Curve E)
  let g := (Hom.fst _ _).pair ((D).comp q)
  have st : (2 • (((θ E).pull D).pull q)).Section (g.val s) := by
    have h := hs.pull g
    rw [Line.nsmul_pull] at h
    exact h
  have h := ((e.pull q).nsmul 2).transport st
  rw [Line.Iso.nsmul_val, Line.Iso.pull_val, Line.nsmul_pull, ← mul_smul] at h
  change (8 • θOver E (Spec ℂ)).Section _ at h
  have sf := ToSFAPI.sect_spec h
  suffices (fun P => e.val (ofPt E P)^2 * toSF E ℂ s (P+P)) =
      toSF E ℂ ((q.val e.val)^2 * g.val s) by
    rw [this]
    exact sf
  funext P
  rw [toSF_apply, map_add, toSF_apply, Val.mul_apply, Val.pow_apply]
  simp only [g, two_smul]
  rfl

private lemma compare_dup (he : e.val (0 : Curve E (.of ℂ)) = 1) (P : Pt) :
    e.val (ofPt E P)^2 = chord E P P ^ 2 := by
  let k (Q : Pt) := e.val (ofPt E Q)^2 / chord E Q Q ^ 2
  have h : k P = k 0 := by
    refine via_pencil k (E := E) ?_ P
    intro f hf
    have eq : k * dup E f = (fun Q => e.val (ofPt E Q)^2 * f (Q+Q)) := by
      funext Q
      rw [Pi.mul_apply,dup, ← mul_assoc]
      dsimp only [k]
      rw [div_mul_cancel₀ _ (pow_ne_zero _ (chord_ne _ _ _))]
    rw [eq]
    exact iso_mem e hf
  exact (div_eq_one_iff_eq (pow_ne_zero _ (chord_ne _ _ _))).mp (h.trans (by simp [k,chord_zero,he]))

private lemma iso_dup [PtAPI] (he : e.val (0 : Curve E (.of ℂ)) = 1)
    (w : World) (x : Curve E (.of ℂ)) :
    w.v (e.val x) * green E w (toPt E x)^4 =
      green E w (toPt E (D x)) := by
  obtain ⟨P,rfl⟩ := (ofPt_bijective E).2 x
  conv_rhs => rw [two_smul]
  rw [Hom.add_apply, Hom.id_apply, map_add, toPt_ofPt]
  have h := green_chord E w P P
  rw [sub_self, green_zero, mul_one, mul_assoc, ← pow_add] at h
  have e' : w.v (e.val (ofPt E P)) = w.v (chord E P P) :=
    (sq_eq_sq₀ (w.v.nonneg _) (w.v.nonneg _)).mp (by
      rw [← map_pow, compare_dup e he, map_pow])
  rw [h,e']

end Curve

namespace stage

/-! ## Duplication for built metrics -/

variable {E : Geo} {A : Type} [CommRing A] {t : Bool} {J : Scope}
variable {L M : Line (stage E A t J)}

local notation "X" => stage E A t J
local notation "D" => mul E A t J 2

private lemma val_symm (e : L.Iso M) (x : X (.of ℂ)) :
    e.symm.val x = (e.val x)⁻¹ :=
  (inv_eq_of_mul_eq_one_right (congrArg (Val.eval x) e.val_mul_symm)).symm

private lemma dup [Curve.ToSFAPI] [Curve.PtAPI] [Curve.CubeAPI]
    {m} (h : Builds L m) :
    ∃ d : (L.pull D).Iso (4 • L),
      (∀ e, d.val (R := .of ℂ) (e,0) = 1) ∧
      ∀ (w : World) (x : X (.of ℂ)), w.v (d.val x) * m w x ^ 4 = m w (D x) := by
  induction h with
  | zero =>
    rw [Line.zero_pull,smul_zero]
    exact ⟨.refl _, fun _ => rfl, by simp⟩
  | add _ _ i j =>
    obtain ⟨d,od,hd⟩ := i
    obtain ⟨f,of',hf⟩ := j
    rw [Line.add_pull, smul_add]
    refine ⟨d.add f, by simp [od,of'], fun w x => ?_⟩
    dsimp only
    rw [Line.Iso.add_val, Val.mul_apply, map_mul, mul_pow, mul_mul_mul_comm, hd, hf]
  | neg _ i =>
    obtain ⟨d,od,hd⟩ := i
    rw [Line.neg_pull, smul_neg]
    refine ⟨d.neg, by simp [Line.Iso.neg_val,val_symm,od], fun w x => ?_⟩
    dsimp only
    rw [Line.Iso.neg_val, val_symm, map_inv₀, inv_pow, ← mul_inv, hd]
  | @theta G f hf =>
    obtain ⟨d,od⟩ := Curve.MetSq.double G
    have eq : ((2 : ℤ) • Hom.id _).comp f = f.comp D := hf.symm
    rw [← Line.pull_comp, ← eq, Line.pull_comp, ← Line.nsmul_pull]
    refine ⟨d.pull f, fun e => ?_, fun w x => ?_⟩
    · have fo : f (R := .of ℂ) (e,0) = 0 :=
        congrArg (fun g => g (R := .of ℂ) e) (comp_origin_zero_of_dbl hf)
      rw [Line.Iso.pull_val, Hom.val_apply, fo, od]
    · dsimp only
      rw [Line.Iso.pull_val, Hom.val_apply, Curve.iso_dup d (od _)]
      exact congrArg (fun g => green G w (Curve.toPt G (g x))) eq

/-! ## Rigidification -/

variable [RegAPI]

private lemma scalar (s : O X) (e : A →+* ℂ) (x : power E t J (.of ℂ)) :
    s.val (R := .of ℂ) (e,x) = s.val (R := .of ℂ) (e,0) := by
  let b := stage.change E e t J
  let o := origin E ℂ t J
  let z := o.comp (base E ℂ t J)
  have h : b.reg s = z.reg (b.reg s) := RegAPI.origin_injective rfl
  exact congrArg (fun a => a.val (R := .of ℂ) (RingHom.id ℂ,x)) h

private lemma iso_scalar (i j : L.Iso M) (e : A →+* ℂ)
    (h : i.val (R := .of ℂ) (e,0) = j.val (R := .of ℂ) (e,0)) (x : power E t J (.of ℂ)) :
    i.val (R := .of ℂ) (e,x) = j.val (R := .of ℂ) (e,x) := by
  have t := (i.trans j.symm).isSection
  rw [Line.Iso.trans_val, sub_self, Line.zero_section_iff] at t
  have hx := scalar ⟨_,t⟩ e x
  change (j.symm.val * i.val) _ = (j.symm.val * i.val) _ at hx
  rw [Val.mul_apply, Val.mul_apply, h, ← Val.mul_apply (g := j.val),
    j.val_symm_mul, Val.one_apply] at hx
  apply (j.symm.isUnit.map (Val.eval (R := .of ℂ) (e,x))).mul_left_cancel
  refine hx.trans ?_
  exact (congrArg (Val.eval (R := .of ℂ) (e,x)) j.val_symm_mul).symm

omit [RegAPI] in
private lemma fourth {α : Type} (f : α → ℝ) (hb : BddAbove (Set.range f))
    (h : ∀ x, ∃ y, f x ^ 4 = f y) (x : α) :
    f x ≤ 1 := by
  obtain ⟨b,hb⟩ := hb
  by_contra! hx
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt b hx
  have aux (n : ℕ) : ∃ y, f x ^ (4 ^ n : ℕ) = f y := by
    induction n with
    | zero => exact ⟨x,by simp⟩
    | succ n ih =>
      obtain ⟨y,hy⟩ := ih
      rw [pow_succ, pow_mul, hy]
      exact h y
  obtain ⟨y,hy⟩ := aux n
  apply hn.not_ge
  exact (pow_le_pow_right₀ hx.le (Nat.lt_pow_self (by decide : 1 < 4)).le).trans
    (hb ⟨y,hy.symm⟩)

variable [Curve.CoordAPI] [Curve.ThetaAPI] [Curve.PtAPI] [Curve.CubeAPI] [Curve.ToSFAPI]

private lemma iso_one {m} (h : Builds L m) (i : Line.Iso 0 L)
    (w : World) (e : A →+* ℂ) (x : power E t J (.of ℂ))
    (hi : i.val (R := .of ℂ) (e,0) = 1) :
    w.v (i.val (R := .of ℂ) (e,x)) * m w (e,x) ≤ 1 := by
  have his : L.Section i.val := by simpa using i.isSection
  refine fourth _ (h.bddAbove_fee his e w) (fun y => ?_) x
  obtain ⟨d,od,hd⟩ := dup h
  have ht := iso_scalar
    ((i.nsmul 4).copy (by rw [smul_zero,Line.zero_pull]))
    ((i.pull D).trans d) e
  simp only [Line.Iso.copy_val, Line.Iso.nsmul_val, Val.pow_apply, Line.Iso.trans_val,
    Line.Iso.pull_val, Val.mul_apply, Hom.val_apply] at ht
  have o : D (R := .of ℂ) (e,0) = (e,0) := mul_origin _ (R := .of ℂ) e
  rw [o, hi, one_pow, od, mul_one] at ht
  refine ⟨(D (R := .of ℂ) (e,y)).2, ?_⟩
  rw [mul_pow, ← map_pow, ht rfl y, map_mul, mul_assoc,
    mul_left_comm, hd]
  rfl

private lemma iso_le {m n} (h : Builds L m) (k : Builds M n) (i : L.Iso M)
    (w : World) (x : X (.of ℂ)) (hi : i.val (R := .of ℂ) (x.1,0) = 1) :
    w.v (i.val x) * n w x ≤ m w x := by
  rw [← div_le_one (h.pos w x), div_eq_mul_inv, mul_assoc]
  exact iso_one (k.add h.neg) (i.copy (by simp [sub_eq_add_neg])) w x.1 x.2 hi

public lemma metricAPI : MetricAPI where
  invariant h k i w x hi := by
    refine (iso_le h k i w x hi).antisymm ?_
    have h' := iso_le k h i.symm w x (by rw [val_symm,hi,inv_one])
    rw [val_symm,map_inv₀] at h'
    exact (inv_mul_le_iff₀ (w.v.pos (i.isUnit.map (Val.eval x)).ne_zero)).mp h'
  bddAbove_fee hL _ hs e w := hL.builds.bddAbove_fee hs e w
  adelic := adelic_bound

end stage

end OAI.NumberTheory.BSD.AG
