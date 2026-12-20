module
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Focus
public import OAI.NumberTheory.BSD.RADCOM.C04.Eval.Here
import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Part
import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Objects
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Places
import OAI.NumberTheory.BSD.RADCOM.Tactic.Chase

public section
namespace OAI.NumberTheory.BSD.RADCOM
variable {r : RP}

open Filter

/-! ## Compactness of absolute values / zones -/

lemma Emb.ultrastable {ι : Type*} (u : Ultrafilter ι) (σ : ι → Emb KB r) :
    ∃ τ : Emb KB r, ∀ F, ∀ᶠ i in u, (σ i).restr F = τ.restr F := by
  have h (F : NF) : ∃ s, ∀ᶠ i in u, (σ i).restr F = s :=
    Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun _ => ⟨_, rfl⟩)
  have k (x : KB) : ∃ y, ∀ᶠ i in u, σ i x = y := by
    obtain ⟨F,hx⟩ := NF.exists_mem x
    obtain ⟨s,hs⟩ := h F
    exact ⟨s ⟨x,hx⟩, hs.mono fun i e => congrArg (fun t : Emb F r => t ⟨x,hx⟩) e⟩
  choose f hf using k

  let τ : Emb KB r := {
    toFun := f
    map_zero' := by
      obtain ⟨i,e⟩ := (hf 0).exists
      rw [← e, map_zero]
    map_one' := by
      obtain ⟨i,e⟩ := (hf 1).exists
      rw [← e, map_one]
    map_add' := fun x y => by
      obtain ⟨i,e,a,b⟩ := ((hf (x+y)).and ((hf x).and (hf y))).exists
      rw [← e, ← a, ← b, map_add]
    map_mul' := fun x y => by
      obtain ⟨i,e,a,b⟩ := ((hf (x*y)).and ((hf x).and (hf y))).exists
      rw [← e, ← a, ← b, map_mul]
  }
  refine ⟨τ, fun F => ?_⟩
  obtain ⟨s,hs⟩ := h F
  have eq : s = τ.restr F := by
    refine RingHom.ext fun x => ?_
    obtain ⟨i,e,a⟩ := (hs.and (hf x)).exists
    rw [← e]
    exact a
  exact eq ▸ hs

lemma Zone.realize (P : Zone r → Prop) (hex : ∃ S, P S) (hb : ¬P ⊥)
    (hi : ∀ S T, P S → P T → P (S ⊓ T)) :
    ∃ v : Abs r, ∀ S, P S → v ∈ S := by
  have : Nonempty (Subtype P) := nonempty_subtype.mpr hex
  have : IsCodirectedOrder (Subtype P) :=
    ⟨fun a b => ⟨⟨_, hi _ _ a.2 b.2⟩, inf_le_left (a := a.val) (b := b.val),
        inf_le_right (a := a.val) (b := b.val)⟩⟩
  obtain ⟨u,hu⟩ := Ultrafilter.exists_le (atBot (α := Subtype P))

  have h (i : Subtype P) : ∃ τ : Emb KB r, τ.av ∈ i.val := by
    have : ∃ v : Abs r, v ∈ i.val := by
      by_contra! n
      have e : i.val = ⊥ := by ext v; simp [n]
      exact hb (e ▸ i.property)
    obtain ⟨v,hv⟩ := this
    obtain ⟨τ,rfl⟩ := Emb.av_surjective v
    exact ⟨τ,hv⟩
  choose σ hσ using h
  obtain ⟨τ,hτ⟩ := Emb.ultrastable u σ
  refine ⟨τ.av, fun S hS => ?_⟩
  obtain ⟨F,o⟩ := S.exists_over
  obtain ⟨i,e,a⟩ := ((hτ F).and ((eventually_le_atBot (⟨S,hS⟩ : Subtype P)).filter_mono hu)).exists
  change i.val ≤ S at a
  have eq : (σ i).av.restr F = τ.av.restr F := congrArg Emb.av e
  exact (o.restr eq).mp (a (hσ i))

lemma AV.ext_zone {v w : Abs r} (h : ∀ S : Zone r, v ∈ S ↔ w ∈ S) : v = w := by
  ext x
  obtain ⟨F,hx⟩ := NF.exists_mem x
  have e : v.restr F = w.restr F := (h (w.restr F).zone).mpr rfl
  exact AV.restr_eq_iff.mp e x hx

/-! ## Detecting zones by evaluated length -/

namespace Coh.Place.Ev
open Sheet Ob Arr Cut
variable [EvalTheory] {W : Coh} [W.Zonal]
  (ω : (W.place r).Ev) {S T : Zone r} {A : W.C.Ob}

omit [EvalTheory] in
private lemma tape_loc : (W.place r).Local ((W.place r).tape 1) :=
  ((W.place r).killed_tape zero_le_one).isLocal

lemma len_part_add_compl (S : Zone r) (a : (W.place r).Local A)
    {U} (u : U ≤ A.full) :
    ω.len (W.part S A U) + ω.len (W.part Sᶜ A U) = ω.len U := by
  have h (T : Zone r) := (ω.local_full a).of_le (W.part_le_full T A U)
  rw [← ω.len.sup (h S) (h _) (W.part_disjoint a disjoint_compl_right U U),
      W.part_compl S a u]

lemma len_im_project_add_compl (S : Zone r) (a : (W.place r).Local A) :
    ω.len (W.project S A).im + ω.len (W.project Sᶜ A).im = ω.len.obj A := by
  rw [← W.part_full, ← W.part_full]
  exact ω.len_part_add_compl S a le_rfl

private def Correct (v : Abs r) : Prop :=
  ∀ (S : Zone r) ⦃A⦄, (W.place r).Local A → 0 < ω.len (W.project S A).im → v ∈ S

private lemma exists_correct : ∃ v, Correct ω v := by
  let P (S : Zone r) : Prop :=
    ∃ A, (W.place r).Local A ∧ 0 < ω.len.obj A ∧ W.project S A = A.id
  have top : P ⊤ := ⟨_, tape_loc, by rw [ω.len_tape zero_le_one]; exact one_pos,
                        W.project_top tape_loc⟩
  have bot : ¬P ⊥ := by
    rintro ⟨A,a,p,e⟩
    rw [W.project_bot a] at e
    have z : A.full = ⊥ := by chase
    rw [LocLen.obj, z, ω.len.zero] at p
    exact lt_irrefl _ p
  have conj : ∀ S T, P S → P T → P (S ⊓ T) := by
    rintro S T ⟨A,a,p,e⟩ ⟨B,b,q,f⟩
    refine ⟨_, a.mul_right B, ω.len_mul_pos a b p q, ?_⟩
    rw [← W.project_mul_project S T a b, e, f, id_mul]
  obtain ⟨v,hv⟩ := Zone.realize P ⟨⊤,top⟩ bot conj

  refine ⟨v, ?_⟩
  intro S A a p
  apply hv
  let U := (W.project S A).im
  refine ⟨_, a.sub U, ?_, ?_⟩
  · have u : U ≤ A.full := by unfold U; wt
    rw [ω.len.obj_sub ((ω.local_full a).of_le u) u]
    exact p
  · have e := W.project_natural S (a.sub U) a (A.incl_on U)
    chase only [e, W.project_idem a S, W.project_on S A, W.project_on S (A.sub U)]

private lemma correct_iff_tape {v} (h : Correct ω v) (S : Zone r) :
    v ∈ S ↔ 0 < ω.len (W.project S ((W.place r).tape 1)).im := by
  refine ⟨fun m => ?_, h S tape_loc⟩
  have e := ω.len_im_project_add_compl S tape_loc
  rw [ω.len_tape zero_le_one] at e
  have k : ω.len (W.project Sᶜ ((W.place r).tape 1)).im ≤ 0 :=
    le_of_not_gt fun p => h Sᶜ tape_loc p m
  linarith only [e, k]

lemma focus_mem (S : Zone r) :
    ω.focus ∈ S ↔ 0 < ω.len (W.project S ((W.place r).tape 1)).im := by
  obtain ⟨v,h⟩ := ω.exists_correct
  exact Classical.epsilon_spec (p := fun w => ∀ S : Zone r,
      w ∈ S ↔ 0 < ω.len (W.project S ((W.place r).tape 1)).im)
    ⟨v,ω.correct_iff_tape h⟩ S

lemma len_im_project (a : (W.place r).Local A) (h : ω.focus ∉ S) :
    ω.len (W.project S A).im = 0 := by
  obtain ⟨v,hv⟩ := ω.exists_correct
  have : ω.focus = v :=
    AV.ext_zone fun T => (ω.focus_mem T).trans (ω.correct_iff_tape hv T).symm
  subst v
  exact le_antisymm (le_of_not_gt fun p => h (hv S a p))
    (ω.len.nonneg ((ω.local_full a).of_le (by wt)))

lemma len_ker_project (a : (W.place r).Local A) (h : ω.focus ∈ S) :
    ω.len (W.project S A).ker = 0 := by
  rw [W.ker_project S a]
  exact ω.len_im_project a (by simpa)

lemma len_im_project_of_mem (a : (W.place r).Local A) (h : ω.focus ∈ S) :
    ω.len (W.project S A).im = ω.len.obj A := by
  rw [← ω.len_im_project_add_compl S a, ω.len_im_project a (S := Sᶜ) (by simpa), add_zero]

lemma len_part_of_notMem (a : (W.place r).Local A) (h : ω.focus ∉ S) (U) :
    ω.len (W.part S A U) = 0 := by
  have m : W.part S A U ≤ (W.project S A).im :=
    by rw [W.part_eq_inf S a]; exact inf_le_right
  have l : ω.len.Local (W.project S A).im := (ω.local_full a).of_le (by wt)
  exact le_antisymm ((ω.len.mono l m).trans_eq (ω.len_im_project a h))
    (ω.len.nonneg (l.of_le m))

lemma len_part_of_mem (a : (W.place r).Local A) (h : ω.focus ∈ S)
    {U} (u : U ≤ A.full) :
    ω.len (W.part S A U) = ω.len U := by
  rw [← ω.len_part_add_compl S a u, ω.len_part_of_notMem a (S := Sᶜ) (by simpa), add_zero]

open Classical in
lemma len_part (S : Zone r) (a : (W.place r).Local A)
    {U} (u : U ≤ A.full) :
    ω.len (W.part S A U) = if ω.focus ∈ S then ω.len U else 0 := by
  split
  · exact ω.len_part_of_mem a ‹_› u
  · exact ω.len_part_of_notMem a ‹_› _

/-! ## Zone probabilities and integrals -/

open MeasureTheory

variable (W)

lemma isClopen_focus (S : Zone r) :
    IsClopen {ω : (W.place r).Ev | ω.focus ∈ S} := by
  have o (T : Zone r) : IsOpen {ω : (W.place r).Ev | ω.focus ∈ T} := by
    simp only [focus_mem]
    exact isOpen_lt continuous_const ((W.place r).continuous_len _)
  exact ⟨(isOpen_compl_iff.mp (o Sᶜ)), o S⟩

lemma integral_focus (S : Zone r) (a : (W.place r).Local A)
    {U} (u : U ≤ A.full) :
    (∫ ω in {ω : (W.place r).Ev | ω.focus ∈ S}, ω.len U ∂(W.place r).law) =
      W.charge (W.part S A U) := by
  classical
  rw [← integral_indicator (isClopen_focus W S).2.measurableSet]
  simp only [Set.indicator, Set.mem_ofPred_eq]
  simp only [← len_part _ S a u]
  rw [(W.place r).integral_len a (by wt), W.place_weight, div_one]

lemma measure_focus (S : Zone r) :
    (W.place r).law.real {ω | ω.focus ∈ S} = S.weight := by
  have e := integral_focus W S tape_loc le_rfl
  have h (ω : (W.place r).Ev) : ω.len ((W.place r).tape 1).full = 1 :=
    ω.len_tape zero_le_one
  simpa only [h, setIntegral_const, smul_eq_mul, W.part_full,
      W.charge_project_tape S zero_le_one, mul_one] using e

end Coh.Place.Ev

namespace Coh.Map
variable [EvalTheory] {W V : Coh} [W.Zonal] [V.Zonal] (F : W.Map V) [F.Zonal]

lemma focus_eval (ω : (V.place r).Ev) :
    (F.eval r ω).focus = ω.focus := by
  apply AV.ext_zone
  intro S
  have a := ((W.place r).killed_tape zero_le_one).isLocal
  rwₒ [Place.Ev.focus_mem, Place.Ev.focus_mem,
    F.len_eval r ω a, F.c.cut_imT, F.project S a, (F.place r).tape]

end Coh.Map
end OAI.NumberTheory.BSD.RADCOM
