module
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Ops
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Shift
public import OAI.NumberTheory.BSD.RADCOM.Cat.Pullback.Basic

/-!
# Actions of words and meets of images
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Sheet.Arr Sheet.Ob

variable {J : Type} {C : Sheet}
  {W W' W'' : WallRep C J} {D D' : WallDom}
  {A B : HMat ℕ} {p q : Wall J} {f g : HMat ℕ → C.Arr}
  {T : Tower} {P P' : HMat ℕ → Prop} {m m' m'' : MarkMap T C}

variable {l l₁ l₂ : List (Wall J)}
open Wall

namespace Wall
@[simp] theorem weight_nil : weight ([] : List (Wall J)) = 0 := rfl
@[simp] theorem weight_cons (p : Wall J) (l) : weight (p :: l) = p.wt + weight l := by
  simp [weight]
@[simp] theorem weight_append (l₁ l₂ : List (Wall J)) :
    weight (l₁ ++ l₂) = weight l₁ + weight l₂ := by simp [weight]
@[simp] theorem weight_reverse (l : List (Wall J)) : weight l.reverse = weight l := by
  simp [weight]
@[simp] theorem weight_replicate (p : Wall J) (n : ℕ) :
    weight (List.replicate n p) = n • p.wt := by simp [weight]
theorem weight_perm (h : l₁.Perm l₂) : weight l₁ = weight l₂ := (h.map _).sum_eq
end Wall

namespace WallDom
abbrev Steps (D : WallDom) (l : List (Wall J)) := ∀ p ∈ l, D.Step p

@[simp] theorem steps_nil : D.Steps ([] : List (Wall J)) := by simp [Steps]
@[simp] theorem steps_cons : D.Steps (p :: l) ↔ D.Step p ∧ D.Steps l := by simp [Steps]
@[simp] theorem steps_append : D.Steps (l₁ ++ l₂) ↔ D.Steps l₁ ∧ D.Steps l₂ := by
  simp [Steps, or_imp, forall_and]

theorem Steps.cons (hl : D.Steps l) (hp : D.Step p) : D.Steps (p :: l) :=
  steps_cons.mpr ⟨hp, hl⟩

theorem Steps.perm (hl : D.Steps l₁) (h : l₁.Perm l₂) : D.Steps l₂ :=
  fun _ hp => hl _ (h.mem_iff.mpr hp)

theorem Closed.steps (dc : D.Closed) (hA : D.Valid A) (hl : D.Steps l) :
    D.Valid (A + weight l) := by
  induction l generalizing A with
  | nil => simpa
  | cons p l ih =>
    obtain ⟨hp,hl⟩ := steps_cons.mp hl
    rw [weight_cons, ← add_assoc]
    exact ih (dc.step hA hp) hl

theorem Closed.backs (dc : D.Closed) (hA : D.Valid A) (hl : D.Steps l) :
    D.Valid (A - weight l) := by
  induction l generalizing A with
  | nil => simpa
  | cons p l ih =>
    obtain ⟨hp,hl⟩ := steps_cons.mp hl
    rw [weight_cons, ← sub_sub]
    exact ih (dc.back hA hp) hl

theorem Steps.weight {s rw} (hl : (axes s rw).Steps l) : (axes s rw).Valid (Wall.weight l) := by
  simpa using (axes_closed s rw).steps (valid_zero s rw) hl

end WallDom

namespace WallRep
open WallDom

section
variable (W) (p : Wall J) (l : List (Wall J)) (A : HMat ℕ)

@[simp] theorem act_nil : W.act [] A = (W.X A).id := by rw [act]
@[simp] theorem act_cons :
    W.act (p :: l) A = W.act l (A + p.wt) ⊚ W.d p A := by rw [act]

@[simp] theorem actInto_at : W.actInto l (A + weight l) = W.act l A := by simp [actInto]
@[simp] theorem actInto_nil : W.actInto [] A = (W.X A).id := by simp [actInto]
theorem actInto_cons :
    W.actInto (p :: l) A = W.actInto l A ⊚ W.into p (A - weight l) := by
  rw [actInto, act_cons, weight_cons, add_comm p.wt, ← sub_sub, sub_add_cancel]
  rfl

@[simp] theorem shift_act (B : HMat ℕ) : (W.shift B).act l A = W.act l (B + A) := by
  induction l generalizing A with
  | nil => simp
  | cons p l ih => simp [ih, add_assoc]

end

namespace Typed
variable (t : W.Typed D) (dc : D.Closed)
include t dc

theorem act (hA : D.Valid A) (hl : D.Steps l) :
    W.act l A :ₒ W.X A ⟶ W.X (A + weight l) := by
  induction l generalizing A with
  | nil => simp
  | cons p l ih =>
    obtain ⟨hp,hl⟩ := steps_cons.mp hl
    rw [act_cons, weight_cons, ← add_assoc]
    exact (ih (dc.step hA hp) hl).comp (t.on hA hp)

theorem actInto (hA : D.Valid A) (hl : D.Steps l) :
    W.actInto l A :ₒ W.X (A - weight l) ⟶ W.X A := by
  simpa only [WallRep.actInto, sub_add_cancel] using t.act dc (dc.backs hA hl) hl

omit dc in
theorem act_singleton (hA : D.Valid A) (hp : D.Step p) : W.act [p] A = W.d p A := by
  rw [act_cons, act_nil, id_comp (t.on hA hp).tgt]

theorem actInto_singleton (hA : D.Valid A) (hp : D.Step p) : W.actInto [p] A = W.into p A := by
  rw [actInto_cons, actInto_nil, weight_nil, sub_zero, id_comp (t.into dc hA hp).tgt]

theorem act_append (hA : D.Valid A) (h₁ : D.Steps l₁) (h₂ : D.Steps l₂) :
    W.act (l₁ ++ l₂) A = W.act l₂ (A + weight l₁) ⊚ W.act l₁ A := by
  induction l₁ generalizing A with
  | nil => rw [List.nil_append, act_nil, weight_nil, add_zero, comp_id (t.act dc hA h₂).src]
  | cons p l ih =>
    obtain ⟨hp,hl⟩ := steps_cons.mp h₁
    rw [List.cons_append, act_cons, ih (dc.step hA hp) hl, comp_assoc, act_cons, weight_cons, add_assoc]

theorem actInto_append (hA : D.Valid A) (h₁ : D.Steps l₁) (h₂ : D.Steps l₂) :
    W.actInto (l₁ ++ l₂) A = W.actInto l₂ A ⊚ W.actInto l₁ (A - weight l₂) := by
  rw [WallRep.actInto, weight_append, add_comm, ← sub_sub,
    t.act_append dc (dc.backs (dc.backs hA h₂) h₁) h₁ h₂, sub_add_cancel]
  rfl

theorem act_prop {R : C.Arr → Prop}
    (rid : ∀ X : C.Ob, R X.id) (rc : ∀ ⦃a b : C.Arr⦄, R b → R a → a.tgt = b.src → R (b ⊚ a))
    (hA : D.Valid A) (hl : D.Steps l)
    (h : ∀ ⦃B⦄, D.Valid B → ∀ p ∈ l, R (W.d p B)) : R (W.act l A) := by
  induction l generalizing A with
  | nil => rw [act_nil]; exact rid _
  | cons p l ih =>
    obtain ⟨hp,hl⟩ := steps_cons.mp hl
    have hb := dc.step hA hp
    rw [act_cons]
    exact rc (ih hb hl fun _ hv _ hq => h hv _ (List.mem_cons_of_mem _ hq))
      (h hA _ List.mem_cons_self) ((t.on hA hp).tgt.trans (t.act dc hb hl).src.symm)
end Typed

theorem Hom.act_comm (h : W.Hom D W' f) (dc : D.Closed)
    (hA : D.Valid A) (hl : D.Steps l) :
    f (A + weight l) ⊚ W.act l A = W'.act l A ⊚ f A := by
  induction l generalizing A with
  | nil =>
    rw [act_nil, act_nil, weight_nil, add_zero, comp_id (h.on hA).src, id_comp (h.on hA).tgt]
  | cons p l ih =>
    obtain ⟨hp,hl⟩ := steps_cons.mp hl
    rw [act_cons, act_cons, weight_cons, ← add_assoc, ← comp_assoc, ih (dc.step hA hp) hl,
      comp_assoc, h.comm hA hp, ← comp_assoc]

theorem Hom.actInto_comm (h : W.Hom D W' f) (dc : D.Closed)
    (hA : D.Valid A) (hl : D.Steps l) :
    f A ⊚ W.actInto l A = W'.actInto l A ⊚ f (A - weight l) := by
  simpa only [actInto, sub_add_cancel] using h.act_comm dc (dc.backs hA hl) hl

theorem MarkLaws.act_comm (h : W.MarkLaws D P m) (dc : D.Closed)
    (hA : D.Valid A) (hl : D.Steps l) {H x} (hH : P H) (hx : x ∈ T.H H) :
    m H (A + weight l) x ⊚ W.act l A = W.act l (A + H) ⊚ m H A x := by
  have := (h.markHom hH hx).act_comm dc hA hl
  rwa [shift_act, add_comm H] at this

namespace Laws
variable (w : W.Laws D) (dc : D.Closed)
include w dc

theorem d_act_comm (hA : D.Valid A) (hl : D.Steps l) (hp : D.Step p) :
    W.d p (A + weight l) ⊚ W.act l A = W.act l (A + p.wt) ⊚ W.d p A := by
  have := (w.dHom hp).act_comm dc hA hl
  rwa [shift_act, add_comm p.wt] at this

theorem act_cons_d (hA : D.Valid A) (hp : D.Step p) (hl : D.Steps l) :
    W.act (p :: l) A = W.d p (A + weight l) ⊚ W.act l A := by
  rw [act_cons, w.d_act_comm dc hA hl hp]

theorem actInto_cons_into (hA : D.Valid A) (hp : D.Step p) (hl : D.Steps l) :
    W.actInto (p :: l) A = W.into p A ⊚ W.actInto l (A - p.wt) := by
  rw [actInto, weight_cons, ← sub_sub,
    w.act_cons_d dc (dc.backs (dc.back hA hp) hl) hp hl, sub_add_cancel]
  rfl

theorem actHom (hl : D.Steps l) : W.Hom D (W.shift (weight l)) (W.act l) where
  on hA := by rw [shift_X, add_comm]; exact w.typed.act dc hA hl
  comm hA hp := by rw [shift_d, add_comm (weight _), w.d_act_comm dc hA hl hp]

theorem act_comm (hA : D.Valid A) (h₁ : D.Steps l₁) (h₂ : D.Steps l₂) :
    W.act l₂ (A + weight l₁) ⊚ W.act l₁ A = W.act l₁ (A + weight l₂) ⊚ W.act l₂ A := by
  have := (w.actHom dc h₂).act_comm dc hA h₁
  rwa [shift_act, add_comm (weight l₂)] at this

theorem act_perm (hA : D.Valid A) (h₁ : D.Steps l₁) (h : l₁.Perm l₂) :
    W.act l₁ A = W.act l₂ A := by
  induction h generalizing A with
  | nil => rfl
  | cons p _ ih =>
    obtain ⟨hp,hl⟩ := steps_cons.mp h₁
    rw [act_cons, act_cons, ih (dc.step hA hp) hl]
  | swap q p l =>
    obtain ⟨hp,hl⟩ := steps_cons.mp h₁
    obtain ⟨hq,_⟩ := steps_cons.mp hl
    simp only [act_cons, comp_assoc]
    rw [w.comm hA hp hq, add_right_comm]
  | trans h _ i j => exact (i hA h₁).trans (j hA (h₁.perm h))

theorem actInto_perm (hA : D.Valid A) (h₁ : D.Steps l₁) (h : l₁.Perm l₂) :
    W.actInto l₁ A = W.actInto l₂ A := by
  rw [actInto, actInto, ← weight_perm h]
  exact w.act_perm dc (dc.backs hA h₁) h₁ h

theorem act_replicate (hA : D.Valid A) (hp : D.Step p) (n : ℕ) :
    W.act (List.replicate n p) A = W.d (n • p) A := by
  induction n generalizing A with
  | zero =>
    rw [List.replicate_zero, act_nil, w.zero hA (dc.step_nsmul hp 0) (by simp)]
  | succ n ih =>
    have e : (n+1) • p = p + n • p := Wall.ext rfl rfl (by simp [add_mul, add_comm])
    rw [List.replicate_succ, act_cons, ih (dc.step hA hp), e, w.add hA hp (dc.step_nsmul hp n) ⟨rfl, rfl⟩]

theorem actInto_im_le (hA : D.Valid A) (hl : D.Steps l) (hp : p ∈ l) :
    (W.actInto l A).im ≤ W.im p A := by
  classical
  have e : l.Perm (p :: l.erase p) := List.perm_cons_erase hp
  obtain ⟨hs,he⟩ := steps_cons.mp (hl.perm e)
  rw [w.actInto_perm dc hA hl e, w.actInto_cons_into dc hA hs he]
  exact im_comp_le_im ..
end Laws

/-- Step `p` has exact preimage property for the images of step `q`. -/
def Cleans (W : WallRep C J) (D : WallDom) (p q : Wall J) : Prop :=
  ∀ ⦃A⦄, D.Valid A → (W.into p A).comap (W.im q A) = W.im q (A - p.wt)

theorem Cleans.d (h : W.Cleans D p q) (hA : D.Valid (A + p.wt)) :
    (W.d p A).comap (W.im q (A + p.wt)) = W.im q A := by
  simpa using h hA

theorem Lex.into (h : W.Lex D) (dc : D.Closed) (hA : D.Valid A)
    (hp : D.Step p) (hq : D.Step q) (ha : p.Alt q) :
    IsPullback (W.into p (A - q.wt)) (W.into q (A - p.wt)) (W.into q A) (W.into p A) := by
  have pb := h (dc.back (dc.back hA hq) hp) hp hq ha
  rw [sub_add_cancel, sub_right_comm _ _ p.wt, sub_add_cancel] at pb
  unfold WallRep.into
  rwa [sub_right_comm]

theorem Lex.cleans (h : W.Lex D) (dc : D.Closed)
    (hp : D.Step p) (hq : D.Step q) (ha : p.Alt q) : W.Cleans D p q :=
  fun _ hA => (h.into dc hA hp hq ha).flip.comap_im

theorem Laws.mem_actInto_im (h : W.Laws D) (dc : D.Closed) (hA : D.Valid A)
    (hl : D.Steps l) (hc : l.Pairwise (W.Cleans D)) (x : C.El) :
    x ∈ (W.actInto l A).im ↔ x ∈ (W.X A).full ∧ ∀ p ∈ l, x ∈ W.im p A := by
  constructor
  · intro hx
    exact ⟨(h.typed.actInto dc hA hl).tgt ▸ im_le_full _ hx,
      fun _ hp => h.actInto_im_le dc hA hl hp hx⟩
  · induction l generalizing A x with
    | nil => simp
    | cons p l ih =>
      rintro ⟨_,hx⟩
      obtain ⟨hp,hl⟩ := steps_cons.mp hl
      obtain ⟨cp,hc⟩ := List.pairwise_cons.mp hc
      obtain ⟨y,hy,rfl⟩ := mem_im.mp (hx p List.mem_cons_self)
      rw [h.actInto_cons_into dc hA hp hl, im_comp]
      apply mem_map_of_mem
      apply ih (dc.back hA hp) hl hc
      refine ⟨(h.into dc hA hp).src ▸ hy, ?_⟩
      intro q hq
      rw [← cp q hq hA]
      exact mem_comap.mpr ⟨hy, hx q (List.mem_cons_of_mem _ hq)⟩

theorem Laws.le_actInto_im (h : W.Laws D) (dc : D.Closed) (hA : D.Valid A)
    (hl : D.Steps l) (hc : l.Pairwise (W.Cleans D)) (U : C.Cut) :
    U ≤ (W.actInto l A).im ↔ U ≤ (W.X A).full ∧ ∀ p ∈ l, U ≤ W.im p A :=
  ⟨fun g => ⟨fun x hx => ((h.mem_actInto_im dc hA hl hc x).mp (g hx)).1,
    fun _ hp => g.trans (h.actInto_im_le dc hA hl hp)⟩,
   fun ⟨g,k⟩ x hx => (h.mem_actInto_im dc hA hl hc x).mpr ⟨g hx, fun p hp => k p hp hx⟩⟩

theorem Laws.meet_zero (h : W.Laws D) (dc : D.Closed) (hA : D.Valid A)
    (hl : D.Steps l) (hc : l.Pairwise (W.Cleans D))
    (hz : (W.X (A - weight l)).full = ⊥)
    {U : C.Cut} (hu : U ≤ (W.X A).full) (hm : ∀ p ∈ l, U ≤ W.im p A) :
    U = ⊥ := by
  apply bot_unique
  refine ((h.le_actInto_im dc hA hl hc U).mpr ⟨hu, hm⟩).trans ?_
  rw [← map_full (h.typed.actInto dc hA hl).src, hz, map_bot]

theorem Lex.pairwise_cleans (h : W.Lex D) (dc : D.Closed) (hl : D.Steps l)
    (ha : l.Pairwise Wall.Alt) : l.Pairwise (W.Cleans D) :=
  ha.imp_of_mem fun hp hq => h.cleans dc (hl _ hp) (hl _ hq)

end WallRep
end OAI.NumberTheory.BSD.RADCOM
