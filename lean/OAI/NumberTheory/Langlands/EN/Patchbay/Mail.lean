module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Post
public import OAI.NumberTheory.Langlands.EN.Patchbay
import OAI.NumberTheory.Langlands.UltraBasic

/-!
# Post: limits of bounded-defect label operations

Approximate-letter precursor to path arrow evaluation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EN.Patchbay

open SetTheory.Langlands

open scoped Ac
open WeightMonodromy Filter ALab

variable {I : Type} {F : LabelFamily I} {s : ULScale I} (B : Patchbay F s)

/-- Mail-ready patchbay. For finite kit limits with rate scaling → ∞. -/
class Mail : Prop where
  all_map (i : I) (A D : Lab (F.K i)) (f : A → D) : A.IsMap D f
  small {A D : Lab F.kit} {f fs n} (hr : A.Reps D f fs)
      (hf : ∀ᶠ i in F.U.f, Few n (fs i)) : Small B.S.plan.N A D f

variable [B.Mail]

theorem exists_approx (R T : Replica F) (f : ∀ i, R.seq i → T.seq i) {n : ℕ}
    (hf : ∀ᶠ i in F.U.f, FewAdd n (f i)) :
    ∃ g : Approx B.S.plan.N R.obj T.obj, R.obj.lab.Reps T.obj.lab g f := by
  let g : R.obj → T.obj := R.obj.lab.rawUltra T.obj.lab f
  have hr := R.obj.lab.reps_rawUltra T.obj.lab f
  have hm : R.obj.lab.IsMap T.obj.lab g :=
    hr.isMap_iff.mpr (.of_forall fun i => Mail.all_map (B := B) i _ _ _)
  have hg (x) : g (R.cls x) = T.cls (fun i => f i (x i)) := hr x
  refine ⟨⟨g, hm, ?_⟩, hr⟩
  let ds : ∀ i, (R.seq i × R.seq i) → T.seq i :=
    fun i x => f i (x.1 + x.2) - f i x.1 - f i x.2
  refine Mail.small (B := B) (fs := ds) ?_ hf
  intro z
  let x : ∀ i, R.seq i := fun i => (z i).1
  let y : ∀ i, R.seq i := fun i => (z i).2
  change g (R.cls x + R.cls y) - g (R.cls x) - g (R.cls y) = T.cls _
  rw [← R.cls_add, hg, hg, hg, ← T.cls_sub, ← T.cls_sub]
  rfl

variable (M : I → Type) (X Y Z : B.C)

/-- Post type on cables. -/
abbrev Letters :=
  Post F.U M (fun i => X.rep.seq i) (fun i => Y.rep.seq i)

/-- Post of exact label maps. -/
def typed (f : ∀ i, M i → Hom (Y.rep.seq i) (X.rep.seq i)) : B.Letters M X Y :=
  Post.exact (fun i m => f i m) fun _ _ => map_add _

theorem exists_dial (p : ∀ i, M i) (f : B.Letters M X Y) :
    ∃ g : Approx B.S.plan.N Y.rep.obj X.rep.obj,
      Y.rep.obj.lab.Reps X.rep.obj.lab g (fun i => f i (p i)) := by
  obtain ⟨n,h⟩ := f.few
  exact B.exists_approx Y.rep X.rep _ (h.mono fun i hi => hi (p i))

variable (p : ∀ i, M i)

/-- Letter limit. -/
def dial (f : B.Letters M X Y) : Approx B.S.plan.N Y.rep.obj X.rep.obj :=
  (B.exists_dial M X Y p f).choose

theorem dial_reps (f) :
    Y.rep.obj.lab.Reps X.rep.obj.lab (B.dial M X Y p f) (fun i => f i (p i)) :=
  (B.exists_dial M X Y p f).choose_spec

theorem dial_cls (f) (x) :
    B.dial M X Y p f (Y.rep.cls x) = X.rep.cls (fun i => f i (p i) (x i)) :=
  B.dial_reps M X Y p f x

theorem dial_eq (f : B.Letters M X Y) (g : Approx B.S.plan.N Y.rep.obj X.rep.obj)
    (h : ∀ x, g (Y.rep.cls x) = X.rep.cls (fun i => f i (p i) (x i))) :
    B.dial M X Y p f = g := by
  ext y
  obtain ⟨x, rfl⟩ := Y.rep.surjective_cls y
  rw [dial_cls, h]

theorem dial_add (f g) :
    B.dial M X Y p (f + g) = B.dial M X Y p f + B.dial M X Y p g := by
  apply B.dial_eq
  intro x
  rw [Approx.add_apply, dial_cls, dial_cls, ← X.rep.cls_add]
  rfl

theorem dial_one : B.dial M X X p 1 = .id _ _ :=
  B.dial_eq M X X p 1 _ fun _ => rfl

theorem dial_mul (f : B.Letters M Y Z) (g : B.Letters M X Y) :
    B.dial M X Z p (f.mul g) = (B.dial M X Y p g).comp (B.dial M Y Z p f) := by
  apply B.dial_eq
  intro x
  rw [Approx.comp_apply, dial_cls, dial_cls]
  rfl

theorem dial_small {f : B.Letters M X Y} (hf : f.Small) :
    Small B.S.plan.N Y.rep.obj.lab X.rep.obj.lab (B.dial M X Y p f) := by
  obtain ⟨n,h⟩ := hf
  exact Mail.small (B.dial_reps M X Y p f) (h.mono fun i hi => hi (p i))

theorem dial_typed (f) :
    B.dial M X Y p (B.typed M X Y f) =
      .exact _ (Y.rep.limitHom X.rep (fun i => f i (p i))) := by
  apply B.dial_eq
  intro x
  exact Y.rep.limitHom_cls X.rep _ x

theorem dial_static {f : B.Letters M X Y} (hf : f.Static) (q : ∀ i, M i) :
    B.dial M X Y p f = B.dial M X Y q f := by
  apply B.dial_eq
  intro x
  rw [dial_cls]
  exact congrArg _ (funext fun i => hf ..)

theorem dial_pre (N : I → Type) (f : B.Letters N X Y) (g : ∀ i, M i → N i) :
    B.dial M X Y p (Post.pre g f) = B.dial N X Y (fun i => g i (p i)) f := by
  apply B.dial_eq
  intro x
  rw [dial_cls]
  rfl

end OAI.NumberTheory.Langlands.EN.Patchbay
