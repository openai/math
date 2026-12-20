module
public import OAI.NumberTheory.HeckeWeil.EN.Single
public import OAI.NumberTheory.HeckeWeil.EN.Split
public import OAI.NumberTheory.HeckeWeil.EN.System
public import OAI.NumberTheory.HeckeWeil.Information.Law

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent

open AR Information Real

variable {A B C : Reg .single} {G : Geo .single} {α β : Type}

/-- Single-scale register from a finite nonempty type. -/
abbrev Reg.make (α : Type) [Nonempty α] [Finite α] : Reg .single :=
  @Reg.of α (anyGroup α) _

lemma _root_.OAI.NumberTheory.HeckeWeil.Information.Uniform.coords {f : A () → B ()} (hf : Uniform f) :
    ∃ C, ∃ g : Gate A (B ×ₑ C), ∀ a, (g () a).1 = f a :=
  ⟨Reg.make (Slack _ _), fun _ => hf.chart, fun _ => rfl⟩

/-- Tag a reading: anchor 1 in the read coordinate (totalized; needs Uniform). -/
def tag (G : Geo .single) (A : Reg .single) (f : A () → α) : G A :=
  letI : Nonempty (G A) := ⟨0⟩
  Classical.epsilon (fun x => ∀ {B C : Reg .single} (g : Gate A (B ×ₑ C)) (e : α ≃ B ()),
    (∀ a, (g () a).1 = e (f a)) → g.act x = anchor 1 ⊗ₑ 0)

variable {f : A () → α}

lemma act_tag_map (G : Geo .single) (g : Gate A (B ×ₑ C)) (e : α ≃ B ())
    (hg : ∀ a, (g () a).1 = e (f a)) :
    g.act (tag G A f) = anchor 1 ⊗ₑ 0 := by
  let : Nonempty (G A) := ⟨0⟩
  suffices ∃ x : G A, ∀ {B C : Reg .single} (g : Gate A (B ×ₑ C)) (e : α ≃ B ()),
      (∀ a, (g () a).1 = e (f a)) → g.act x = anchor 1 ⊗ₑ 0 from
    Classical.epsilon_spec this g e hg
  refine ⟨g.symm.act (anchor 1 ⊗ₑ 0), ?_⟩
  intro B' C' g' e' hg'
  let k : Gate B' B := fun _ => e'.symm.trans e
  apply (k.prod (.refl C')).act_injective
  rw [Gate.act_prod, Gate.act_anchor, Gate.act_refl,
    ← Gate.act_trans, ← Gate.act_trans]
  rw [← anchor_zero, ← anchor_zero]
  apply (lower_anchor zero_le_one).pad
  rintro ⟨⟩ a
  change e (e'.symm (g' () ((g ()).symm a)).1) = _
  rw [hg', Equiv.symm_apply_apply, ← hg, Equiv.apply_symm_apply]

lemma act_tag (G : Geo .single) {f : A () → B ()} (g : Gate A (B ×ₑ C))
    (hg : ∀ a, (g () a).1 = f a) :
    g.act (tag G A f) = anchor 1 ⊗ₑ 0 :=
  act_tag_map G g (Equiv.refl _) hg

/-- Output register of uniform reading. -/
abbrev regOf (hf : Uniform f) : Reg .single := @Reg.make α hf.nonempty hf.finite

lemma coords (hf : Uniform f) :
    ∃ C, ∃ g : Gate A (regOf hf ×ₑ C), ∀ a, (g () a).1 = f a :=
  hf.coords

section
variable (G)

lemma tag_map (hf : Uniform f) (e : α ≃ β) :
    tag G A (fun a => e (f a)) = tag G A f := by
  obtain ⟨_, g, hg⟩ := coords hf
  apply g.act_injective
  rw [act_tag G g hg, act_tag_map G g e.symm]
  simpa using hg

lemma tag_pull (hf : Uniform f) (k : Gate B A) :
    k.act (tag G B (fun a => f (k () a))) = tag G A f := by
  obtain ⟨_, g, hg⟩ := coords hf
  apply g.act_injective
  rw [act_tag G g hg, ← Gate.act_trans, act_tag]
  intro a; exact hg _

lemma tag_push (hf : Uniform f) (k : Gate A B) (y : B () → α)
    (hy : ∀ a, y (k () a) = f a) :
    k.act (tag G A f) = tag G B y := by
  have e : y = fun b => f (k.symm () b) := by ext; simp [← hy]
  rw [Gate.act_eq_iff, e, tag_pull G hf]

@[simp] lemma tag_full (A) : tag G A (fun a => a) = anchor 1 := by
  apply (Gate.runit A).symm.act_injective
  rw [act_tag, Gate.act_runit_symm]; intro; rfl

@[simp] lemma tag_fst (A B) : tag G (A ×ₑ B) (fun a => a.1) = anchor 1 ⊗ₑ 0 := by
  rw [← Gate.act_refl (tag ..), act_tag]; intro; rfl

@[simp] lemma tag_snd (A B) : tag G (A ×ₑ B) (fun a => a.2) = 0 ⊗ₑ anchor 1 := by
  apply (Gate.swap A B).act_injective
  rw [Gate.act_swap, act_tag]; intro; rfl

lemma tag_left (hf : Uniform f) (B) :
    tag G (A ×ₑ B) (fun a => f a.1) = tag G A f ⊗ₑ 0 := by
  obtain ⟨_, g, hg⟩ := coords hf
  apply ((g.prod (.refl B)).trans (.assoc _ _ _)).act_injective
  rw [act_tag, Gate.act_trans, Gate.act_prod, act_tag G g hg, Gate.act_assoc,
    Gate.act_refl, tensor_zero]
  intro; exact hg _

lemma tag_right (hf : Uniform f) (B) :
    tag G (B ×ₑ A) (fun a => f a.2) = 0 ⊗ₑ tag G A f := by
  rw [← Gate.act_swap, ← tag_left G hf]
  symm
  apply tag_push
  · exact hf.comp (uniform_fst _ _)
  · intro; rfl

lemma tag_prod (hf : Uniform f) {w : B () → β} (hw : Uniform w) :
    tag G (A ×ₑ B) (fun a => (f a.1, w a.2)) = tag G A f ⊗ₑ tag G B w := by
  obtain ⟨_, g, hg⟩ := coords hf
  obtain ⟨_, k, hk⟩ := coords hw
  apply ((g.prod k).trans (.inter _ _ _ _)).act_injective
  refine (act_tag G _ ?_).trans ?_
  · intro a; exact Prod.ext (hg _) (hk _)
  · rw [Gate.act_trans, Gate.act_prod, act_tag G g hg, act_tag G k hk, Gate.act_inter,
      tensor_anchor, tensor_zero]

lemma len_tag (hf : Uniform f) : len (tag G A f) = log (Nat.card α) := by
  obtain ⟨_, g, hg⟩ := coords hf
  rw [← g.len_act, act_tag G g hg, len_tensor, len_zero, add_zero, len_anchor, Geo.rate_eq,
    Reg.rate_single, mul_one]

lemma size_sq_tag (hf : Uniform f) : size (tag G A f) ^ 2 = log (Nat.card α) := by
  obtain ⟨_, g, hg⟩ := coords hf
  rw [← g.size_act, act_tag G g hg, size_sq_tensor, size_zero, size_sq_anchor, Geo.rate_eq,
    Reg.rate_single]
  change log (Nat.card α) * 1 ^ 2 + 0 ^ 2 = _; ring

lemma size_tag (hf : Uniform f) : size (tag G A f) = √(log (Nat.card α)) := by
  rw [← size_sq_tag G hf, sqrt_sq (size_nonneg _)]

lemma lower_tag (hf : Uniform f) : Lower (tag G A f) 0 := by
  obtain ⟨_, g, hg⟩ := coords hf
  rw [← g.symm_act_act (tag ..), act_tag G g hg, ← anchor_zero]
  exact ((lower_anchor zero_le_one).tensor (lower_anchor le_rfl)).act _

end

lemma Mor.tag_apply {G' : Geo .single} (m : Mor G G') (hf : Uniform f) :
    m.apply (tag G A f) = tag G' A f := by
  obtain ⟨_, g, hg⟩ := coords hf
  apply g.act_injective
  rw [← m.act, act_tag G g hg, act_tag G' g hg, m.tensor, m.anchor, m.zero]

lemma Sys.h_tag {ι : Type} {ν : ι → ℝ} (S : Sys .single ν) (hf : Uniform f) :
    S.h (tag S.G A f) = 0 := by
  obtain ⟨_, g, hg⟩ := coords hf
  rw [← S.h_act g, act_tag _ g hg, S.h_tensor, ← anchor_zero,
    (S.good _).anchor, (S.good _).anchor, add_zero]

variable (G) [Conical G]

lemma cadd_tag_pair {w : A () → β} (h : Uniform (fun a => (f a, w a))) :
    cadd (tag G A f) (tag G A w) = tag G A (fun a => (f a, w a)) := by
  have hf : Uniform f := (uniform_fst _ _).comp h
  have hw : Uniform w := (uniform_snd _ _).comp h
  obtain ⟨t, g, hg⟩ := Information.Uniform.coords (B := regOf hf ×ₑ regOf hw) h
  apply g.act_injective
  rw [g.act_cadd,
    tag_push G hf g (fun p => p.1.1) (fun a => congrArg Prod.fst (hg a)),
    tag_push G hw g (fun p => p.1.2) (fun a => congrArg Prod.snd (hg a)),
    act_tag G g hg,
    tag_left G (uniform_fst _ _), tag_left G (uniform_snd _ _),
    tag_fst, tag_snd, cadd_tensor, cadd_tensor, cadd_zero, zero_cadd, cadd_zero, tensor_anchor]

/-- Recover a tag from the displacement on an independent pad. -/
lemma tag_recover {f : A () → B ()} (hf : Uniform f) :
    cadd (0 ⊗ₑ anchor 1)
      ((Gate.shear (fun _ a => f a)).act (0 ⊗ₑ anchor 1)) =
    tag G A f ⊗ₑ anch G B 1 := by
  let e : (B () × B ()) ≃ (B () × B ()) :=
    { toFun p := (p.2, p.2 - p.1)
      invFun p := (p.1 - p.2, p.1)
      left_inv _ := by simp
      right_inv _ := by simp }
  have hp := hf.prod (uniform_id (B ()))
  rw [← tag_snd G A B, tag_push G (B := A ×ₑ B) (uniform_snd _ _) _ (fun p => p.2 - f p.1)]
  · rw [cadd_tag_pair]
    · exact (tag_map G hp e).trans ((tag_prod G hf (uniform_id _)).trans (by rw [tag_full]))
    · exact (uniform_equiv e).comp hp
  · intro a; simp

lemma dist_tag {f g : A () → B ()} (hf : Uniform f) (hg : Uniform g) :
    dist (tag G A f) (tag G A g) ≤
      disp (0 : G A) (fun _ a => f a - g a) (anch G B 1) := by
  rw [← dist_tensor_left (y := anch G B 1), ← tag_recover G hf, ← tag_recover G hg]
  apply (dist_cadd_le ..).trans
  rw [dist_self, zero_add, dist_comm, Gate.dist_act_eq, ← Gate.act_trans]
  unfold disp Gate.disp
  apply le_of_eq; congr 3
  apply Gate.ext
  rintro ⟨⟩ a
  simp [sub_eq_add_neg, add_assoc]

end OAI.NumberTheory.HeckeWeil.Ent
