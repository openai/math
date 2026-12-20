module
public import OAI.NumberTheory.HeckeWeil.EN.EmLaws

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent.ENProof

open Filter AR

variable {s : Scale} {G : Geo s} {A B C D : Reg s}

variable [EmAPI] [ProjLaw G]

lemma box_anchor (a : ℝ) :
    (anchor a : Em G A) ⊞ₑ (anchor a : Em G B) = anchor a :=
  Em.ext (by simp [val_box])

lemma split_len (x : Em G (A ×ₑ B)) : len x.port + len x.ker = len x := by
  rw [← Em.len_val, ← Em.len_val x.ker, val_port, val_ker, grade_len, Em.len_val]

lemma split_eq_of {x y : Em G (A ×ₑ B)} (h : x ≤ y)
    (hp : y.port ≤ x.port) (hk : y.ker ≤ x.ker) : x = y :=
  eq_of_len h (by rw [← split_len, ← split_len x]; exact add_le_add (len_mono hp) (len_mono hk))

section
variable {x : Em G (A ×ₑ B)} {α β : Em G A} {a b : Em G B}
variable (hl : α ⊞ₑ a ≤ x) (hu : x ≤ β ⊞ₑ b)

include hl in
lemma lower_pad : x.port ⊞ₑ a ≤ x := by
  rw [box_le] at hl ⊢
  exact ⟨port_emit x, hl.2⟩

include hu in
lemma upper_pad : x ≤ β ⊞ₑ x.ker := by
  rw [le_box] at hu ⊢
  exact ⟨hu.1, ker_emit x⟩

include hl hu

lemma tag_inf' : x ⊓ (β ⊞ₑ a) = x.port ⊞ₑ a := by
  symm
  have hp : x.port ≤ β := by simpa [port_box] using port_mono hu
  apply split_eq_of
  · exact le_inf (lower_pad hl) ((box_le_box ..).mpr ⟨hp, le_rfl⟩)
  · rw [port_box]
    exact port_mono inf_le_left
  · exact (ker_mono inf_le_right).trans (by rw [ker_box, ker_box])

lemma tag_sup' : x ⊔ (β ⊞ₑ a) = β ⊞ₑ x.ker := by
  have hk : a ≤ x.ker := by simpa [ker_box] using ker_mono hl
  apply split_eq_of
  · exact sup_le (upper_pad hu) ((box_le_box ..).mpr ⟨le_rfl, hk⟩)
  · exact le_trans (by rw [port_box, port_box]) (port_mono le_sup_right)
  · rw [ker_box]
    exact ker_mono le_sup_left

lemma tag_dist :
    dist x (β ⊞ₑ x.ker) = dist x.port β := by
  rw [← tag_sup' hl hu, ← dist_inf_eq_sup', tag_inf' hl hu,
    ← Em.dist_val, val_box, val_box, dist_tensor_left, Em.dist_val]

end

section
variable {a b t : ℝ} {x : Em G (A ×ₑ B)}

lemma tag_inf (_ : a ≤ b) (hx : InCap a b x) :
    x ⊓ (anchor b ⊞ₑ anchor a) = x.port ⊞ₑ anchor a :=
  tag_inf' ((box_anchor _).le.trans hx.1) (hx.2.trans (box_anchor _).ge)

lemma tag_sup (_ : a ≤ b) (hx : InCap a b x) :
    x ⊔ (anchor b ⊞ₑ anchor a) = anchor b ⊞ₑ x.ker :=
  tag_sup' ((box_anchor _).le.trans hx.1) (hx.2.trans (box_anchor _).ge)

/-- Heated state is exactly split into the grades (with port grade shifted)
once heat time is at least cap width. Indeed `tag_dist` gives the distance
between the starting and proposed points. Then in heat inequality comparing
actual to proposed output, RHS is zero. -/
lemma heat_split (hx : InCap a b x) (ht : 0 ≤ t) (hw : b - a ≤ t) :
    heat x.val t = shift x.port.val t ⊗ₑ x.ker.val := by
  have hl := (box_anchor _).le.trans hx.1
  have hu := hx.2.trans (box_anchor _).ge
  have ht' : anchor b ≤ shift x.port t := by
    have g := shift_mono t (port_mono hl)
    simp only [port_box, shift_anchor] at g
    exact (anchor_mono (by linarith)).trans g
  have e := tag_dist hl (hu.trans ((box_le_box ..).mpr ⟨ht', le_rfl⟩))
  rw [← Em.dist_val, val_box, Em.val_shift] at e
  have h := heat_inequality x.val (shift x.port.val t ⊗ₑ x.ker.val) ht
  rw [e, dist_sq_shift_right, dist_self, entropy_tensor, len_shift, grade_entropy,
    ← val_port, Em.rate_eq, G.rate_eq] at h
  apply dist_eq_zero.mp
  nlinarith

end

@[elab_as_elim] lemma bounded_induction {P : Em G A → Prop} (x : Em G A)
    (bounded : ∀ y, Capped y → P y) (closed : IsClosed {y | P y}) : P x :=
  closure_minimal (fun y => bounded y) closed (bt_tight x)

/-- Grouping with emitter: for capped emitter, heated projection is as expected
for large time by `heat_split` and spectator law. Then continuity. -/
lemma grade_inter_em (x : G (A ×ₑ B)) (y : Em G (C ×ₑ D)) :
    grade ((Gate.inter _ _ _ _).act (x ⊗ₑ y.val)) =
      ((grade x).1 ⊗ₑ (grade y.val).1, (grade x).2 ⊗ₑ (grade y.val).2) := by
  have hc : Continuous (Em.val : Em G (C ×ₑ D) → _) := Em.isometry_val.continuous
  induction y using bounded_induction with
  | bounded y hy =>
    obtain ⟨a, b, l, u⟩ := hy
    refine grade_inter_of _ _ ?_
    filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop (b - a)] with t ht hw
    rw [heat_split ⟨l, u⟩ ht hw]
    exact interSplit_right ..
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)

end OAI.NumberTheory.HeckeWeil.Ent.ENProof
