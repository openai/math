module
public import OAI.Geometry.PlaneColoring.Pipes.Basic

/-! Equivariance for pipe tuples -/

@[expose] public section

noncomputable section

namespace OAI.Geometry.PlaneColoring.Pipes

namespace Frame

@[simp] lemma sgn_inv {α} [Neg α] (f : Frame) (a : α) : sgn f⁻¹ a = sgn f a := rfl
@[simp] lemma side_inv (f : Frame) (b : Bool) : side f⁻¹ b = side f b := rfl

@[simp] lemma sgn_sgn {α} [InvolutiveNeg α] (f : Frame) (a : α) :
    f.sgn (f.sgn a) = a := by cases h : f.rev <;> simp [sgn,h]

@[simp] lemma side_side (f : Frame) (b : Bool) : f.side (f.side b) = b := by simp [side]

@[simp] lemma sgn_zero {α} [NegZeroClass α] (f : Frame) : f.sgn (0 : α) = 0 := by simp [sgn]

lemma sgn_neg {α} [InvolutiveNeg α] (f : Frame) (a : α) : f.sgn (-a) = -(f.sgn a) := by
  cases h : f.rev <;> simp [sgn,h]

lemma sgn_add {α} [AddCommGroup α] (f : Frame) (a b : α) :
    f.sgn (a+b) = f.sgn a + f.sgn b := by
  cases h : f.rev <;> simp [sgn,h,add_comm]

lemma sgn_coe (f : Frame) (a : ℝ) : f.sgn (a:Ang) = ↑(f.sgn a : ℝ) := by
  cases h : f.rev <;> simp [sgn,h]

@[simp] lemma sgn_three (f : Frame) : f.sgn (3:Ang) = 3 := by
  have h : (3:Ang) + 3 = 0 := by simpa using add_three_add_three 0
  cases e : f.rev <;> simp [sgn,e,neg_eq_of_add_eq_zero_left h]

@[simp] lemma pal_inv_pal (f : Frame) (p : Palette) : (f⁻¹).pal (f.pal p) = p := by
  simp [← pal_mul]

@[simp] lemma pal_pal_inv (f : Frame) (p : Palette) : f.pal ((f⁻¹).pal p) = p := by
  simp [← pal_mul]

@[simp] lemma pal_inj (f : Frame) {p q : Palette} : f.pal p = f.pal q ↔ p = q :=
  ⟨fun h => by simpa using congrArg (f⁻¹).pal h, congrArg _⟩

@[simp] lemma perm_mem_pal (f : Frame) (c : Color) (p : Palette) :
    f.perm c ∈ f.pal p ↔ c ∈ p := by
  simp [pal]

lemma mem_pal (f : Frame) (c : Color) (p : Palette) :
    c ∈ f.pal p ↔ f.perm.symm c ∈ p := by
  simpa using f.perm_mem_pal (f.perm.symm c) p

@[simp] lemma pal_card (f : Frame) (p : Palette) : (f.pal p).card = p.card :=
  Finset.card_image_of_injective _ f.perm.injective

@[simp] lemma pal_empty (f : Frame) : f.pal ∅ = ∅ := by simp [pal]

lemma pal_singleton (f : Frame) (c : Color) : f.pal {c} = {f.perm c} := by simp [pal]
lemma pal_insert (f : Frame) (c : Color) (p : Palette) :
    f.pal (insert c p) = insert (f.perm c) (f.pal p) := by simp [pal]
lemma pal_union (f : Frame) (p q : Palette) :
    f.pal (p ∪ q) = f.pal p ∪ f.pal q := by ext; simp [mem_pal]
lemma pal_inter (f : Frame) (p q : Palette) :
    f.pal (p ∩ q) = f.pal p ∩ f.pal q := by ext; simp [mem_pal]

end Frame

@[simp] lemma Sig.turn_one (s : Sig) : s.turn 1 = s := by simp [Sig.turn]; rfl
lemma Sig.turn_mul (f g : Frame) (s : Sig) : s.turn (f*g) = (s.turn g).turn f := by
  cases hf : f.rev <;> cases hg : g.rev <;>
    simp [Sig.turn, hf, hg, Frame.pal_mul]; all_goals rfl

@[simp] lemma Half.turn_one (h : Half) : h.turn 1 = h := by simp [Half.turn]
lemma Half.turn_mul (f g : Frame) (h : Half) : h.turn (f*g) = (h.turn g).turn f := by
  cases hf : f.rev <;> cases hg : g.rev <;>
    simp [Half.turn, Sig.turn_mul, Frame.side, hf, hg, Frame.pal_mul]

@[simp] lemma Pipe.turn_one (p : Pipe) : p.turn 1 = p := by
  rcases p with ⟨_,_,_ | _⟩ <;> simp [Pipe.turn]
lemma Pipe.turn_mul (f g : Frame) (p : Pipe) : p.turn (f*g) = (p.turn g).turn f := by
  rcases p with ⟨_,_,_ | _⟩ <;> simp [Pipe.turn, Half.turn_mul, Frame.pal_mul]

@[simp] lemma Sig.turn_inv_turn (f : Frame) (p : Sig) : (p.turn f).turn f⁻¹ = p := by
  simp [← Sig.turn_mul]
@[simp] lemma Sig.turn_turn_inv (f : Frame) (p : Sig) : (p.turn f⁻¹).turn f = p := by
  simp [← Sig.turn_mul]
@[simp] lemma Sig.turn_inj (f : Frame) {p q : Sig} : p.turn f = q.turn f ↔ p = q :=
  ⟨fun h => by simpa using congrArg (Sig.turn f⁻¹) h, congrArg _⟩

@[simp] lemma Half.turn_inv_turn (f : Frame) (p : Half) : (p.turn f).turn f⁻¹ = p := by
  simp [← Half.turn_mul]
@[simp] lemma Half.turn_turn_inv (f : Frame) (p : Half) : (p.turn f⁻¹).turn f = p := by
  simp [← Half.turn_mul]
@[simp] lemma Half.turn_inj (f : Frame) {p q : Half} : p.turn f = q.turn f ↔ p = q :=
  ⟨fun h => by simpa using congrArg (Half.turn f⁻¹) h, congrArg _⟩

@[simp] lemma Pipe.turn_inv_turn (f : Frame) (p : Pipe) : (p.turn f).turn f⁻¹ = p := by
  simp [← Pipe.turn_mul]
@[simp] lemma Pipe.turn_turn_inv (f : Frame) (p : Pipe) : (p.turn f⁻¹).turn f = p := by
  simp [← Pipe.turn_mul]
@[simp] lemma Pipe.turn_inj (f : Frame) {p q : Pipe} : p.turn f = q.turn f ↔ p = q :=
  ⟨fun h => by simpa using congrArg (Pipe.turn f⁻¹) h, congrArg _⟩

@[simp] lemma Pipe.turn_on (f : Frame) (p : Pipe) : (p.turn f).On ↔ p.On := by
  simp [Pipe.turn, Pipe.On]

lemma Pipe.turn_spin (f : Frame) (p : Pipe) :
    p.spin.turn f = (p.turn f).spin := by
  rcases p with ⟨_,_,_ | _⟩ <;> rfl

end OAI.Geometry.PlaneColoring.Pipes
