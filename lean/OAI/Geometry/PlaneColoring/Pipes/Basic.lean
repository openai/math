module

public import OAI.Geometry.PlaneColoring.PolarInnerProduct
public import OAI.Geometry.PlaneColoring.Cover.Crown

/-!
# Semantic data for Pipes

We represent the finite pipe data by tuples. Angles are measured in sixths of a turn
in the usual orientation of ℂ. A change of frame acts on the reading of the data,
leaving the cover and the score fixed.
-/

@[expose] public section

noncomputable section

open Filter _root_.Topology

namespace OAI.Geometry.PlaneColoring.Pipes

abbrev Ang := AddCircle (6 : ℝ)
abbrev Phase := AddCircle (1 : ℝ)
abbrev Gap := ZMod 12

-- For the numerals denoting multiples of 60 degrees.
scoped instance : AddCommGroupWithOne Ang where
  one := ↑(1:ℝ)
  natCast n := ↑(n:ℝ)
  intCast z := ↑(z:ℝ)
  natCast_zero := by change (↑((0:ℕ):ℝ) : Ang) = _; simp
  natCast_succ n := by
    change (↑((n.succ:ℕ):ℝ) : Ang) = ↑(n:ℝ) + ↑(1:ℝ)
    simp
  intCast_ofNat n := by
    change (↑(((n:ℕ):ℤ):ℝ) : Ang) = ↑(n:ℝ)
    simp
  intCast_negSucc n := by
    change (↑((Int.negSucc n):ℝ) : Ang) = -(↑((n+1:ℕ):ℝ))
    simp

lemma coe_one : (↑(1:ℝ) : Ang) = 1 := rfl
lemma coe_natCast (n : ℕ) : (↑(n:ℝ) : Ang) = n := rfl
lemma coe_intCast (z : ℤ) : (↑(z:ℝ) : Ang) = z := rfl

lemma six_eq_zero : (6:Ang) = 0 := AddCircle.coe_period (6:ℝ)

lemma add_three_add_three (a : Ang) : a + 3 + 3 = a := by
  rw [add_assoc, show (3:Ang)+3 = 6 from by norm_num, six_eq_zero, add_zero]

def dir (a : Ang) : ℂ := ray_periodic.lift a

@[simp] lemma dir_coe (t : ℝ) : dir (t : Ang) = ray t := rfl

@[simp] lemma norm_dir (a : Ang) : ‖dir a‖ = 1 := by
  induction a using QuotientAddGroup.induction_on; simp

@[simp] lemma dir_add_three (a : Ang) : dir (a + 3) = -dir a := by
  induction a using QuotientAddGroup.induction_on with | _ t =>
    change dir ((t:Ang)+↑(3:ℝ)) = _
    rw [← AddCircle.coe_add]
    exact ray_add_three _

lemma dir_injective : Function.Injective dir := by
  intro a b
  induction a using QuotientAddGroup.induction_on
  induction b using QuotientAddGroup.induction_on
  exact ray_eq_ray_iff_coe.mp

/-- Coordinate change from the old reading to the new one. -/
@[ext] structure Frame where
  perm : Equiv.Perm Color
  rev : Bool

namespace Frame
instance : One Frame := ⟨⟨1, false⟩⟩
instance : Mul Frame := ⟨fun f g => ⟨f.perm * g.perm, f.rev ^^ g.rev⟩⟩
instance : Inv Frame := ⟨fun f => ⟨f.perm⁻¹, f.rev⟩⟩

@[simp] lemma perm_one : (1 : Frame).perm = 1 := rfl
@[simp] lemma rev_one : (1 : Frame).rev = false := rfl
@[simp] lemma perm_mul (f g : Frame) : (f*g).perm = f.perm * g.perm := rfl

@[simp] lemma rev_mul (f g : Frame) : (f*g).rev = (f.rev ^^ g.rev) := rfl
@[simp] lemma perm_inv (f : Frame) : (f⁻¹).perm = f.perm⁻¹ := rfl
@[simp] lemma rev_inv (f : Frame) : (f⁻¹).rev = f.rev := rfl

instance : Group Frame where
  mul_assoc _ _ _ := by apply Frame.ext <;> simp [mul_assoc]
  one_mul _ := by apply Frame.ext <;> simp
  mul_one _ := by apply Frame.ext <;> simp
  inv_mul_cancel _ := by apply Frame.ext <;> simp

def pal (f : Frame) (p : Palette) : Palette := p.image f.perm
/-- Action on angles and gaps (and real lifts). -/
def sgn {α} [Neg α] (f : Frame) (a : α) : α := if f.rev then -a else a
def side (f : Frame) (b : Bool) : Bool := b ^^ f.rev

@[simp] lemma pal_one (p : Palette) : pal 1 p = p := by simp [pal]
lemma pal_mul (f g : Frame) (p : Palette) : pal (f*g) p = pal f (pal g p) := by
  simp [pal, Finset.image_image, Function.comp_def]

@[simp] lemma sgn_one {α} [Neg α] (a : α) : sgn 1 a = a := rfl
lemma sgn_mul {α} [InvolutiveNeg α] (f g : Frame) (a : α) :
    sgn (f*g) a = sgn f (sgn g a) := by
  cases hf : f.rev <;> cases hg : g.rev <;> simp [sgn, hf, hg]

@[simp] lemma side_one (b : Bool) : side 1 b = b := by simp [side]

lemma side_mul (f g : Frame) (b : Bool) : side (f*g) b = side f (side g b) := by
  cases hf : f.rev <;> cases hg : g.rev <;> simp [side, hf, hg]

end Frame

/-- Left/right samples (false = left, true = right). -/
structure Sample (H : Cover) where
  letter : ℂ → Ang → Bool → Palette
  sync (a : ℝ) (b : Bool) (s : Finset (ℂ × ℤ)) :
    ∃ᶠ e in 𝓝[>] (0:ℝ), ∀ x k, (x,k) ∈ s →
      H.Reading x (a+k+(if b then e else -e)) (letter x ((a:Ang)+k) b)
  interp (s : Finset ℂ) {a b : ℝ} (h : a < b) :
    Relation.TransGen (fun t u : ℝ =>
      t < u ∧ ∀ x ∈ s, ∀ k : ℤ,
        letter x ((t:Ang)+k) true = letter x ((u:Ang)+k) false) a b

/-- Sector choices and a Sample locked together once for all. -/
structure Score (H : Cover) extends Sample H where
  sectors : ∀ x, H.Crown x → H.Sectors x

/-- Signature. Next relation at a Crown; empty otherwise.
At type S additionally marks the blocker (empty otherwise). -/
@[ext] structure Sig where
  pal : Palette
  next : Color → Color → Prop
  mark : Palette

@[ext] structure Half where
  sig : Sig
  letter : Bool → Palette
  recv : Palette → Prop
  hot : Bool → Prop

@[ext] structure Pipe where
  here : Half
  near : Palette
  there : Option Half

def Pipe.On (p : Pipe) : Prop := p.there ≠ none

/-- Swap ends; useful for active pipes. -/
def Pipe.spin (p : Pipe) : Pipe :=
  match p.there with
  | none => p
  | some h => ⟨h, p.near, some p.here⟩

def Sig.turn (f : Frame) (s : Sig) : Sig where
  pal := f.pal s.pal
  next a b :=
    if f.rev then s.next (f.perm.symm b) (f.perm.symm a)
    else s.next (f.perm.symm a) (f.perm.symm b)
  mark := f.pal s.mark

def Half.turn (f : Frame) (h : Half) : Half where
  sig := h.sig.turn f
  letter b := f.pal (h.letter (f.side b))
  recv p := h.recv ((f⁻¹).pal p)
  hot b := h.hot (f.side b)

def Pipe.turn (f : Frame) (p : Pipe) : Pipe where
  here := p.here.turn f
  near := f.pal p.near
  there := p.there.map (Half.turn f)

end OAI.Geometry.PlaneColoring.Pipes
