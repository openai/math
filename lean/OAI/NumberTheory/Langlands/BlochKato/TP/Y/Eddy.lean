module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Ferry

/-!
# Splicing passive caps

Eddy constraint incorporates all excess into two parameters:
a·frequency+r. Pays for both fee and score deficit. Target a=1,
may start with much better a but worse r. Two different caps
furnish a new one by compromising between high-frequency good
behaviour and an improvement at low frequencies. The high part
is inevitably perturbed: a decay in the rate absorbs this.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Cap Shape Projector ED

variable {R U : Type} [CommRing R] [AddCommGroup U] [Lattice U] [Module ℝ U]
variable {B : Budget R U}

/-- Variable-rate pipe for the splicing argument. -/
def eddy (X : Shape B ℝ) (d f : U) (a r : ℝ) : AddSubgroup B.Trunc :=
  (X.strip .unit (d+a • f) (r • f) (2-a) (-r)).comap B.truncVal

theorem eddy_one (X : Shape B ℝ) (d f : U) (r : ℝ) :
    eddy X d f 1 r = pipe X (d+f) (r • f) r := by
  rw [eddy,one_smul,show (2:ℝ)-1 = 1 by norm_num]; rfl

/-- Test a group condition through a given rim. -/
def thru (c : Rim) (G : AddSubgroup B.Trunc) :=
  G.comap (B.clock.cut c.r)

namespace Eddy

variable [IsOrderedAddMonoid U] [PosSMulMono ℝ U]
  {X : Shape B ℝ} (h : X.Regular) {d f : U} {a b r s : ℝ}
  {x y : B.Trunc}

include h

theorem mul (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hx : x ∈ eddy X d f a r) (hy : y ∈ eddy X d f a s) :
    x*y ∈ eddy X d f a (r+s) := by
  have p := h.slice_mem_family .unit (h.mul_mem_strip (.inr (neg_nonpos.mpr hr))
    (.inr (neg_nonpos.mpr hs)) hx hy)
  rw [B.slice_unit, ← neg_add, ← add_smul] at p
  exact p

variable (hf : 0 ≤ f)
include hf

theorem mono (ab : a ≤ b) (rs : r ≤ s) :
    eddy X d f a r ≤ eddy X d f b s := fun _ hx =>
  h.family_mono le_rfl (fun _ hv => add_le_add
      (smul_le_smul_of_nonneg_left (add_le_add le_rfl (smul_le_smul_of_nonneg_right ab hf)) hv.1)
      (smul_le_smul_of_nonneg_right rs hf))
    (fun _ hv => add_le_add (smul_le_smul_of_nonneg_left (sub_le_sub_left ab _) hv.1)
      (neg_le_neg rs)) hx

theorem one (d a) (hr : 0 ≤ r) :
    1 ∈ eddy X d f a r := by
  apply mono h hf le_rfl hr
  exact h.below_mem_family (fun _ => B.static_one.below)
    (by simpa using B.one_mem) (by simp) _ _

theorem lift (c : Rim) (ab : a ≤ b) (le : s ≤ r + c.r*(b-a))
    (low : x ∈ thru c (eddy X d f a r)) (allfreq : x ∈ eddy X d f a s) :
    x ∈ eddy X d f b r := by
  rw [← sub_add_cancel x (B.clock.cut c.r x)]
  refine add_mem ?_ (mono h hf ab le_rfl low)
  change x.val - B.cut c.r x.val ∈ X.strip _ _ _ _ _
  rw [← c.high]
  have tax {u} (hu : u ∈ c.band.range) : u*a+s ≤ u*b+r := by
    linarith [mul_le_mul_of_nonneg_right (show c.r ≤ u from hu.1) (sub_nonneg.mpr ab)]
  refine h.family_mono c.sub ?_ ?_ (h.slice_mem_family _ allfreq)
  · intro u hu
    simp only [smul_add, smul_smul, add_assoc, ← add_smul]
    exact add_le_add le_rfl (smul_le_smul_of_nonneg_right (tax hu) hf)
  · intro u hu
    simp only [smul_eq_mul]
    linarith [tax hu]

variable [Algebra K0 R] [Quartic] [Package] {A : Line B.Trunc}

/-- Splice better low solution onto global one. -/
theorem splice (c : Rim) (ab : a ≤ b) (rs : r ≤ s) (hs : 0 ≤ s)
    (tax : s+s+s ≤ r + c.r*(b-a))
    (high : Under (eddy X d f a s) A)
    (low : Under (thru c (eddy X d f a r)) A) :
    Under (eddy X d f b r) A := by

  obtain ⟨p,cp,hp⟩ := low
  obtain ⟨q,cq,hq⟩ := high
  let k := B.clock.matrix.cut c.r (p-q)
  let z := q + adjust q k
  have hk : In (eddy X d f a s) k := by
    dsimp only [k]
    rw [map_sub]
    exact fun i j => sub_mem (mono h hf le_rfl rs (hp i j)) (h.cut_mem_family _ (hq i j))

  have rough : In (eddy X d f a (s+s+s)) z :=
    In.add (hq.mono (mono h hf le_rfl (by linarith)))
      ((hq.mul hk (fun _ _ => mul h hs hs)).mul
        ((In.one (one h hf d a hs)).sub hq) (fun _ _ => mul h (add_nonneg hs hs) hs))
  have eq : B.clock.matrix.cut c.r z = B.clock.matrix.cut c.r p := by
    rw [eq_comm, ← sub_eq_zero, ← map_sub]
    exact B.clock.matrix.rewind c.pos (cp.same cq)
  refine ⟨z,cq.add_adjust _,fun i j => lift h hf c ab tax ?_ (rough i j)⟩
  change (B.clock.matrix.cut c.r z) i j ∈ eddy X d f a r
  rw [eq]
  exact hp i j

end Eddy

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
