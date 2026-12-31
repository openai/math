module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spectrum.Clock
public import OAI.NumberTheory.Langlands.BlochKato.TP.Adjust
public import OAI.NumberTheory.Langlands.BlochKato.TP.Cap.Cost
public import OAI.NumberTheory.Langlands.BlochKato.TP.Trunc
public import OAI.NumberTheory.Langlands.BlochKato.TP.RayOps
public import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.Profiles

/-!
# Through-one strips and projector costs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Cap Shape Projector ED

variable {R U : Type} [CommRing R] [AddCommGroup U] [Lattice U] [Module ℝ U]
variable {B : Budget R U}

/-- Conduit: base slope, added fee, score loss. -/
def pipe (X : Shape B ℝ) (d f : U) (r : ℝ) : AddSubgroup B.Trunc :=
  (X.strip .unit d f 1 (-r)).comap B.truncVal

variable {X : Shape B ℝ} {d e f g : U} {r s : ℝ} {x y : B.Trunc}

theorem pipe_base (X : Shape B ℝ) (d) :
    pipe X d 0 0 = (X.cone .unit d 1).comap B.truncVal := by
  simp only [pipe, neg_zero, strip_zero]

variable [IsOrderedAddMonoid U] [PosSMulMono ℝ U]

theorem pipe_mono (h : X.Regular) (hd : d ≤ e) (hf : f ≤ g) (hr : r ≤ s) :
    pipe X d f r ≤ pipe X e g s :=
  fun _ hx => h.family_mono le_rfl
    (fun _ hv => add_le_add (smul_le_smul_of_nonneg_left hd hv.1) hf)
    (fun _ _ => by gcongr) hx

theorem pipe_mul (h : X.Regular) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hx : x ∈ pipe X d f r) (hy : y ∈ pipe X d g s) :
    x*y ∈ pipe X d (f+g) (r+s) := by
  have p := h.mul_mem_strip (.inr (neg_nonpos.mpr hr)) (.inr (neg_nonpos.mpr hs)) hx hy

  have q := h.slice_mem_family .unit p
  rw [B.slice_unit, ← neg_add] at q
  exact q

theorem pipe_ribbon (h : X.Regular) (hx : x ∈ pipe X d f r) :
    x.val ∈ B.ribbon .unit d f :=
  h.family_le _ _ _ hx

theorem pipe_scalar [Algebra K0 R] [B.Scalar] (h : X.Regular) (d) (z : K0) :
    algebraMap K0 B.Trunc z ∈ pipe X d 0 0 := by
  change (algebraMap K0 B.Trunc z).val ∈ X.strip _ _ _ _ _
  rw [B.val_scalar]
  exact h.below_mem_family (fun _ => (B.scalar_static z).below)
    (by simpa using B.scalar_mem z) (by simp) _ _

theorem pipe_cost [Algebra K0 R] [B.Scalar] (h : X.Regular) (d)
    (hf : 0 ≤ f) (hr : 0 ≤ r) :
    Cost (fun t => pipe X d (t • f) (t*r)) where
  scalar z := by rw [zero_smul, zero_mul]; exact pipe_scalar h d z
  mono _ le := pipe_mono h le_rfl (smul_le_smul_of_nonneg_right le hf)
    (mul_le_mul_of_nonneg_right le hr)
  mul ha hb _ _ hx hy := by
    rw [add_smul, add_mul]
    exact pipe_mul h (mul_nonneg ha hr) (mul_nonneg hb hr) hx hy

theorem pipe_one (h : X.Regular) (d) (hf : 0 ≤ f) (hr : 0 ≤ r) :
    1 ∈ pipe X d f r := by
  apply pipe_mono h le_rfl hf hr
  exact h.below_mem_family (fun _ => B.static_one.below)
    (by simpa using B.one_mem) (by simp) _ _

theorem pipe_trivial (h : X.Regular) (hr : 1 ≤ r) (hx : x.val ∈ B.ribbon .unit d f) :
    x ∈ pipe X d f r := by
  change x.val ∈ X.strip _ _ _ _ _
  unfold strip
  rw [h.family_nonpos]
  · exact hx
  · intro v hv
    simpa using hv.2.trans hr

theorem pipe_low (h : X.Regular) (hr : 0 < r) (hr' : r ≤ 1)
    (hx : x.val ∈ B.ribbon .unit d f) :
    B.clock.cut r x ∈ pipe X d f r := by
  let I := Band.upto r hr
  change B.cut r x.val ∈ X.strip _ _ _ _ _
  apply h.family_mono (show I ≤ .unit from ⟨le_rfl,hr'⟩) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  rw [h.family_nonpos, ← B.slice_upto r hr]
  · exact B.layer.slice_mem_family _ hx
  · intro v hv
    simpa using (show v ≤ r from hv.2)

variable {p k : Mat B.Trunc}

theorem pipe_adjust (h : X.Regular)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hp : In (pipe X d f r) p) (hk : In (pipe X d g s) k) :
    In (pipe X d (f + g + f) (r+s+r)) (p + adjust p k) := by
  apply In.add (hp.mono (pipe_mono h le_rfl
    ((le_add_of_nonneg_right hg).trans (le_add_of_nonneg_right hf)) (by linarith)))
  exact (hp.mul hk (fun _ _ => pipe_mul h hr hs)).mul
    ((In.one (pipe_one h d hf hr)).sub hp) (fun _ _ => pipe_mul h (add_nonneg hr hs) hr)

variable [Algebra K0 R] [Quartic] [Package] {a : Line B.Trunc}

theorem pipe_sync (h : X.Regular) (hr : 0 < r) (hr' : r ≤ 1) (hf : 0 ≤ f)
    (cap : Caps p a) (hp : In ((B.ribbon .unit d f).comap B.truncVal) p)
    (pass : Under (pipe X d f 0) a) :
    ∃ q, Caps q a ∧ B.clock.matrix.cut r (p - q) = 0 ∧ In (pipe X d (f+f+f) r) q := by
  obtain ⟨q,c,hq⟩ := pass
  refine ⟨_, c.add_adjust _, B.clock.matrix.rewind hr (cap.same c), ?_⟩
  simpa only [zero_add,add_zero] using
    (pipe_adjust h hf hf le_rfl hr.le hq
      (k := B.clock.matrix.cut r (p - q)) (fun i j =>
        pipe_low h hr hr' (sub_mem (hp i j) (pipe_ribbon h (hq i j)))))

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
