module

public import OAI.NumberTheory.BSD.C05.Grid.Rep.Sub
public import OAI.NumberTheory.BSD.C05.Var.Action
public import OAI.NumberTheory.BSD.C05.Var.Border.Cell
public import OAI.NumberTheory.BSD.C05.Var.Profile
public import OAI.NumberTheory.BSD.Cat.Mat.KLin
import OAI.NumberTheory.BSD.C04.Herm.Block
import OAI.NumberTheory.BSD.C05.Grid.Diag.Lift
import OAI.NumberTheory.BSD.C05.Grid.Raise.Transport
import OAI.NumberTheory.RankCircuits.Cash

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C05.DWidth

variable {ι : Bool → Type}

def Hinge (f : DWidth ι → ℝ) : Prop :=
  ∀ (A) {P : DWidth ι}, P.Ray →
    ∃ a b : ℝ, ∀ t : ℝ, f (A + t • P) = max (a + t*b) 0

theorem ray_zero : (0 : DWidth ι).Ray :=
  ⟨true, 0, 0, le_rfl, by rw [zero_smul, single_zero]⟩

theorem Hinge.nonneg {f : DWidth ι → ℝ} (h : Hinge f) (A) : 0 ≤ f A := by
  obtain ⟨_,_,e⟩ := h A ray_zero
  simpa only [smul_zero,add_zero] using
    (e 0).ge.trans' (le_max_right _ _)

variable {f : DWidth ι → ℝ} {p q r x : DWidth ι}

theorem Hinge.shift_mul (h : Hinge f) (D) {m : ℝ} (hm : 0 ≤ m) :
    Hinge (fun A => m * f (A + D)) := by
  intro A p hp
  obtain ⟨a,b,g⟩ := h (A+D) hp
  refine ⟨m*a, m*b, fun t => ?_⟩
  beta_reduce
  rw [add_right_comm, g, mul_max_of_nonneg _ _ hm, mul_add, mul_zero, mul_left_comm m t b]

/-- For the injection via monomials: growth by a factor of at least
`n+1` over n steps means vanishing one step before. -/
theorem Hinge.pred_zero (h : Hinge f) (hp : p.Ray)
    {n : ℝ} (hn : 0 < n) (hx : 0 < f x)
    (hg : (n+1)*f x ≤ f (x + n • p)) : f (x-p) = 0 := by
  obtain ⟨a,b,g⟩ := h x hp
  have e0 : f x = max a 0 := by simpa using g 0
  rw [g] at hg
  have e : f (x-p) = max (a-b) 0 := by simpa [sub_eq_add_neg] using g (-1)
  cash

/-- Think squares (up to a common positive scale) of `w+v,v,w`, respectively. -/
structure Tri (p q r : DWidth ι) : Prop where
  pray : p.Ray
  qray : q.Ray
  rray : r.Ray
  pos (t : ℝ) : 0 ≤ (t^2) • r + t • (p-q-r) + q

theorem Tri.smul (h : Tri p q r) {a : ℝ} (ha : 0 ≤ a) :
    Tri (a • p) (a • q) (a • r) where
  pray := h.pray.smul ha
  qray := h.qray.smul ha
  rray := h.rray.smul ha
  pos t := by
    rw [← smul_sub, ← smul_sub, smul_comm _ a, smul_comm t a, ← smul_add, ← smul_add]
    exact smul_nonneg ha (h.pos t)

private theorem le_p (h : Tri p q r) : p ≤ q+q+r+r := by
  apply sub_nonneg.mp
  refine (h.pos (-1)).trans_eq ?_
  module

/-- Split-line scaling property, to be obtained from splitting of diagrams.
`q` is on the new axes and `r` on the old axes. -/
def SplitLine (f : DWidth ι → ℝ) (x q r : DWidth ι) : Prop :=
  ∀ (a t : ℝ), 0 ≤ a → 0 ≤ t →
    f (x + a • r + t • q) = t * f (x + a • r + q)

theorem SplitLine.vanish (h : SplitLine f x q r) (a : ℝ) (ha : 0 ≤ a) :
    f (x + a • r) = 0 := by simpa using h a 0 ha le_rfl

theorem SplitLine.zero (h : SplitLine f x q r) : f x = 0 := by
  simpa using h.vanish 0 le_rfl

private theorem SplitLine.smul (h : SplitLine f x q r)
    {c : ℝ} (hc : 0 ≤ c) : SplitLine f x (c • q) (c • r) := by
  intro a t ha ht
  rw [← mul_smul, ← mul_smul,
    h _ _ (mul_nonneg ha hc) (mul_nonneg ht hc), h _ c (mul_nonneg ha hc) hc,
    mul_assoc]

def Doubles (f : DWidth ι → ℝ) (x p : DWidth ι) : Prop :=
  ∀ t : ℝ, 0 ≤ t → 2 * f (x + t • p) = f (x + t • p + t • p)

theorem SplitLine.doubles (h : SplitLine f x q r) : Doubles f x q := by
  have e (t : ℝ) (ht : 0 ≤ t) : f (x + t • q) = t * f (x + q) := by
    simpa using h 0 t le_rfl ht
  intro t ht
  rw [add_assoc, ← add_smul, e _ ht, e _ (add_nonneg ht ht)]
  ring

namespace Hinge

variable (h : Hinge f) (hm : Monotone f)
include h hm

private theorem half (hp : p.Ray) (x) :
    2 * f (x+p) ≤ f x + f (x+p+p) ∧
    (0 < f x → f x + f (x+p+p) ≤ 2 * f (x+p)) := by
  obtain ⟨a,b,g⟩ := h x hp
  have g0 : f x = max a 0 := by simpa using g 0
  have g1 : f (x+p) = max (a+b) 0 := by simpa using g 1
  have g2 : f (x+p+p) = max (a+2*b) 0 := by
    rw [add_assoc, ← two_smul ℝ p]
    exact g 2
  have g3 : f x ≤ f (x+p) := hm (le_add_of_nonneg_right hp.nonneg)
  constructor
  · cash
  · intro hx; cash

open Filter Topology

variable (hc : Continuous f)
include hc

private theorem half_eq (hp : p.Ray)
    (hs : SplitLine f x q r) {a : ℝ} (ha : 0 ≤ a)
    (hy : 0 < f (x + a • r + q)) :
    2 * f (x + a • r + p) = f (x + a • r + p + p) := by
  refine le_antisymm (by simpa [hs.vanish _ ha] using (h.half hm hp (x + a • r)).1) ?_
  let y := x + a • r
  have l : Tendsto (fun t : ℝ => y + t • q + p) (𝓝[>] 0) (𝓝 (y+p)) := by
    have id : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using ((id.smul_const q).const_add y).add_const p
  apply le_of_tendsto_of_tendsto
    ((hc.tendsto _).comp (l.add_const p)) (((hc.tendsto _).comp l).const_mul 2)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have h0 : 0 < f (x + a • r + t • q) := by
    rw [hs _ _ ha (le_of_lt ht)]
    exact mul_pos ht hy
  exact (le_add_of_nonneg_left h0.le).trans ((h.half hm hp _).2 h0)

private theorem step (htri : Tri p q r) (hs : SplitLine f x q r) :
    2 * f (x+p) = f (x+p+p) := by
  refine le_antisymm (by simpa [hs.zero] using (h.half hm htri.pray x).1) ?_
  by_cases hx : 0 < f (x+p+p)
  swap
  · exact (not_lt.mp hx).trans (mul_nonneg (by norm_num) (h.nonneg _))
  let z := (4:ℝ) • r
  have h4 : (0:ℝ) ≤ 4 := by norm_num
  have hz : z.Ray := htri.rray.smul h4
  have hy : 0 < f (x + z + q) := by
    have e : x+p+p ≤ x + (4:ℝ) • r + (4:ℝ) • q :=
      (add_le_add (add_le_add le_rfl (le_p htri)) (le_p htri)).trans_eq (by module)
    have i := hx.trans_le (hm e)
    rw [hs _ _ h4 h4] at i
    exact pos_of_mul_pos_right i h4
  have hy' : f (x + z + z) = 0 := by
    unfold z; rw [add_assoc, ← add_smul]
    exact hs.vanish _ (add_nonneg h4 h4)
  have a := (h.half hm htri.pray (x + z + z)).1
  rw [hy'] at a
  have b := h.half_eq hm hc htri.pray hs h4 hy
  have c := (h.half hm hz _).2 hx
  have d := (h.half hm hz (x+p)).1
  simp only [add_right_comm _ p z] at c d
  cash only [a,b,c,d]

theorem doubles_tri (htri : Tri p q r) (hs : SplitLine f x q r) :
    Doubles f x p :=
  fun _ ht => h.step hm hc (htri.smul ht) (hs.smul ht)

end Hinge

end OAI.NumberTheory.BSD.C05.DWidth

end

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C05.DWidth

open scoped Matrix
open Filter Topology

variable {ι κ : Bool → Type}

def fromBlocks (A : DWidth ι) (C : DCols ι κ) (B : DWidth κ) :
    DWidth (DSum ι κ) :=
  fun b => (A b).fromBlocks (C b) (B b)

theorem fromBlocks_apply (A : DWidth ι) (C : DCols ι κ) (B : DWidth κ) (b) :
    A.fromBlocks C B b = (A b).fromBlocks (C b) (B b) := rfl

theorem fromBlocks_zero (A : DWidth ι) (B : DWidth κ) :
    A.fromBlocks 0 B = A.block B :=
  funext fun _ => Herm.fromBlocks_zero ..

/-- Function on extended widths compatible with splitting and
switching between mixed and purely new directions. -/
structure Switch (f : DWidth (DSum ι κ) → ℝ)
    (α : DWidth ι → ℝ) (β : DWidth κ → ℝ) : Prop where
  nonneg (W) : 0 ≤ f W
  mono : Monotone f
  split (A B) : f (A.block B) = α A * β B
  switch {p q r} (h : Tri p q r) (x)
    (hs : ∀ g (γ : DWidth ι → ℝ), (∀ A B, g (block A B) = γ A * β B) →
      SplitLine g x q r) :
    f (x+p) = f (x+q)

private theorem addfb (A A' : DWidth ι) (C C' : DCols ι κ) (B B' : DWidth κ) :
    fromBlocks A C B + fromBlocks A' C' B' =
      fromBlocks (A+A') (C+C') (B+B') := by
  funext b
  apply Herm.mat_injective
  simp only [fromBlocks, Pi.add_apply, Herm.mat_add, Herm.mat_fromBlocks,
    Matrix.conjTranspose_add, Matrix.fromBlocks_add]

private theorem cost_nonneg_one {I K : Type} [Fintype I] [Fintype K]
    (C : Matrix I K ℝ) {ε : ℝ} (he : 0 < ε) :
    0 ≤ Herm.fromBlocks (ε • 1) C
      (ε⁻¹ • (1 : Herm I ℝ).push Cᴴ) := by
  classical
  let M : Matrix (I ⊕ K) (I ⊕ K) ℝ :=
    Matrix.fromBlocks (ε • 1) 0 Cᴴ 0
  refine (smul_nonneg (inv_nonneg.mpr he.le)
    (Herm.push_nonneg Herm.pd_one.nonneg M)).trans_eq ?_
  apply Herm.mat_injective
  rw [Herm.mat_smul, Herm.mat_push, Herm.mat_one, Matrix.mul_one]
  unfold M
  rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_smul, Matrix.conjTranspose_smul, star_trivial,
    Herm.mat_fromBlocks, Herm.mat_smul, Herm.mat_smul, Herm.mat_push, Herm.mat_one]
  simp only [Matrix.zero_mul, add_zero, Matrix.conjTranspose_one,
    Matrix.conjTranspose_conjTranspose, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_smul, Matrix.mul_one, inv_smul_smul₀ he.ne']

namespace Switch

variable [∀ b, Finite (ι b)] [∀ b, Finite (κ b)]
variable {f : DWidth (DSum ι κ) → ℝ}
  {α : DWidth ι → ℝ} {β : DWidth κ → ℝ}
variable (h : Switch f α β)

private def cost (ε : ℝ) (D : DCols ι κ) : DWidth κ :=
  fun b => ε⁻¹ • (1 : Herm (ι b) ℝ).push (D b)ᴴ

private theorem fb_le (A : DWidth ι) (C C' : DCols ι κ) (B : DWidth κ)
    {ε : ℝ} (he : 0 < ε) :
    fromBlocks A C B ≤ fromBlocks (A + ε • 1) C' (B + cost ε (C'-C)) := by
  have hcost : 0 ≤ fromBlocks (ε • 1) (C'-C) (cost ε (C'-C)) := by
    intro b
    let := Fintype.ofFinite (ι b)
    let := Fintype.ofFinite (κ b)
    exact cost_nonneg_one ((C'-C) b) he
  refine (le_add_of_nonneg_right hcost).trans_eq ?_
  rw [addfb, add_sub_cancel]

include h

private theorem squeeze (A : DWidth ι) (C C' : DCols ι κ) (B : DWidth κ)
    (g : DWidth ι → ℝ) (hc : Continuous g)
    (hi : ∀ A ε, f (fromBlocks A C' (B + cost ε (C'-C))) = g A)
    (lo : ∀ A ε, f (fromBlocks A C' (B - cost ε (C-C'))) = g A) :
    f (fromBlocks A C B) = g A := by
  have t : Tendsto (fun ε : ℝ => ε • (1 : DWidth ι)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) from
      tendsto_id.mono_left nhdsWithin_le_nhds).smul_const (1 : DWidth ι)
  have tp : Tendsto (fun ε : ℝ => A + ε • 1) (𝓝[>] 0) (𝓝 A) := by
    simpa using t.const_add A
  have tm : Tendsto (fun ε : ℝ => A - ε • 1) (𝓝[>] 0) (𝓝 A) := by
    simpa using t.const_sub A
  apply le_antisymm
  · apply ge_of_tendsto ((hc.tendsto A).comp tp)
    filter_upwards [self_mem_nhdsWithin] with ε he
    exact (h.mono (fb_le A C C' B he)).trans_eq (hi _ _)
  · apply le_of_tendsto ((hc.tendsto A).comp tm)
    filter_upwards [self_mem_nhdsWithin] with ε he
    have h' := fb_le (A - ε • 1) C' C (B - cost ε (C-C')) (ε := ε) he
    rw [sub_add_cancel, sub_add_cancel] at h'
    exact (lo _ ε).ge.trans (h.mono h')

theorem point (hc : Continuous α) {m : ℝ} (hb : ∀ B, β B = m)
    (A : DWidth ι) (C : DCols ι κ) (B : DWidth κ) :
    f (fromBlocks A C B) = m * α A := by
  have eq (A B) : f (fromBlocks A 0 B) = m * α A := by
    rw [fromBlocks_zero, h.split, hb, mul_comm]
  exact h.squeeze A C 0 B (fun X => m * α X) (continuous_const.mul hc)
    (fun _ _ => eq ..) (fun _ _ => eq ..)

end Switch

private theorem square_tri {b : Bool} (v w : ι b → ℝ) :
    Tri (single b (Herm.outer (w+v))) (single b (Herm.outer v))
      (single b (Herm.outer w)) := by
  have ray (u : ι b → ℝ) : (single b (Herm.outer u)).Ray :=
    ⟨b, u, 1, zero_le_one, by rw [one_smul]⟩
  refine ⟨ray _,ray _,ray _, fun s => ?_⟩
  have single_sub (a d : Herm (ι b) ℝ) : single b (a - d) = single b a - single b d :=
    eq_sub_of_add_eq (by rw [← single_add, sub_add_cancel])
  rw [← single_smul, ← single_sub, ← single_sub, ← single_smul,
    ← single_add, ← single_add]
  apply single_nonneg
  refine (Herm.outer_nonneg (s • w + v)).trans_eq (Herm.ext ?_)
  intro i j
  simp only [Herm.outer_apply, Pi.add_apply, Pi.smul_apply,
    Herm.add_apply, Herm.sub_apply, Herm.smul_apply, smul_eq_mul, star_trivial]
  ring

namespace Switch

variable {b : Bool}

private def cross (z : ι b → ℝ) (u : κ b → ℝ) : DCols ι κ :=
  Pi.single b (Matrix.vecMulVec z u)

private theorem cross_same (z : ι b → ℝ) (u : κ b → ℝ) :
    cross z u b = Matrix.vecMulVec z u :=
  Pi.single_eq_same ..

private theorem fb_one (z : ι b → ℝ) (u : κ b → ℝ) {t : ℝ} (ht : 0 < t) :
    fromBlocks (single b (t⁻¹ • Herm.outer z)) (cross z u)
      (single b (t • Herm.outer u)) =
    t⁻¹ • single (ι := DSum ι κ) b (Herm.outer (Sum.elim z (t • u))) := by
  funext c
  rcases eq_or_ne c b with rfl|hne
  · simp only [fromBlocks_apply, Pi.smul_apply, single_same, cross_same]
    apply Herm.ext
    rintro (i|i) (j|j)
    all_goals
      simp only [Herm.mat_fromBlocks, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Herm.smul_apply,
        Herm.outer_apply, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, star_trivial]
    all_goals cash only [ht]
  · simp [fromBlocks_apply, cross, hne, Herm.fromBlocks_zero, Herm.block_zero]

private theorem tri (z : ι b → ℝ) (u : κ b → ℝ) {t : ℝ} (ht : 0 < t) :
    let R := single b (t⁻¹ • Herm.outer z)
    let Q := single b (t • Herm.outer u)
    Tri (fromBlocks R (cross z u) Q) (block 0 Q) (block R 0) := by
  have left := fb_one (ι := ι) 0 u ht
  have right := fb_one (κ := κ) z 0 ht
  have cl : cross (ι := ι) 0 u = 0 := by simp [cross]
  have cr : cross (κ := κ) z 0 = 0 := by
    simp [cross]
    ext; simp [Matrix.vecMulVec_apply]
  rw [cl, Herm.outer_zero, smul_zero, single_zero, fromBlocks_zero] at left
  rw [cr, Herm.outer_zero, smul_zero, smul_zero, single_zero, fromBlocks_zero] at right
  dsimp only
  rw [fb_one z u ht, left, right,
    show Sum.elim z (t • u) = Sum.elim z (0 : κ b → ℝ) + Sum.elim (0 : ι b → ℝ) (t • u)
      from funext (by rintro (_|_) <;> simp)]
  exact Tri.smul (square_tri ..) (inv_nonneg.mpr ht.le)

private theorem blk (A R : DWidth ι) (B Q : DWidth κ) :
    block A B + block R Q = block (A + R) (B + Q) :=
  funext fun _ => Herm.block_add_block ..

private theorem smul_blk (t : ℝ) (A : DWidth ι) (B : DWidth κ) :
    t • block A B = block (t • A) (t • B) :=
  funext fun _ => Herm.smul_block ..

variable {f : DWidth (DSum ι κ) → ℝ}
  {α : DWidth ι → ℝ} {β : DWidth κ → ℝ}
variable (h : Switch f α β)

include h in
private theorem switch_fb (z : ι b → ℝ) (u : κ b → ℝ)
    {t : ℝ} (ht : 0 < t) (A : DWidth ι) (B Q : DWidth κ)
    (hQ : Q = single b (t • Herm.outer u))
    (hβ : ∀ s : ℝ, 0 ≤ s → β (B-Q + s • Q) = s * β B) :
    f (fromBlocks A (cross z u) B) =
      α (A - single b (t⁻¹ • Herm.outer z)) * β B := by
  let R := single b (t⁻¹ • Herm.outer z)
  let x := block (A-R) (B-Q)
  have ht' : Tri (fromBlocks R (cross z u) Q) (block 0 Q) (block R 0) := by
    rw [hQ]
    exact tri z u ht
  have he : fromBlocks A (cross z u) B = x + fromBlocks R (cross z u) Q := by
    unfold x
    rw [← fromBlocks_zero, addfb, sub_add_cancel, zero_add, sub_add_cancel]
  rw [he, h.switch ht' x]
  · unfold x
    rw [blk, add_zero, sub_add_cancel, h.split]
  · intro g γ eq a s _ hs
    simp only [x, smul_blk, smul_zero, blk, add_zero, sub_add_cancel, eq, hβ s hs]
    ring

variable {u : κ b → ℝ} [Fintype (κ b)] (hu : u ⬝ᵥ u = 1)

include hu

private theorem unit (t : ℝ) :
    ((single b (t • Herm.outer u)) b).quad u = t := by
  rw [single_same, Herm.quad_smul, Herm.quad_outer, star_trivial u, hu]
  simp

variable {m : ℝ} (hβ : ∀ B, β B = m * max ((B b).quad u) 0)

include h hβ in
private theorem canonical (z : ι b → ℝ)
    {t : ℝ} (ht : 0 < t) (A : DWidth ι) (B : DWidth κ)
    (hb : (B b).quad u = t) :
    f (fromBlocks A (cross z u) B) =
      m * (t * α (A - single b (t⁻¹ • Herm.outer z))) := by
  rw [h.switch_fb z u ht A B _ rfl]
  · rw [hβ, hb, max_eq_left ht.le]; ring
  · intro s hs
    rw [hβ, hβ, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Herm.quad_add, Herm.quad_sub,
      Herm.quad_smul, unit hu, hb, sub_self, zero_add, smul_eq_mul,
      max_eq_left (mul_nonneg hs ht.le), max_eq_left ht.le]
    ring

variable [∀ b, Finite (ι b)]

omit hu in
private theorem vanishing_cost {D : DCols ι κ} (hD : D b *ᵥ u = 0) (ε : ℝ) :
    ((cost ε D) b).quad u = 0 := by
  unfold cost
  rw [Herm.quad_smul, Herm.quad_push, Matrix.conjTranspose_conjTranspose,
    hD, Herm.quad_zero_vec, smul_zero]

variable [∀ b, Finite (κ b)] (hc : Continuous α)

include h hβ hc

private theorem curve_pos {t : ℝ} (ht : 0 < t)
    (A : DWidth ι) (C : DCols ι κ) (B : DWidth κ) (hb : (B b).quad u = t) :
    f (fromBlocks A C B) =
      m * (t * α (A - single b (t⁻¹ • Herm.outer (C b *ᵥ u)))) := by
  let z := C b *ᵥ u
  have hz : cross z u b *ᵥ u = C b *ᵥ u := by
    rw [cross_same, Matrix.vecMulVec_mulVec, hu]
    simp [z]
  refine h.squeeze A C (cross z u) B
    (fun X => m * (t * α (X - single b (t⁻¹ • Herm.outer z)))) ?_ ?_ ?_
  · exact continuous_const.mul (continuous_const.mul
      (hc.comp (continuous_id.sub continuous_const)))
  · intro A ε
    apply h.canonical hu hβ z ht
    rw [Pi.add_apply, Herm.quad_add, hb, vanishing_cost _ _, add_zero]
    rw [Pi.sub_apply, Matrix.sub_mulVec, hz, sub_self]
  · intro A ε
    apply h.canonical hu hβ z ht
    rw [Pi.sub_apply, Herm.quad_sub, hb, vanishing_cost _ _, sub_zero]
    rw [Pi.sub_apply, Matrix.sub_mulVec, hz, sub_self]

theorem curve (A : DWidth ι) (C : DCols ι κ) (B : DWidth κ)
    {t} (hb : (B b).quad u = t) :
    f (fromBlocks A C B) =
      m * (if 0 < t then t * α (A - single b (t⁻¹ • Herm.outer (C b *ᵥ u))) else 0) := by
  rcases lt_or_ge 0 t with ht|ht
  · rw [ite_eq_left ht]
    exact h.curve_pos hu hβ hc ht A C B hb
  rw [ite_eq_right ht.not_gt, mul_zero]
  have l : Tendsto (fun ε => α A * (m * ε)) (𝓝[>] 0) (𝓝 0) := by
    have id : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (id.const_mul m).const_mul (α A)
  refine le_antisymm (ge_of_tendsto l ?_) (h.nonneg _)
  filter_upwards [self_mem_nhdsWithin] with ε he
  change 0 < ε at he
  let D := single b ((ε-t) • Herm.outer u)
  have hD : 0 ≤ D := single_nonneg
    (smul_nonneg (sub_nonneg.mpr (ht.trans he.le)) (Herm.outer_nonneg _))
  have ht' : ((B+D) b).quad u = ε := by
    unfold D
    rw [Pi.add_apply, Herm.quad_add, hb, unit hu, add_sub_cancel]
  have eβ : β (B+D) = m * ε := by rw [hβ, ht', max_eq_left he.le]

  let E := single b (ε⁻¹ • Herm.outer (C b *ᵥ u))
  have hE : 0 ≤ E := single_nonneg (smul_nonneg (inv_nonneg.mpr he.le) (Herm.outer_nonneg _))
  calc
    _ ≤ f (fromBlocks A C (B+D)) := by
      have h0 : 0 ≤ block (0 : DWidth ι) D :=
        fun i => Herm.block_nonneg_iff.mpr ⟨le_rfl, hD i⟩
      apply h.mono
      refine (le_add_of_nonneg_right h0).trans_eq ?_
      rw [← fromBlocks_zero, addfb, add_zero, add_zero]
    _ = m * (ε * α (A-E)) := h.curve_pos hu hβ hc he A C (B+D) ht'
    _ = f (block (A-E) (B+D)) := by rw [h.split, eβ]; ring
    _ ≤ f (block A (B+D)) :=
      h.mono fun i => Herm.block_le_block_iff.mpr ⟨sub_le_self _ (hE i), le_rfl⟩
    _ = α A * (m * ε) := by rw [h.split, eβ]

end Switch

end OAI.NumberTheory.BSD.C05.DWidth

end

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C05.Term

open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj

variable {C : Stage} [C.Tensor] {k : C.KLin Kalg} {M : MarkAlg}
variable {W : Ground M C} {X Y : Bundle W}
variable {s : Scope} {σ : Site}

namespace Warp

variable (a : Vtx (idx s))

private def frame (σ : Site) :
    Reframe (σ.OK s) (fun _ : DFace σ.ax => True) where
  emb := .id _
  face f := ⟨f.val.merge (a.face.val.carry f.property.on.inc), trivial⟩
  width A := A + σ.width a.width
  width_add W T := by rw [add_right_comm]; simp
  mono f g h := DFace.merge_mono (f.property.away.apart _)
    (g.property.away.apart _) h le_rfl

private theorem valid_frame (σ : Site) : (frame a σ).Valid where
  thick f w h := by
    simpa [frame] using
      (f.property.away.apart a.face.val).subset_merge w (DFace.mem_support.mpr h.ne')
  cuts f g _ _ h := by
    simpa [frame] using
      h.merge (f.property.away.apart a.face.val) (g.property.away.apart _)

variable {a} {r : Warp}

private def shape (M : MarkAlg) (hr : r.Offset a) (σ : Site) :
    (FShape M σ.ax (σ.OK s)).Hom (FShape M σ.ax (fun _ => True)) where
  vtx i := r σ (vx i.face.val i.width)
  lbl := MonoidHom.id _
  has {i j _} h := hr.edge i.face.property j.face.property h

private theorem shape_eq (hr : r.Offset a) (σ : Site) :
    shape M hr σ = (frame a σ).shape M := by
  apply Shape.Hom.ext
  · funext i
    change r σ _ = vx _ (_ + σ.width a.width)
    rw [hr σ _ i.face.property, i.face.property.on.width]
    rfl
  · exact MonoidHom.ext fun l => (FLbl.lift_id l).symm

private theorem diag_atom (hr : r.Offset a) (σ : Site) (K : C.Obj) :
    (Bundle.Good.atom (W := W) K hr).diag σ =
      ((W _).pre (shape M hr σ)).post K.tensLeft := by
  unfold Bundle.Good.diag Rep.post
  rw [Rep.mk.injEq]
  refine ⟨rfl, heq_of_eq ?_⟩
  funext i j l h
  exact congrArg (K.id ⊗ₕ ·)
    (groundAct_of_edge W (hr.edge i.face.property j.face.property h))

private theorem reg_atom [C.TensorFlat] (hw : (W σ.ax).Reg k.toScalars)
    (hr : r.Offset a) (K : C.Obj) :
    ((Bundle.Good.atom (W := W) K hr).diag σ).Reg k.toScalars := by
  rw [diag_atom hr, shape_eq hr]
  exact (hw.reframe (valid_frame a σ)).post _ (k.tensLeft_linear K)

end Warp

section Reg
variable [C.TensorFlat]
theorem Bundle.Good.reg_at (hX : X.Good s) (hw : (W σ.ax).Reg k.toScalars) :
    (hX.diag σ).Reg k.toScalars := by
  induction hX with
  | atom K hr => exact Warp.reg_atom hw hr K
  | prod _ _ ih₁ ih₂ => exact ih₁.prod ih₂
  | pi _ ih => exact Rep.Reg.pi ih

theorem Arrow.reg_ker_at {f : X.Map Y} (hf : Arrow s f)
    (hw : (W σ.ax).Reg k.toScalars) :
    (hf.diag σ).ker.sub.Reg k.toScalars :=
  (hf.src.reg_at hw).ker (hf.tgt.reg_at hw) _

end Reg

open HeckeWeil.AR

/-- Uniform difference of kernels, at all valid worlds. -/
theorem PP.len_sub_ker {U : X.Cut} (hu : PP s U) :
    ∃ (Y Z Z' : Bundle W) (f : Y.Map Z) (p : Y.Map Z'),
      Arrow s f ∧ Arrow s p ∧
      ∀ w, w.Valid s → len (U w) = len (f w).ker - len (p w).ker := by
  obtain ⟨_,_,f,g,hf,hg,e⟩ := hu.exists_ker
  refine ⟨_,_,_,f,_,hf,hf.prod hg,?_⟩
  intro w hw
  have eq : (f.prod g w).ker = (f w).ker ⊓ (g w).ker := by
    ext x
    exact Prod.ext_iff
  rw [e w hw, eq]
  exact eq_sub_of_add_eq ((g w).rank _)

variable [C.TensorFlat] {F : DFace σ.ax}

theorem Arrow.profile_ker_at {f : X.Map Y} (hf : Arrow s f)
    (hw : (W σ.ax).Reg k.toScalars) (hF : σ.OK s F) :
    DWidth.Profile (fun A => len (f ⟨σ, vx F A⟩).ker) := by
  have eq : (fun A => len (f ⟨σ, vx F A⟩).ker) =
      fun A => ((hf.diag σ).ker.sub.cell ⟨F,hF⟩ A).vol :=
    funext fun A => (Obj.Cut.vol_sub _).symm
  rw [eq]
  exact (hf.reg_ker_at hw).pencil.profile _

namespace PP

variable {U : X.Cut} (hu : PP s U)
variable (hw : (W σ.ax).Reg k.toScalars) (hF : σ.OK s F)
include hu hw hF

theorem len_sub_profile :
    ∃ a b, DWidth.Profile a ∧ DWidth.Profile b ∧
      (fun A => len (U ⟨σ, vx F A⟩)) = fun A => a A - b A := by
  obtain ⟨_,_,_,f,p,hf,hp,e⟩ := hu.len_sub_ker
  exact ⟨_,_,hf.profile_ker_at hw hF,hp.profile_ker_at hw hF,
    funext fun A => e _ hF⟩

theorem continuous_len_at : Continuous (fun A => len (U ⟨σ, vx F A⟩)) := by
  obtain ⟨_,_,ha,hb,e⟩ := hu.len_sub_profile hw hF
  rw [e]
  exact ha.continuous.sub hb.continuous

theorem monotone_len_at : Monotone (fun A => len (U ⟨σ, vx F A⟩)) :=
  DWidth.WallMono.monotone
    ((hu.good.reg_at hw).pencil.wallMono_len (hu.diag σ) ⟨F,hF⟩)
    (hu.continuous_len_at hw hF)

theorem diff_Ici_at (A) :
    DifferentiableWithinAt ℝ (fun D => len (U ⟨σ, vx F D⟩)) (Set.Ici A) A := by
  obtain ⟨_,_,ha,hb,e⟩ := hu.len_sub_profile hw hF
  rw [e]
  exact (ha.diff_Ici A).sub (hb.diff_Ici A)

theorem diff_Iic_at (A) :
    DifferentiableWithinAt ℝ (fun D => len (U ⟨σ, vx F D⟩)) (Set.Iic A) A := by
  obtain ⟨_,_,ha,hb,e⟩ := hu.len_sub_profile hw hF
  rw [e]
  exact (ha.diff_Iic A).sub (hb.diff_Iic A)

theorem double_le_at (A) {P : DWidth σ.ax} (hp : P.Ray) :
    2 * len (U ⟨σ, vx F (A+P)⟩) ≤
      len (U ⟨σ, vx F (A+P+P)⟩) + (X.obj ⟨σ, vx F A⟩).vol :=
  (hu.good.reg_at hw).pencil.double_le (hu.diag σ) ⟨F,hF⟩
    (hu.continuous_len_at hw hF) A hp

end PP

section Doubling

variable {x p q r : DWidth σ.ax}

private def vol (X : Bundle W) (F : DFace σ.ax) (A : DWidth σ.ax) : ℝ :=
  (X.obj ⟨σ, vx F A⟩).vol

private def size {X : Bundle W} (U : X.Cut) (F : DFace σ.ax) (A : DWidth σ.ax) : ℝ :=
  len (U ⟨σ, vx F A⟩)

omit [C.TensorFlat] in
private theorem length_le {X : Bundle W} (U : X.Cut) (A) :
    size U F A ≤ vol X F A := len_mono le_top

variable (hw : (W σ.ax).Reg k.toScalars) (hF : σ.OK s F)
variable (hp : p.Ray)

include hw hF hp

private theorem doubles_kernel
    (hz : ∀ X : Bundle W, X.Good s → vol X F x = 0)
    (hd : ∀ X : Bundle W, X.Good s →
      DWidth.Doubles (vol X F) x p)
    {f : X.Map Y} (hf : Arrow s f) :
    DWidth.Doubles (size f.ker F) x p := by
  intro t ht
  have both {T : Bundle W} {U : T.Cut} (hu : PP s U) :
      2 * size U F (x+t•p) ≤ size U F (x+t•p+t•p) := by
    calc
      _ ≤ size U F (x+t•p+t•p) + vol T F x := hu.double_le_at hw hF x (hp.smul ht)
      _ = _ := by rw [hz T hu.good, add_zero]
  have sum (A) : size f.range F A + size f.ker F A = vol X F A := by
    have e := (f ⟨σ,vx F A⟩).rank ⊤
    rw [top_inf_eq] at e
    exact e
  cash only [both hf.range, both hf.ker, sum (x+t•p), sum (x+t•p+t•p), hd X hf.src t ht]

private theorem doubles_term
    (hz : ∀ X : Bundle W, X.Good s → vol X F x = 0)
    (hd : ∀ X : Bundle W, X.Good s → DWidth.Doubles (vol X F) x p)
    {U : X.Cut} (hu : PP s U) :
    DWidth.Doubles (size U F) x p := by
  obtain ⟨_,_,_,f,g,hf,hg,e⟩ := hu.len_sub_ker
  have sub (A) : size U F A = size f.ker F A - size g.ker F A := e _ hF
  intro t ht
  rw [sub, sub, mul_sub, doubles_kernel hw hF hp hz hd hf t ht,
    doubles_kernel hw hF hp hz hd hg t ht]

end Doubling

section Shear

variable [C.TensorVol]
variable (hw : (W σ.ax).Reg k.toScalars)
variable (hground : ∀ G, DWidth.Hinge (fun A => ((W σ.ax).obj (vx G A)).vol))
variable (hF : σ.OK s F)

include hground hF

omit [C.TensorFlat] in
theorem Bundle.atom_hinge (K : C.Obj) {r : Warp} {a} (ha : r.Offset (s := s) a) :
    DWidth.Hinge (fun A => ((Bundle.atom W K r).obj ⟨σ, vx F A⟩).vol) := by
  let z := a.carry hF.on.inc
  let G := F.merge z.face.val
  have e : (fun A => ((Bundle.atom W K r).obj ⟨σ, vx F A⟩).vol) =
      fun A => K.vol * ((W σ.ax).obj (vx G (A + z.width))).vol := by
    funext A
    change (K ⊗ₒ (W _).obj (r σ (vx F A))).vol = _
    rw [TensorVol.vol_tens, ha σ _ hF]
    rfl
  rw [e]
  exact (hground G).shift_mul _ K.vol_nonneg

variable {x p q r : DWidth σ.ax} (ht : DWidth.Tri p q r)
include hw ht

private theorem doubles_vol
    (hs : ∀ X : Bundle W, X.Good s → DWidth.SplitLine (vol X F) x q r)
    (hx : X.Good s) : DWidth.Doubles (vol X F) x p := by
  induction hx with
  | atom K ha =>
      have hx := Bundle.Good.atom (W := W) K ha
      have hp := (hx.reg_at hw).pencil.profile ⟨F,hF⟩
      exact (Bundle.atom_hinge hground hF K ha).doubles_tri
        hp.mono hp.continuous ht (hs _ hx)
  | @prod X Y _ _ ix iy =>
      have e (A) : vol (X.prod Y) F A = vol X F A + vol Y F A := Obj.vol_prod ..
      intro t h
      rw [e, e, mul_add, ix t h, iy t h]
  | @pi I _ X _ ih =>
      let := Fintype.ofFinite I
      have e (A) : vol (Bundle.pi X) F A = ∑ i, vol (X i) F A := Obj.vol_pi ..
      intro t h
      rw [e, e, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => ih i t h

/-- Switching law in the extended-width space. -/
theorem PP.switch_at {U : X.Cut} (hu : PP s U)
    (hs : ∀ X : Bundle W, X.Good s →
      DWidth.SplitLine (fun A => (X.obj ⟨σ, vx F A⟩).vol) x q r) :
    len (U ⟨σ, vx F (x+p)⟩) = len (U ⟨σ, vx F (x+q)⟩) := by
  change ∀ X : Bundle W, X.Good s → DWidth.SplitLine (vol X F) x q r at hs
  have hz (X : Bundle W) (hx : X.Good s) := (hs X hx).zero
  exact compare_cross (hu.monotone_len_at hw hF) (hu.diff_Ici_at hw hF x)
    ht.pray.nonneg ht.qray.nonneg ht.rray.nonneg ht.pos
    (doubles_term hw hF ht.pray hz
      (fun _ => doubles_vol hw hground hF ht hs) hu)
    (doubles_term hw hF ht.qray hz (fun X hx => (hs X hx).doubles) hu)
    (fun t h => le_antisymm
      ((length_le U _).trans_eq ((hs X hu.good).vanish t h)) (Obj.Cut.len_nonneg _))

end Shear

end OAI.NumberTheory.BSD.C05.Term
