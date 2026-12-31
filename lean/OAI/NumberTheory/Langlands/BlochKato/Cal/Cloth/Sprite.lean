module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Cloth.Glaze

/-!
# Painting a vanishing matrix with auxiliary registers

Repeated copies of a source stack implementing generic scalar
approximations into a target stack implement a vanishing matrix with
fixed encoding on input and a vanishing posted shear.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal
open _root_.Filter Grant _root_.Matrix
open scoped Topology Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius

namespace Cloth
variable {R J : Type} {n : R → ℕ} [∀ r, NeZero (n r)]
    {W : ℕ → Type} [∀ k, Finite (W k)] [∀ k, CommRing (W k)] {g : Ground}
    {c : Cloth g (Tag.shape (J := J) n) W}
    {m u z : Type} [Fintype m] [Fintype u] [Fintype z]
    {Ω : Type} {p : Run Ω}
    {d w : Fogs g p} {b : Grant p}

def Paintable (c : Cloth g (Tag.shape (J := J) n) W) (f : Glaze R J W) (p : Run Ω)
    (T : Stack (Marker.shape (J := J) n) u) (a : Ω → Matrix u m ℂ) :=
  ∃ (z : Type) (_ : Fintype z) (U : Stack (Marker.shape (J := J) n) z) (D : Matrix z m ℂ),
    ∀ α : ℝ, 0 < α →
      ∃ C dc, c.Touched f (clear g p) (vanishing p) U T C dc ∧
        Tendsto dc p.f (𝓝 0) ∧
        Tendsto (fun i => EE 0.81 (p.k i) • (a i + dc i * (α • D))) p.f (𝓝 0)

variable {f : Glaze R J W} {T : Stack (Marker.shape (J := J) n) u}
    {x y : Ω → Matrix u m ℂ}


omit [Fintype m] [Fintype u] [Fintype z] in
lemma flank_lim {q : Filter Ω} {x : Ω → Matrix u m ℂ} {y : Ω → Matrix u z ℂ} {a b}
    (h : Tendsto x q (𝓝 a)) (k : Tendsto y q (𝓝 b)) :
    Tendsto (fun i => flank (x i) (y i)) q (𝓝 (flank a b)) := by
  apply tendsto_pi_nhds.mpr
  intro j
  apply tendsto_pi_nhds.mpr
  rintro (s|s)
  · exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h j) s
  · exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp k j) s

omit [Fintype m] [Fintype u] [Fintype z] in
lemma flank_zero : flank (0 : Matrix u m ℂ) (0 : Matrix u z ℂ) = 0 := by
  ext i j
  cases j <;> rfl

omit [Fintype m] in
lemma Paintable.zero (F : c.Glazed f) :
    Paintable c f p T (0 : Ω → Matrix u m ℂ) := by
  refine ⟨u,inferInstance,T,0,fun _ _ => ⟨_,_,Touched.zero F,tendsto_const_nhds,?_⟩⟩
  simp

omit [Fintype m] in
lemma Paintable.add (hx : Paintable c f p T x) (hy : Paintable c f p T y) :
    Paintable c f p T (x + y) := by
  obtain ⟨z,_,U,D,H⟩ := hx
  obtain ⟨z',_,V,E,I⟩ := hy
  let P : Matrix (z ⊕ z') m ℂ := of (Sum.elim D E)
  refine ⟨_,inferInstance,U.sum V,P,fun α ha => ?_⟩
  obtain ⟨_,a,t,h,j⟩ := H α ha
  obtain ⟨_,b,s,k,l⟩ := I α ha
  refine ⟨_,_,t.flank s,flank_zero ▸ flank_lim h k,?_⟩
  have r := j.add l
  rw [add_zero] at r
  apply r.congr'
  apply Eventually.of_forall
  intro i
  have g : flank (a i) (b i) * (α • P) = a i * (α • D) + b i * (α • E) := by
    ext
    exact Fintype.sum_sum_type _
  beta_reduce
  rw [g,Pi.add_apply,← smul_add,add_add_add_comm (x i)]

omit [Fintype m] in
lemma paintable_sum (F : c.Glazed f) {α : Type*} (s : Finset α)
    {v : α → Ω → Matrix u m ℂ}
    (h : ∀ j, Paintable c f p T (v j)) : Paintable c f p T (∑ j ∈ s, v j) :=
  Finset.sum_induction v _ (fun _ _ => Paintable.add) (Paintable.zero F) (fun _ _ => h _)

variable [DecidableEq u]

/-- Vanishing scalar approximations, from some fixed same-size source. -/
def Etches (c : Cloth g (Tag.shape (J := J) n) W) (f : Glaze R J W) (p : Run Ω)
    (T : Stack (Marker.shape (J := J) n) u) :=
  ∃ U, ∀ a : Ω → ℂ, Tendsto a p.f (𝓝 0) →
    ∃ C, ∃ b : Ω → ℂ,
      c.Touched f (clear g p) (vanishing p) U T C (fun i => b i • (1 : Matrix u u ℂ)) ∧
      Tendsto b p.f (𝓝 0) ∧
      Tendsto (fun i => EE 0.81 (p.k i) • (b i - a i)) p.f (𝓝 0)

omit [Fintype m] in
lemma Etches.paint_smul (h : Etches c f p T) (D : Matrix u m ℂ)
    {a : Ω → ℂ} (ha : Tendsto a p.f (𝓝 0)) :
    Paintable c f p T (fun i => a i • D) := by
  obtain ⟨U,h⟩ := h
  refine ⟨u,inferInstance,U,D,fun α hf => ?_⟩
  obtain ⟨_,b,t,r,d⟩ := h (fun i => -a i / α) (by simpa using ha.neg.div_const (α:ℂ))
  refine ⟨_,_,t,?_,?_⟩
  · simpa using r.smul (tendsto_const_nhds (x := (1 : Matrix u u ℂ)))
  have l := d.smul (tendsto_const_nhds (x := α • D))
  rw [zero_smul] at l
  apply l.congr'
  apply Eventually.of_forall
  intro i
  beta_reduce
  have ne : (α:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hf.ne'
  rw [smul_assoc, Matrix.smul_mul, Matrix.one_mul]
  refine congrArg _ ?_
  rw [←Complex.coe_smul α,smul_smul,smul_smul,←add_smul,sub_mul,div_mul_cancel₀ _ ne,
    sub_neg_eq_add,add_comm]

lemma Etches.paint (h : Etches c f p T) (F : c.Glazed f) (hx : Tendsto x p.f (𝓝 0)) :
    Paintable c f p T x := by
  classical
  have l (i : u) (j : m) : Tendsto (fun k => x k i j) p.f (𝓝 0) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hx i) j
  have e : x = ∑ i, ∑ j, fun k => x k i j • (single i j 1 : Matrix u m ℂ) := by
    funext k
    simp only [Finset.sum_apply,smul_single,smul_eq_mul,mul_one]
    exact (sum_sum_single _).symm
  rw [e]
  exact paintable_sum F _ (fun i => paintable_sum F _ (fun j => h.paint_smul _ (l i j)))
end Cloth

end OAI.NumberTheory.Langlands.BlochKato.Cal
