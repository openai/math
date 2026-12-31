module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Radiance
public import OAI.NumberTheory.Langlands.ED.Code.ShiftGenerate

/-!
# Shifted column chips
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open ED ED.Torsion ED.Code
variable {d : Type} [Fintype d] [Division] [TorsionData] [Phases]

def band (l : Lens (Vect d)) : Width d := l.width • Width.sq l.v

def chip (l : Lens (Vect d)) (c : Vect d) (i : l.Index) :=
  shift (band l) c (pull l.v (l.theta i))

omit [Division] [TorsionData] [Phases] [Fintype d] in
lemma band_sq (l : Lens (Vect d)) : ∃ v, band l = twice v := by
  unfold band Lens.width
  split
  · exact ⟨_, (twice_rot l.v).symm⟩
  · exact ⟨_, rfl⟩

variable [PhaseLaws]

omit [Division] [TorsionData] in
lemma shift_pull_eq (v : Vect d) (c) (q : ℚ) (f) :
    shift (q • Width.sq v) c (pull v f) = pull v (ushift q (v ⬝ᵥ c) f) := by
  let W := q • (1 : Width Unit)
  have h : W.pull (row v) = q • Width.sq v := by
    have h : (1 : Width Unit).pull (row v) = Width.sq v := by
      apply Subtype.ext
      ext i j : 1
      simp [Width.pull_val, row, Matrix.mul_apply]
    simp [W, h]
  funext x
  rw [← h]
  exact (shift_pull W (row v) c (fun t => f (t ())) x).trans (shift_unit q _ f _)

lemma chip_eq (l : Lens (Vect d)) (c : Vect d) (i : l.Index) :
    chip l c i = pull l.v (ushift l.width (l.v ⬝ᵥ c) (l.theta i)) :=
  shift_pull_eq ..

variable [TorsionLaws] [UnaryLaws]

lemma chip_mem {l : Lens (Vect d)} (hl : l.Valid) (c : Vect d) (i : l.Index) :
    chip l c i ∈ gamma (band l) := by
  rw [chip_eq]
  exact gamma_of_unary (unary_shift (hl i) _) l.v

variable [InfiniteLaws]

omit [Fintype d] in
lemma lens_generate (l : Lens (Vect d)) (a : P) {f} (hf : f ∈ unary 18) :
    ∃ g ∈ unary (18-l.width), ∃ h ∈ unary (18-l.width),
      f = ushift l.width a (l.theta (.inl false))*g + ushift l.width a (l.theta (.inl true))*h := by
  obtain ⟨u,hu,v,hv,rfl⟩ := sq_generate_shift a (by norm_num) hf
  unfold Lens.width
  simp only [Lens.theta]
  split
  swap
  · exact ⟨u,hu,v,hv,rfl⟩
  obtain ⟨U,hU,V,hV,rfl⟩ := sq_generate_shift a (by norm_num) hu
  obtain ⟨R,hR,S,hS,rfl⟩ := sq_generate_shift a (by norm_num) hv
  obtain ⟨X,hX,Y,hY,e⟩ := sq_generate_shift a (by norm_num) (add_mem hV hR)
  have hx := unary_mul (unary_shift unary_thetaX a) hX
  have hy := unary_mul (unary_shift (show thetaFn^2 ∈ unary 2 from col_mem false) a) hY
  norm_num at hx hy hU hS ⊢
  refine ⟨_,add_mem hU hx,_,add_mem hS hy,?_⟩
  have z (f) : ushift 4 a (f^2) = ushift 2 a f * ushift 2 a f := by
    rw [show (4:ℚ)=2+2 by norm_num, pow_two, ushift_mul]
  rw [z,z]
  linear_combination ushift 2 a (thetaFn^2) * ushift 2 a thetaX * e

lemma core_pillar {l : Lens (Vect d)} (hl : l.Valid) (c) :
    Pillar (band l) (fun i => chip l c (.inl i)) where
  at_sq := band_sq l
  mem i := chip_mem hl _ _
  span := by
    let v := (3 : P) • l.v
    have w : twice v = (18:ℚ) • Width.sq l.v := by
      apply Subtype.ext
      ext i j : 1
      simp [v, twice, Rat.smul_def]
      ring
    refine ⟨v, fun b => ?_⟩
    have hu := unary_scale (col_mem b) 3
    norm_num at hu
    obtain ⟨g,hg,h,hh,e⟩ := lens_generate l (l.v ⬝ᵥ c) hu
    rw [w, band, ← sub_smul]
    refine ⟨false,true,pull l.v g,gamma_of_unary hg _,pull l.v h,gamma_of_unary hh _,?_⟩
    simp only [chip_eq]
    funext x
    unfold rowPair pull v
    rw [smul_dotProduct]
    exact congrFun e (l.v ⬝ᵥ x)

lemma chip_pillar {l : Lens (Vect d)} (hl : l.Valid) (c) :
    Pillar (band l) (chip l c) where
  at_sq := band_sq l
  mem := chip_mem hl c
  span := by
    obtain ⟨v,h⟩ := (core_pillar hl c).span
    refine ⟨v, fun b => ?_⟩
    obtain ⟨i,j,e⟩ := h b
    exact ⟨_,_,e⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval
