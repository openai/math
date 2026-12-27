module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Sync.Stock
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Carry

/-!
# Integral graph trails

For a SumFrame A B X and tick integral matrix g : A→B,
we use a sheared basis high on its first block:
the column (I;-g).
This file calculates its properties at each site.

The matrix may be very large. Gen and the price will initially
come only on a widened graph (next file), using the fourth column.
Thus we also need to identify the narrower trails without yet
knowing if they synchronize.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Sync


open H2 Approx Row CAT
open _root_.Filter Filter Topology CategoryTheory MonoidalCategory
open BSD.P2.Count (Scale)
open scoped NumberField
set_option maxHeartbeats 40000

variable {F : Type} [Field F] [NumberField F]

variable {A B C X Y : G F}

-- The integral matrices are not required to be of bounded degree.
abbrev InkMat (A B : G F) := Row.Mat B.shape A.shape (𝓞 F)

def slant (g : InkMat A B) :
    Coords (A.shape + B.shape) (A.shape + B.shape) (𝓞 F) where
  mat := .block 1 0 (-g) 1
  inv := .block 1 0 g 1
  mat_inv := by rw [Row.Mat.block_mm]; simp; exact Row.Mat.bidi_one
  inv_mat := by rw [Row.Mat.block_mm]; simp; exact Row.Mat.bidi_one

namespace Line

open Reg (joinMat splitMat mat)

variable (s : SumFrame A B X) (g : InkMat A B)

def basis := (Coords.frame s).mul (slant g)

def col : InkMat A X := (basis s g).mat ◆ Row.Mat.inl _ _ _

def test : InkMat X B := Row.Mat.snd _ _ _ ◆ (basis s g).inv


lemma col_eq : col s g = mat s.inl - mat s.inr ◆ g := by
  simp [col,basis,Coords.mul,Coords.frame,slant,Reg.joinMat,sub_eq_add_neg]

lemma test_eq : test s g = g ◆ mat s.fst + mat s.snd := by
  simp [test,basis,Coords.mul,Coords.frame,slant,Reg.splitMat]

variable [BSD.Places F] {v : FPlace F} (σ : Scale) (z : Site v)

def high (A B : G F) (t : ℝ) := (Score.const A.shape t).concat (0 : Score B.shape)

def low (A B : G F) (t : ℝ) := (0 : Score A.shape).concat (Score.const B.shape t)

def line (t : ℝ) := (stage σ z).basis X (basis s g) (high A B t)

lemma line_smul (c t) :
    line s g σ z (c*t) = (stage σ z).basis X (basis s g) (c • high A B t) := by
  rw [line, high, high, ← Score.concat_smul, smul_zero]
  rfl

lemma high_axis (t) :
    (stage σ z).basis X (.frame s) (high A B t) = s⟬shift t 0,0⟭ := by
  unfold high
  rw [← (stage σ z).basis_const A (.refl ..), ← (stage σ z).basis_zero B (.refl ..),
    ← Stage.basis_blk]
  congr 1
  apply Coords.ext
  simp


lemma low_axis (t) :
    (stage σ z).basis X (.frame s) (low A B t) = s⟬0,shift t 0⟭ := by
  unfold low
  rw [← (stage σ z).basis_const B (.refl ..), ← (stage σ z).basis_zero A (.refl ..),
    ← Stage.basis_blk]
  congr 1
  apply Coords.ext
  simp

lemma vol_same {L} (d e : Coords X.shape L (𝓞 F)) (f) :
    vol ((stage σ z).basis X d f) = vol ((stage σ z).basis X e f) :=
  tendsto_nhds_unique ((stage σ z).vol_basis ..) ((stage σ z).vol_basis ..)

lemma dist_same {L} (d e : Coords X.shape L (𝓞 F)) (f f') :
    dist ((stage σ z).basis X d f) ((stage σ z).basis X d f') ^ 2 =
    dist ((stage σ z).basis X e f) ((stage σ z).basis X e f') ^ 2 :=
  tendsto_nhds_unique ((stage σ z).dist_basis ..) ((stage σ z).dist_basis ..)

lemma vol (t) : H2.vol (line s g σ z t) = share A B * t := by
  rw [line,vol_same σ z _ (.frame s),high_axis]
  simp

lemma zero : line s g σ z 0 = 0 := by
  simpa using line_smul s g σ z 0 1

lemma norm (t) : dist (line s g σ z t) 0 ^ 2 = share A B * t^2 := by
  rw [← zero s g σ z, line,line,dist_same σ z _ (.frame s),high_axis,high_axis,Raw.dist_blk_sq]
  simp [dist_sq_shift]


variable {t : ℝ}

lemma nonneg (ht : 0 ≤ t) : 0 ≤ line s g σ z t := by
  rw [line, ← (stage σ z).basis_zero X (basis s g)]
  refine Stage.basis_mono _ _ _ ?_
  rintro i (_|_)
  · exact ht
  · exact le_refl 0

lemma bound (ht : 0 ≤ t) : line s g σ z t ≤ shift t 0 := by
  rw [line, ← (stage σ z).basis_const X (basis s g)]
  refine Stage.basis_mono _ _ _ ?_
  rintro i (_|_)
  · exact le_refl t
  · exact ht

lemma opposite (ht : 0 ≤ t) :
    (stage σ z).basis X (basis s g) (low A B t) = s⟬0,shift t 0⟭ := by
  rw [← low_axis]
  apply (Tight.near _ _).eq_of_vol _ (vol_same ..)
  refine Stage.basis_le _ _ (SiteMap.carries_of _ _ _ _ _ ?_)
  refine .of_forall fun j => ?_
  simp only [basis,Coords.mat_mul,Coords.inv_mat_assoc, slant, Row.Mat.block]
  rintro (_|_) (_|_) h
  · exact le_refl 0
  · exact (h rfl).elim
  · exact ht
  · exact le_refl t

lemma apart (ht : 0 ≤ t) :
    dist (line s g σ z t) s⟬0,shift t 0⟭ = t := by
  apply (sq_eq_sq₀ dist_nonneg ht).mp
  rw [line, ← opposite s g σ z ht,
    dist_same σ z _ (.frame s),high_axis,low_axis, Raw.dist_blk_sq]
  simp only [dist_sq_shift_right,dist_sq_shift]
  simp [← add_mul]


lemma flat (ht : 0 ≤ t) (e : ∀ᶠ i in (tickAt z.n).toFilter, ∀ a b,
    ‖coeff v (g i a b)‖ ≤ Real.exp (U σ i.toShot * i.t * -t)) :
    line s g σ z t = s⟬shift t 0,0⟭ := by
  rw [line, ← high_axis]
  symm
  apply (Tight.near _ _).eq_of_vol _ (vol_same ..)
  refine Stage.basis_le _ _ ?_
  unfold SiteMap.Carries
  simp only [basis,Coords.inv_mul,Row.Mat.mm_assoc,Coords.inv_mat, Row.Mat.mm_one]
  refine (z.tick.eventually e).mono fun j hj c b => ?_
  by_cases h : high A B t j.toTick b ≤ high A B t j.toTick c
  · exact (norm_coeff ..).trans (Real.one_le_exp
      (mul_nonneg (mul_nonneg (U_pos ..).le (by change 0 ≤ (j.t:ℝ); positivity))
        (sub_nonneg.mpr h)))
  rcases c with c|c <;> rcases b with b|b
  · exact (h (le_refl t)).elim
  · exact (h ht).elim
  · change ‖coeff v (g j.toTick c b)‖ ≤ Real.exp (_ * (0-t))
    rw [zero_sub]
    exact hj c b
  · exact (h (le_refl 0)).elim


omit [BSD.Places F] in
private lemma shear_matrix {Z : G F} (u : SumFrame X Y Z) (f : X ⟶ Y) :
    splitMat u ◆ mat (u.shearIso f).hom ◆ joinMat u =
      Row.Mat.block 1 0 (mat f) 1 := by
  apply Row.Mat.ext_rows <;> apply Row.Mat.ext_cols <;>
    simp [Reg.splitMat,Reg.joinMat,← Reg.mat_comp]

omit [BSD.Places F] in
private lemma shear_basis {Z : G F} (u : SumFrame X Y Z) (f : X ⟶ Y) {P Q}
    (d : Coords X.shape P (𝓞 F)) (e : Coords Y.shape Q (𝓞 F)) :
    let c := (Coords.frame u).mul (d.bidi e)
    c.inv ◆ ((Coords.iso (u.shearIso f)).mul c).mat =
      Row.Mat.block 1 0 (e.inv ◆ mat f ◆ d.mat) 1 := by
  simp only [Coords.inv_mul,Coords.mat_mul,Coords.mat_bidi,Coords.inv_bidi,
    Coords.iso,Coords.frame,Row.Mat.mm_assoc]
  rw [← Row.Mat.mm_assoc _ (joinMat u), ← Row.Mat.mm_assoc (splitMat u),shear_matrix]
  simp [Row.Mat.bidi,Row.Mat.block_mm]


/-- Column rule: a rig map respecting the scored columns
carries the resulting basis points. -/
lemma basis_carry (f : X ⟶ Y) {P Q} (d : Coords X.shape P (𝓞 F))
    (e : Coords Y.shape Q (𝓞 F)) (p : Score P) (q : Score Q)
    (h : ∀ᶠ i in (tickAt z.n).toFilter, ∀ a b,
      (e.inv ◆ mat f ◆ d.mat) i a b ≠ 0 → p i b ≤ q i a) :
    Raw.Carry ((stage σ z).basis X d p) f ((stage σ z).basis Y e q) := by
  classical
  intro Z u
  rw [← Stage.basis_blk, ← Stage.basis_act]
  apply (Tight.near _ _).eq_of_vol _ (vol_same ..)
  refine Stage.basis_le _ _ (SiteMap.carries_of _ _ _ _ _ ?_)
  simp only [shear_basis]
  refine (z.tick.eventually h).mono fun _ g => ?_
  rintro (a|a) (b|b) hc
  · by_cases ha : a = b
    · subst b; exact le_rfl
    · exact (hc (Matrix.one_apply_ne ha)).elim
  · exact (hc rfl).elim
  · exact g a b hc
  · by_cases ha : a = b
    · subst b; exact le_rfl
    · exact (hc (Matrix.one_apply_ne ha)).elim

lemma carry (ht : 0 ≤ t) {A' B' : G F}
    (s' : SumFrame A' B' Y) (g' : InkMat A' B') (f : X ⟶ Y)
    (h : ∀ᶠ i in (tickAt z.n).toFilter, (test s' g' ◆ mat f ◆ col s g) i = 0) :
    Raw.Carry (line s g σ z t) f (line s' g' σ z t) := by
  refine basis_carry _ _ _ _ _ _ _ ?_
  refine h.mono fun i hi => ?_
  rintro (a|a) (b|b) hc
  · exact le_refl t
  · exact ht
  · exfalso
    apply hc
    simp only [test,col,Row.Mat.mm_assoc] at hi
    rw [← Row.Mat.mm_assoc _ _ (Row.Mat.inl _ _ _),
      ← Row.Mat.mm_assoc (basis s' g').inv] at hi
    have e := congrArg (fun M => M a b) hi
    simpa only [Row.Mat.mm_apply,Matrix.zero_apply,Row.Mat.snd_mm_apply,Row.Mat.mm_inl_apply] using e
  · exact le_refl 0


abbrev oneMat (A : G F) : InkMat A A := 1

omit [BSD.Places F] in
lemma test_col : test s g ◆ col s g = 0 := by
  simp [test,col]

omit [BSD.Places F] in
lemma col_left :
    col (s.left C) (oneMat C ⍟ g) = oneMat C ⍟ col s g := by
  rw [col_eq,col_eq]
  change (oneMat C ⍟ mat s.inl) - (oneMat C ⍟ mat s.inr) ◆ _ = _
  unfold oneMat
  rw [Row.Mat.kron_mm,Row.Mat.kron_sub,Row.Mat.mm_one]

omit [BSD.Places F] in
private lemma pick {P Q : Shape Tick} (i : Tick) {U : Type}
    (d : Matrix U ((C.shape*(P+Q)) i) (𝓞 F)) a c b :
    (d * (oneMat C ⍟ Row.Mat.inl P Q _) i) a (c,b) = d a (c,Sum.inl b) := by
  rw [oneMat,← Row.Mat.graph_id,Row.Mat.inl,Row.Mat.kron_graph,Row.Mat.mm_graph_apply]


lemma line_left (C : G F) (ht : 0 ≤ t) :
    0 ⊗ₛ line s g σ z t = line (s.left C) (oneMat C ⍟ g) σ z t := by
  apply (Tight.near _ _).eq_of_vol _ (by simp [vol])
  rw [line,← (stage σ z).basis_zero C (.refl ..),← Stage.basis_kron,line]
  refine Stage.basis_le _ _ (SiteMap.carries_of _ _ _ _ _ ?_)
  let g' := oneMat C ⍟ g
  let M := (basis (s.left C) g').inv ◆ (oneMat C ⍟ (basis s g).mat)
  have hc : M ◆ (oneMat C ⍟ Row.Mat.inl _ _ _) = Row.Mat.inl _ _ _ := by
    unfold M
    rw [Row.Mat.mm_assoc, Row.Mat.kron_mm,oneMat,Row.Mat.mm_one]
    rw [← col,← col_left,col,Coords.inv_mat_assoc]
  refine .of_forall fun j a ⟨c,b⟩ h => ?_
  let i : Tick := j.toTick
  change M i a (c,b) ≠ 0 at h
  change 0 + high A B t i b ≤ high _ _ t i a
  rw [zero_add]
  rcases a with a|a <;> rcases b with b|b
  · exact le_refl t
  · exact ht
  · exfalso
    apply h
    have h' := congrArg (fun m => m i (Sum.inr a) (c,b)) hc
    simp only [Row.Mat.mm_apply,pick,Row.Mat.inl_inr_apply] at h'
    exact h'
  · exact le_refl 0


/-- Scalar graph commute changing register. -/
lemma scalar_iso (α : Tick → 𝓞 F) (ht : 0 ≤ t)
    (d : SumFrame A A X) (e : SumFrame B B Y) (a : A ≅ B) :
    d.mapIso e a a ◃ line d (α • oneMat A) σ z t = line e (α • oneMat B) σ z t := by
  let f := d.mapIso e a a
  have h : mat f.hom ◆ col d (α • oneMat A) =
      col e (α • oneMat B) ◆ mat a.hom := by
    simp only [col_eq,oneMat,Row.Mat.mm_smul,Row.Mat.mm_one,
      Row.Mat.mm_sub,Row.Mat.sub_mm,Row.Mat.smul_mm]
    simp [f,← Reg.mat_comp]
  have c := carry d (α • oneMat A) σ z ht e (α • oneMat B) f.hom (.of_forall fun i => by
    rw [h,← Row.Mat.mm_assoc,test_col,Row.Mat.zero_mm]; rfl)
  apply (Tight.near _ _).eq_of_vol _ (by simp [vol])
  refine Raw.carry_id.mp ?_
  have j := Raw.Carry.comp (Raw.trans f _).inv c
  rw [f.inv_hom_id] at j
  exact j


omit [BSD.Places F] in
lemma peel {T : G F} (u : SumFrame X C Y) (r : SumFrame B C T)
    (g' : InkMat A T) (h : mat r.fst ◆ g' = g) :
    mat u.fst ◆ col (u.assoc s r) g' = col s g := by
  let s' := u.assoc s r
  have e : s'.inr ≫ u.fst = r.fst ≫ s.inr := by
    apply r.hom_ext' <;> simp [s', SumFrame.assoc_inr]
  rw [col_eq,col_eq,Row.Mat.mm_sub,← Row.Mat.mm_assoc,← Reg.mat_comp,
      ← Reg.mat_comp,e,Reg.mat_comp r.fst,Row.Mat.mm_assoc,h]
  simp [SumFrame.assoc_inl]

variable {s g σ z}

/-- The line trail, with time rescaled by b. -/
def path (D : Stock F) (s : SumFrame A B X) (g : InkMat A B) (b : ℝ) : D.Path X :=
  fun _ z t => line s g D.σ z (b*t)


lemma stem (D : Stock F) (s : SumFrame A B X) (g : InkMat A B) {b : ℝ} (hb : 0 < b) :
    D.Stem (path D s g b) where
  one := ⟨√(share A B * (b*1)^2), .of_forall fun _ _ _ =>
    Real.le_sqrt_of_sq_le (norm ..).le⟩
  rays := by
    refine .of_forall fun n v r => ?_
    unfold path
    constructor
    · rw [mul_zero,zero]
    · intro x y hx hy
      dsimp only
      rw [mul_comm b x,mul_comm b y,line_smul,line_smul,Stage.dist_basis_smul,mul_one]
      rfl
  tight t ht ε hε := by
    have hn := mul_nonneg hb.le ht
    refine ⟨b*t,hn,.of_forall fun n v r => ?_⟩
    unfold path crop
    rw [sup_eq_left.mpr ((shift_le_self (neg_nonpos.mpr hn) _).trans (nonneg _ _ _ _ hn)),
      inf_eq_left.mpr (bound _ _ _ _ hn),dist_self]
    exact hε.le

end Line
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Sync
