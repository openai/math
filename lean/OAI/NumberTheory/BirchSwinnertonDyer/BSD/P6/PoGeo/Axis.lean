module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Sheet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Seed.Trivial
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.PlumeOps

/-!
# Marker axis

Unimodular adaptation preserving a fixed axis. Applying
the marker rule with an appended unit.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo
open Plate Module Filter
open scoped TensorProduct Topology

open Matrix Ad.Door Common.TruncPath POend Middle ExtQ

variable {V : Type} [AddCommGroup V] [Module ℚ V]
variable {L : Latch} {t : Tip L.U} {a : Arc t.base L.one}

namespace Axis

variable {ι : Type} {e : ι} {R : Type} [Semiring R]

/-- Both row and column fixed. -/
structure Fix (e : ι) (A : Matrix ι ι R) : Prop where
  diag : A e e = 1
  row : ∀ j, j ≠ e → A e j = 0
  col : ∀ j, j ≠ e → A j e = 0

lemma Fix.map [Fintype ι] [DecidableEq ι] {A : Matrix ι ι R} (ha : Fix e A)
    {S : Type} [Semiring S] (f : R →+* S) : Fix e (f.mapMatrix A) := by
  constructor
  · simp [ha.diag]
  · intro j hj; simp [ha.row j hj]
  · intro j hj; simp [ha.col j hj]

section

variable [Fintype ι] {A B : Matrix ι ι R}

lemma Fix.mul_row (ha : Fix e A) (B : Matrix ι ι R) (j) :
    (A * B) e j = B e j := by
  rw [mul_apply, Finset.sum_eq_single_of_mem e (Finset.mem_univ _), ha.diag, one_mul]
  intro k _ hk; rw [ha.row k hk, zero_mul]

lemma Fix.mul_col (ha : Fix e A) (hb : ∀ j, j ≠ e → B j e = 0)
    (i) (hi : i ≠ e) : (A * B) i e = 0 := by
  rw [mul_apply, Finset.sum_eq_single_of_mem e (Finset.mem_univ _), ha.col i hi, zero_mul]
  intro k _ hk; rw [hb k hk, mul_zero]

lemma Fix.mul (ha : Fix e A) (hb : Fix e B) : Fix e (A*B) :=
  ⟨(ha.mul_row _ _).trans hb.diag,
    fun j hj ↦ (ha.mul_row _ _).trans (hb.row j hj),
    ha.mul_col hb.col⟩

lemma Fix.isolated {A B : Matrix ι ι ℂ} (ha : Fix e A) (hb : Isolated e B) :
    Isolated e (A * B) :=
  ⟨by rw [ha.mul_row,hb.diag],
    fun j hj ↦ (ha.mul_row _ _).trans (hb.row j hj),
    ha.mul_col hb.col⟩

end

abbrev Away (e : ι) := {i // i ≠ e}

/-- Discarding the distinguished coordinate. -/
def cut (e : ι) : (ι → R) →ₗ[R] (Away e → R) := BC.select _ Subtype.val

lemma ext {x y : ι → R} (h : x e = y e) (h' : cut e x = cut e y) : x = y := by
  funext i
  by_cases hi : i = e
  · rwa [hi]
  exact congrFun h' ⟨i,hi⟩

variable [DecidableEq ι]

/-- Adjoin identity on axis e. -/
def add (A : Matrix (Away e) (Away e) R) : Matrix ι ι R :=
  Matrix.of fun i j ↦
    if hi : i ≠ e then if hj : j ≠ e then A ⟨i,hi⟩ ⟨j,hj⟩ else 0
    else if j = e then 1 else 0

lemma fix_add (A : Matrix (Away e) (Away e) R) : Fix e (add A) :=
  ⟨by simp [add], fun j h ↦ by simp [add,h], fun i h ↦ by simp [add,h]⟩

section
variable [Fintype ι]

lemma add_vec (A : Matrix (Away e) (Away e) R) (x : ι → R) :
    (add A *ᵥ x) e = x e := by
  simp [mulVec, dotProduct, add]

lemma cut_vec (A : Matrix (Away e) (Away e) R) (x : ι → R) :
    cut e (add A *ᵥ x) = A *ᵥ cut e x := by
  ext i
  simp only [cut, BC.select_apply, mulVec, dotProduct]
  rw [Fintype.sum_eq_add_sum_subtype_ne _ e, (fix_add A).col _ i.property, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [add,i.property,j.property]

lemma add_inverse {A B : Matrix (Away e) (Away e) R} (h : A * B = 1) :
    add A * add B = 1 := by
  apply mulVec_injective
  funext x
  rw [one_mulVec, ← mulVec_mulVec]
  exact ext (e := e) (by rw [add_vec,add_vec])
    (by rw [cut_vec,cut_vec,mulVec_mulVec,h,one_mulVec])

def extend (b : Rotor (Away e)) : Rotor ι where
  mat := add b.mat
  inv := add b.inv
  mat_inv := add_inverse b.mat_inv
  inv_mat := add_inverse b.inv_mat

lemma extend_write (b : Rotor (Away e)) :
    (extend b).write ℚ = add (b.write ℚ) := by
  ext i j
  rw [Rotor.write_apply]
  simp only [extend, add, of_apply, Rotor.write_apply]
  split_ifs <;> simp

end

/-- Reinsert a zero axis. -/
def pad (e : ι) : (Away e → R) →ₗ[R] (ι → R) where
  toFun x i := if hi : i ≠ e then x ⟨i,hi⟩ else 0
  map_add' := by intros; ext; simp; split <;> simp
  map_smul' := by intros; ext; simp

lemma decomp (e : ι) (x : ι → R) :
    x = pad e (cut e x) + x e • Pi.single e 1 := by
  ext i
  by_cases hi : i = e <;> simp [pad,cut,BC.select_apply,hi]

section

variable {P : Submodule ℚ (ι → ℚ)}

lemma mem_off (h : ∀ x ∈ P, x e = 0) (x : ι → ℚ) :
    x ∈ P ↔ x e = 0 ∧ cut e x ∈ P.comap (pad e) := by
  by_cases he : x e = 0
  · have : pad e (cut e x) = x := by simpa [he] using (decomp e x).symm
    simp [he,this]
  · exact ⟨fun hx ↦ (he (h x hx)).elim, fun hx ↦ (he hx.1).elim⟩

lemma mem_on (h : Pi.single e 1 ∈ P) (x : ι → ℚ) :
    x ∈ P ↔ cut e x ∈ P.comap (pad e) := by
  conv_lhs => rw [decomp e x]
  exact P.add_mem_iff_left (P.smul_mem _ h)

end

private def axes (S : Finset (Away e)) : Finset ι := S.image Subtype.val

private lemma axes_ne (S : Finset (Away e)) : e ∉ axes S := by
  rintro h
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
  exact i.property hi

private lemma mem_axes (S : Finset (Away e)) (i : Away e) : i.val ∈ axes S ↔ i ∈ S :=
  by simp [axes, Subtype.val_injective.eq_iff]

private lemma on_axes (S : Finset (Away e)) (x : ι → R) :
    Split.On (axes S) x ↔ x e = 0 ∧ Split.On S (cut e x) := by
  constructor
  · exact fun h ↦ ⟨h (axes_ne _), fun i hi ↦ h (mt (mem_axes S i).mp hi)⟩
  · rintro ⟨he,h⟩ i hi
    by_cases hne : i = e
    · rwa [hne]
    exact h (mt (mem_axes S ⟨i,hne⟩).mpr hi)

private lemma on_axes_insert (S : Finset (Away e)) (x : ι → R) :
    Split.On (insert e (axes S)) x ↔ Split.On S (cut e x) := by
  constructor
  · intro h i hi
    change x i.val = 0
    exact h (by simp [i.property,mem_axes,hi])
  · intro h i hi
    simp only [Finset.mem_insert, not_or] at hi
    exact h (mt (mem_axes S ⟨i,hi.1⟩).mpr hi.2)

lemma adapt [Fintype ι] (K L : Submodule ℚ (ι → ℚ)) (h : K ≤ L)
    (hk : ∀ x ∈ K, x e = 0) (hl : Pi.single e 1 ∈ L) :
    ∃ (s : Split ι) (b : Rotor ι), e ∈ s.V ∧ Fix e b.mat ∧ Fix e b.inv ∧
      (∀ x, b.write ℚ *ᵥ x ∈ K ↔ Split.On s.K x) ∧
      (∀ x, b.write ℚ *ᵥ x ∈ L ↔ Split.On s.L x) := by
  obtain ⟨s,b,hK,hL⟩ := adapted_basis (K.comap (pad e)) (L.comap (pad e))
    (Submodule.comap_mono h)
  have hsub : axes s.K ⊆ insert e (axes s.L) :=
    (Finset.image_subset_image s.sub).trans (Finset.subset_insert ..)
  refine ⟨⟨_,_,hsub⟩, extend b, Split.is_middle _ |>.mpr ⟨Finset.mem_insert_self ..,
    axes_ne _⟩, fix_add _, fix_add _, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [mem_off hk, extend_write, add_vec, cut_vec, hK]
    exact (on_axes ..).symm
  · rw [mem_on hl, extend_write, cut_vec, hL]
    exact (on_axes_insert ..).symm

end Axis

open Axis Sheet

/-- Marker bridge, with a dummy axis already present. -/
lemma marker_axis (H : Principle) (X : Leaf V) (hd : 1 < finrank ℚ V) (hm : X.mono = 1)
    (r : Program L t a X) (ht : r.far 0 = ⊤) (hb : r.far 1 = ⊥)
    (e : r.d.I)
    (he : Pi.single e 1 ∈ r.compile.dom)
    (p : V →ₗ[ℚ] ℚ) (hk : ∀ x, p (r.compile.send x) = x e)
    (hg : ∀ g, Fix e (r.d.gal g))
    (hi : ∀ p, Isolated e (r.d.g p)) :
    ∃ x, x ≠ 0 ∧ (p.baseChange ℚ_[2]) x = 0 ∧ ∀ᶠ g in 𝓝 1, X.gal g x = x := by
  obtain ⟨s,b,he,hmx,hinv,hK,hL⟩ := adapt
    (r.compile.dom ⊓ (⊥ : Submodule ℚ V).comap r.compile.send) r.compile.dom inf_le_left
    (fun x hx ↦ by rw [← hk x, show r.compile.send x = 0 from hx.2,map_zero]) he
  have hp := r.compile.full_of_hits ((r.far_compile 0).trans ht)
  obtain ⟨f,h⟩ := of_adapted hm hp X.stable_bot hK hL
  have hcard : 1 < Fintype.card s.V := by
    rwa [(LinearEquiv.ofBijective f ⟨LinearMap.ker_eq_bot.mp h.ker,h.surj⟩).finrank_eq,
      finrank_fintype_fun_eq_card] at hd
  let v : s.V := ⟨e,he⟩
  have ef : (LinearMap.proj v).comp f = p := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,hx,rfl⟩ := (show y ∈ r.compile.dom.map r.compile.send from hp.ge trivial)
    rw [hk,LinearMap.comp_apply,h.calc_drop _ hx]
    change (b.read ℚ *ᵥ x) e = _
    have hr : Fix e (b.read ℚ) := hinv.map _
    rw [mulVec,dotProduct,Finset.sum_eq_single_of_mem e (Finset.mem_univ _),hr.diag,one_mul]
    intro i _ nei; rw [hr.row i nei,zero_mul]
  suffices m : Marker r.d b s v by
    obtain ⟨z,nz,ax,hz⟩ := (H h.steady).marker m
    obtain ⟨x,rfl⟩ := out_surj ℚ_[2] h.surj z
    refine ⟨x,fun e ↦ nz (by rw [e,map_zero]),?_,(eventually_sub L).mpr ?_⟩
    · rw [← ef, LinearMap.baseChange_comp]
      simpa [out,BC.col_apply,BC.row] using ax
    · filter_upwards [hz,h.gal] with g hfix hr
      exact h.injective _ ((hr.2 x).trans hfix)
  constructor
  · exact Fintype.exists_ne_of_one_lt_card hcard v
  · filter_upwards with g u
    have hspin : Fix e (gal₂ r.d b g) :=
      ((hinv.map _).mul ((hg g).map _)).mul (hmx.map _)
    by_cases hu : u = v
    · subst u
      rw [one_apply_eq]
      exact ⟨hspin.diag,hspin.diag⟩
    · have hu' : u.val ≠ e := fun he ↦ hu (Subtype.ext he)
      rw [one_apply_ne hu, one_apply_ne (Ne.symm hu)]
      exact ⟨hspin.row _ hu', hspin.col _ hu'⟩
  · exact fun p ↦ (hinv.map _).isolated (hi p)
  · intro x
    rw [h.hit, r.far_compile, ht]
    obtain ⟨y,rfl⟩ := out_surj ℂ h.surj x
    exact ⟨y,trivial,rfl⟩
  · intro x hx
    rw [h.hit, r.far_compile, hb] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    rw [show y = 0 from hy,map_zero]

/-- Distinguished unit entry in a program. -/
def UnitEntry {X : Leaf ℚ} (r : Program L t a X) : Prop :=
  r.p.dom = ⊤ ∧
  ∃ j : r.d.J, ∃ i : r.d.ι j,
    (∀ x, r.p.send x = x j i) ∧
    (∀ k, k = i) ∧
    (∀ g, (r.d.seed j).gal g i i = 1) ∧
    ∀ p, ‖(r.d.seed j).frame p i i‖ = 1

lemma axes_batch (d : Batch L t a)
    (j : d.J) (i : d.ι j) (hs : ∀ k, k = i)
    (hg : ∀ g, (d.seed j).gal g i i = 1)
    (hi : ∀ p, ‖(d.seed j).frame p i i‖ = 1) :
    (∀ g, Fix ⟨j,i⟩ (d.gal g)) ∧ ∀ p, Isolated ⟨j,i⟩ (d.g p) := by
  have ne {u : d.J} {k : d.ι u} (h : (⟨u,k⟩ : d.I) ≠ ⟨j,i⟩) : u ≠ j := by
    rintro rfl
    exact h (by rw [hs k])
  constructor
  · intro g
    rw [Batch.gal_apply]
    constructor
    · rw [blockDiagonal'_apply_eq]; exact hg _
    · rintro ⟨u,k⟩ h
      exact blockDiagonal'_apply_ne _ _ _ (ne h).symm
    · rintro ⟨u,k⟩ h
      exact blockDiagonal'_apply_ne _ _ _ (ne h)
  · intro p
    rw [Batch.g]
    constructor
    · rw [blockDiagonal'_apply_eq]; exact hi _
    · rintro ⟨u,k⟩ h
      exact blockDiagonal'_apply_ne _ _ _ (ne h).symm
    · rintro ⟨u,k⟩ h
      exact blockDiagonal'_apply_ne _ _ _ (ne h)

def Good {X : Leaf V} (r : Program L t a X) : Prop :=
  X.mono = 1 ∧ r.far 0 = ⊤ ∧ r.far 1 = ⊥

variable (L t a) in
private structure Stage where
  W : Type
  [add : AddCommGroup W]
  [mod : Module ℚ W]
  [fin : FiniteDimensional ℚ W]
  X : Leaf W
  p : Program L t a X
  good : Good p

private def pair (x y : Stage L t a) : Bool → Stage L t a := Bool.rec x y

attribute [local instance] Stage.add Stage.mod Stage.fin

lemma marker_zip (H : Principle)
    [FiniteDimensional ℚ V] [Nontrivial V]
    {F : Leaf V} {Y : Leaf ℚ}
    (B : Program L t a F) (C : Program L t a Y)
    (hB : Good B) (hC : Good C) (hu : UnitEntry C) :
    ∃ x, x ≠ 0 ∧ ∀ᶠ g in 𝓝 1, F.gal g x = x := by
  let Z : Bool → Stage L t a := pair ⟨V,F,B,hB⟩ ⟨ℚ,Y,C,hC⟩
  let X := fun b ↦ (Z b).X
  let r := fun b ↦ (Z b).p
  have h : ∀ b, Good (r b) := fun b ↦ (Z b).good
  let p : (∀ b, (Z b).W) →ₗ[ℚ] ℚ := (LinearMap.proj true : _ →ₗ[ℚ] (Z true).W)
  suffices ∃ x, x ≠ 0 ∧ (p.baseChange ℚ_[2]) x = 0 ∧
      ∀ᶠ g in 𝓝 1, (Leaf.pi X).gal g x = x by
    obtain ⟨x,nz,ax,hx⟩ := this
    refine ⟨((LinearMap.proj false).baseChange ℚ_[2]) x, fun e ↦ nz ?_, ?_⟩
    · refine BC.proj_ext ?_
      rintro (_|_) <;> rw [map_zero]
      exact e
      exact ax
    · filter_upwards [hx] with g hg
      exact (Leaf.pi_gal X g x false).symm.trans (by rw [hg])
  obtain ⟨hd,j,i,hsend,h1,hg,hi⟩ := hu
  obtain ⟨h2,h3⟩ := axes_batch (Program.zip r).d ⟨true,j⟩ i h1 hg hi
  refine marker_axis H (Leaf.pi X) ?_ ?_ (Program.zip r) ?_ ?_ _ ?_ p ?_ h2 h3
  · rw [finrank_pi_fintype, Fintype.sum_bool]
    change 1 < finrank ℚ ℚ + finrank ℚ V
    simpa using (Module.finrank_pos : 0 < finrank ℚ V)
  · apply LinearMap.ext; intro x; funext b
    rw [Leaf.pi_mono, (h b).1]
    rfl
  · rw [Program.far_zip]
    apply top_unique
    intro x _
    rw [Leaf.mem_pack]
    intro b
    rw [(h b).2.1]
    trivial
  · rw [Program.far_zip]
    apply bot_unique
    intro x hx
    rw [Leaf.mem_pack] at hx
    apply BC.proj_ext
    intro b
    simpa [(h b).2.2] using hx b
  · rw [Program.compile_dom, Submodule.mem_comap]
    apply (Program.zip_dom _ _).mpr
    rintro (_|_)
    · convert (r false).p.dom.zero_mem using 1
      ext k l
      change (Pi.single ⟨⟨true,j⟩,i⟩ 1 : (Program.zip r).d.I → ℚ) ⟨⟨false,k⟩,l⟩ = 0
      exact Pi.single_eq_of_ne (by
        intro he
        have : false = true := congrArg (fun z ↦ z.1.1) he
        contradiction) _
    · exact hd.ge trivial
  · intro x
    rw [Program.compile_send]
    exact (Program.zip_send r _ true).trans (hsend _)

lemma dummy (L : Latch) (t : Tip L.U) (a : Arc t.base L.one) :
    ∃ X : Leaf ℚ, ∃ r : Program L t a X, Good r ∧ UnitEntry r := by
  let S := Seed.trivial L t a
  let X : Leaf ℚ := ⟨1,fun _ ↦ 1⟩
  have hm : S.M t.turn = 1 := rfl
  have hg (g) : S.gal g = 1 := rfl
  have hf : S.leaf.Hom X (LinearMap.proj ()) := by
    constructor
    · intro x
      simp [X,Seed.leaf_mono,hm]
    · apply Eventually.of_forall
      intro g x
      have : S.leaf.gal g x = x := by
        apply (BC.col ℚ ℚ_[2] Unit).injective
        rw [Seed.leaf, Leaf.col_gal_mat, hg]
        simp
      rw [this]
      rfl
  have ht : S.far 0 = ⊤ := by
    ext
    simp [S,Seed.mem_far, Seed.trivial_limit]
  have hb : S.far 1 = ⊥ := by
    ext
    simp [S,Seed.mem_far, Seed.trivial_limit]
  refine ⟨X,(Program.single S (Seed.trivial_generates ..) Quill.id).thenPipe hf.pipe,
    ⟨rfl, ?_, ?_⟩, ?_, (), (), fun _ ↦ rfl, fun _ ↦ rfl, ?_, ?_⟩
  · rw [Program.far_thenPipe, Program.far_single, ht]
    exact hf.pipe.full_iff.mp (hf.pipe_full (LinearMap.proj_surjective _))
  · rw [Program.far_thenPipe, Program.far_single, hb, Pipe.hits_bot]
  · exact top_inf_eq _
  · intro g; change S.gal g () () = 1; simp [hg]
  · intro p
    change ‖S.frame p () ()‖ = 1
    have hB : S.BC = 1 := by simp [VHS.System.BC, show S.B = 1 from rfl]
    have h := (S.ortho p).pairing
    rw [hB,mul_one] at h
    have h2 := congrArg (fun A ↦ ‖A () ()‖) h
    simp [mul_apply,VHS.signature,show S.w = 0 from rfl] at h2
    nlinarith [norm_nonneg (S.frame p () ())]

/-- Middle criteria imply the needed endgame goal in the program language. -/
theorem from_middle (H : Principle) : POendGoal where
  rational X r i h :=
    kernel_exists H (by rfl) (r.compile.full_of_hits ((r.far_compile i).trans h))
  propagate := propagate H
  beacon {L} {t} {a} {_} _ _ _ _ X hm r h h' := by
    obtain ⟨Y,s,hs,hu⟩ := dummy L t a
    exact marker_zip H r s ⟨hm,h,h'⟩ hs hu

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo
