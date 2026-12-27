module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.Switch.Bind
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.HeightAPI

/-!
# Elimination for a difference set

Use a Macaulay matrix to cut out Z-Z effectively for closed Z. We
only need a polynomial bound in the input degree; don't optimize.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open Common P2

namespace Seed.Switch

open MvPolynomial

variable {X : Surface} {x : X.Pt} {z : X.I → Qbar}
  {Z W : Set X.Pt} {d e : ℕ}

def Vanish (Z : Set X.Pt) (f : Poly X.I) : Prop :=
  ∀ ⦃x z⦄, x ∈ Z → X.Coords x z → f.eval z = 0

lemma Vanish.subset {f} (h : Vanish Z f) (hle : W ⊆ Z) : Vanish W f :=
  fun _ _ hx => h (hle hx)

lemma separator (hc : Cut X d Z) (hx : x ∉ Z) (hz : X.Coords x z) :
    ∃ f : Poly X.I, f.IsHomogeneous d ∧ Vanish Z f ∧ f.eval z ≠ 0 := by
  obtain ⟨S,hS,he⟩ := hc
  rw [he hz] at hx
  push Not at hx
  obtain ⟨f,hf,hn⟩ := hx
  exact ⟨_, hS f hf, fun _ _ hy hw => (he hw).mp hy f hf, hn⟩

lemma cut_of
    (h : ∀ x z, x ∉ Z → X.Coords x z →
      ∃ f : Poly X.I, f.IsHomogeneous d ∧ Vanish Z f ∧ f.eval z ≠ 0) :
    Cut X d Z := by
  refine ⟨{f | f.IsHomogeneous d ∧ Vanish Z f}, fun _ hf => hf.1,
    fun x z hz => ⟨fun hx _ hf => hf.2 hx hz, fun he => ?_⟩⟩
  by_contra hx
  obtain ⟨_,hh,hv,hn⟩ := h x z hx hz
  exact hn (he _ ⟨hh,hv⟩)

lemma cut_mono (hc : Cut X d Z) (hle : d ≤ e) : Cut X e Z := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hle
  apply cut_of
  intro x z hx hz
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz.ne_zero
  obtain ⟨f,hh,hv,hn⟩ := separator hc hx hz
  refine ⟨_, hh.mul (isHomogeneous_X_pow i n), fun _ _ hy hw => by rw [map_mul, hv hy hw, zero_mul], ?_⟩
  rw [map_mul, map_pow, eval_X]
  exact mul_ne_zero hn (pow_ne_zero _ hi)

lemma cut_inter (hZ : Cut X d Z) (hW : Cut X d W) : Cut X d (Z ∩ W) := by
  apply cut_of
  intro x z hx hz
  by_cases ha : x ∈ Z
  · obtain ⟨_,hh,hv,hn⟩ := separator hW (fun h => hx ⟨ha,h⟩) hz
    exact ⟨_,hh,hv.subset Set.inter_subset_right,hn⟩
  · obtain ⟨_,hh,hv,hn⟩ := separator hZ ha hz
    exact ⟨_,hh,hv.subset Set.inter_subset_left,hn⟩

lemma shift_separator (L : Laws X) (hd : 0 < d) (hc : Cut X d Z)
    {y} (hx : x + y ∉ Z) (hz : X.Coords x z) {w} (hw : X.Coords y w) :
    ∃ f : Poly X.I, f.IsHomogeneous d ∧ ∃ j,
      (pull L f w 1 j).eval z ≠ 0 ∧
      ∀ x' y' z' w', x'+y' ∈ Z → X.Coords x' z' → X.Coords y' w' →
        (pull L f w' 1 j).eval z' = 0 := by
  obtain ⟨v,hv⟩ := X.exists_coords (x+y)
  obtain ⟨f,hh,hf,hn⟩ := separator hc hx hv
  rw [Ne, ← pull_vanish L hh hd hz hw hv one_ne_zero, not_forall] at hn
  obtain ⟨j,hj⟩ := hn
  exact ⟨_,hh,j,hj,fun _ _ _ _ ha hb hc =>
    (pull_vanish L hh hd hb hc (X.coords_spec _) one_ne_zero).mpr
      (hf ha (X.coords_spec _)) _⟩

def fiber (Z : Set X.Pt) (y : X.Pt) : Set X.Pt := {x ∈ Z | x + y ∈ Z}

lemma cut_fiber (L : Laws X) (hd : 0 < d) (hc : Cut X d Z) (y) :
    Cut X (L.d*d) (fiber Z y) := by
  change Cut X _ (Z ∩ {x | x+y ∈ Z})
  apply cut_inter (cut_mono hc (Nat.le_mul_of_pos_left _ L.dpos))
  obtain ⟨w,hw⟩ := X.exists_coords y
  apply cut_of
  intro x z hx hz
  obtain ⟨_,hh,_,hn,h⟩ := shift_separator L hd hc hx hz hw
  exact ⟨_, hom_pull L hh .., fun _ _ ha hb => h _ _ _ _ ha hb hw, hn⟩

variable {ι κ : Type}

/-- Family of forms with coefficient dependence in another homogeneous degree d. -/
def Family (d : ℕ) (f : (ι → Qbar) → Poly κ) : Prop :=
  ∀ m, ∃ p : Poly ι, p.IsHomogeneous d ∧ ∀ w, p.eval w = (f w).coeff m

namespace Family

variable {f g : (ι → Qbar) → Poly κ}

lemma const (p : Poly κ) : Family 0 (fun _ : ι → Qbar => p) :=
  fun m => ⟨_, isHomogeneous_C _ (p.coeff m), fun _ => eval_C ..⟩

lemma zero : Family d (fun _ : ι → Qbar => (0 : Poly κ)) :=
  fun _ => ⟨0, isHomogeneous_zero .., by simp⟩

lemma add (hf : Family d f) (hg : Family d g) : Family d (fun w => f w + g w) := by
  intro m
  obtain ⟨_,hp,h₁⟩ := hf m
  obtain ⟨_,hq,h₂⟩ := hg m
  exact ⟨_, hp.add hq, fun _ => by simp [h₁, h₂]⟩

lemma mul (hf : Family d f) (hg : Family e g) : Family (d+e) (fun w => f w * g w) := by
  classical
  choose p hp hp' using hf
  choose q hq hq' using hg
  intro m
  refine ⟨∑ t ∈ Finset.antidiagonal m, p t.1 * q t.2,
    .sum _ _ _ (fun _ _ => (hp _).mul (hq _)), fun w => ?_⟩
  simp only [map_sum, map_mul, hp', hq', coeff_mul]

lemma const_mul (hf : Family d f) (p : Poly κ) :
    Family d (fun w => p * f w) := by simpa using (const p).mul hf

lemma pow (hf : Family d f) (n : ℕ) : Family (d*n) (fun w => f w ^ n) := by
  induction n with
  | zero => simp; exact const _
  | succ _ ih => simpa only [pow_succ, Nat.mul_succ] using ih.mul hf

variable {α : Type} {s : Finset α} {u : α → (ι → Qbar) → Poly κ}

lemma sum (hu : ∀ i ∈ s, Family d (u i)) : Family d (fun w => ∑ i ∈ s, u i w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact add (hu _ (by simp)) (ih fun j hj => hu j (Finset.mem_insert_of_mem hj))

lemma prod {v : α → ℕ} (hu : ∀ i ∈ s, Family (v i) (u i)) :
    Family (∑ i ∈ s, v i) (fun w => ∏ i ∈ s, u i w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact const _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi, Finset.prod_insert hi]
    exact mul (hu _ (by simp)) (ih fun j hj => hu j (Finset.mem_insert_of_mem hj))

lemma bind {p : Poly α} (hp : p.IsHomogeneous d) {v : (ι → Qbar) → α → Poly κ}
    (hv : ∀ i, Family e (fun w => v w i)) :
    Family (e*d) (fun w => bind₁ (v w) p) := by
  simp only [bind_eq]
  refine sum (u := fun m w => C (p.coeff m) * ∏ i ∈ m.support, v w i ^ m i) ?_
  intro m hm
  apply const_mul
  rw [← hom_iff.mp hp _ (mem_support_iff.mp hm), Finsupp.degree_apply, Finset.mul_sum]
  exact prod (u := fun i w => v w i ^ m i) fun i _ => (hv i).pow _

end Family

lemma family_pull (L : Laws X) {f : Poly X.I} (hf : f.IsHomogeneous d) (a j) :
    Family (L.e*d) (fun w => pull L f w a j) := by
  apply Family.const_mul
  apply Family.bind hf
  intro i m
  obtain ⟨_,hh,_,_,he⟩ := L.coeff j i m
  exact ⟨_,hh,fun w => (he w).symm⟩

/-- Columns that can be produced at parameter w by families vanishing
on pairs (x,y) with x,x+y in Z. -/
def Column (Z : Set X.Pt) (w : X.I → Qbar) (r d : ℕ) (p : Poly X.I) : Prop :=
  ∃ f : (X.I → Qbar) → Poly X.I, Family r f ∧ f w = p ∧
    (∀ v, (f v).IsHomogeneous d) ∧
    ∀ y v, X.Coords y v → Vanish (fiber Z y) (f v)

variable {r : ℕ} {w : X.I → Qbar} {p q : Poly X.I}

namespace Column

lemma hom (h : Column Z w r d p) : p.IsHomogeneous d := by
  obtain ⟨_,_,rfl,h,_⟩ := h
  exact h _

lemma zero : Column Z w r d 0 :=
  ⟨_,.zero,rfl,fun _ => isHomogeneous_zero ..,fun _ _ _ _ _ _ _ => map_zero _⟩

lemma add (hp : Column Z w r d p) (hq : Column Z w r d q) :
    Column Z w r d (p+q) := by
  obtain ⟨_,hf,rfl,h₁,h₂⟩ := hp
  obtain ⟨_,hg,rfl,h₃,h₄⟩ := hq
  exact ⟨_,hf.add hg,rfl,fun v => (h₁ v).add (h₃ v),fun _ _ hv _ _ hx hz => by
    rw [map_add, h₂ _ _ hv hx hz, h₄ _ _ hv hx hz, add_zero]⟩

lemma mul (hp : p.IsHomogeneous d) (hq : Column Z w r e q) :
    Column Z w r (d+e) (p*q) := by
  obtain ⟨_,hf,rfl,h₁,h₂⟩ := hq
  exact ⟨_,hf.const_mul p,rfl,fun v => hp.mul (h₁ v),fun _ _ hv _ _ hx hz => by
    rw [map_mul, h₂ _ _ hv hx hz, mul_zero]⟩

lemma smul (hp : Column Z w r d p) (a : Qbar) : Column Z w r d (a • p) := by
  simpa [smul_eq_C_mul] using mul (isHomogeneous_C _ a) hp

lemma of_vanish (hw : w ≠ 0) (hh : p.IsHomogeneous d) (hp : Vanish Z p) :
    Column Z w r d p := by
  obtain ⟨i, hi : w _ ≠ 0⟩ := Function.ne_iff.mp hw
  let g : Poly X.I := C ((w i ^ r)⁻¹) * MvPolynomial.X i ^ r
  have hg : g.IsHomogeneous r := (isHomogeneous_X_pow ..).C_mul _
  have hw' : g.eval w = 1 := by
    dsimp [g]; rw [map_mul, eval_C, map_pow, eval_X, inv_mul_cancel₀ (pow_ne_zero _ hi)]
  refine ⟨fun v => C (g.eval v) * p, ?_, by simp only [hw', map_one, one_mul],
    fun v => hh.C_mul _,fun _ _ _ _ _ hx hz => by rw [map_mul, hp hx.1 hz, mul_zero]⟩
  intro m
  exact ⟨_,hg.C_mul (p.coeff m),fun _ => by rw [map_mul, eval_C, coeff_C_mul, mul_comm]⟩

lemma of_macaulay {D} (hd : 0 < d) (hD : Fintype.card X.I * d ≤ D)
    (hne : ∀ z, z ≠ 0 → ∃ n q, (n ≤ d ∧ Column Z w r n q) ∧ q.eval z ≠ 0)
    (hp : p.IsHomogeneous D) :
    Column Z w r D p := by
  have h := macaulay (S := fun n q => n ≤ d ∧ Column Z w r n q)
    hd hD (fun _ _ h => ⟨h.2.hom,h.1⟩) hne (show p ∈ homogeneousSubmodule _ _ _ from hp)
  refine Submodule.span_induction (p := fun q _ => Column Z w r D q) ?_ zero
    (fun _ _ _ _ => add) (fun a _ _ h => h.smul a) h
  rintro _ ⟨n,q,⟨_,hq⟩,m,he,rfl⟩
  rw [← he]
  exact mul (hom_monomial rfl 1) hq

end Column

def diffSet (Z : Set X.Pt) : Set X.Pt :=
  {y | (fiber Z y).Nonempty}

lemma equations_vanish (E : Equations X) (hp : p ∈ E.set) : Vanish Z p :=
  fun _ _ _ hz => (E.locus hz.ne_zero).mpr ⟨_,hz⟩ p hp

lemma columns_full (E : Equations X) (L : Laws X) (hd : 0 < d) (hc : Cut X d Z)
    {y} (hy : y ∉ diffSet Z) (hw : X.Coords y w)
    {D} (hD : Fintype.card X.I * (E.d + L.d*d) ≤ D) (hp : p.IsHomogeneous D) :
    Column Z w (L.e*d) D p := by
  refine Column.of_macaulay (by have := E.pos; omega) hD ?_ hp
  intro z hz
  by_cases hz' : ∃ x ∈ Z, X.Coords x z
  · obtain ⟨x,hx,hz⟩ := hz'
    obtain ⟨f,hh,j,hn,hf⟩ := shift_separator L hd hc
      (fun he : x+y ∈ Z => hy ⟨x,hx,he⟩) hz hw
    refine ⟨L.d*d, _, ⟨by omega, ?_⟩, hn⟩
    exact ⟨_, family_pull L hh 1 j, rfl, fun _ => hom_pull L hh ..,
      fun _ _ hv _ _ hx hz => hf _ _ _ _ hx.2 hz hv⟩
  by_cases hz'' : ∃ x, X.Coords x z
  · obtain ⟨_,hx⟩ := hz''
    obtain ⟨_,hh,hf,hn⟩ := separator hc (fun h => hz' ⟨_,h,hx⟩) hx
    exact ⟨_, _, ⟨(Nat.le_mul_of_pos_left _ L.dpos).trans (Nat.le_add_left ..),
      .of_vanish hw.ne_zero hh hf⟩, hn⟩
  rw [← E.locus hz] at hz''
  push Not at hz''
  obtain ⟨_,hf,hn⟩ := hz''
  exact ⟨E.d, _, ⟨by omega, .of_vanish hw.ne_zero (E.hom hf) (equations_vanish E hf)⟩, hn⟩

lemma hom_det [Fintype κ] [DecidableEq κ] {M : Matrix κ κ (Poly ι)}
    (h : ∀ i j, (M i j).IsHomogeneous r) :
    M.det.IsHomogeneous (Fintype.card κ * r) := by
  rw [Matrix.det_apply']
  apply IsHomogeneous.sum
  intro σ _
  rw [← map_intCast (C (R := Qbar))]
  apply IsHomogeneous.C_mul
  rw [show Fintype.card κ * r = ∑ _ : κ, r by simp]
  exact .prod _ _ _ fun _ _ => h _ _

lemma eval_sum (hp : p.IsHomogeneous d) (z : X.I → Qbar) :
    ∑ m : Index X.I d, (monomial m.1 1).eval z * p.coeff m.1 = p.eval z :=
  calc
    _ = (form (fun m : Index X.I d => p.coeff m.1)).eval z := by
      rw [form_apply, map_sum]
      exact Finset.sum_congr rfl fun m _ => by
        rw [eval_monomial, eval_monomial, one_mul, mul_comm]
    _ = _ := by rw [form_coeff hp]

lemma det_zero [DecidableEq (Index X.I d)]
    {M : Matrix (Index X.I d) (Index X.I d) Qbar} (hz : z ≠ 0)
    (h : ∀ j, ∃ f : Poly X.I, f.IsHomogeneous d ∧ f.eval z = 0 ∧
      ∀ i, M i j = f.coeff i.1) :
    M.det = 0 := by
  rw [← Matrix.exists_vecMul_eq_zero_iff]
  refine ⟨fun i => (monomial i.1 1).eval z, ?_, funext fun j => ?_⟩
  · intro he
    have ht (i : Index X.I d) : (monomial i.1 1).eval z = 0 := congrFun he i
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
    have hh := eval_sum (isHomogeneous_X_pow i d) z
    simp only [ht, zero_mul, Finset.sum_const_zero, map_pow, eval_X] at hh
    exact pow_ne_zero d hi hh.symm
  · obtain ⟨_,hf,hz',hf'⟩ := h j
    change ∑ i, (monomial i.1 1).eval z * M i j = 0
    simp only [hf', eval_sum hf, hz']

lemma eliminate
    (h : ∀ m : Index X.I d, Column Z w r d (monomial m.1 1)) :
    ∃ f : Poly X.I, f.IsHomogeneous (Fintype.card (Index X.I d) * r) ∧
      Vanish (diffSet Z) f ∧ f.eval w ≠ 0 := by
  classical
  choose q hq hw hh hv using h
  choose c hc he using fun (i j : Index X.I d) => hq j i.1
  let M := Matrix.of c
  have hM (i j v) : (eval v).mapMatrix M i j = (q j v).coeff i.1 := he i j v
  refine ⟨M.det, hom_det hc, fun y v hy hy' => ?_, ?_⟩
  · obtain ⟨x,hx⟩ := hy
    obtain ⟨z,hz⟩ := X.exists_coords x
    rw [RingHom.map_det]
    exact det_zero hz.ne_zero fun j =>
      ⟨_,hh j v,hv j y v hy' hx hz,fun i => hM i j v⟩
  · have hw' : (eval w).mapMatrix M = 1 := by
      ext i j
      rw [hM, hw, coeff_monomial, Matrix.one_apply]
      by_cases h : i = j
      · simp [h]
      · rw [_root_.ite_eq_right (mt Subtype.ext (Ne.symm h)), _root_.ite_eq_right h]
    rw [RingHom.map_det, hw', Matrix.det_one]
    exact one_ne_zero

def diffDeg (E : Equations X) (L : Laws X) (d : ℕ) :=
  (Fintype.card X.I * (E.d + L.d*d) + 1) ^ Fintype.card X.I * (L.e*d) + 1

lemma cut_diffSet (E : Equations X) (L : Laws X)
    (hd : 0 < d) (hc : Cut X d Z) : Cut X (diffDeg E L d) (diffSet Z) := by
  unfold diffDeg
  refine cut_mono (cut_of ?_) ((Nat.mul_le_mul_right _ (Index.card_le _)).trans
    (Nat.le_succ _))
  intro y w hy hw
  exact eliminate fun m =>
    columns_full E L hd hc hy hw le_rfl (hom_monomial m.2 1)

end Seed.Switch
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
