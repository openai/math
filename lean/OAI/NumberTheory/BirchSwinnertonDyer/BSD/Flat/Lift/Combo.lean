module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.LiftDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Words

/-!
Additive budgeting for combinations modulo integers.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift

open Filter

variable {I J L K : Type} [Field K] {a b c r s d : ℝ}
variable {u v : I → K} {S T : (I → K) → Prop}

/-! ### Errors -/

lemma Small.mono (h : Small a u) (e : a ≤ b) : Small b u := fun i σ ↦ (h i σ).trans e

lemma small_zero : Small 0 (0 : I → K) := fun i σ ↦ by simp

lemma Small.add (h : Small a u) (g : Small b v) : Small (a+b) (u+v) := by
  intro i σ
  simpa using (norm_add_le _ _).trans (add_le_add (h i σ) (g i σ))

lemma Small.neg (h : Small a u) : Small a (-u) := fun i σ ↦ by simpa using h i σ

lemma Small.sum [Fintype J] {u : J → I → K} {a : J → ℝ} (h : ∀ j, Small (a j) (u j)) :
    Small (∑ j, a j) (∑ j, u j) := by
  intro i σ
  rw [Finset.sum_apply, map_sum]
  exact norm_sum_le_of_le _ (fun j _ ↦ h j i σ)

lemma bound_mul {x y : K} {σ : K →+* ℂ} (hx : ‖σ x‖ ≤ a) (hy : ‖σ y‖ ≤ b) :
    ‖σ (x*y)‖ ≤ a*b := by
  rw [map_mul, norm_mul]
  exact mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)

lemma Small.smul (h : Small a u) {x : K} (g : ∀ σ : K →+* ℂ, ‖σ x‖ ≤ b) :
    Small (b*a) (x • u) := fun i σ ↦ bound_mul (g σ) (h i σ)

lemma whole_zero : Whole (0 : I → K) := fun _ ↦ isIntegral_zero

lemma Whole.add (h : Whole u) (g : Whole v) : Whole (u+v) := fun i ↦ (h i).add (g i)

lemma Whole.sub (h : Whole u) (g : Whole v) : Whole (u-v) := fun i ↦ (h i).sub (g i)

lemma Whole.neg (h : Whole u) : Whole (-u) := fun i ↦ (h i).neg

lemma Whole.smul (h : Whole u) {x : K} (hx : IsIntegral ℤ x) : Whole (x • u) := fun i ↦ hx.mul (h i)

lemma Whole.sum [Fintype J] {u : J → I → K} (h : ∀ j, Whole (u j)) :
    Whole (∑ j, u j) := by
  intro i
  rw [Finset.sum_apply]
  exact IsIntegral.sum _ (fun j _ ↦ h j i)

lemma Whole.torus (h : Whole u) : Torus 0 u := ⟨0, by simpa, small_zero⟩

lemma Small.torus (h : Small a u) : Torus a u := ⟨_, by simpa using whole_zero, h⟩

lemma torus_zero : Torus 0 (0 : I → K) := whole_zero.torus

lemma Torus.mono (h : Torus a u) (e : a ≤ b) : Torus b u :=
  let ⟨_,hw,hs⟩ := h
  ⟨_,hw,hs.mono e⟩

lemma Torus.add (h : Torus a u) (g : Torus b v) : Torus (a+b) (u+v) :=
  let ⟨_,hw,hs⟩ := h
  let ⟨_,gw,gs⟩ := g
  ⟨_, by rw [add_sub_add_comm]; exact hw.add gw, hs.add gs⟩

lemma Torus.sum [Fintype J] {u : J → I → K} {a : J → ℝ} (h : ∀ j, Torus (a j) (u j)) :
    Torus (∑ j, a j) (∑ j, u j) := by
  choose v hw hs using h
  exact ⟨_, by rw [← Finset.sum_sub_distrib]; exact Whole.sum hw, Small.sum hs⟩

/-! ### Combinations -/

lemma Combo.mono (h : Combo S a r u) (e : a ≤ b) (f : r ≤ s) : Combo S b s u :=
  let ⟨_,w,_,ha,hm,hr⟩ := h
  ⟨_,w,_,ha.trans e,hm,hr.mono f⟩

lemma Combo.mp (h : Combo S a r u) (m : ∀ x, S x → T x) : Combo T a r u :=
  let ⟨_,w,_,ha,hm,hr⟩ := h
  ⟨_,w,_,ha,fun j ↦ m _ (hm j),hr⟩

lemma Combo.term (h : S u) : Combo S 1 0 u :=
  ⟨Unit, inferInstance, fun _ ↦ u, by simp, fun _ ↦ h, by simpa using torus_zero⟩

lemma Torus.combo (h : Torus r u) : Combo S 0 r u :=
  ⟨Empty, inferInstance, Empty.elim, by simp, fun j ↦ j.elim, by simpa⟩

lemma Combo.zero : Combo S 0 0 0 := torus_zero.combo

lemma Combo.add (h : Combo S a r u) (g : Combo S b s v) : Combo S (a+b) (r+s) (u+v) := by
  obtain ⟨X, _, f, ha, hm, hr⟩ := h
  obtain ⟨Y, _, e, gb, gm, gs⟩ := g
  exact ⟨X ⊕ Y, inferInstance, Sum.elim f e, by simpa using add_le_add ha gb,
    Sum.forall.mpr ⟨hm,gm⟩, by rw [Fintype.sum_sum_type, add_sub_add_comm]; exact hr.add gs⟩

lemma Combo.of_sub (h : Combo S a r u) (e : Torus s (v-u)) : Combo S a (s+r) v := by
  simpa using e.combo.add h

lemma Combo.sum [Fintype J] {a r : J → ℝ} {u : J → I → K}
    (h : ∀ j, Combo S (a j) (r j) (u j)) :
    Combo S (∑ j, a j) (∑ j, r j) (∑ j, u j) := by
  classical
  induction (Finset.univ : Finset J) using Finset.induction_on with
  | empty => simpa using Combo.zero
  | @insert j _ hn ih =>
    simp only [Finset.sum_insert hn]
    exact (h j).add ih

lemma Combo.sum_const [Fintype J] {u : J → I → K} (h : ∀ j, Combo S a r (u j)) :
    Combo S (Nat.card J * a) (Nat.card J * r) (∑ j, u j) := by
  simpa [Nat.card_eq_fintype_card] using sum h

lemma Combo.sum_le [Fintype J] {u : J → I → K} (hc : (Nat.card J : ℝ) ≤ b)
    (ha : 0 ≤ a) (hr : 0 ≤ r) (h : ∀ j, Combo S a r (u j)) :
    Combo S (b*a) (b*r) (∑ j, u j) :=
  (sum_const h).mono (by gcongr) (by gcongr)

lemma Combo.sum_terms [Fintype J] {u : J → I → K} (h : ∀ j, S (u j)) :
    Combo S (Nat.card J) 0 (∑ j, u j) := by
  simpa using sum_const fun j ↦ term (h j)

lemma Combo.bind (h : Combo S a r u) (hb : 0 ≤ b) (hs : 0 ≤ s)
    (m : ∀ x, S x → Combo T b s x) : Combo T (a*b) (r+a*s) u := by
  obtain ⟨_,_,_,ha,hm,hr⟩ := h
  apply Combo.of_sub _ hr
  exact Combo.sum_le (by rwa [Nat.card_eq_fintype_card]) hb hs fun j ↦ m _ (hm j)

lemma Combo.split (h : Combo S a r u) (hb : 0 ≤ b)
    (m : ∀ x, S x → Combo T b 0 x) : Combo T (a*b) r u := by
  simpa using h.bind hb le_rfl m

lemma Combo.map [Field L] {T : (J → L) → Prop} (h : Combo S a r u)
    (F : (I → K) → J → L) (ha : ∀ x y, F (x+y) = F x + F y)
    (hw : ∀ x, Whole x → Whole (F x)) (he : ∀ x, Small r x → Small s (F x))
    (m : ∀ x, S x → T (F x)) : Combo T a s (F u) := by
  let M : (I → K) →+ (J → L) := AddMonoidHom.mk' F ha
  obtain ⟨_,w,f,hc,hm,v,hv,hr⟩ := h
  exact ⟨_,w,fun j ↦ M (f j),hc,fun j ↦ m _ (hm j), M v,
    by change Whole (M _ - _ - _); rw [← map_sum, ← map_sub, ← map_sub]; exact hw _ hv, he _ hr⟩

/-! ### Terms -/

variable {P : Type} {x y z t : Ten P K} {B C : Box P}

/-- Digital restriction output (no outside scalar). -/
def Raw (x t : Ten P K) : Prop :=
  ∃ k : Ker x.toBox t.toBox K, k.Digital ∧ k.act x.val = t.val

lemma Raw.refl (x : Ten P K) : Raw x x := ⟨_, Ker.In.id _ _, Ker.act_id _⟩

lemma Raw.mul (h : Raw x y) (g : Raw z t) : Raw (x*z) (y*t) := by
  obtain ⟨_,hk,ek⟩ := h
  obtain ⟨_,hl,el⟩ := g
  exact ⟨_,hk.prod hl,funext fun _ ↦ (Ker.prod_act_val ..).trans (by rw [ek,el]; rfl)⟩

lemma Raw.term (h : Raw x y) (s : K) : Term x y.toBox (s • y.val) :=
  let ⟨_,hk,ek⟩ := h
  ⟨_,s,hk,by rw [ek]⟩

lemma Term.smul {v : B.I → K} (h : Term x B v) (s : K) : Term x B (s • v) :=
  let ⟨_,_,hk,ek⟩ := h
  ⟨_,_,hk,by rw [ek, smul_smul]⟩

lemma Term.raw {v : B.I → K} (h : Term x B v) :
    ∃ u s, Raw x (B.tensor u) ∧ v = (s : K) • u :=
  let ⟨_,_,hk,ek⟩ := h
  ⟨_,_,⟨_,hk,rfl⟩,ek⟩

lemma Raw.src (h : Raw x t) (e : x.Iso y) : Raw y t := by
  obtain ⟨_,hk,ek⟩ := h
  refine ⟨_,hk.emb_trans e.symm.toEmb,?_⟩
  rw [Ker.act_trans, Box.Emb.ker_act, ← ek]
  refine congrArg _ (funext fun i ↦ ?_)
  obtain ⟨j,rfl⟩ := e.symm.surjective i
  exact (Box.Emb.extend_apply ..).trans (e.symm.val_eq j).symm

lemma Term.src {v : B.I → K} (h : Term x B v) (e : x.Iso y) : Term y B v := by
  obtain ⟨_,_,g,rfl⟩ := h.raw
  exact (g.src e).term _

lemma Term.pull {v : B.I → K} (h : Term x B v)
    (f : C.I → B.I) (hf : C.fmt.Morph B.fmt f) : Term x C (v ∘ f) := by
  obtain ⟨k,s,hk,rfl⟩ := h
  let l : Ker x.toBox C K := ⟨fun i j ↦ k.val i (f j),
    k.sep.comp (F := x.fmt.prod C.fmt) (fun z ↦ (z.1, f z.2)) fun _ _ _ h ↦ ⟨h.1, hf h.2⟩⟩
  exact ⟨l,s,fun i j ↦ hk i (f j),rfl⟩

lemma Combo.pull {v : B.I → K} (h : Combo (Term x B) a r v)
    (f : C.I → B.I) (hf : C.fmt.Morph B.fmt f) :
    Combo (Term x C) a r (v ∘ f) :=
  h.map _ (fun _ _ ↦ rfl) (fun _ h _ ↦ h _) (fun _ h _ ↦ h _) fun _ t ↦ t.pull f hf

def outer (u : I → K) (v : J → K) : I × J → K := fun i ↦ u i.1 * v i.2

lemma Small.outer {v : J → K} (h : Small a u) (g : Small b v) :
    Small (a*b) (outer u v) := fun i σ ↦ bound_mul (h i.1 σ) (g i.2 σ)

lemma Whole.outer {v : J → K} (h : Whole u) (g : Whole v) :
    Whole (outer u v) := fun i ↦ (h i.1).mul (g i.2)

lemma Combo.outer {v : J → K} {T : (I × J → K) → Prop} (h : Combo S a r u)
    (hw : Whole v) (hs : Small s v) (m : ∀ w, S w → T (outer w v)) :
    Combo T a (r*s) (outer u v) :=
  h.map _ (fun _ _ ↦ funext fun _ ↦ add_mul ..)
    (fun _ h ↦ h.outer hw) (fun _ h ↦ h.outer hs) m

lemma Term.outer {u : B.I → K} {v : C.I → K}
    (h : Term x B u) (g : Term y C v) :
    Term (x*y) (B.prod C) (outer u v) := by
  obtain ⟨k,a,hk,rfl⟩ := h
  obtain ⟨l,b,hl,rfl⟩ := g
  refine ⟨_, a*b, hk.prod hl, funext fun i ↦ ?_⟩
  change (a * _)*(b*_) = _ * (k.prod l).act _ i
  rw [k.prod_act_val, mul_mul_mul_comm]

lemma Raw.term_id (h : Raw x y) : Term x y.toBox y.val := by simpa using h.term 1

/-! ### Approximations -/

lemma Approx.mono (h : Approx x y a r) (e : a ≤ b) (f : r ≤ s) :
    Approx x y b s := fun c ↦ (h c).mono e f

lemma Approx.src (h : Approx x t a r) (e : x.Iso y) : Approx y t a r :=
  fun c ↦ (h c).mp fun _ h ↦ h.src e

lemma Approx.tgt (h : Approx x y a r) (e : y.Iso z) : Approx x z a r := by
  intro c
  rw [show c • z.val = (c • y.val) ∘ e.symm from funext fun i ↦
    congrArg (c * ·) (e.symm.val_eq i).symm]
  exact (h c).pull _ e.symm.toEmb.morph

lemma Approx.iso (h : Approx x y a r) (e : x.Iso z) (f : y.Iso t) :
    Approx z t a r := (h.src e).tgt f

lemma Raw.approx (h : Raw x y) : Approx x y 1 0 := fun _ ↦ Combo.term (h.term _)

lemma Approx.mul_fixed (h : Approx x y a r) {c : K} (hc : c ≠ 0)
    (hw : Whole (c • z.val)) (hs : Small s (c • z.val)) :
    Approx (x*z) (y*z) a (r*s) := by
  intro d
  rw [show d • (y*z).val = outer ((d/c) • y.val) (c • z.val) by
    funext i
    simp [outer]
    field_simp]
  exact (h _).outer hw hs fun _ t ↦ t.outer ((Raw.refl _).term c)

/-! ### Coordinates -/

open Classical in
def basis (K : Type) [Field K] (i : I) : I → K := fun j ↦ if j = i then 1 else 0

lemma basis_apply [DecidableEq I] (i j : I) :
    basis K i j = if j = i then 1 else 0 := by unfold basis; split <;> simp_all

lemma whole_basis (i : I) : Whole (basis K i) := by
  classical
  intro j
  rw [basis_apply]; split
  · exact isIntegral_one
  · exact isIntegral_zero

lemma small_basis (i : I) : Small 1 (basis K i) := by
  classical
  intro j σ
  rw [basis_apply]; split <;> simp

lemma sum_basis [Fintype I] (u : I → K) : ∑ i, (u i) • basis K i = u := by
  classical
  funext j
  simp [Finset.sum_apply, basis_apply]

lemma outer_basis [Fintype J] (u : I → K) (v : J → K) (s : K) :
    ∑ j, outer ((s * v j) • u) (basis K j) = s • outer u v := by
  classical
  funext i
  simp [Finset.sum_apply, outer, basis_apply]
  ring

lemma raw_basis (x : Ten P K) (i : x.I) (j : B.I) :
    Raw x (B.tensor ((x.val i) • basis K j)) := by
  classical
  refine ⟨_,
    (Ker.In.emb (.point i) _).transpose.trans_emb (.point j), ?_⟩
  change _ = (x.val i) • basis K j
  rw [Ker.act_trans, Box.Emb.ker_act]
  funext k
  simp only [Pi.smul_apply, smul_eq_mul, basis_apply]
  split
  · rename_i h
    rw [show k = Box.Emb.point j () from h, Box.Emb.extend_apply,
      Box.Emb.transpose_ker_act, mul_one]; rfl
  · rename_i h
    rw [Box.Emb.extend_of_not_mem, mul_zero]
    rintro ⟨_,e⟩; exact h e.symm

lemma term_basis (hx : x.NZ) (j : B.I) : Term x B (basis K j) := by
  obtain ⟨i,hi⟩ := x.nz_iff.mp hx
  have h : Term x B ((x.val i)⁻¹ • ((x.val i) • basis K j)) :=
    (raw_basis x i j).term (x.val i)⁻¹
  rwa [inv_smul_smul₀ hi] at h

lemma exact_basis (hx : x.NZ) (v : B.I → K) :
    ∃ (J : Type) (_ : Fintype J) (f : J → B.I → K),
      Nat.card J = Nat.card B.I ∧ (∀ j, Term x B (f j)) ∧ ∑ j, f j = v :=
  letI := Fintype.ofFinite B.I
  ⟨_,‹_›,_,rfl,fun _ ↦ (term_basis hx _).smul _,sum_basis v⟩

/-! ### Blocks

Approximation of repeated blocks. If blocks are repeated,
one can broadcast a combination to all identical blocks
using only the same terms and one error bound.
-/

section
variable {w : J → Box P} {U : Finset P} (D : Box.Blocks U w B)
    {g : ∀ j, (w j).I → K}

lemma stack_whole (h : ∀ j, Whole (g j)) : Whole (D.stack g) := by
  intro i
  by_cases hi : i ∈ Set.range D.index
  · obtain ⟨x,rfl⟩ := hi
    rw [Box.Blocks.stack_index]
    exact h _ _
  · rw [D.stack_of_not_mem _ hi]
    exact isIntegral_zero

lemma stack_small (hr : 0 ≤ r) (h : ∀ j, Small r (g j)) : Small r (D.stack g) := by
  intro i σ
  by_cases hi : i ∈ Set.range D.index
  · obtain ⟨x,rfl⟩ := hi
    rw [Box.Blocks.stack_index]
    exact h _ _ _
  · rw [D.stack_of_not_mem _ hi]
    simpa

lemma stack_add (g h : ∀ j, (w j).I → K) :
    D.stack (fun j ↦ g j + h j) = D.stack g + D.stack h := by
  symm
  apply D.eq_stack
  · intros; simp
  · intro i hi; simp [D.stack_of_not_mem _ hi]

lemma stack_smul (g : ∀ j, (w j).I → K) (s : K) :
    D.stack (fun j ↦ s • g j) = s • D.stack g := by
  symm
  apply D.eq_stack
  · intros; simp
  · intro i hi; simp [D.stack_of_not_mem _ hi]

end

section

variable [Finite I] {W : I → Type} [∀ i, Finite (W i)]
variable {f g : I → Ten P K} {U : Finset P}
    (hx : Ten.IsStack U (fun i : Σ i, W i ↦ f i.1) x)
    (B : Box.Blocks U (fun i : Σ i, W i ↦ (g i.1).toBox) y.toBox)
include hx

lemma raw_broadcast (i : I) {v : (g i).I → K}
    (h : Raw (f i) ((g i).toBox.tensor v)) :
    Raw x (y.toBox.tensor ((B.fiber i).stack fun _ ↦ v)) := by
  classical
  obtain ⟨k,hk,ek⟩ := h
  let l : ∀ j, Ker (f j).toBox (g j).toBox K := Function.update 0 i k
  have hl (j) : (l j).Digital := by
    by_cases e : j = i
    · subst j; simpa [l]
    · simp only [l, Function.update_of_ne e, Pi.zero_apply]
      exact Ker.In.zero
  obtain ⟨D,ex⟩ := hx
  obtain ⟨p,hp,ep⟩ := D.exists_ker_stack_stack B _ _ fun j ↦ hl j.1
  refine ⟨p,hp,?_⟩
  change p.act x.val = (B.fiber i).stack (fun _ ↦ v)
  rw [ex, ep, B.stack_reindex (Sigma.mk i) sigma_mk_injective]
  · exact congrArg (B.fiber i).stack (funext fun _ ↦ by simpa [l])
  · rintro ⟨j,t⟩ hj
    have e : j ≠ i := by rintro rfl; exact hj ⟨_,rfl⟩
    simp [l, Function.update_of_ne e]

lemma term_broadcast (i : I) {v : (g i).I → K}
    (h : Term (f i) (g i).toBox v) :
    Term x y.toBox ((B.fiber i).stack fun _ ↦ v) := by
  obtain ⟨_,_,g,rfl⟩ := h.raw
  rw [stack_smul]
  exact (raw_broadcast hx B i g).term _

lemma approx_broadcast
    (hy : Ten.IsStack U (fun i : Σ i, W i ↦ g i.1) y)
    (hr : 0 ≤ r)
    (h : ∀ i, Approx (f i) (g i) a r) :
    Approx x y (Nat.card I * a) (Nat.card I * r) := by
  let := Fintype.ofFinite I
  obtain ⟨D,ey⟩ := hy
  intro s
  rw [ey, ← stack_smul, D.stack_sum_fiber, finsum_eq_sum_of_fintype]
  refine Combo.sum_const fun i ↦ (h i s).map
    (fun v ↦ (D.fiber i).stack fun _ ↦ v) (fun _ _ ↦ stack_add ..)
    (fun _ w ↦ stack_whole _ fun _ ↦ w) (fun _ w ↦ stack_small _ hr fun _ ↦ w)
    (fun _ t ↦ term_broadcast hx D i t)

end

lemma Term.of_stack [Finite I] {U} {f : I → Ten P K}
    (hx : Ten.IsStack U f x) {v : B.I → K} (h : Term x B v) :
    Combo (fun w ↦ ∃ i, Term (f i) B w) (Nat.card I) 0 v := by
  let := Fintype.ofFinite I
  obtain ⟨D,ex⟩ := hx
  obtain ⟨k,s,hk,rfl⟩ := h
  rw [ex, D.stack_sum, finsum_eq_sum_of_fintype, k.act_sum, Finset.smul_sum]
  refine Combo.sum_terms fun i ↦ ⟨i,?_⟩
  rw [Box.Emb.act_extend]
  exact ⟨_,_,hk.emb_trans _,rfl⟩

/-! ### Bounds on powers -/

lemma Small.pow (h : Small a x.val) (n : ℕ) : Small (a^n) (x^n).val := by
  intro i σ
  rw [Ten.pow_val, map_prod, norm_prod]
  apply (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ h _ σ)).trans
  simp

lemma val_pow_smul (x : Ten P K) (s : K) (n : ℕ) :
    ((s • x)^n).val = s^n • (x^n).val := by
  funext i
  rw [Ten.pow_val]
  change (∏ j, s * x.val (i j)) = s^n * (x^n).val i
  simp [Finset.prod_mul_distrib]

lemma Small.pow_le (h : Small a x.val) (ha : 1 ≤ a) {n m : ℕ} (e : n ≤ m) :
    Small (a^m) (x^n).val := (h.pow _).mono (pow_le_pow_right₀ ha e)

lemma card_pow (x : Ten P K) (n : ℕ) : Nat.card (x^n).I = Nat.card x.I ^ n := by
  change Nat.card (Fin n → x.I) = _
  rw [Nat.card_fun, Nat.card_fin]

lemma card_pow_le (hx : (Nat.card x.I : ℝ) ≤ a) (ha : 1 ≤ a) {n m : ℕ} (e : n ≤ m) :
    (Nat.card (x^n).I : ℝ) ≤ a^m := by
  rw [card_pow, Nat.cast_pow]
  exact (pow_le_pow_left₀ (by positivity) hx n).trans (pow_le_pow_right₀ ha e)

lemma dig_int {r : K} (h : r ∈ Gate.digital K) : IsIntegral ℤ r := by
  rcases h with (rfl|rfl|rfl)
  · exact isIntegral_zero
  · exact isIntegral_one
  · exact isIntegral_one.neg

lemma dig_bound {r : K} (h : r ∈ Gate.digital K) (σ : K →+* ℂ) : ‖σ r‖ ≤ 1 := by
  rcases h with (rfl|rfl|rfl) <;> simp

lemma Whole.act {k : Ker B C K} (hk : k.Digital) {v : B.I → K} (h : Whole v) :
    Whole (k.act v) := by
  let := Fintype.ofFinite B.I
  intro i
  rw [Ker.act_apply, finsum_eq_sum_of_fintype]
  exact IsIntegral.sum _ (fun _ _ ↦ (h _).mul (dig_int (hk ..)))

lemma Small.act {k : Ker B C K} (hk : k.Digital) {v : B.I → K} (h : Small a v) :
    Small (Nat.card B.I * a) (k.act v) := by
  let := Fintype.ofFinite B.I
  intro i σ
  rw [Ker.act_apply, finsum_eq_sum_of_fintype, map_sum]
  refine (norm_sum_le_of_le _ (fun _ _ ↦ bound_mul (h _ σ) (dig_bound (hk ..) σ))).trans ?_
  simp [Nat.card_eq_fintype_card]

lemma Raw.whole (h : Raw x y) (w : Whole x.val) : Whole y.val := by
  obtain ⟨_,hk,ek⟩ := h
  rw [← ek]
  exact w.act hk

lemma Raw.small (h : Raw x y) (w : Small a x.val) :
    Small (Nat.card x.I * a) y.val := by
  obtain ⟨_,hk,ek⟩ := h
  rw [← ek]
  exact w.act hk

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift
