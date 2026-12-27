module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CT.Surface

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CT

open CategoryTheory

/-!
# Our final staircase (Čech vs Koszul)

Consider columns C(Qⱼ), with Qⱼ ≅ Qⱼ₊₁ ⊗ P. Suppose Qⱼ
for j>0 gives an acyclic column, and P has a finite family
of generating sections. We arrange the columns into the Koszul
complex on those sections; its rows split because decoration
tuples are represented by affines. A diagram chase then says
Q₀ has only the zero section.

For a concrete Koszul model we use all subsets as indices,
imposing a lower cardinality support bound only on our way *up*
the staircase. Thus we use the Koszul differential formula on
larger arrays; for lifting at j=0 we still only use the proper
Koszul term (cardinality zero).
-/

namespace Masks

variable {I A B C D : Type*} [LinearOrder I]
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]

open Finset

def flip (i : I) (s : Finset I) := if i ∈ s then s.erase i else insert i s

@[simp] theorem mem_self (i : I) (s : Finset I) : i ∈ flip i s ↔ i ∉ s := by
  by_cases h : i ∈ s <;> simp [flip,h]

theorem mem_other {i j : I} (h : j ≠ i) (s : Finset I) :
    j ∈ flip i s ↔ j ∈ s := by
  by_cases hi : i ∈ s <;> simp [flip,hi,h]

@[simp] theorem flip_flip (i : I) (s : Finset I) : flip i (flip i s) = s := by
  ext j
  by_cases h : j = i <;> simp [mem_other, h]

theorem commute {i j : I} (h : i ≠ j) (s : Finset I) :
    flip i (flip j s) = flip j (flip i s) := by
  ext k
  by_cases h₁ : k = i
  · simp [h₁, mem_other h]
  by_cases h₂ : k = j
  · simp [h₂, mem_other h.symm]
  simp [mem_other h₁,mem_other h₂]

def sign (i : I) (s : Finset I) : ℤ := (-1)^(s.filter (· < i)).card

theorem stable {i j : I} (h : i ≤ j) (s : Finset I) :
    sign i (flip j s) = sign i s := by
  have e : (flip j s).filter (· < i) = s.filter (· < i) := by
    ext k
    by_cases e : k < i
    · simp [mem_other (e.trans_le h).ne]
    simp [e]
  unfold sign
  rw [e]

theorem change_sign {i j : I} (h : i < j) (s : Finset I) :
    sign j (flip i s) = -sign j s := by
  have step (s : Finset I) (e : i ∉ s) : sign j (flip i s) = -sign j s := by
    simp [sign,flip,e,filter_insert,h,pow_succ]
  by_cases e : i ∈ s
  · simpa using congrArg Neg.neg (step (flip i s) (by simpa using e)).symm
  · exact step s e

@[simp] theorem sign_twice (i : I) (s : Finset I) :
    sign i s * sign i (flip i s) = 1 := by
  rw [stable le_rfl]
  simp [sign, ← mul_pow]

def coeff (i : I) (up : Bool) (s : Finset I) : ℤ :=
  if i ∈ s ↔ up then sign i s else 0

/-- Signed exterior step down (false) or up (true) in direction i. -/
def act (i : I) (b : Bool) (f : A →+ B) : (Finset I → A) →+ (Finset I → B) where
  toFun x s := coeff i b s • f (x (flip i s))
  map_add' _ _ := by ext; simp [smul_add]
  map_zero' := by ext; simp

theorem twice (i j : I) (b c : Bool) (f : A →+ B) (g : B →+ C)
    (x) (s) : act i b g (act j c f x) s =
      (coeff i b s * coeff j c (flip i s)) • g (f (x (flip j (flip i s)))) := by
  simp [act,mul_smul]

theorem coeff_pair {i j : I} (h : i ≠ j) (b c : Bool) (s) :
    coeff i b s * coeff j c (flip i s) =
      -(coeff j c s * coeff i b (flip j s)) := by
  have hsign : sign i s * sign j (flip i s) = -(sign j s * sign i (flip j s)) := by
    rcases h.lt_or_gt with l|l <;> rw [stable l.le, change_sign l] <;> ring
  unfold coeff
  simp only [mem_other h, mem_other h.symm]
  split_ifs <;> simp [hsign]

theorem anti {i j : I} (h : i ≠ j) (b c : Bool) (f : A →+ B)
    (g : B →+ D) (k : A →+ C) (l : C →+ D) (comm : ∀ a, g (f a) = l (k a)) (x) :
    act i b g (act j c f x) + act j c l (act i b k x) = 0 := by
  ext s
  rw [Pi.add_apply, twice, twice, comm, coeff_pair h, commute h, neg_smul, neg_add_cancel]
  rfl

variable [Fintype I]

/-- Koszul differential for a family of operators indexed by I. -/
def diff (f : I → A →+ B) : (Finset I → A) →+ (Finset I → B) where
  toFun x := ∑ i, act i false (f i) x
  map_add' _ _ := by simp [sum_add_distrib]
  map_zero' := by simp

theorem diff_def (f : I → A →+ B) (x) :
    diff f x = ∑ i, act i false (f i) x := rfl

theorem diff_diff (f : I → A →+ B) (g : I → B →+ C)
    (comm : ∀ i j x, g i (f j x) = g j (f i x)) (x) :
    diff g (diff f x) = 0 := by
  rw [diff_def g, diff_def f]
  simp only [map_sum]
  rw [← Fintype.sum_prod_type']
  have z (i) : act i false (g i) (act i false (f i) x) = 0 := by
    ext s
    by_cases h : i ∈ s <;> simp [twice,coeff,h]
  refine sum_involution (fun a _ => a.swap) ?_ ?_ (fun _ _ => mem_univ _) (fun _ _ => rfl)
  · rintro ⟨i,j⟩ -
    dsimp
    by_cases h : i = j
    · simp [h,z]
    · exact anti h _ _ _ _ _ _ (comm i j) x
  · rintro ⟨i,j⟩ - h eq
    have : j = i := congrArg Prod.fst eq
    subst j
    exact h (z i)

def lift (t : I → A →+ B) (x) := ∑ j, act j true (t j) x

theorem lift_support (t : I → A →+ B) (n : ℕ) (x)
    (hx : ∀ s : Finset I, s.card < n → x s = 0) (s) (h : card s < n+1) :
    lift t x s = 0 := by
  simp only [lift,Finset.sum_apply]
  refine sum_eq_zero fun i _ => ?_
  change coeff i true s • t i (x (flip i s)) = 0
  by_cases e : i ∈ s
  · rw [hx, map_zero, smul_zero]
    have v : (flip i s).card < s.card := by simpa [flip,e] using card_erase_lt_of_mem e
    omega
  · simp [coeff,e]

/-- Contracting formula, applied to a cycle. -/
theorem homotopy
    (f : I → C →+ B) (g : I → B →+ A)
    (t : I → A →+ B) (u : I → B →+ C)
    (comm : ∀ i j x, f i (u j x) = t j (g i x))
    (total : ∀ x, ∑ i, f i (u i x) = x)
    (x) (h : diff g x = 0) :
    diff f (lift u x) = x := by
  have step (j : I) : diff f (act j true (u j) x) = fun s => f j (u j (x s)) := by
    have hz := congrArg (act j true (t j)) h
    rw [map_zero] at hz
    rw [← add_zero (diff f _), ← hz, diff_def f, diff_def g, map_sum, ← sum_add_distrib,
      sum_eq_single_of_mem j (mem_univ j)]
    · ext s
      rw [Pi.add_apply, twice, twice, flip_flip, ← comm]
      by_cases hj : j ∈ s <;> simp [coeff,hj]
    exact fun i _ hi => anti hi _ _ _ _ _ _ (comm i j) x
  unfold lift
  rw [map_sum]
  simp_rw [step]
  ext
  rw [Finset.sum_apply,total]

theorem lift_start (f : I → B →+ A) (t : I → A →+ B)
    (total : ∀ x, ∑ i, f i (t i x) = x) (a : A) :
    diff f (lift t (Pi.single ∅ a)) = Pi.single ∅ a := by
  have up (s : Finset I) (hs : 1 < s.card) :
      lift t (Pi.single ∅ a) s = 0 := by
    simp only [lift, Finset.sum_apply]
    refine sum_eq_zero fun j _ => ?_
    have e : flip j s ≠ ∅ := by
      intro h
      rw [← flip_flip j s,h] at hs
      simp [flip] at hs
    simp [act,e]
  have single (i : I) : lift t (Pi.single ∅ a) {i} = t i a := by
    simp only [lift, Finset.sum_apply]
    rw [sum_eq_single_of_mem i (mem_univ i)]
    · simp [act,coeff,flip,sign,filter_singleton]
    · intro j _ hj; simp [act,coeff,hj]
  rw [diff_def]
  ext s
  rw [Finset.sum_apply]
  by_cases e : s = ∅
  · simp [e,act,flip,single,coeff,sign,total]
  rw [Pi.single_eq_of_ne e]
  refine sum_eq_zero fun i _ => ?_
  by_cases h : i ∈ s
  · simp [act,coeff,h]
  have p := card_pos.mpr (nonempty_iff_ne_empty.mpr e)
  have hs : 1 < (flip i s).card := by simpa [flip,h] using p
  simp [act,up _ hs]

/-- An additive homomorphism on masks, coordinatewise. -/
def through (d : A →+ B) : (Finset I → A) →+ (Finset I → B) where
  toFun x s := d (x s)
  map_add' _ _ := by ext; simp
  map_zero' := by ext; simp

theorem naturality (f : I → A →+ B) (g : I → C →+ D)
    (d : A →+ C) (e : B →+ D)
    (comm : ∀ i x, g i (d x) = e (f i x)) (x) :
    diff g (through d x) = through e (diff f x) := by
  rw [diff_def, diff_def, map_sum]
  refine sum_congr rfl (fun i _ => ?_)
  ext s
  simp [act,through,comm]

end Masks

variable {R I : Type} [CommRing R] [Fintype I] {X : Sch R}

/-- Splitting data: a family of operators tᵢ going backward,
such that the sum ∑ fᵢ tᵢ is identity and a commutation law holds. -/
structure Splitting {A : ℕ → Type*} [∀ j, AddCommGroup (A j)]
    (f : ∀ j, I → A (j+1) →+ A j) where
  t : ∀ j, I → A j →+ A (j+1)
  comm (j i l x) : f (j+1) i (t (j+1) l x) = t j l (f j i x)
  total (j x) : ∑ i, f j i (t j i x) = x

/-- Data to which we apply Koszul (differentials by commuting
operators that are chain maps; each horizontal row with splitting data). -/
structure Koszul (D : Decor X) (Q : ℕ → LineBundle X) (I : Type) [Fintype I] where
  f (p j : ℕ) : I → C (Q (j+1)) D p →+ C (Q j) D p
  comm (p j i l x) : f p j i (f p (j+1) l x) = f p j l (f p (j+1) i x)
  chain (p j i x) : f (p+1) j i (δ x) = δ (f p j i x)
  split (p) : Nonempty (Splitting (A := fun j => C (Q j) D p) (f p))

namespace Koszul

variable {D : Decor X} {Q : ℕ → LineBundle X}
variable (K : Koszul D Q I) (acyc : ∀ j, Acyclic (Q (j+1)) D)

open Masks

private abbrev v {p : ℕ} {L : LineBundle X} :
    (Finset I → C L D p) →+ (Finset I → C L D (p+1)) :=
  through δ.toAddMonoidHom

private theorem interchange [LinearOrder I] (p j x) :
    diff (K.f (p+1) j) (v x) = v (diff (K.f p j) x) :=
  naturality _ _ _ _ (K.chain p j) _

include acyc

/-- In Koszul stage j+1, Čech stage p.
Suppose the vertical differential v y is a Koszul cycle.
Then y is a vertical cocycle modulo a Koszul boundary,
provided supported in cardinality ≥ j+1.
Climb (`lift`) until cardinality vanishing, descend by acyclicity
(now no longer constraining supports). -/
private theorem staircase [LinearOrder I] (p j) (y)
    (h : diff (K.f (p+1) j) (v y) = 0)
    (support : ∀ s : Finset I, s.card < j + 1 → y s = 0) :
    ∃ w, v (y - diff (K.f p (j+1)) w) = 0 := by
  induction e : Fintype.card I - j generalizing p j with
  | zero =>
    have hy : y = 0 := by
      funext s
      have := s.card_le_univ
      exact support s (by omega)
    exact ⟨0, by simp [hy]⟩
  | succ n ih =>
    obtain ⟨t,c,r⟩ := (K.split (p+1)).some
    let z := lift (t (j+1)) (v y)
    have dz : diff (K.f (p+1) (j+1)) z = v y :=
      homotopy _ _ _ _ (c j) (r (j+1)) _ h
    have sv (s : Finset I) (hs : s.card < j+1) : v y s = 0 := by
      change δ (y s) = _
      rw [support s hs, map_zero]
    have zz : diff (K.f (p+2) (j+1)) (v z) = 0 := by
      rw [interchange, dz]
      exact funext fun _ => δδ _
    obtain ⟨w,hw⟩ := ih _ _ z zz (lift_support _ _ _ sv) (by omega)
    have primitive (s) : ∃ a, δ a = (z - diff (K.f (p+1) (j+2)) w) s :=
      acyc _ _ (congrFun hw s)
    choose a ha using primitive
    have va : v a = z - diff _ w := funext ha
    refine ⟨a,?_⟩
    rw [map_sub, ← interchange, va, map_sub, dz,
      diff_diff _ _ (K.comm _ _), sub_zero, sub_self]

include K

theorem zero_cocycle (x : C (Q 0) D 0) (hx : δ x = 0) : x = 0 := by
  let : LinearOrder I := WellOrderingRel.isWellOrder.linearOrder
  obtain ⟨t,_,r⟩ := (K.split 0).some
  let y := lift (t 0) (Pi.single ∅ x)
  have dy : diff (K.f 0 0) y = Pi.single ∅ x := lift_start _ _ (r 0) x
  have yy : diff (K.f 1 0) (v y) = 0 := by
    rw [interchange,dy]
    funext s
    change δ ((Pi.single ∅ x : Finset I → C (Q 0) D 0) s) = 0
    by_cases e : s = ∅ <;> simp [e,hx]
  obtain ⟨w,hw⟩ := K.staircase acyc 0 0 y yy (lift_support _ _ _ (by simp))
  have z : y - diff (K.f 0 1) w = 0 := funext fun s => acyc 0 _ (congrFun hw s)
  rw [sub_eq_zero.mp z, diff_diff _ _ (K.comm _ _)] at dy
  simpa using congrFun dy.symm ∅

theorem no_sections (full : D.Full) : Subsingleton (Q 0).Section := by
  have z (s : (Q 0).Section) : s = 0 := by
    let x : C (Q 0) D 0 := ⟨fun y _ => s.app y, fun i w e _ => s.naturality i w e⟩
    have hx : δ x = 0 :=
      Form.ext fun y _ => sub_self (s.app y)
    have e := K.zero_cocycle acyc x hx
    exact LineBundle.Section.ext fun y => congr($(e).app y (fun _ => (full y).some))
  exact ⟨fun s t => (z s).trans (z t).symm⟩

end Koszul

namespace Line

open TensorProduct

variable {P A B E : LineMod R}

theorem switch (d : P →ₗ[R] R) (s t : P) : d s • t = d t • s := by
  have h : s ⊗ₜ[R] t = t ⊗ₜ s := Module.Invertible.tmul_comm
  exact congrArg (fun x => TensorProduct.lid R P (d.rTensor P x)) h

/-- If a finite family generates, there is a matching dual family
pairing to 1. -/
theorem partner (s : I → P) (h : Submodule.span R (Set.range s) = ⊤) :
    ∃ d : I → P →ₗ[R] R, ∑ i, d i (s i) = 1 := by
  refine P.pair_ind (P := fun x => ∃ d : I → P →ₗ[R] R, ∑ i, d i (s i) = x)
    1 ?_ ⟨0,by simp⟩ ?_
  · intro d x
    have hx : x ∈ Submodule.span R (Set.range s) := by rw [h]; exact trivial
    obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hx
    exact ⟨fun i => c i • P.pair d, by simp⟩
  · rintro a b ⟨c,rfl⟩ ⟨d,rfl⟩
    exact ⟨c+d, by simp [Finset.sum_add_distrib]⟩

/-- One step of multiplication by s. -/
def down (e : B ⊗[R] P ≃ₗ[R] A) (s : P) : B →ₗ[R] A :=
  e.toLinearMap.comp ((TensorProduct.mk R B P).flip s)

theorem down_eq (e : B ⊗[R] P ≃ₗ[R] A) (s : P) (x : B) :
    down e s x = e (x ⊗ₜ[R] s) := rfl

theorem comm (e : B ⊗[R] P ≃ₗ[R] A) (f : E ⊗[R] P ≃ₗ[R] B)
    (s t : P) (x : E) :
    down e s (down f t x) = down e t (down f s x) := by
  simp only [down_eq]
  have h : t ⊗ₜ[R] s = s ⊗ₜ t := Module.Invertible.tmul_comm
  exact congrArg (fun y => e (f.toLinearMap.rTensor P
    ((TensorProduct.assoc R E P P).symm (x ⊗ₜ y)))) h

variable (e : B ⊗[R] P ≃ₗ[R] A) (d : P →ₗ[R] R)

def up : A →ₗ[R] B :=
  (TensorProduct.rid R B).toLinearMap ∘ₗ d.lTensor B ∘ₗ e.symm.toLinearMap

theorem up_tmul (x : B) (s : P) : up e d (e (x ⊗ₜ s)) = d s • x := by
  simp [up]

theorem up_down (s : P) (x : B) : up e d (down e s x) = d s • x :=
  up_tmul e d x s

theorem down_up (s : P) (x : A) : down e s (up e d x) = d s • x := by
  obtain ⟨x,rfl⟩ := e.surjective x
  induction x with
  | add _ _ i j => rw [map_add, map_add, map_add, i, j, smul_add]
  | tmul x t =>
    rw [up_tmul, down_eq, smul_tmul, switch, tmul_smul, map_smul]

end Line

/-- Assemble the splitting using affine evaluation and partner sections. -/
theorem koszul (Q : ℕ → LineBundle X) (P : LineBundle X)
    (s : I → P.Section) (gen : P.Generated s)
    (step : ∀ j, (Q (j+1) * P).Iso (Q j))
    (D : Decor X) (hp : D.Probe) (ac : ∀ j, Acyclic (Q (j+1)) D) :
    Subsingleton (Q 0).Section := by
  let u j i := (Arr.mul _ (s i)).thenDo (Arr.iso (step j))
  let f p j i : C (Q (j+1)) D p →+ C (Q j) D p :=
    (u j i).forms.toAddMonoidHom
  refine Koszul.no_sections (I := I) ⟨f,?_,?_,?_⟩ ac hp.full
  · intro p j i l y
    exact Form.ext fun x d =>
      Line.comm ((step j).app x) ((step (j+1)).app x)
        ((s i).app x) ((s l).app x) (y.app x d)
  · intro p j i y
    exact (u j i).forms_δ y
  intro p
  obtain ⟨S,_,_,x,b,a⟩ := hp.representable p
  let sx i := (s i).app x
  obtain ⟨d,total⟩ := Line.partner sx (gen x)
  let v j : C (Q j) D p ≃+ (Q j).fiber x :=
    AddEquiv.ofBijective (Form.eval _ _ x b).toAddMonoidHom (a.bijective (Q j))
  let e j := (step j).app x
  let t j i := (v (j+1)).symm.toAddMonoidHom.comp
    ((Line.up (e j) (d i)).toAddMonoidHom.comp (v j).toAddMonoidHom)
  have tv (j i y) : v (j+1) (t j i y) = Line.up (e j) (d i) (v j y) :=
    (v (j+1)).apply_symm_apply _
  have fv (j i y) : v j (f p j i y) = Line.down (e j) (sx i) (v (j+1) y) := rfl
  refine ⟨⟨t,?_,?_⟩⟩
  · intro j i l y
    apply (v (j+1)).injective
    rw [fv,tv,tv,fv,Line.down_up,Line.up_down]
  · intro j y
    apply (v j).injective
    rw [map_sum]
    simp_rw [fv,tv,Line.down_up]
    rw [← Finset.sum_smul,total,one_smul]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CT
