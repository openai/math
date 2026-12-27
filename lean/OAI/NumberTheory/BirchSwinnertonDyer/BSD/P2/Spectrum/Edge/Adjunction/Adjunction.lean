module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum.Edge.Layer

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum

namespace Edge

open Press Gauss AddMonoidAlgebra
open scoped Classical

/-!
# Adjoining operator-polynomial values

Start in the free (purely scalar signals) arena. Choose positive elements
in a layer and a commuting family of operator polynomials without
constant terms. Take representatives of those elements and adjoin the
*evaluated* family to a larger arena. Promote the whole layer (retaining
gaps) and apply the right-action lemma to get the order bounds there.
-/

universe u v
variable {d : Type} [Fintype d]
variable {Op : Type v} [Ring Op] [Algebra ℚ Op]

namespace Adjunction

open Cardinal

abbrev Side (d : Type) [Fintype d] :=
  ℝ × Page d × Σ n : ℕ, (Fin n → Cell d)

abbrev Row (Op : Type v) (d : Type) [Fintype d] :=
  Op ⊕ ULift.{v} (Side d) ⊕ ULift.{v} ℕ

lemma room (M : Arena Op) [Nontrivial Op] (h : Function.Injective M.ι)
    (e : Row Op d ≃ M.Row) :
    Room M d := by
  have hR : #Op ≤ #M.Row := mk_le_of_injective
    (e.injective.comp Sum.inl_injective)
  let hS : Side d ↪ M.Row := ⟨fun x => e (.inr (.inl ⟨x⟩)), by intro; simp⟩
  have hm : ℵ₀ ≤ #M.Row := aleph0_le_mk _
  have he : #M.Exp = #M.Row := by
    unfold Arena.Exp
    rw [mk_finsupp_lift_of_infinite]
    simp
  have : Infinite M.Exp := infinite_iff.mpr (he.symm ▸ hm)
  have hA : #M.A ≤ #M.Row := calc
    _ ≤ #(M.Exp →₀ Op) := mk_le_of_injective (AddMonoidAlgebra.coeff_injective.comp h)
    _ ≤ _ := by rw [mk_finsupp_of_infinite, he, max_eq_left hR]
  let inj (x : Request M d) := (x.f, hS (x.h, x.P, ⟨x.n,x.R⟩))
  have hi : Function.Injective inj := by
    rintro ⟨⟩ ⟨⟩
    simp [inj]
  refine (mk_le_of_injective hi).trans ?_
  rw [mk_prod, lift_id, lift_id]
  exact (mul_le_mul_left hA _).trans (mul_eq_self hm).le

abbrev Ink (Op : Type v) [Ring Op] (Z : Type*) := AddMonoidAlgebra Op (Z →₀ ℕ)

variable {Z : Type*}

def ct : Ink Op Z →ₐ[ℚ] Op where
  toFun f := f.coeff 0
  map_zero' := rfl
  map_add' _ _ := rfl
  map_one' := by simp [one_def]
  map_mul' f g := by
    rw [coeff_mul_antidiag _ _ _ {(0,0)} (by rintro ⟨a,b⟩; simp)]
    simp
  commutes' q := by
    change (single 0 (algebraMap ℚ Op q)).coeff 0 = _
    simp

def row (Op : Type v) [Ring Op] (z : Z) : Ink Op Z :=
  .single (.single z 1) 1

theorem ct_row (z : Z) : ct (row Op z) = 0 := by
  change (row Op z).coeff 0 = 0
  simp [row]

omit [Algebra ℚ Op] in
theorem row_comm (z : Z) (x : Ink Op Z) : Commute (row Op z) x :=
  single_commute (fun _ => add_comm ..) (fun _ => Commute.one_left _) _

def draw : MvPolynomial Z ℚ →ₐ[ℚ] Ink Op Z :=
  mapAlgHom _ (Algebra.ofId ℚ Op)

@[simp] lemma draw_x (z : Z) : draw (MvPolynomial.X z) = row Op z := by
  change mapAlgHom _ (Algebra.ofId ℚ Op) (single _ 1) = _
  simp [row]

lemma coeff_draw (f : MvPolynomial Z ℚ) (i) :
    (draw f).coeff i = algebraMap ℚ Op (f.coeff i) :=
  coeff_mapAlgHom (Algebra.ofId ℚ Op) f i

lemma draw_comm (f : MvPolynomial Z ℚ) (x : Ink Op Z) : Commute (draw f) x := by
  induction f using MvPolynomial.induction_on with
  | C q =>
    change Commute (draw (algebraMap ℚ _ q)) x
    rw [AlgHom.commutes]
    exact Algebra.commutes ..
  | add _ _ h k => rw [map_add]; exact h.add_left k
  | mul_X _ _ h => rw [map_mul,draw_x]; exact h.mul_left (row_comm ..)

/-- Free arena. -/
def blank (Op : Type v) [Ring Op] [Algebra ℚ Op] (d : Type) [Fintype d] : Arena Op where
  A := MvPolynomial (Row Op d) ℚ
  Row := Row Op d
  ι := draw
  aug := { MvPolynomial.constantCoeff with
    commutes' _ := MvPolynomial.constantCoeff_C _ _ }
  X := MvPolynomial.X
  const f := coeff_draw f 0
  ι_X z := draw_x z
  aug_X _ := MvPolynomial.constantCoeff_X _ _

lemma blank_room [Nontrivial Op] : Room (blank Op d) d := by
  refine room _ ?_ (.refl _)
  change Function.Injective draw
  intro f g h
  ext i
  exact (algebraMap ℚ Op).injective (by rw [← coeff_draw,← coeff_draw,h])

variable (N : Arena Op) (y : Row Op d ↪ N.Row)

def pushed : MvPolynomial (Row Op d) ℚ →ₐ[ℚ] N.A :=
  MvPolynomial.aeval (N.X ∘ y)

lemma via (f) : N.ι (pushed N y f) = draw (MvPolynomial.rename y f) := by
  suffices N.ι.comp (pushed N y) = draw.comp (MvPolynomial.rename y) from
    DFunLike.congr_fun this f
  apply MvPolynomial.algHom_ext
  intro z
  simp [pushed,N.ι_X,row]

def lift : Lift (blank Op d) N where
  push := pushed N y
  y := y
  aug f := by
    suffices N.aug.comp (pushed N y) = (blank Op d).aug from DFunLike.congr_fun this f
    apply MvPolynomial.algHom_ext
    intro z
    simp [pushed]
    exact ((blank Op d).aug_X z).symm
  push_X z := MvPolynomial.aeval_X _ z
  coeff f i := by
    change MvPolynomial (Row Op d) ℚ at f
    change Row Op d →₀ ℕ at i
    change (N.ι (pushed N y f)).coeff (i.mapDomain y) = (draw f).coeff i
    rw [via,coeff_draw,MvPolynomial.coeff_rename_mapDomain _ y.injective,coeff_draw]
  support f i := by
    contrapose!
    intro hi
    change MvPolynomial (Row Op d) ℚ at f
    change (N.ι (pushed N y f)).coeff i = 0
    rw [via,coeff_draw]
    refine Eq.trans (congrArg _ ?_) (map_zero _)
    by_contra h
    have h := MvPolynomial.mem_support_iff.mpr h
    rw [MvPolynomial.support_rename_of_injective y.injective] at h
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    exact hi ⟨j,rfl⟩

/-- Qualifies as a family to be adjoined. -/
structure Listable (S : Set (Ink Op Z)) : Prop where
  positive : ∀ f ∈ S, ct f = 0
  coherent : ∀ f ∈ S, ∀ g ∈ S, Commute f g

abbrev chain (S : Set (Ink Op Z)) := Algebra.adjoin ℚ (S ∪ Set.range (row Op))

lemma chain_comm {S : Set (Ink Op Z)} (h : Listable S) :
    IsMulCommutative (chain S) := by
  apply Algebra.isMulCommutative_adjoin
  rintro f (hf|⟨z,rfl⟩) g hg _
  · rcases hg with hg|⟨z,rfl⟩
    · exact h.coherent _ hf _ hg
    exact (row_comm ..).symm
  exact row_comm ..

variable {S : Set (Ink Op Z)}

theorem Listable.augmentation [Nontrivial Op] (h : Listable S) :
    ∃ a : (chain S) →ₐ[ℚ] ℚ, ∀ f : chain S, ct f.val = algebraMap ℚ Op (a f) := by
  let p := Algebra.ofId ℚ Op
  have h : chain S ≤ p.range.comap ct := by
    rw [chain,Algebra.adjoin_le_iff]
    rintro f (hf|⟨z,rfl⟩)
    · change ct f ∈ p.range
      simp [h.positive _ hf]
    · change ct (row Op z) ∈ p.range
      simp [ct_row]
  let k := (ct.comp (chain S).val).codRestrict p.range (fun f => h f.property)
  let e := AlgEquiv.ofInjective p p.injective
  exact ⟨e.symm.toAlgHom.comp k, fun f =>
    congrArg Subtype.val (e.apply_symm_apply (k f)).symm⟩

def Listable.assemble [Nontrivial Op] {S : Set (Ink Op (Row Op d))} (h : Listable S) :
    Arena Op where
  Row := Row Op d
  A := chain S
  comm := open scoped IsMulCommutative in
    have := chain_comm h
    inferInstance
  ι := (chain S).val
  aug := h.augmentation.choose
  X z := ⟨row Op z, Algebra.subset_adjoin (Or.inr ⟨z,rfl⟩)⟩
  const := h.augmentation.choose_spec
  ι_X _ := rfl
  aug_X z := by
    apply (algebraMap ℚ Op).injective
    rw [← h.augmentation.choose_spec,map_zero]
    exact ct_row z

variable (η : Row Op d ↪ Row Op d) (f : Z → (blank Op d).A)

def freshdraw : (blank Op d).A →ₐ[ℚ] Ink Op (Row Op d) :=
  draw.comp (MvPolynomial.rename η)

lemma freshdraw_comm (g) (x : Ink Op (Row Op d)) :
    Commute (freshdraw η g) x := draw_comm ..

lemma freshdraw_ct (g) :
    ct (freshdraw η g) = algebraMap ℚ Op ((blank Op d).aug g) := by
  change (draw (MvPolynomial.rename η g)).coeff 0 = algebraMap ℚ Op (AddMonoidAlgebra.coeff g 0)
  rw [coeff_draw,
      show 0 = Finsupp.mapDomain η 0 by simp,
      MvPolynomial.coeff_rename_mapDomain _ η.injective,Finsupp.mapDomain_zero]

def substitute : Ink Op Z →ₐ[ℚ] Ink Op (Row Op d) :=
  let pow : Multiplicative (Z →₀ ℕ) →* (blank Op d).A :=
    { toFun m := m.toAdd.prod fun i k => f i ^ k
      map_one' := Finsupp.prod_zero_index
      map_mul' := fun _ _ => Finsupp.prod_add_index (by simp) (fun _ _ => pow_add _) }
  liftNCAlgHom singleZeroAlgHom ((freshdraw η).toMonoidHom.comp pow)
    fun _ _ => (freshdraw_comm ..).symm

lemma substitute_single (m r) :
    substitute η f (single m r) =
      freshdraw η (m.prod fun i k => f i ^ k) * single 0 r := by
  rw [freshdraw_comm]
  exact liftNC_single ..

lemma substitute_ct (hf : ∀ i, (blank Op d).aug (f i) = 0) (g : Ink Op Z) :
    ct (substitute η f g) = ct g := by
  induction g using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ hg hk => rw [map_add,map_add,map_add,hg,hk]
  | single m r =>
    rw [substitute_single,map_mul,freshdraw_ct]
    by_cases hm : m = 0
    · simp [hm,ct]
    obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr hm
    rw [Finsupp.prod,map_prod, Finset.prod_eq_zero hi _,map_zero,zero_mul]
    · change (0 : Op) = (single m r).coeff 0
      simp [hm]
    · rw [map_pow,hf, zero_pow (Finsupp.mem_support_iff.mp hi)]

lemma Listable.image (h : Listable S) (hf : ∀ i, (blank Op d).aug (f i) = 0) :
    Listable (substitute η f '' S) where
  positive := by rintro _ ⟨g,hg,rfl⟩; rw [substitute_ct η f hf,h.positive g hg]
  coherent := by
    rintro _ ⟨g,hg,rfl⟩ _ ⟨k,hk,rfl⟩
    exact (h.coherent g hg k hk).map _

variable {M : Arena Op} {D : Market Op d} {X : Space M D}

/-- Realize commuting operator-polynomial signals at chosen elements.
Namely, a homomorphism defined on some subalgebra including the
prescribed signals and the indeterminates, with base mark estimates. -/
structure Kit (S : Set (Ink Op Z)) (t : Z → X.A) where
  B : Subalgebra ℚ (Ink Op Z)
  got : ∀ g ∈ S, g ∈ B
  mon (m) : single m 1 ∈ B
  send : B →ₐ[ℚ] X.A
  variable_rule (m) : send ⟨_,mon m⟩ = m.prod fun i k => t i ^ k
  positive (g : B) : ct g.val = 0 → X.aug (send g) = 0
  order {Y : Layer X} (g : B) (h : ℝ) : ct g.val = 0 →
    (∀ m ∈ g.val.coeff.support, Y.V 0 (m.prod fun i k => t i ^ k) h) →
    Y.V 0 (send g) h

lemma Kit.homogeneous {t : Z → X.A} (k : Kit S t) {Y : Layer X} {a : ℝ}
    (ht : ∀ i, Y.V 0 (t i) a) (g : k.B) (hg : ct g.val = 0)
    {n : ℕ} (hn : ∀ m ∈ g.val.coeff.support, m.degree = n) :
    Y.V 0 (k.send g) (n*a) := by
  apply k.order _ _ hg
  intro m hm
  rw [← hn m hm, Finsupp.degree_apply,Nat.cast_sum,Finset.sum_mul]
  exact Layer.v_prod (fun i _ => (ht i).pow _)

variable [Nontrivial Op]

lemma makeKit (hi : Function.Injective M.ι)
    (ψ : Ink Op Z →ₐ[ℚ] Ink Op M.Row)
    (hct : ∀ g, ct (ψ g) = ct g)
    (hψ : ∀ g ∈ S, ψ g ∈ M.ι.range)
    (u : (Z →₀ ℕ) → M.A)
    (hu : ∀ m r, ψ (single m r) = M.ι (u m) * single 0 r)
    (t : Z → X.A) (hte : ∀ m, X.π (u m) = m.prod fun i k => t i ^ k) :
    Nonempty (Kit S t) := by
  let B := M.ι.range.comap ψ
  let k := (ψ.comp B.val).codRestrict _ (fun g => show ψ g.val ∈ M.ι.range from g.property)
  let e := AlgEquiv.ofInjective M.ι hi
  let s := e.symm.toAlgHom.comp k
  have hs (g) : M.ι (s g) = ψ g.val :=
    congrArg Subtype.val (e.apply_symm_apply (k g))
  have hpos (g : B) (hg : ct g.val = 0) : M.aug (s g) = 0 := by
    apply (algebraMap ℚ Op).injective
    rw [← M.const,hs,map_zero (algebraMap ℚ Op)]
    exact (hct _).trans hg
  have he (m) : M.ι (u m) = ψ (single m 1) := by rw [hu,← one_def,mul_one]
  have hm (m) : single m 1 ∈ B := ⟨u m,he _⟩
  refine ⟨⟨B,hψ,hm,X.π.comp s,?_,?_,?_⟩⟩
  · intro m
    rw [AlgHom.comp_apply, ← hte]
    exact congrArg X.π (hi ((hs _).trans (he m).symm))
  · intro g hg
    rw [AlgHom.comp_apply,X.aug_π]
    exact hpos _ hg
  · intro Y g h hg hv
    refine Layer.v_operator (s:=g.val.coeff.support) (g:=u) (coeff:=g.val.coeff)
      (hpos _ hg) ?_ (fun m hm => hte m ▸ hv m hm)
    refine (hs g).trans ?_
    conv_lhs =>
      rw [← sum_coeff_single g.val,Finsupp.sum,map_sum]
    exact Finset.sum_congr rfl fun m _ => hu m _

lemma spread_out (A : Type*) [Infinite A] :
    ∃ e : A ↪ A, #(↥(Set.range e)ᶜ) = #A := by
  obtain ⟨j⟩ : Nonempty (A ⊕ A ↪ A) := by
    change #(A ⊕ A) ≤ #A
    rw [mk_sum,lift_id,add_eq_self (aleph0_le_mk _)]
  refine ⟨⟨_,j.injective.comp Sum.inl_injective⟩, le_antisymm (mk_subtype_le _) ?_⟩
  refine mk_le_of_injective (f := fun x => ⟨j (.inr x), ?_⟩) ?_
  · rintro ⟨y,hy⟩
    cases j.injective hy
  · intro; simp

lemma acquire {X : Space (blank Op d) D} (Y : Layer X) (h : Listable S)
    (t : Z → X.A) (ht : ∀ i, X.aug (t i) = 0) :
    ∃ (N : Arena Op) (L : Lift (blank Op d) N)
      (X' : Space N D) (p : Promotion Y L X'), Nonempty (Kit S (p.map ∘ t)) := by
  choose f hf using fun i => X.surj (t i)
  have ha i := X.rep_pos (hf i) (ht i)
  obtain ⟨η,hη⟩ := spread_out (Row Op d)
  have h' := h.image η f ha
  let N := h'.assemble
  have hi : Function.Injective N.ι := Subtype.val_injective
  let L := lift N η
  obtain ⟨X',p⟩ := promote Y L hη (room N hi (.refl _))
  refine ⟨N,L,X',p,?_⟩
  let u : (Z →₀ ℕ) → N.A := fun m => L.push (m.prod fun i k => f i ^ k)
  refine makeKit hi (substitute η f) (substitute_ct η f ha) ?_ u ?_ _ ?_
  · intro g hg
    exact ⟨⟨_,Algebra.subset_adjoin (Or.inl ⟨_,hg,rfl⟩)⟩,rfl⟩
  · intro m r
    have e : N.ι (u m) = freshdraw η (m.prod fun i k => f i ^ k) := via N η _
    rw [e]
    exact substitute_single ..
  · intro m
    unfold u
    rw [← p.map_π]
    simp [Finsupp.prod,hf]

end Adjunction
end Edge
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum
