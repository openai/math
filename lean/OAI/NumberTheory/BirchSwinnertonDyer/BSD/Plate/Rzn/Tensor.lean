module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Ops
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Hom

/-!
# Tensor products of realizations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open TensorProduct Filter Function ExtQ
open scoped Topology

namespace Rzn

variable {V : Type} [AddCommGroup V] [Module ℚ V]
  {W : Type} [AddCommGroup W] [Module ℚ W]
  {T : Type} [AddCommGroup T] [Module ℚ T]
variable (X : Rzn V) (Y : Rzn W) (Z : Rzn T)
  {l : Filter (GalAbs ℚ)}

/-! ## Formulae for the structures -/

theorem tensor_D :
    (X.tensor Y).D = Submodule.span alg {z | ∃ x ∈ X.D, ∃ y ∈ Y.D, pair ℂ x y = z} := by
  let e := (cross ℂ V W).restrictScalars alg
  change (Raw.tensorD X.D Y.D).comap e.symm.toLinearMap = _
  rw [← Submodule.map_equiv_eq_comap_symm, Raw.tensorD, Submodule.map_span]
  congr 1
  ext z
  constructor
  · rintro ⟨_,⟨x,hx,y,hy,rfl⟩,rfl⟩
    exact ⟨x,hx,y,hy,(cross_tmul ..).symm⟩
  · rintro ⟨x,hx,y,hy,rfl⟩
    exact ⟨_,⟨x,hx,y,hy,rfl⟩,cross_tmul ..⟩

private theorem conv
    (s : ℤ → Submodule ℂ (ℂ ⊗[ℚ] V)) (t : ℤ → Submodule ℂ (ℂ ⊗[ℚ] W)) (n : ℤ) :
    (Hodge.convolution s t n).comap (cross ..).symm.toLinearMap =
    Submodule.span ℂ {z | ∃ i j, i + j = n ∧ ∃ x ∈ s i, ∃ y ∈ t j, pair ℂ x y = z} := by
  rw [← Submodule.map_equiv_eq_comap_symm, Hodge.convolution, Submodule.map_span]
  congr 1
  ext z
  constructor
  · rintro ⟨_,⟨i,j,rfl,x,hx,y,hy,rfl⟩,rfl⟩
    exact ⟨i,j,rfl,x,hx,y,hy,(cross_tmul ..).symm⟩
  · rintro ⟨i,j,rfl,x,hx,y,hy,rfl⟩
    exact ⟨_,⟨i,j,rfl,x,hx,y,hy,rfl⟩,cross_tmul ..⟩

theorem tensor_W (n : ℤ) :
    (X.tensor Y).H.W n = Submodule.span ℂ
      {z | ∃ i j, i + j = n ∧ ∃ x ∈ X.H.W i, ∃ y ∈ Y.H.W j, pair ℂ x y = z} := conv ..

theorem tensor_F (n : ℤ) :
    (X.tensor Y).F n = Submodule.span ℂ
      {z | ∃ i j, i + j = n ∧ ∃ x ∈ X.H.F i, ∃ y ∈ Y.H.F j, pair ℂ x y = z} := conv ..

theorem tensor_G (n : ℤ) :
    (X.tensor Y).H.G n = Submodule.span ℂ
      {z | ∃ i j, i + j = n ∧ ∃ x ∈ X.H.G i, ∃ y ∈ Y.H.G j, pair ℂ x y = z} := conv ..

theorem tensor_ρ (g x y) :
    (X.tensor Y).ρ g (pair ℚ_[2] x y) = pair ℚ_[2] (X.ρ g x) (Y.ρ g y) := by
  change cross _ _ _ (TensorProduct.map (X.ρ g) (Y.ρ g)
    ((cross ..).symm (pair ℚ_[2] x y))) = _
  simp

theorem pair_tensor : X.Pair Y (X.tensor Y) (TensorProduct.mk ..) l where
  d := by
    intro _ _ hx hy
    rw [tensor_D]
    exact Submodule.subset_span ⟨_,hx,_,hy,rfl⟩
  mh := by
    constructor <;> intro i j x hx y hy
    · rw [tensor_W]
      exact Submodule.subset_span ⟨_,_,rfl,_,hx,_,hy,rfl⟩
    · change _ ∈ (X.tensor Y).F _
      rw [tensor_F]
      exact Submodule.subset_span ⟨_,_,rfl,_,hx,_,hy,rfl⟩
    · rw [tensor_G]
      exact Submodule.subset_span ⟨_,_,rfl,_,hx,_,hy,rfl⟩
  gal := Eventually.of_forall fun g x y => (tensor_ρ X Y g x y).symm

theorem tensor_D_mem {x y} (hx : x ∈ X.D) (hy : y ∈ Y.D) :
    pair ℂ x y ∈ (X.tensor Y).D :=
  (X.pair_tensor (l := ⊤) Y).d hx hy

theorem tensor_F_mem {i j x y} (hx : x ∈ X.F i) (hy : y ∈ Y.F j) :
    pair ℂ x y ∈ (X.tensor Y).F (i+j) :=
  (X.pair_tensor (l := ⊤) Y).mh.f i j _ hx _ hy

variable {X Y Z}
variable {f : V →ₗ[ℚ] W →ₗ[ℚ] T}

/-! ## Universal property -/

theorem Pair.lift (hf : X.Pair Y Z f l) :
    (X.tensor Y).Hom Z (TensorProduct.lift f) l where
  d := by
    change (X.tensor Y).D ≤ Z.D.comap (((TensorProduct.lift f).baseChange ℂ).restrictScalars alg)
    rw [tensor_D,Submodule.span_le]
    rintro _ ⟨x,hx,y,hy,rfl⟩
    change (TensorProduct.lift f).baseChange ℂ _ ∈ Z.D
    rw [lift_pair]
    exact hf.d hx hy
  mh := by
    constructor <;> intro i
    · change (X.tensor Y).H.W i ≤ (Z.H.W i).comap ((TensorProduct.lift f).baseChange ℂ)
      rw [tensor_W,Submodule.span_le]
      rintro _ ⟨i,j,rfl,x,hx,y,hy,rfl⟩
      rw [SetLike.mem_coe,Submodule.mem_comap,lift_pair]
      exact hf.mh.w _ _ _ hx _ hy
    · change (X.tensor Y).F i ≤ (Z.H.F i).comap ((TensorProduct.lift f).baseChange ℂ)
      rw [tensor_F,Submodule.span_le]
      rintro _ ⟨i,j,rfl,x,hx,y,hy,rfl⟩
      rw [SetLike.mem_coe,Submodule.mem_comap,lift_pair]
      exact hf.mh.f _ _ _ hx _ hy
    · change (X.tensor Y).H.G i ≤ (Z.H.G i).comap ((TensorProduct.lift f).baseChange ℂ)
      rw [tensor_G,Submodule.span_le]
      rintro _ ⟨i,j,rfl,x,hx,y,hy,rfl⟩
      rw [SetLike.mem_coe,Submodule.mem_comap,lift_pair]
      exact hf.mh.g _ _ _ hx _ hy
  gal := by
    filter_upwards [hf.gal] with g h z
    induction z using induction_pair with
    | pair => rw [tensor_ρ,lift_pair,lift_pair,h]
    | add => simp [*]

variable {U : Type} [AddCommGroup U] [Module ℚ U]
  {P : Type} [AddCommGroup P] [Module ℚ P]
  {Q : Type} [AddCommGroup Q] [Module ℚ Q]
  {Z' : Rzn U} {X' : Rzn P} {Y' : Rzn Q}

theorem Pair.post (hf : X.Pair Y Z f l)
    {g : V →ₗ[ℚ] W →ₗ[ℚ] U} {c : T →ₗ[ℚ] U}
    (hc : Z.Hom Z' c l) (h : ∀ x y, c (f x y) = g x y) :
    X.Pair Y Z' g l := by
  have e (k : Type) [Field k] [CharZero k] (x y) :
      ext₂ k g x y = c.baseChange k (ext₂ k f x y) := by
    rw [ext₂_nat f g LinearMap.id LinearMap.id c h]
    simp
  constructor
  · intro x y hx hy
    rw [e]; exact hc.d (hf.d hx hy)
  · constructor <;> intro i j x hx y hy <;> rw [e]
    · exact hc.mh.w _ (hf.mh.w _ _ _ hx _ hy)
    · exact hc.mh.f _ (hf.mh.f _ _ _ hx _ hy)
    · exact hc.mh.g _ (hf.mh.g _ _ _ hx _ hy)
  · filter_upwards [hf.gal,hc.gal] with _ h₁ h₂ _ _
    rw [e,e,h₁,h₂]

theorem pair_iff_lift : X.Pair Y Z f l ↔ (X.tensor Y).Hom Z (lift f) l :=
  ⟨Pair.lift,fun h => (X.pair_tensor Y).post h (by simp)⟩

theorem Hom.curry {f : V ⊗[ℚ] W →ₗ[ℚ] T} (hf : (X.tensor Y).Hom Z f l) :
    X.Pair Y Z (TensorProduct.curry f) l :=
  (X.pair_tensor Y).post hf (by simp)

theorem Pair.hom (hf : X.Pair Y Z f l) {g : V ⊗[ℚ] W →ₗ[ℚ] T}
    (h : ∀ x y, g (x ⊗ₜ y) = f x y) :
    (X.tensor Y).Hom Z g l := by
  rw [show g = TensorProduct.lift f by ext; simp [h]]
  exact hf.lift

theorem Pair.pre (hf : X.Pair Y Z f l)
    {a : P →ₗ[ℚ] V} {b : Q →ₗ[ℚ] W} {g : P →ₗ[ℚ] Q →ₗ[ℚ] T}
    (ha : X'.Hom X a l) (hb : Y'.Hom Y b l)
    (h : ∀ x y, g x y = f (a x) (b y)) : X'.Pair Y' Z g l := by
  have e (k : Type) [Field k] [CharZero k] (x y) :
      ext₂ k g x y = ext₂ k f (a.baseChange k x) (b.baseChange k y) := by
    simpa using ext₂_nat g f a b LinearMap.id h x y
  constructor
  · intro x y hx hy
    rw [e]; exact hf.d (ha.d hx) (hb.d hy)
  · constructor <;> intro i j x hx y hy <;> rw [e]
    · exact hf.mh.w _ _ _ (ha.mh.w _ hx) _ (hb.mh.w _ hy)
    · exact hf.mh.f _ _ _ (ha.mh.f _ hx) _ (hb.mh.f _ hy)
    · exact hf.mh.g _ _ _ (ha.mh.g _ hx) _ (hb.mh.g _ hy)
  · filter_upwards [hf.gal,ha.gal,hb.gal] with _ hf' ha' hb' _ _
    rw [e,e,ha',hb',hf']

theorem Hom.tensor {a : V →ₗ[ℚ] P} {b : W →ₗ[ℚ] Q}
    (ha : X.Hom X' a l) (hb : Y.Hom Y' b l) :
    (X.tensor Y).Hom (X'.tensor Y') (TensorProduct.map a b) l := by
  have h : X.Pair Y (X'.tensor Y') (TensorProduct.curry (TensorProduct.map a b)) l :=
    (X'.pair_tensor Y').pre ha hb (by simp)
  exact h.hom (by simp)

theorem Pair.cancel_inj
    {g : V →ₗ[ℚ] W →ₗ[ℚ] U} (hg : X.Pair Y Z' g l) {c : T →ₗ[ℚ] U}
    (hc : Z.Hom Z' c l) (inj : Injective c) (h : ∀ x y, c (f x y) = g x y) :
    X.Pair Y Z f l := by
  rw [pair_iff_lift]
  exact hc.cancel_inj inj (hg.hom (by simp [h]))

theorem Pair.cancel_surj
    {g : P →ₗ[ℚ] Q →ₗ[ℚ] T} (hg : X'.Pair Y' Z g l)
    {a : P →ₗ[ℚ] V} {b : Q →ₗ[ℚ] W}
    (ha : X'.Hom X a l) (hb : Y'.Hom Y b l)
    (sa : Surjective a) (sb : Surjective b)
    (h : ∀ x y, g x y = f (a x) (b y)) : X.Pair Y Z f l := by
  rw [pair_iff_lift]
  exact (ha.tensor hb).cancel_surj (map_surjective sa sb) (hg.hom (by simp [h]))

namespace Pair

theorem mono (hf : X.Pair Y Z f l) {l'} (h : l' ≤ l) : X.Pair Y Z f l' :=
  ⟨hf.d,hf.mh,h hf.gal⟩

theorem of_top (hf : X.Pair Y Z f ⊤) : X.Pair Y Z f l := hf.mono le_top

theorem compl₁₂ (hf : X.Pair Y Z f l)
    {a : P →ₗ[ℚ] V} {b : Q →ₗ[ℚ] W}
    (ha : X'.Hom X a l) (hb : Y'.Hom Y b l) :
    X'.Pair Y' Z (f.compl₁₂ a b) l :=
  hf.pre ha hb (fun _ _ => rfl)

theorem compr₂ (hf : X.Pair Y Z f l)
    {c : T →ₗ[ℚ] U} (hc : Z.Hom Z' c l) :
    X.Pair Y Z' (f.compr₂ c) l :=
  hf.post hc (fun _ _ => rfl)

theorem of_hom {g : V ⊗[ℚ] W →ₗ[ℚ] T}
    (hg : (X.tensor Y).Hom Z g l) (h : ∀ x y, g (x ⊗ₜ y) = f x y) :
    X.Pair Y Z f l :=
  (X.pair_tensor Y).post hg h

theorem zero : X.Pair Y Z 0 l :=
  of_hom (Hom.zero) (by simp)

theorem add (hf : X.Pair Y Z f l) {f'} (hf' : X.Pair Y Z f' l) :
    X.Pair Y Z (f + f') l :=
  of_hom (hf.lift.add hf'.lift) (by simp)

theorem smul (hf : X.Pair Y Z f l) (a : ℚ) : X.Pair Y Z (a • f) l :=
  of_hom (hf.lift.smul a) (by simp)

theorem flip (hf : X.Pair Y Z f l) : Y.Pair X Z (f.flip) l := by
  have e (k : Type) [Field k] [CharZero k] (x y) :
      ext₂ k f.flip x y = ext₂ k f y x := by
    induction x using induction_emb <;> try simp [*]
    induction y using induction_emb <;> simp [*]
  constructor
  · intro x y hx hy
    rw [e]; exact hf.d hy hx
  · constructor <;> intro i j x hx y hy <;> rw [e,add_comm]
    · exact hf.mh.w _ _ _ hy _ hx
    · exact hf.mh.f _ _ _ hy _ hx
    · exact hf.mh.g _ _ _ hy _ hx
  · filter_upwards [hf.gal] with _ h x y
    rw [e,e,h]

end Pair

variable (X Y) in
theorem hom_comm : (X.tensor Y).Hom (Y.tensor X) (TensorProduct.comm ..).toLinearMap l :=
  (Y.pair_tensor X).flip.hom (by simp)

/-! ## Closure properties -/

theorem Piece.tensor (hx : X.Piece X') (hy : Y.Piece Y') :
    (X.tensor Y).Piece (X'.tensor Y') := by
  obtain ⟨A,_,_,hi,hp,ii,sp⟩ := hx
  obtain ⟨B,_,_,hj,hq,ij,sq⟩ := hy
  exact ⟨(A.X.tensor B.X).pack,_,_,hi.tensor hj,hp.tensor hq,
    map_injective_of_flat_flat _ _ ii ij,map_surjective sp sq⟩

theorem Acts.tensor {G} (hx : X.Acts G) (hy : Y.Acts G) : (X.tensor Y).Acts G := by
  intro g h hg hh
  apply LinearMap.ext
  intro z
  induction z using induction_pair with
  | pair => simp [tensor_ρ,hx hg hh,hy hg hh]
  | add => rw [map_add,map_add]; congr 1

theorem IsRealOp.tensor {c d} (hc : X.IsRealOp c) (hd : Y.IsRealOp d) :
    (X.tensor Y).IsRealOp (TensorProduct.map c d) where
  gal := by
    apply LinearMap.ext
    intro z
    induction z using induction_pair with
    | pair => rw [map_pair,hc.gal,hd.gal,tensor_ρ]
    | add => simp [*]
  filtration n z hz := by
    rw [tensor_F] at hz
    induction hz using Submodule.span_induction with
    | mem _ hz =>
      obtain ⟨i,j,rfl,x,hx,y,hy,rfl⟩ := hz
      rw [changeV_pair,map_pair]
      exact X.tensor_F_mem Y (hc.filtration _ hx) (hd.filtration _ hy)
    | zero => simp
    | add => rw [map_add,map_add]; apply Submodule.add_mem <;> assumption
    | smul => rw [map_smulₛₗ,map_smul]; apply Submodule.smul_mem; assumption

theorem RealGood.tensor (hx : X.RealGood) (hy : Y.RealGood) :
    (X.tensor Y).RealGood :=
  let ⟨_,hc⟩ := hx
  let ⟨_,hd⟩ := hy
  ⟨_,hc.tensor hd⟩

theorem Pair.act (hf : X.Pair Y Z f l) (σ : AlgAut) (x y) :
    ext₂ ℂ f (X.form.act σ x) (Y.form.act σ y) = Z.form.act σ (ext₂ ℂ f x y) := by
  induction x using X.form.induction with
  | d x hx =>
    induction y using Y.form.induction with
    | d y hy =>
      rw [X.form.act_of_mem σ hx,Y.form.act_of_mem σ hy,
        Z.form.act_of_mem σ (hf.d hx hy)]
    | add => simp [*]
    | smul => simp [map_smulₛₗ, *]
  | add => simp [*]
  | smul => simp [map_smulₛₗ, *]

variable (X Y) in
theorem tensor_act (σ : AlgAut) (x y) :
    (X.tensor Y).form.act σ (pair ℂ x y) = pair ℂ (X.form.act σ x) (Y.form.act σ y) :=
  ((X.pair_tensor (l := ⊤) Y).act σ x y).symm

theorem RationalF.tensor (hx : X.RationalF) (hy : Y.RationalF) :
    (X.tensor Y).RationalF := by
  intro n
  rw [(X.tensor Y).form.defined_iff]
  intro σ z hz
  rw [tensor_F] at hz
  induction hz using Submodule.span_induction with
  | mem _ hz =>
    obtain ⟨i,j,rfl,x,hx',y,hy',rfl⟩ := hz
    rw [tensor_act]
    exact X.tensor_F_mem Y
      (X.form.act_mem (hx _) σ hx') (Y.form.act_mem (hy _) σ hy')
  | zero => simp
  | add => rw [map_add]; apply Submodule.add_mem <;> assumption
  | smul => rw [map_smulₛₗ]; apply Submodule.smul_mem; assumption

/-! ## Associativity -/

/-- Two groupings of a triple product. -/
theorem Pair.reassoc
    {a : V →ₗ[ℚ] Q →ₗ[ℚ] U}
    {b : W →ₗ[ℚ] T →ₗ[ℚ] Q}
    {c : V ⊗[ℚ] W →ₗ[ℚ] T →ₗ[ℚ] U}
    (ha : X.Pair Y' Z' a l) (hb : Y.Pair Z Y' b l)
    (h : ∀ x y z, c (x ⊗ₜ y) z = a x (b y z)) :
    (X.tensor Y).Pair Z Z' c l := by
  have e (k : Type) [Field k] [CharZero k] (x y z) :
      ext₂ k c (pair k x y) z = ext₂ k a x (ext₂ k b y z) := by
    induction x using induction_emb <;> try simp [*]
    induction y using induction_emb <;> try simp [*]
    induction z using induction_emb <;> simp [*]
  constructor
  · intro t z ht hz
    suffices (X.tensor Y).D ≤ Z'.D.comap (((ext₂ ℂ c).flip z).restrictScalars alg) from this ht
    rw [tensor_D,Submodule.span_le]
    rintro _ ⟨x,hx,y,hy,rfl⟩
    change ext₂ ℂ c _ z ∈ Z'.D
    rw [e]
    exact ha.d hx (hb.d hy hz)
  · constructor <;> intro n k t ht z hz
    · suffices (X.tensor Y).H.W n ≤ (Z'.H.W (n+k)).comap ((ext₂ ℂ c).flip z) from this ht
      rw [tensor_W,Submodule.span_le]
      rintro _ ⟨i,j,rfl,x,hx,y,hy,rfl⟩
      rw [SetLike.mem_coe,Submodule.mem_comap,LinearMap.flip_apply,e,add_assoc]
      exact ha.mh.w _ _ _ hx _ (hb.mh.w _ _ _ hy _ hz)
    · suffices (X.tensor Y).F n ≤ (Z'.H.F (n+k)).comap ((ext₂ ℂ c).flip z) from this ht
      rw [tensor_F,Submodule.span_le]
      rintro _ ⟨i,j,rfl,x,hx,y,hy,rfl⟩
      rw [SetLike.mem_coe,Submodule.mem_comap,LinearMap.flip_apply,e,add_assoc]
      exact ha.mh.f _ _ _ hx _ (hb.mh.f _ _ _ hy _ hz)
    · suffices (X.tensor Y).H.G n ≤ (Z'.H.G (n+k)).comap ((ext₂ ℂ c).flip z) from this ht
      rw [tensor_G,Submodule.span_le]
      rintro _ ⟨i,j,rfl,x,hx,y,hy,rfl⟩
      rw [SetLike.mem_coe,Submodule.mem_comap,LinearMap.flip_apply,e,add_assoc]
      exact ha.mh.g _ _ _ hx _ (hb.mh.g _ _ _ hy _ hz)
  · filter_upwards [ha.gal,hb.gal] with _ h₁ h₂ t z
    induction t using induction_pair with
    | pair => rw [tensor_ρ,e,h₂,h₁,e]
    | add => simp [*]

variable (X Y Z) in
theorem hom_assoc :
    ((X.tensor Y).tensor Z).Hom (X.tensor (Y.tensor Z))
      (TensorProduct.assoc ..).toLinearMap l := by
  have p : (X.tensor Y).Pair Z (X.tensor (Y.tensor Z))
      (curry (TensorProduct.assoc ..).toLinearMap) l :=
    (X.pair_tensor _).reassoc (Y.pair_tensor Z) (by simp)
  exact p.hom (by simp)

end Rzn

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
