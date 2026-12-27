module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Ops
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Hom

/-!
# Products of realizations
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
variable (X : Rzn V) (Y : Rzn W) {Z : Rzn T}
  {l : Filter (GalAbs ℚ)}

theorem prod_ext {k : Type} [Field k] [CharZero k] {x y : k ⊗[ℚ] (V × W)}
    (h : (LinearMap.fst ..).baseChange k x = (LinearMap.fst ..).baseChange k y)
    (h' : (LinearMap.snd ..).baseChange k x = (LinearMap.snd ..).baseChange k y) :
    x = y := by
  apply (prodRight ℚ k k V W).injective
  apply Prod.ext
  · simpa only [BC.fst_prodRight]
  · simpa only [BC.snd_prodRight]

theorem prod_D {z} :
    z ∈ (X.prod Y).D ↔
      (LinearMap.fst ..).baseChange ℂ z ∈ X.D ∧
      (LinearMap.snd ..).baseChange ℂ z ∈ Y.D := by
  rw [←BC.fst_prodRight,←BC.snd_prodRight]; rfl

theorem prod_W (n : ℤ) {z} :
    z ∈ (X.prod Y).H.W n ↔
      (LinearMap.fst ..).baseChange ℂ z ∈ X.H.W n ∧
      (LinearMap.snd ..).baseChange ℂ z ∈ Y.H.W n := by
  rw [←BC.fst_prodRight,←BC.snd_prodRight]; rfl

theorem prod_F (n : ℤ) {z} :
    z ∈ (X.prod Y).F n ↔
      (LinearMap.fst ..).baseChange ℂ z ∈ X.F n ∧
      (LinearMap.snd ..).baseChange ℂ z ∈ Y.F n := by
  rw [←BC.fst_prodRight,←BC.snd_prodRight]; rfl

theorem prod_G (n : ℤ) {z} :
    z ∈ (X.prod Y).H.G n ↔
      (LinearMap.fst ..).baseChange ℂ z ∈ X.H.G n ∧
      (LinearMap.snd ..).baseChange ℂ z ∈ Y.H.G n := by
  rw [←BC.fst_prodRight,←BC.snd_prodRight]; rfl

private theorem prod_gal (g z) :
    prodRight ℚ ℚ_[2] ℚ_[2] V W ((X.prod Y).ρ g z) =
      (X.ρ g ((LinearMap.fst ..).baseChange ℚ_[2] z),
        Y.ρ g ((LinearMap.snd ..).baseChange ℚ_[2] z)) := by
  rw [←BC.fst_prodRight,←BC.snd_prodRight]
  exact (prodRight ℚ ℚ_[2] ℚ_[2] V W).apply_symm_apply _

theorem prod_ρ_fst (g z) :
    (LinearMap.fst ..).baseChange ℚ_[2] ((X.prod Y).ρ g z) =
      X.ρ g ((LinearMap.fst ..).baseChange ℚ_[2] z) := by
  rw [←BC.fst_prodRight,prod_gal]

theorem hom_fst : (X.prod Y).Hom X (LinearMap.fst ..) l where
  d _ h := ((prod_D ..).mp h).1
  mh := ⟨fun _ _ h => ((prod_W ..).mp h).1,
    fun _ _ h => ((prod_F ..).mp h).1, fun _ _ h => ((prod_G ..).mp h).1⟩
  gal := Eventually.of_forall (prod_ρ_fst X Y)

theorem prod_ρ_snd (g z) :
    (LinearMap.snd ..).baseChange ℚ_[2] ((X.prod Y).ρ g z) =
      Y.ρ g ((LinearMap.snd ..).baseChange ℚ_[2] z) := by
  rw [←BC.snd_prodRight,prod_gal]

theorem hom_snd : (X.prod Y).Hom Y (LinearMap.snd ..) l where
  d _ h := ((prod_D ..).mp h).2
  mh := ⟨fun _ _ h => ((prod_W ..).mp h).2,
    fun _ _ h => ((prod_F ..).mp h).2, fun _ _ h => ((prod_G ..).mp h).2⟩
  gal := Eventually.of_forall (prod_ρ_snd X Y)

private theorem bc_comp {k : Type} [Field k] [CharZero k]
    (f : V →ₗ[ℚ] W) (g : T →ₗ[ℚ] V) (x) :
    f.baseChange k (g.baseChange k x) = (f ∘ₗ g).baseChange k x := by
  rw [LinearMap.baseChange_comp]; rfl

variable {X Y}

theorem hom_prod {f : T →ₗ[ℚ] V × W}
    (h : Z.Hom X (LinearMap.fst ℚ _ _ ∘ₗ f) l)
    (h' : Z.Hom Y (LinearMap.snd ℚ _ _ ∘ₗ f) l) :
    Z.Hom (X.prod Y) f l where
  d := by
    intro z hz
    rw [prod_D,bc_comp,bc_comp]
    exact ⟨h.d hz,h'.d hz⟩
  mh := by
    constructor <;> intro i z hz
    · rw [prod_W,bc_comp,bc_comp]
      exact ⟨h.mh.w _ hz,h'.mh.w _ hz⟩
    · change _ ∈ (X.prod Y).F _
      rw [prod_F,bc_comp,bc_comp]
      exact ⟨h.mh.f _ hz,h'.mh.f _ hz⟩
    · rw [prod_G,bc_comp,bc_comp]
      exact ⟨h.mh.g _ hz,h'.mh.g _ hz⟩
  gal := by
    filter_upwards [h.gal,h'.gal] with _ h h' z
    apply prod_ext
    · rw [prod_ρ_fst,bc_comp,bc_comp,h]
    · rw [prod_ρ_snd,bc_comp,bc_comp,h']

theorem Hom.prod {f : T →ₗ[ℚ] V} {g : T →ₗ[ℚ] W}
    (hf : Z.Hom X f l) (hg : Z.Hom Y g l) :
    Z.Hom (X.prod Y) (f.prod g) l :=
  hom_prod hf hg

variable (X Y) in
theorem hom_inl : X.Hom (X.prod Y) (LinearMap.inl ..) l :=
  Hom.id.prod Hom.zero

variable (X Y) in
theorem hom_inr : Y.Hom (X.prod Y) (LinearMap.inr ..) l :=
  Hom.zero.prod Hom.id

theorem Hom.coprod {f : V →ₗ[ℚ] T} {g : W →ₗ[ℚ] T}
    (hf : X.Hom Z f l) (hg : Y.Hom Z g l) :
    (X.prod Y).Hom Z (f.coprod g) l :=
  (hf.comp (X.hom_fst Y)).add (hg.comp (X.hom_snd Y))

variable {U : Type} [AddCommGroup U] [Module ℚ U] {S : Rzn U}

theorem Hom.prodMap {f : V →ₗ[ℚ] T} {g : W →ₗ[ℚ] U}
    (hf : X.Hom Z f l) (hg : Y.Hom S g l) :
    (X.prod Y).Hom (Z.prod S) (f.prodMap g) l :=
  (hf.comp (X.hom_fst Y)).prod (hg.comp (X.hom_snd Y))

theorem Piece.prod (hx : X.Piece Z) (hy : Y.Piece S) :
    (X.prod Y).Piece (Z.prod S) := by
  obtain ⟨A,_,_,hi,hp,ii,sp⟩ := hx
  obtain ⟨B,_,_,hj,hq,ij,sq⟩ := hy
  exact ⟨(A.X.prod B.X).pack,_,_,hi.prodMap hj,hp.prodMap hq,
    ii.prodMap ij,sp.prodMap sq⟩

theorem Hom.act {f : V →ₗ[ℚ] W} (hf : X.Hom Y f l) (σ x) :
    f.baseChange ℂ (X.form.act σ x) = Y.form.act σ (f.baseChange ℂ x) :=
  (X.form.maps_iff Y.form _).mp hf.d σ x

theorem RationalF.prod (hx : X.RationalF) (hy : Y.RationalF) :
    (X.prod Y).RationalF := by
  intro i
  rw [(X.prod Y).form.defined_iff]
  intro σ z hz
  rw [prod_F] at *
  rw [(X.hom_fst (l := ⊤) Y).act,(X.hom_snd (l := ⊤) Y).act]
  exact ⟨X.form.act_mem (hx i) σ hz.1,Y.form.act_mem (hy i) σ hz.2⟩

theorem Acts.prod {G} (hx : X.Acts G) (hy : Y.Acts G) : (X.prod Y).Acts G := by
  intro g h hg hh
  apply LinearMap.ext; intro z
  apply prod_ext
  · simp [prod_ρ_fst,hx hg hh]
  · simp [prod_ρ_snd,hy hg hh]

private theorem real_square' {c : V →ₗ[ℚ] V} {d : W →ₗ[ℚ] W}
    {f : V →ₗ[ℚ] W} (hf : X.Hom Y f ⊤) (hd : Y.IsRealOp d)
    (h : f ∘ₗ c = d ∘ₗ f) :
    (∀ x, f.baseChange ℚ_[2] (c.baseChange ℚ_[2] x) = f.baseChange ℚ_[2] (X.ρ qbarConj x)) ∧
    (∀ i, ∀ ⦃x⦄, x ∈ X.F i →
      f.baseChange ℂ (c.baseChange ℂ (changeV (starRingEnd ℂ) x)) ∈ Y.F i) := by
  constructor
  · intro x
    rw [hf.gal_all,bc_comp,h,←bc_comp,hd.gal]
  · intro i x hx
    rw [bc_comp,h,←bc_comp,←changeV_baseChange]
    exact hd.filtration i (hf.mh.f i hx)

theorem IsRealOp.prod {c d} (hc : X.IsRealOp c) (hd : Y.IsRealOp d) :
    (X.prod Y).IsRealOp (c.prodMap d) := by
  have h := real_square' (c := c.prodMap d) (X.hom_fst Y) hc rfl
  have k := real_square' (c := c.prodMap d) (X.hom_snd Y) hd rfl
  exact ⟨LinearMap.ext (fun z => prod_ext (h.1 z) (k.1 z)),
    fun i _ hz => (prod_F ..).mpr ⟨h.2 i hz,k.2 i hz⟩⟩

theorem RealGood.prod (hx : X.RealGood) (hy : Y.RealGood) :
    (X.prod Y).RealGood :=
  let ⟨_,hc⟩ := hx
  let ⟨_,hd⟩ := hy
  ⟨_,hc.prod hd⟩

/-! ## Finite sums -/

variable {ι : Type} {M : ι → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module ℚ (M i)]
  [Finite ι] (A : ∀ i, Rzn (M i))

theorem pi_D {z} :
    z ∈ (pi A).D ↔ ∀ i, (LinearMap.proj i).baseChange ℂ z ∈ (A i).D :=
  ⟨fun h i => h i trivial, fun h i _ => h i⟩

theorem pi_W (n : ℤ) {z} :
    z ∈ (pi A).H.W n ↔ ∀ i, (LinearMap.proj i).baseChange ℂ z ∈ (A i).H.W n :=
  ⟨fun h i => h i trivial, fun h i _ => h i⟩

theorem pi_F (n : ℤ) {z} :
    z ∈ (pi A).F n ↔ ∀ i, (LinearMap.proj i).baseChange ℂ z ∈ (A i).F n :=
  ⟨fun h i => h i trivial, fun h i _ => h i⟩

theorem pi_G (n : ℤ) {z} :
    z ∈ (pi A).H.G n ↔ ∀ i, (LinearMap.proj i).baseChange ℂ z ∈ (A i).H.G n :=
  ⟨fun h i => h i trivial, fun h i _ => h i⟩

theorem pi_ρ (i g z) :
    (LinearMap.proj i).baseChange ℚ_[2] ((pi A).ρ g z) =
      (A i).ρ g ((LinearMap.proj i).baseChange ℚ_[2] z) :=
  BC.proj_pi_symm (fun j => (A j).ρ g ((LinearMap.proj j).baseChange ℚ_[2] z)) i

theorem hom_proj (i) : (pi A).Hom (A i) (LinearMap.proj i) l where
  d _ h := (pi_D ..).mp h i
  mh := ⟨fun _ _ h => (pi_W ..).mp h i,
    fun _ _ h => (pi_F ..).mp h i, fun _ _ h => (pi_G ..).mp h i⟩
  gal := Eventually.of_forall (pi_ρ A i)

variable {A}

theorem hom_pi {f : V →ₗ[ℚ] ∀ i, M i}
    (hf : ∀ i, X.Hom (A i) (LinearMap.proj i ∘ₗ f) l) :
    X.Hom (pi A) f l where
  d := by
    intro x hx
    apply (pi_D ..).mpr
    intro i
    rw [bc_comp]
    exact (hf i).d hx
  mh := by
    constructor <;> intro n x hx
    · apply (pi_W ..).mpr; intro i; rw [bc_comp]; exact (hf i).mh.w _ hx
    · apply (pi_F ..).mpr; intro i; rw [bc_comp]; exact (hf i).mh.f _ hx
    · apply (pi_G ..).mpr; intro i; rw [bc_comp]; exact (hf i).mh.g _ hx
  gal := by
    filter_upwards [eventually_all.mpr (fun i => (hf i).gal)] with _ h x
    apply BC.proj_ext; intro i
    rw [pi_ρ,bc_comp,bc_comp,h]

theorem Hom.pi {f : ∀ i, V →ₗ[ℚ] M i} (hf : ∀ i, X.Hom (A i) (f i) l) :
    X.Hom (Rzn.pi A) (LinearMap.pi f) l :=
  hom_pi hf

variable (A) in
theorem hom_single [DecidableEq ι] (i) :
    (A i).Hom (pi A) (LinearMap.single ℚ M i) l := by
  apply hom_pi
  intro j
  by_cases e : j = i
  · subst j
    rw [show LinearMap.proj i ∘ₗ LinearMap.single ℚ M i = LinearMap.id by ext; simp]
    exact Hom.id
  · rw [show LinearMap.proj j ∘ₗ LinearMap.single ℚ M i = 0 by ext; simp [e]]
    exact Hom.zero

theorem Hom.lsum [Fintype ι] [DecidableEq ι] {f : ∀ i, M i →ₗ[ℚ] V}
    (hf : ∀ i, (A i).Hom X (f i) l) :
    (Rzn.pi A).Hom X (LinearMap.lsum ℚ M ℚ f) l := by
  rw [LinearMap.lsum_apply]
  exact Hom.sum fun i _ => (hf i).comp (hom_proj A i)

theorem hom_of_single [DecidableEq ι] {f : (∀ i, M i) →ₗ[ℚ] V}
    (hf : ∀ i, (A i).Hom X (f ∘ₗ LinearMap.single ℚ M i) l) :
    (pi A).Hom X f l := by
  let := Fintype.ofFinite ι
  obtain ⟨g,rfl⟩ := (LinearMap.lsum ℚ M ℚ).surjective f
  apply Hom.lsum; intro i
  have e : LinearMap.lsum ℚ M ℚ g ∘ₗ LinearMap.single ℚ M i = g i :=
    congrFun ((LinearMap.lsum ℚ M ℚ).symm_apply_apply g) i
  rw [← e]; exact hf i

variable {N : ι → Type} [∀ i, AddCommGroup (N i)] [∀ i, Module ℚ (N i)]
  {B : ∀ i, Rzn (N i)}

theorem Hom.piMap {f : ∀ i, M i →ₗ[ℚ] N i}
    (hf : ∀ i, (A i).Hom (B i) (f i) l) :
    (Rzn.pi A).Hom (Rzn.pi B) (LinearMap.piMap f) l :=
  hom_pi fun i => (hf i).comp (hom_proj A i)

theorem Piece.pi (h : ∀ i, (A i).Piece (B i)) :
    (Rzn.pi A).Piece (Rzn.pi B) := by
  choose P f g hf hg inj surj using h
  refine ⟨(Rzn.pi (fun i => (P i).X)).pack,_,_,Hom.piMap hf,Hom.piMap hg,?_,?_⟩
  · exact fun _ _ e => funext fun i => inj i (congrFun e i)
  · intro x
    choose y hy using fun i => surj i (x i)
    exact ⟨y,funext hy⟩

theorem RationalF.pi (h : ∀ i, (A i).RationalF) :
    (Rzn.pi A).RationalF := by
  intro n
  rw [(Rzn.pi A).form.defined_iff]
  intro σ z hz
  rw [pi_F] at *
  intro i
  rw [(hom_proj (l := ⊤) A i).act]
  exact (A i).form.act_mem (h i n) σ (hz i)

theorem Acts.pi {G} (h : ∀ i, (A i).Acts G) : (Rzn.pi A).Acts G := by
  intro g k hg hk
  apply LinearMap.ext; intro z
  apply BC.proj_ext; intro i
  simp [pi_ρ,h i hg hk]

theorem IsRealOp.pi {c} (h : ∀ i, (A i).IsRealOp (c i)) :
    (Rzn.pi A).IsRealOp (LinearMap.piMap c) := by
  have e i := real_square' (c := LinearMap.piMap c) (hom_proj A i) (h i) rfl
  exact ⟨LinearMap.ext (fun z => BC.proj_ext (fun i => (e i).1 z)),
    fun n _ hz => (pi_F ..).mpr fun i => (e i).2 n hz⟩

theorem RealGood.pi (h : ∀ i, (A i).RealGood) : (Rzn.pi A).RealGood := by
  choose c hc using h
  exact ⟨_,IsRealOp.pi hc⟩

end Rzn

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
