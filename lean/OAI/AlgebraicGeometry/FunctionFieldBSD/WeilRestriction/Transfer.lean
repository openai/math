module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRestriction.Split
public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.API
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LFunctions.L
public import OAI.AlgebraicGeometry.FunctionFieldBSD.GlobalFunctionFields.Window
public import OAI.NumberTheory.Transcendence.MixedTate.AV.BaseChange
import OAI.AlgebraicGeometry.FunctionFieldBSD.GlobalFunctionFields.Facts
import OAI.NumberTheory.Transcendence.PeriodRelations.FrobFixed.Points
import Mathlib.LinearAlgebra.Trace

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LFunctions.KT
public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRestriction.Generic
public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRestriction.Norm
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.Variants
public import OAI.AlgebraicGeometry.FunctionFieldBSD.TateShafarevich.Spec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.VolumeTransfer
public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.PairSpec
import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.RegAPI
import OAI.AlgebraicGeometry.FunctionFieldBSD.GlobalFunctionFields.Cover
import OAI.AlgebraicGeometry.FunctionFieldBSD.LeadingCoefficient.Primary


/-!
# Trace for Weil restriction

At a finite-field point of the finite étale locus, the Frobenius
trace is the sum of the traces over the rational preimages.
After scalar extension to the algebraic closure, Weil restriction
becomes a product, and Frobenius permutes the factors: in the cyclic
trace calculation on rational Tate modules, non-fixed sheets thus
contribute zero.
-/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry Function OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

namespace Tate

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]
  (ℓ : ℕ) [Fact ℓ.Prime]

@[expose] public def trace (f : G →+ G) : ℚ_[ℓ] :=
  LinearMap.trace ℚ_[ℓ] _ (Tate.map ℓ f)

public lemma trace_zero : trace ℓ (0 : G →+ G) = 0 := by
  simp [trace]

variable [Module.Finite ℚ_[ℓ] (V G ℓ)]

public lemma trace_cycle [Module.Finite ℚ_[ℓ] (V H ℓ)] (f : G →+ H) (g : H →+ G) :
    trace ℓ (g.comp f) = trace ℓ (f.comp g) := by
  rw [trace, trace, map_comp, map_comp, LinearMap.trace_comp_comm']

public lemma trace_equiv (e : G ≃+ H) (f : G →+ G) (g : H →+ H)
    (w : ∀ x, e (f x) = g (e x)) :
    Module.Finite ℚ_[ℓ] (V H ℓ) ∧ trace ℓ f = trace ℓ g := by
  let a := e.toAddMonoidHom
  let b := f.comp e.symm.toAddMonoidHom
  have := Module.Finite.of_surjective (map ℓ a) (map_bijective ℓ e.bijective).surjective
  refine ⟨this, ?_⟩
  have u : b.comp a = f := AddMonoidHom.ext fun x => congrArg f (e.symm_apply_apply x)
  have v : a.comp b = g := AddMonoidHom.ext fun x =>
    (w _).trans (congrArg g (e.apply_symm_apply x))
  exact u ▸ v ▸ trace_cycle ℓ a b

public lemma trace_blocks {I : Type*} [Fintype I] {K : I → Type*} [∀ i, AddCommGroup (K i)]
    (p : ∀ i, G →+ K i) (hp : Bijective fun x i => p i x) (g : G →+ G) :
    ∃ j : ∀ i, K i →+ G,
      (∀ i x, p i (j i x) = x) ∧
      (∀ i z, z ≠ i → ∀ x, p z (j i x) = 0) ∧
      trace ℓ g = ∑ i, trace ℓ ((p i).comp (g.comp (j i))) := by
  classical
  let e := AddEquiv.ofBijective (AddMonoidHom.pi p) hp
  let j i := e.symm.toAddMonoidHom.comp (AddMonoidHom.single K i)
  have pj i (x) : p i (j i x) = x :=
    (congrFun (e.apply_symm_apply _) i).trans (Pi.single_eq_same i x)
  refine ⟨j, pj, fun i z h x => (congrFun (e.apply_symm_apply _) z).trans
    (Pi.single_eq_of_ne h _), ?_⟩
  have a : ∑ i, (g.comp (j i)).comp (p i) = g := by
    refine AddMonoidHom.ext fun x => ?_
    rw [AddMonoidHom.finsetSum_apply]
    change ∑ i, g (e.symm (Pi.single i (e x i))) = g x
    rw [← map_sum, ← map_sum, Finset.univ_sum_single, e.symm_apply_apply]
  trans ∑ i, trace ℓ ((g.comp (j i)).comp (p i))
  · unfold trace
    rw [← map_sum, ← map_sum, a]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := Module.Finite.of_injective (map ℓ (j i)) (map_injective ℓ (LeftInverse.injective (pj i)))
  exact trace_cycle ..

end Tate

namespace WeilRes

variable {k Ω : Type} [Field k] [Finite k] [Field Ω]
  (b : k →+* Ω) (σ : Ω →+* Ω) (hσ : ∀ z, (σ z) ^ Nat.card k = z)
  {X Y : Scheme.{0}} {f : Y ⟶ X}
  (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0)

include hσ

private lemma fix (x : X.pt k) : Sp.map σ ≫ (x.map b).hom = (x.map b).hom := by
  have e : Sp.map σ ≫ Sp.map b = Sp.map b :=
    congrArg Scheme.pt.hom (FFPoly.fixes_geo b σ hσ)
  change _ ≫ Sp.map b ≫ x.hom = Sp.map b ≫ x.hom
  rw [← Category.assoc, e]

private lemma desc (a : X.pt Ω) (ha : a.map σ = a) :
    ∃ x : X.pt k, x.map b = a := by
  rw [Scheme.pt.exists_map_field_iff]
  rintro _ ⟨z,rfl⟩
  apply OAI.NumberTheory.Transcendence.PeriodRelations.FrobFixed.mem_range
  have h := hσ (a.eval z)
  rwa [← Scheme.pt.eval_map, ha] at h

variable [FFPoly.Available] [IsAlgClosed Ω]
include hℓ

private lemma read {R : AGp X} (hr : R.Good)
    (x : X.pt k) (a : Sp Ω ⟶ X) (ha : (Sp.pt b).hom ≫ x.hom = a) (e : Sp.map σ ≫ a = a) :
    Module.Finite ℚ_[ℓ] (Tate.V (Sec R a) ℓ) ∧
    (FFPoly.tr (R.baseChange x.hom) : ℚ_[ℓ]) =
      Tate.trace ℓ (Sec.pull (E := R) (Sp.map σ) e) := by
  subst a
  let r := FFPoly.result (hr.baseChange x.hom)
  have := r.finiteV b ℓ hℓ
  let h := FFPoly.fixes_geo b σ hσ
  have j := Tate.trace_equiv ℓ
    ((Sec.ofPt (q := Sp.pt b)).trans (Sec.cart (R.cart x.hom) rfl))
    ((R.baseChange x.hom).map σ h) (Sec.pull (Sp.map σ) e)
    fun z => cart_pull _ _ (congrArg Scheme.pt.hom h) (Sec.ofPt z)
  exact ⟨j.1, (r.trace b ℓ hℓ σ hσ h).trans j.2⟩

omit hℓ [FFPoly.Available] in
private lemma sum_fixed {I M : Type} [Fintype I] [AddCommMonoid M]
    (x : X.pt k) {v : I → (Sp Ω ⟶ Y)} (s : Res.Sheets f (x.map b).hom v)
    [Fintype {y // f.pt y = x}] (a : I → M) (c : Y.pt k → M)
    (hz : ∀ i, Sp.map σ ≫ v i ≠ v i → a i = 0)
    (he : ∀ y i, v i = (y.map b).hom → a i = c y) :
    ∑ i, a i = ∑ y : {y // f.pt y = x}, c y := by
  have h (y : {y // f.pt y = x}) : ∃! i, v i = (y.val.map b).hom := by
    have l := (Scheme.pt.pt_map f y.val b).trans (congrArg (·.map b) y.property)
    simpa using s.full (𝟙 _) _ ((Category.id_comp _).trans (congrArg Scheme.pt.hom l.symm))
  choose g hg using fun y => (h y).exists
  refine (Fintype.sum_of_injective g ?_ _ _ ?_ (fun y => (he _ _ (hg y)).symm)).symm
  · intro y z e
    exact Subtype.ext (Scheme.pt.map_field_injective b (Scheme.pt.ext
      ((hg y).symm.trans ((congrArg v e).trans (hg z)))))
  · intro i hi
    refine hz i fun E => hi ?_
    obtain ⟨y,ey⟩ := desc b σ hσ ⟨v i⟩ (Scheme.pt.ext E)
    have hy : f.pt y = x := Scheme.pt.map_field_injective b (by
      dsimp only
      rw [← Scheme.pt.pt_map, ey]
      exact Scheme.pt.ext (s.over i))
    exact ⟨⟨y,hy⟩,(h _).unique (hg _) (congrArg Scheme.pt.hom ey.symm)⟩

variable [IsFinite f] [Etale f] {R : AGp X} {A : AGp Y}

include b in
private lemma trace_fiber₀ (r : WeilRes f R A) (hr : R.Good) (ha : A.Good)
    (x : X.pt k) [Fintype {y // f.pt y = x}] :
    (FFPoly.tr (R.baseChange x.hom) : ℚ_[ℓ]) =
      ∑ y : {y // f.pt y = x}, (FFPoly.tr (A.baseChange y.val.hom) : ℚ_[ℓ]) := by
  let t := (x.map b).hom
  have h : Sp.map σ ≫ t = t := fix b σ hσ x
  obtain ⟨_,e⟩ := read b σ hσ ℓ hℓ hr x t rfl h
  obtain ⟨I,_,v,s⟩ := Res.sheets_geom f t
  have w (i) : 𝟙 _ ≫ t = v i ≫ f := by rw [Category.id_comp, s.over]
  let g := Sec.pull (E := R) (Sp.map σ) h
  let p i := r.proj _ (w i)
  obtain ⟨j,jp,jz,ej⟩ := Tate.trace_blocks ℓ p (r.bijective_sheets s w) g
  have act (i z : I) (l : Sp.map σ ≫ v z = v i) (a) :
      p i (g a) = Sec.pull (Sp.map σ) l (p z a) :=
    r.natural _ _ _ _ (by simp) _
  refine e.trans (ej.trans (sum_fixed b σ hσ x s _ (fun y =>
    (FFPoly.tr (A.baseChange y.hom) : ℚ_[ℓ])) ?_ ?_))
  · intro i hi
    obtain ⟨z,l⟩ := (s.full (Sp.map σ) (v i) (by rw [h, s.over])).exists
    have ne : z ≠ i := by rintro rfl; contradiction
    have : (p i).comp (g.comp (j i)) = 0 :=
      AddMonoidHom.ext fun a => (act i z l (j i a)).trans (by rw [jz _ _ ne, map_zero]; rfl)
    rw [this, Tate.trace_zero]
  · intro y i hy
    have l : Sp.map σ ≫ v i = v i := by rw [hy]; exact fix b σ hσ y
    have : (p i).comp (g.comp (j i)) = Sec.pull _ l :=
      AddMonoidHom.ext fun a => (act i i l (j i a)).trans (by rw [jp])
    rw [this]
    exact (read b σ hσ ℓ hℓ ha y (v i) hy.symm l).2.symm

omit hℓ hσ

public lemma trace_fiber (r : WeilRes f R A) (hr : R.Good) (ha : A.Good)
    (x : X.pt k) [Fintype {y // f.pt y = x}] :
    FFPoly.tr (R.baseChange x.hom) =
      ∑ y : {y // f.pt y = x}, FFPoly.tr (A.baseChange y.val.hom) := by
  obtain ⟨p,_,hp⟩ := FFPoly.exists_ell k
  let a := algebraMap k (AlgebraicClosure k)
  obtain ⟨g,hg⟩ := FFPoly.exists_geo a
  apply (algebraMap ℚ ℚ_[p]).injective
  rw [map_sum]
  exact trace_fiber₀ a g hg p hp r hr ha x

public lemma traceSum_eq (r : WeilRes f R A) (hr : R.Good) (ha : A.Good)
    [Finite (X.pt k)] [Finite (Y.pt k)] :
    traceSum R k = traceSum A k := by
  classical
  let := Fintype.ofFinite (X.pt k)
  let := Fintype.ofFinite (Y.pt k)
  rw [traceSum, traceSum, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    ← Fintype.sum_fiberwise (f.pt (A := k))]
  exact Finset.sum_congr rfl fun x _ => r.trace_fiber hr ha x

public theorem isL_window {B C : Base} {s : Window B} {t : Window C}
    {d : s.U ⟶ t.U} [IsFinite d] [Etale d]
    {R : AGp t.U} {A : AGp s.U} (r : WeilRes d R A) (hr : R.Good) (ha : A.Good)
    (p : ℕ) [Fact p.Prime] (L : PolyFrac ℚ) :
    IsL p R L ↔ IsL p A L := by
  refine forall_congr' fun n => forall_congr' fun hn => ?_
  have : NeZero n := ⟨hn.ne'⟩
  have := s.finite_pt (GaloisField p n)
  have := t.finite_pt (GaloisField p n)
  rw [r.traceSum_eq hr ha]

end OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRes

/-! ## Heights -/

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Res

variable {B C : Base} {f : BaseCover B C} {t : Window C}

public lemma height_agrees [NeronIdentity] {A D : AGp (Sp B.K)}
    {N : NeronModel B.η.hom A} {M : NeronModel B.η.hom D}
    (R : Restricted f t N) (S : Restricted f t M)
    (ha : A.AbVar) (hd : D.AbVar)
    {P : N.G.Bi M.G} {Q : R.model.G.Bi S.model.G}
    (n : R.res.IsNorm S.res P Q)
    (z : (N.G.prod M.G).origin P = 0)
    {h : A.ratPt →+ D.ratPt →+ ℚ} {k : R.A.ratPt →+ S.A.ratPt →+ ℚ}
    (hh : IsHeight B A D (P.base N.cart M.cart) h)
    (hk : IsHeight C R.A S.A (Q.base R.model.cart S.model.cart) k)
    (x : R.A.ratPt) (y : S.A.ratPt) :
    k x y = h (R.rat x) (S.rat y) := by
  obtain ⟨I⟩ := NeronIdentity.nonempty _ ha N
  obtain ⟨J⟩ := NeronIdentity.nonempty _ hd M
  obtain ⟨I'⟩ := NeronIdentity.nonempty _ R.av R.model
  obtain ⟨J'⟩ := NeronIdentity.nonempty _ S.av S.model
  obtain ⟨a,b,ha,hb,H⟩ := hh.neron_sections I J P rfl z
  obtain ⟨c,d,hc,hd,K⟩ := hk.neron_sections I' J' Q rfl
    (by rw [n.origin,z,Scheme.Hom.picNorm_zero])
  obtain ⟨u,rfl⟩ := (R.model.mapping.bijective_secEval R.model.cart).surjective x
  obtain ⟨v,rfl⟩ := (S.model.mapping.bijective_secEval S.model.cart).surjective y
  rw [R.rat_secEval, S.rat_secEval]
  have sq : IsPullback f.hom (𝟙 _) (𝟙 _) f.hom := .of_vert_isIso ⟨by simp⟩
  have e := K (a • u) (b • v)
  rw [n sq, f.degQ_picNorm, ← R.res.global_apply, ← S.res.global_apply,
    smul_comm c a, smul_comm d b, map_nsmul R.res.global, map_nsmul S.res.global, ← H] at e
  simp only [map_nsmul, AddMonoidHom.nsmul_apply] at e
  exact nsmul_right_injective hc.ne' (nsmul_right_injective ha.ne'
    (nsmul_right_injective hd.ne' (nsmul_right_injective hb.ne' e)))

/-! ## Transfer arithmetic -/

variable {s : Window B}

lemma KT_transport (F : Family s) (G : Family t)
    (e : C.Sha G.Aη ≃+ B.Sha F.Aη)
    (a : G.Aη.ratPt ≃+ F.Aη.ratPt)
    (b : G.Dη.ratPt ≃+ F.Dη.ratPt)
    (hh : ∀ h, IsHeight B F.Aη F.Dη F.Pη h →
      ∃ k, IsHeight C G.Aη G.Dη G.Pη k ∧ ∀ x y, k x y = h (a x) (b y))
    (vol : C.volume G.N.G t.ends = B.volume F.N.G s.ends)
    (l : ∀ L, IsL C.p G.A L → IsL B.p F.A L)
    (kt : G.KT) : F.KT := by
  rintro ⟨p,hp,fin⟩ _ _ h H d reg pos
  have fp : Finite (AddCommGroup.primaryComponent (C.Sha G.Aη) p) :=
    Finite.of_injective (fun x => (⟨_,Index.primary_map e.toAddMonoidHom x.property⟩ :
        AddCommGroup.primaryComponent (B.Sha F.Aη) p))
      (fun _ _ q => Subtype.ext (e.injective (congrArg Subtype.val q)))
  obtain ⟨k,K,w⟩ := hh h H
  obtain ⟨_,L,hl,v⟩ := kt ⟨p,hp,fp⟩ (.equiv a.symm.toIntLinearEquiv)
    (.equiv b.symm.toIntLinearEquiv) k K d (reg.congr a.symm b.symm (by simp [w])) pos
  rw [a.toIntLinearEquiv.finrank_eq, Family.leading, vol, Nat.card_congr e.toEquiv,
    torOrd_congr a, torOrd_congr b] at v
  exact ⟨Finite.of_equiv _ e.toEquiv,L,l L hl,v⟩

lemma isL_cast {p q : ℕ} [Fact p.Prime] [Fact q.Prime] {X : Scheme} {A : AGp X}
    {L} (h : p = q) : IsL p A L → IsL q A L := by
  subst h; exact id

lemma pair_generic (F : Family s) (P : F.N.G.Bi F.M.G)
    (p : P.base F.aU F.dU = F.P) :
    P.base F.N.cart F.M.cart = F.Pη := by
  rw [← F.aη_comp, ← F.dη_comp, P.base_cast, P.base_comp, p]
  rfl

section
variable [AGp.DualTheory] [NeronIdentity] [VolumeTransfer] [ShaOpen] [FFPoly.Available]

lemma KT_transfer (u : OverCover f s t) [Etale u.hom] (F : Family s) (G : Family t)
    (r : WeilRes f.hom G.N.G F.N.G) (d : WeilRes f.hom G.M.G F.M.G)
    (P : F.N.G.Bi F.M.G) (Q : G.N.G.Bi G.M.G)
    (p : P.base F.N.cart F.M.cart = F.Pη)
    (q : Q.base G.N.cart G.M.cart = G.Pη)
    (z : (F.N.G.prod F.M.G).origin P = 0) (n : r.IsNorm d P Q)
    (kt : G.KT) : F.KT := by
  let R : Restricted f t F.N := ⟨_,G.isDual.left,G.N,r,_,G.aU,G.dual.left⟩
  let S : Restricted f t F.M := ⟨_,G.isDual.right,G.M,d,_,G.dU,G.dual.right⟩
  obtain ⟨e⟩ := ShaOpen.transfer f F.Aη G.Aη R.generic
  refine KT_transport F G e R.rat S.rat ?_ (VolumeTransfer.eq u r) ?_ kt
  · intro h H
    obtain ⟨I⟩ := NeronIdentity.nonempty _ G.isDual.left G.N
    obtain ⟨J⟩ := NeronIdentity.nonempty _ G.isDual.right G.M
    obtain ⟨k,K⟩ := (I.height J G.isDual.bi).exists
    refine ⟨k,K,?_⟩
    rw [← p] at H
    rw [← q] at K
    exact height_agrees R S F.isDual.left F.isDual.right n z H K
  · intro L g
    exact isL_cast f.p_eq (((r.baseChange u.cart.flip G.aU F.aU).isL_window
      G.dual.left.toGood F.dual.left.toGood C.p L).mp g)

attribute [local instance] Base.noetherian

public theorem KT_of_cover [WeilTheory] [Neron]
    (u : OverCover f s t) [Etale u.hom] (kt : ∀ G : Family t, G.KT) (F : Family s) : F.KT := by
  have : AlgebraicGeometry.IsNoetherian s.U := {}
  have : AlgebraicGeometry.IsNoetherian t.U := {}
  obtain ⟨P,p,z⟩ := F.P.originExtension B.π.isRegularLocalRing F.aU F.dU
    inferInstance inferInstance F.dual.bi.origin
  obtain ⟨R⟩ := exists_restricted u F.isDual.left F.N F.aU F.dual.left
  obtain ⟨S⟩ := exists_restricted u F.isDual.right F.M F.dU F.dual.right
  obtain ⟨Q,n⟩ := R.res.exists_norm S.res f.normable P
  have l : WeilRes.IsNorm
      (R.res.baseChange u.cart.flip R.cart F.aU)
      (S.res.baseChange u.cart.flip S.cart F.dU) _ _ := n.base
    (R.res.compatible_baseChange u.cart.flip R.cart F.aU)
    (S.res.compatible_baseChange u.cart.flip S.cart F.dU)
  rw [p] at l
  let G : Family t :=
    ⟨_,_,_,l.dual (t.j ≫ C.π).isRegularLocalRing R.ab S.ab F.dual,
     _,_,R.model,S.model,R.cart,S.cart⟩
  exact KT_transfer u F G R.res S.res P Q (pair_generic F P p)
    (pair_generic G Q rfl) z n (kt G)

end

/-! ## Spreading -/

section

variable [AGp.DualTheory] [Neron] [AGp.PairSpreadTheory]
attribute [local instance] Base.noetherian

public lemma spread_pair {A D : AGp (Sp B.K)}
    {N : NeronModel B.η.hom A} {M : NeronModel B.η.hom D}
    (P : N.G.Bi M.G)
    (z : (N.G.prod M.G).origin P = 0)
    (h : A.IsDual D (P.base N.cart M.cart)) :
    ∃ W : B.X.Opens, (W : Set B.X).Nonempty ∧
      ∀ {T : Scheme} (b : T ⟶ B.X), Set.range b ⊆ W →
      ∀ {G J : AGp T} (i : AGp.Cart b G N.G) (j : AGp.Cart b J M.G),
        G.DualPair J (P.base i j) := by
  obtain ⟨U,hu,u⟩ := Neron.ab_var B h.left N
  obtain ⟨V,hv,v⟩ := Neron.ab_var B h.right M
  have : Nonempty ((U ⊓ V : B.X.Opens) : Scheme) := ⟨⟨_,hu,hv⟩⟩
  let w := Base.window (U ⊓ V : B.X.Opens).ι
  let c := N.G.cart w.j
  let e := M.G.cart w.j
  obtain ⟨c',-⟩ := c.exists_factor (N.G.cart U.ι)
    (B.X.homOfLE_ι (inf_le_left (b := V)))
  obtain ⟨e',-⟩ := e.exists_factor (M.G.cart V.ι)
    (B.X.homOfLE_ι (inf_le_right (a := U)))
  have ha := u.of_cart c'
  have hd := v.of_cart e'
  obtain ⟨a,ea⟩ := N.cart.exists_factor c w.triangle
  obtain ⟨d,ed⟩ := M.cart.exists_factor e w.triangle
  rw [← ea, ← ed, P.base_cast, P.base_comp] at h
  have : AlgebraicGeometry.IsNoetherian w.U := {}
  have sq : IsPullback (𝟙 _) w.η B.η.hom w.j :=
    IsPullback.of_horiz_isIso_mono ⟨(Category.id_comp _).trans w.triangle.symm⟩
  have : Flat w.η := MorphismProperty.of_isPullback (P := @Flat) sq inferInstance
  have : Mono w.η := sq.mono_snd_of_mono
  have bi := AGp.IsBi.vertical (w.j ≫ B.π).isRegularLocalRing a d ha.toGood hd.toGood
    (P.base c e) (by rw [P.origin_base, z, map_zero]) h.bi
  have zero : (B.p : Γ(w.U, ⊤)) = 0 := by
    rw [← map_natCast (w.j ≫ B.π).appTop.hom, ← map_natCast Sp.global,
      CharP.cast_eq_zero, map_zero, map_zero]
  obtain ⟨O,ho,H⟩ := AGp.PairSpreadTheory.spread B.p B.prime zero ha hd bi a d h
  refine ⟨(O.ι ≫ w.j).opensRange, ⟨_,⟨⟨_,ho default⟩,rfl⟩⟩,?_⟩
  intro T b hb G J i j
  let l := IsOpenImmersion.lift (O.ι ≫ w.j) b hb
  have r : (l ≫ O.ι) ≫ w.j = b := (Category.assoc ..).trans (IsOpenImmersion.lift_fac ..)
  obtain ⟨i',hi⟩ := i.exists_factor c r
  obtain ⟨j',hj⟩ := j.exists_factor e r
  rw [← hi, ← hj, P.base_cast, P.base_comp]
  exact H _ (fun x => (l x).property) _ _

end

attribute [local instance] Base.noetherian

public instance [GmKT] [FFPoly.Available] [AGp.PairSpreadTheory] [WeilTheory]
    [AGp.DualTheory] [Neron] [NeronIdentity] [BaseTools] [VolumeTransfer] [ShaOpen] :
    SpreadKT where
  spread B motive step A D P dual N M := by
    obtain ⟨L,rfl,z⟩ := P.originExtension B.π.isRegularLocalRing N.cart M.cart
      inferInstance inferInstance dual.bi.origin
    obtain ⟨W,hw,h⟩ := spread_pair L z dual
    obtain ⟨g,w,u,_,b⟩ := BaseTools.belyi B W hw
    let F : Family w :=
      ⟨_,_,_,h w.j b (N.G.cart _) (M.G.cart _),A,D,N,M,N.G.cart _,M.G.cart _⟩
    have eq : L.base N.cart M.cart = F.Pη := pair_generic F L rfl
    rw [eq]
    exact step w F (KT_of_cover u (GmKT.holds B.p) F)

end OAI.AlgebraicGeometry.FunctionFieldBSD.Res
