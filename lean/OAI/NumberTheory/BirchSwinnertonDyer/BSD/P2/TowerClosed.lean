module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TowerEnd.TowerRank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Txn.TowerRel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Descends
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Slot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SatHigh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ProbeHigh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatOps
public import Mathlib.CategoryTheory.Idempotents.Basic

/-! # Transactions intertwining tower operations

* The relation is closed, provided the transaction has continuity and respects rays.
* Simulated Sat actions are related.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter Topology

namespace BSD.P2
open SharedCat QSlot TowerEnd
open scoped ERankMetric

variable {I : Type} [Finite I] [LinearOrder I]
  {W : Type} [AddCommGroup W] [PartialOrder W]
  {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  {M : Type*} [Category* M] [Preadditive M]
  {A : Type*} [Category* A] [Abelian A] [LengthInf A]
variable {J : Type} [Finite J] [LinearOrder J]
  {V : Type} [AddCommGroup V] [PartialOrder V]
  {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
  {N : Type*} [Category* N] [Preadditive N]
  {B : Type*} [Category* B] [Abelian B] [LengthInf B]
  [IsOrderedAddMonoid W] [IsDirectedOrder W] [IsOrderedAddMonoid V] [IsDirectedOrder V]

variable {r : RayData I W T} {s : RayData J V U}
  {P : Obj M ⥤ A} {Q : Obj N ⥤ B}
  {X : Sh I T (Obj M)} {Y : Sh J U (Obj N)}
  {F : Obj M ⥤ Obj N} {τ : TMap T U} {S : Txn F τ X Y}
  {ps : List (Cut T)} {qs : List (Cut U)}


namespace Txn

lemma isClosed_towerRel [P.Additive] [Q.Additive] [F.Additive] (S : Txn F τ X Y)
    (ps : List (Cut T)) (qs : List (Cut U))
    (hx : Setting r P X) (hy : Setting s Q Y)
    (hray : τ.Rays r s)
    (hrep : ∀ c, (reps M).essImage c → (reps N).essImage (F.obj c))
    (hc : PMatProbe.Continues P Q F) :
    letI := TowerEnd.rank P X ps
    letI := TowerEnd.rank Q Y qs
    IsClosed {p : TowerEnd X ps × TowerEnd Y qs | S.TowerRel p.1 p.2} := by
  let := TowerEnd.rank P X ps
  let := TowerEnd.rank Q Y qs
  have := hx.full
  have := hy.full
  rw [isClosed_iff_frequently]
  intro a ha us vs hu hv lx ly R hR
  apply natRel_high hray (hy.mat hv).toIsWeak
  filter_upwards [(hx.mat hu).repr_high] with t ht
  have hF := hrep _ ht
  apply hy.measures.injective_essImage hF (show (reps N).essImage ((Γ (QSlot Y vs)).obj (τ t)) from by
    obtain ⟨c,⟨i⟩⟩ := hF
    exact ⟨c,⟨i ≪≫ R.app t⟩⟩)
  let G (p : TowerEnd X ps × TowerEnd Y qs) := gamma us lx t p.1
  have tl : Tendsto (fun p => Q.map (F.map (G p).coeHom)) (𝓝 a)
      (𝓝 (Q.map (F.map (G a).coeHom))) :=
    hc.tendsto_essImage ht ht (((hx.continuous_probe hu lx t).comp continuous_fst).tendsto a)


  let H (p : TowerEnd X ps × TowerEnd Y qs) := gamma vs ly (τ t) p.2
  have tr : Tendsto (fun p => Q.map (H p).coeHom) (𝓝 a)
      (𝓝 (Q.map (H a).coeHom)) :=
    ((hy.continuous_probe hv ly (τ t)).comp continuous_snd).tendsto a
  rw [Q.map_comp,Q.map_comp]
  refine tendsto_nhds_unique_of_frequently_eq (ERankMetric.tendsto_post tl _)
    (ERankMetric.tendsto_pre tr _) (ha.mono fun p hp => ?_)
  rw [← Q.map_comp, ← Q.map_comp]
  exact congrArg _ ((show S.TowerRel p.1 p.2 from hp) hu hv lx ly hR t)


/-- Slotwise compatibility in spite of a shift, if the increase paying that
shift is invertible on one side. -/
lemma towerRel_simulates [F.PreservesEpimorphisms]
    (hx : Setting r P X) (hy : Setting s Q Y)
    (hray : τ.Rays r s) {d : T} {e : U}
    {a : TowerEnd X ps} {b : TowerEnd Y qs} {f : Sat X X d} {g : Sat Y Y e}
    (ha : Simulates a f) (hb : Simulates b g) (hfg : S.Rel S f g)
    (hi : IsoFee X ps d) :
    S.TowerRel a b := by
  intro us vs hu hv lx ly R hR
  apply natRel_high hray (hy.mat hv).toIsWeak
  filter_upwards [hx.epi hu] with t ht
  have hdesc : S.Rel R ((f.qslot us).prepend (π X us)) ((g.qslot vs).prepend (π Y vs)) := by
    convert hfg.append hR using 1
    · exact Sat.ext (f.π_qslot us)
    · exact Sat.ext (g.π_qslot vs)
  rw [ha.eq us lx, hb.eq vs ly] at hdesc
  have hc := hdesc.comm t _ le_rfl
  simp only [Sat.Γ_prepend, Sat.Γ_relax, Sat.Γ_ofNat,
    Sat.prepend_app, Sat.relax_app, Sat.ofNat_app] at hc

  have ht' : t ≤ t+d := le_add_of_nonneg_right ha.nonneg
  have := hi us lx t ht'
  have : IsIso ((Γ (QSlot X us)).map (homOfLE ht')) :=
    (sections I _).map_isIso _
  let m := (Γ (QSlot Y vs)).map (homOfLE (τ.monotone ht'))
  have : IsIso ((R.app t).hom ≫ m) := by dsimp only [m]; rw [← R.naturality ht']; infer_instance
  have : IsIso m := IsIso.of_isIso_comp_left (R.app t).hom m
  rw [← cancel_mono m, ← cancel_epi (F.map ((Γmap (π X us)).app t))]
  rw [F.map_comp_assoc, F.map_comp_assoc, R.naturality ht', ← hR.comm_assoc] at hc
  simpa only [Category.assoc] using hc

/-- Pass through redundant quotient by cancelling a single epi. -/
lemma redundant_square {C : Type*} [Category* C] {A B A₁ A₂ B₁ B₂ : C}
    {p₁ : A ⟶ A₁} {p₂ : A ⟶ A₂} {q₁ : B ⟶ B₁} {q₂ : B ⟶ B₂}
    {f : A ⟶ B} {f₁ : A₁ ⟶ B₁} {f₂ : A₂ ⟶ B₂}
    {a₁ : A₁ ⟶ A₁} {a₂ : A₂ ⟶ A₂} {b₁ : B₁ ⟶ B₁} {b₂ : B₂ ⟶ B₂}
    {u : A₁ ⟶ A₂} {v : B₁ ⟶ B₂}
    [Epi p₁] [Epi p₂]
    (h₁ : p₁ ≫ f₁ = f ≫ q₁)
    (h₂ : p₂ ≫ f₂ = f ≫ q₂)
    (h : a₁ ≫ f₁ = f₁ ≫ b₁)
    (hp : p₁ ≫ u = p₂) (hq : q₁ ≫ v = q₂)
    (hu : u ≫ a₂ = a₁ ≫ u) (hv : v ≫ b₂ = b₁ ≫ v) :
    a₂ ≫ f₂ = f₂ ≫ b₂ := by
  have hf : u ≫ f₂ = f₁ ≫ v := by
    rw [← cancel_epi p₁, ← Category.assoc, hp, h₂, ← Category.assoc _ f₁, h₁,
      Category.assoc,hq]
  rw [← cancel_epi p₂, ← hp, Category.assoc, Category.assoc]
  congr 1
  rw [← Category.assoc,hu,Category.assoc,hf]

  rw [← Category.assoc,h,Category.assoc,← hv, ← Category.assoc, ← hf, Category.assoc]

omit [LinearOrder I] in
lemma gamma_pi_res {C : Type*} [Category* C] [Abelian C] {X : Sh I T C}
    {ps qs} (h : Restr X ps qs) (t : T) :
    (Γmap (π X ps)).app t ≫ (Γmap (res X _ _ h)).app t = (Γmap (π X qs)).app t := by
  rw [← π_res X _ _ h]
  exact ((sections I _).map_comp _ _).symm

omit [Finite I] [LinearOrder I] [Finite J] [LinearOrder J] in
lemma common_level {us vs} (hx : Live X ps us) (hy : Live Y qs vs) :
    ∃ n, Restr X (level ps n) us ∧ Restr Y (level qs n) vs := by
  obtain ⟨n,hn⟩ := hx.exists_level
  obtain ⟨m,hm⟩ := hy.exists_level
  exact ⟨_,(Restr.level X ps (le_max_left n m)).trans hn,
    (Restr.level Y qs (le_max_right n m)).trans hm⟩

/-- Testing at levels is sufficient. -/
lemma towerRel_of_levels [F.PreservesEpimorphisms]
    (hx : Setting r P X) (hy : Setting s Q Y) (hp : Regular X ps)
    (hray : τ.Rays r s)
    {a : TowerEnd X ps} {b : TowerEnd Y qs}
    (h : ∀ n, ∃ R : Txn F τ (QSlot X (level ps n)) (QSlot Y (level qs n)),
      S.NatRel R (π _ _) (π _ _) ∧ R.NatRel R (atLevel n a) (atLevel n b)) :
    S.TowerRel a b := by
  intro us vs hu hv lx ly R hR
  obtain ⟨n,r₁,r₂⟩ := common_level lx ly
  obtain ⟨R',hR',h⟩ := h n

  apply natRel_high hray (hy.mat hv).toIsWeak
  filter_upwards [hx.epi hu, hx.epi (hx.regular_level hp n)] with t i j
  apply redundant_square (u := F.map ((Γmap (res X _ _ r₁)).app t))
    (hR'.comm t) (hR.comm t) (h.comm t) _ (gamma_pi_res r₂ (τ t))
  · rw [← F.map_comp, ← F.map_comp]
    exact congrArg _ (res_gamma a (.level X ps n) r₁ t)
  · exact res_gamma b (.level Y qs n) r₂ (τ t)
  · rw [← F.map_comp, gamma_pi_res]


end Txn

/-- Mild exactness of a tensor, in either order. -/
structure StackExact {M L E : Type*} [Category* M] [Preadditive M]
    [Category* L] [Preadditive L] [Category* E] [Abelian E]
    (μ : BiAdd (Obj M) (Obj L) E) : Prop where
  left {c} : (reps M).essImage c → PreservesFiniteLimits (μ.left c) ∧ PreservesFiniteColimits (μ.left c)
  right {c} : (reps L).essImage c → PreservesFiniteLimits (μ.right c) ∧ PreservesFiniteColimits (μ.right c)
  either : (∀ c, PreservesFiniteLimits (μ.left c)) ∨ ∀ c, PreservesFiniteLimits (μ.right c)

lemma StackExact.flip {M L E : Type*} [Category* M] [Preadditive M]
    [Category* L] [Preadditive L] [Category* E] [Abelian E]
    {μ : BiAdd (Obj M) (Obj L) E} (h : StackExact μ) : StackExact μ.flip :=
  ⟨h.right,h.left,h.either.symm⟩


namespace Stack

variable {K : Type} [Finite K] [LinearOrder K]
  {W' : Type} [AddCommGroup W'] [PartialOrder W'] [IsDirectedOrder W']
  {T' : Type*} [AddCommGroup T'] [Preorder T'] [IsOrderedAddMonoid T']
  {L : Type*} [Category* L] [Preadditive L]
  {r' : RayData K W' T'} {X' : Sh K T' (Obj L)}
  {μ : BiAdd (Obj M) (Obj L) (Obj N)} {σ : TMap₂ T T' U}
  {D : Stack μ σ X X' Y}

section

variable {A : Sh I T (Obj M)} {B : Sh K T' (Obj L)} {C : Sh J U (Obj N)}

private def sq (S : Stack μ σ A B C) (D : Stack μ σ X X' Y) (f : A ⟶ X) (g : B ⟶ X') (k : C ⟶ Y)
    (x : T) (y : T') : Prop :=
    μ.map ((Γmap f).app x) ((Γmap g).app y) ≫ (D.app x y).hom =
      (S.app x y).hom ≫ (Γmap k).app (σ x y)

variable {S : Stack μ σ A B C} {f : A ⟶ X} {g : B ⟶ X'} {k : C ⟶ Y}

omit [IsOrderedAddMonoid W] in
private lemma sq_left (hX : IsPMat r X) (y : T')
    (he : PreservesFiniteLimits (μ.right ((Γ X').obj y)))
    (h : ∀ᶠ x in r.high, S.sq D f g k x y) (x : T) :
    S.sq D f g k x y := by
  obtain ⟨ds,le,e,m⟩ := hX.toIsWeak.detect_high (μ.right ((Γ X').obj y)) h x
  change Mono (biproduct.lift (fun c => μ.map ((Γ X).map (homOfLE (le c))) (𝟙 ((Γ X').obj y)))) at m
  unfold sq at e ⊢
  rw [← cancel_mono (D.app x y).inv]
  apply m.right_cancellation
  apply biproduct.hom_ext
  intro c
  simp only [Category.assoc, biproduct.lift_π, Iso.hom_inv_id_assoc]
  rw [← cancel_mono (D.app (ds c) y).hom]
  have en := D.naturality (le c) (le_refl y)
  rw [show homOfLE (le_refl y) = 𝟙 y by rfl, (Γ X').map_id] at en
  simp only [Category.assoc]
  rw [← Category.assoc, μ.comp_map, ← NatTrans.naturality]
  conv_lhs => rw [Category.comp_id, ← Category.id_comp ((Γmap g).app y)]
  have en' := S.naturality (le c) (le_refl y)
  rw [show homOfLE (le_refl y) = 𝟙 y by rfl, (Γ B).map_id] at en'
  rw [μ.map_comp, Category.assoc, e c, ← Category.assoc, en, Category.assoc,
    ← Category.assoc, en', Category.assoc, NatTrans.naturality]
  simp only [Iso.inv_hom_id_assoc]


omit [IsOrderedAddMonoid W] in
private lemma sq_high (e : StackExact μ) (hX : IsPMat r X) (hX' : IsPMat r' X')
    {p : T → Prop} {q : T' → Prop}
    (hp : ∀ᶠ x in r.high, p x) (hq : ∀ᶠ y in r'.high, q y)
    (h : ∀ x y, p x → q y → S.sq D f g k x y) :
    S.NatRel D f g k := by
  intro x y
  change S.sq D f g k x y
  rcases e.either with l|r
  · apply sq_left (S := S.flip) (D := D.flip) (f := g) (g := f) hX' x (l _)
    filter_upwards [hq, hX'.repr_high] with y hy hr
    exact sq_left (S := S) hX y (e.right hr).1 (hp.mono fun x hx => h x y hx hy) x
  · apply sq_left hX y (r _)
    filter_upwards [hp, hX.repr_high] with x hx hr
    apply sq_left (S := S.flip) (D := D.flip) (f := g) (g := f) hX' x (e.left hr).1
    exact hq.mono fun y hy => h x y hx hy

end


private lemma epi_map (e : StackExact μ) {x y : Obj M} {x' y' : Obj L}
    (f : x ⟶ y) (g : x' ⟶ y') [Epi f] [Epi g]
    (hy : (reps M).essImage y) (hx : (reps L).essImage x') :
    Epi (μ.map f g) := by
  have := (e.left hy).2
  have := (e.right hx).2
  have h : μ.map f g = (μ.right x').map f ≫ (μ.left y).map g := by
    change _ = μ.map f (𝟙 _) ≫ μ.map (𝟙 _) g
    rw [μ.comp_map, Category.comp_id, Category.id_comp]
  have : Epi (μ.map f (𝟙 x')) := (μ.right x').map_epi _
  have : Epi (μ.map (𝟙 y) g) := (μ.left y).map_epi _
  rw [h]
  change Epi (μ.map f (𝟙 x') ≫ μ.map (𝟙 y) g)
  infer_instance

omit [Finite I] [LinearOrder I] [AddCommGroup T] [IsOrderedAddMonoid T] in
private lemma gamma_id (X : Sh I T (Obj M)) (x : T) :
    (Γmap (𝟙 X)).app x = 𝟙 _ := (sections I _).map_id _

/-- If tower operators match when freezing any concentrated spectator, they
also match on all the induced comparisons of slots. Apply also with
`Stack.flip`. -/
theorem slot_natRel
    {A' : Type*} [Category* A'] [Abelian A'] [LengthInf A'] {P' : Obj L ⥤ A'}
    (e : StackExact μ)
    (hx : Setting r P X) (hx' : Setting r' P' X') (hy : Setting s Q Y)
    (hp : Regular X ps) (hq : Regular Y qs)
    (cuts : qs = ps.map (σ.right 0).cut)
    (hr : (σ.right 0).Rays r s)
    {a : TowerEnd X ps} {b : TowerEnd Y qs}
    (h : ∀ {y} (hc : Concentrated X' y), (D.right hc).TowerRel a b)

    {us us' vs}
    {D' : Stack μ σ (QSlot X us) (QSlot X' us') (QSlot Y vs)}
    (hd : D.NatRel D' (π _ _) (π _ _) (π _ _))
    (hu : Regular X us) (hu' : Regular X' us')
    (lu : Live X ps us) (lv : Live Y qs vs) :
    D'.NatRel D' (TowerEnd.slot us lu a) (𝟙 _) (TowerEnd.slot vs lv b) := by
  obtain ⟨n,r₁,r₂⟩ := Txn.common_level lu lv
  have hp' := hx.regular_level hp n
  have hq' := hy.regular_level hq n
  have mx : IsPMat r X := hx.mat (regular_nil X)
  have mx' : IsPMat r' X' := hx'.mat (regular_nil X')
  have my : IsPMat s Y := hy.mat (regular_nil Y)
  apply sq_high e (hx.mat hu) (hx'.mat hu')
    (((hx.epi hu).and (hx.epi hp')).and (hx.mat hu).repr_high)
    (((hx'.epi hu').and mx'.repr_high).and mx'.conc_high)
  rintro x y ⟨⟨i,j⟩,rX⟩ ⟨⟨i',rY⟩,hc⟩
  have := (e.right rY).1
  have := (e.right rY).2
  have hr' : (σ.right y).Rays r s := hr
  obtain ⟨R,hR⟩ := (D.right hc).descends hr' mx.toIsWeak my.toIsWeak mx.conc_high hp' hq'
    (fun q => by rw [cuts]; unfold level; change _ ↔ q ∈ List.map (σ.right 0).cut _
                 simp [List.map_map, Function.comp_def])


  unfold sq
  rw [gamma_id]
  have := epi_map e ((Γmap (π X us)).app x) ((Γmap (π X' us')).app y) rX rY
  have : Epi (μ.map ((Γmap (π X (level ps n))).app x) (𝟙 ((Γ X').obj y))) :=
    (μ.right ((Γ X').obj y)).map_epi _
  refine Txn.redundant_square
    (f₁ := (R.app x).hom)
    (p₁ := μ.map ((Γmap (π X (level ps n))).app x) (𝟙 ((Γ X').obj y)))
    (a₁ := μ.map (gamma _ (.level X ps n) x a).coeHom (𝟙 _))
    (b₁ := (gamma _ (.level Y qs n) (σ x y) b).coeHom)
    (u := μ.map ((Γmap (res X _ _ r₁)).app x) ((Γmap (π X' us')).app y))
    ?_ (hd x y) ?_ ?_ (Txn.gamma_pi_res r₂ (σ x y)) ?_ (res_gamma b _ r₂ _)


  · exact hR x
  · exact h hc hp' hq' (.level X ps n) (.level Y qs n) hR x
  · rw [μ.comp_map, Txn.gamma_pi_res, Category.id_comp]
  · rw [μ.comp_map, μ.comp_map, Category.comp_id, Category.id_comp]
    exact congrArg (fun z => μ.map z _) (res_gamma a (.level X ps n) r₁ x)

section
variable {A : Sh I T (Obj M)} {B : Sh K T' (Obj L)} {C : Sh J U (Obj N)}
variable {S : Stack μ σ A B C} {f : A ⟶ X} {g : B ⟶ X'} {k : C ⟶ Y}

omit [IsOrderedAddMonoid W] in
theorem natRel_of_high (e : StackExact μ) (hX : IsPMat r X) (hX' : IsPMat r' X')
    {p : T → Prop} {q : T' → Prop}
    (hp : ∀ᶠ x in r.high, p x) (hq : ∀ᶠ y in r'.high, q y)
    (h : ∀ x y, p x → q y →
      μ.map ((Γmap f).app x) ((Γmap g).app y) ≫ (D.app x y).hom =
         (S.app x y).hom ≫ (Γmap k).app (σ x y)) :
    S.NatRel D f g k :=
  sq_high e hX hX' hp hq h

end

omit [IsOrderedAddMonoid W] in
/-- Intertwining with slot restrictions. -/
theorem natRel_res [IsIdempotentComplete M] [IsIdempotentComplete L]
    (e : StackExact μ) (hX : IsPMat r X) (hX' : IsPMat r' X')
    {u u' v w w' z}
    {D₁ : Stack μ σ (QSlot X u) (QSlot X' u') (QSlot Y v)}
    {D₂ : Stack μ σ (QSlot X w) (QSlot X' w') (QSlot Y z)}
    (hu : Regular X u) (hu' : Regular X' u')
    (hw : Regular X w) (hw' : Regular X' w')
    (h₁ : D.NatRel D₁ (π _ _) (π _ _) (π _ _))
    (h₂ : D.NatRel D₂ (π _ _) (π _ _) (π _ _))
    (r₁ : Restr X u w) (r₂ : Restr X' u' w') (r₃ : Restr Y v z) :
    D₁.NatRel D₂ (res _ _ _ r₁) (res _ _ _ r₂) (res _ _ _ r₃) := by
  apply natRel_of_high e (hX.qslot hw) (hX'.qslot hw')
    ((hu.epi_high hX.conc_high).and (hX.qslot hu).repr_high)
    ((hu'.epi_high hX'.conc_high).and hX'.repr_high)
  rintro x y ⟨a,b⟩ ⟨a',b'⟩
  apply (epi_map e ((Γmap (π X u)).app x) ((Γmap (π X' u')).app y) b b').left_cancellation
  rw [← Category.assoc, μ.comp_map, Txn.gamma_pi_res, Txn.gamma_pi_res, h₂ x y,
    ← Category.assoc _ (D₁.app x y).hom, h₁ x y, Category.assoc, Txn.gamma_pi_res]

end Stack

namespace Txn

omit [IsOrderedAddMonoid W]
variable [PreservesFiniteLimits F]

theorem natRel_of_high_src
    {X' : Sh I T (Obj M)} {Y' : Sh J U (Obj N)}
    {S' : Txn F τ X' Y'} {f : X ⟶ X'} {g : Y ⟶ Y'}
    (hx : r.IsWeak X')
    (h : ∀ᶠ x in r.high, F.map ((Γmap f).app x) ≫ (S'.app x).hom =
      (S.app x).hom ≫ (Γmap g).app (τ x)) :
    S.NatRel S' f g := by
  intro x
  rw [← cancel_mono (S'.app x).inv]
  obtain ⟨ds,le,e,m⟩ := hx.detect_high F h x
  apply m.right_cancellation
  apply biproduct.hom_ext
  intro c
  simp only [Category.assoc, biproduct.lift_π, Iso.hom_inv_id_assoc]
  rw [← cancel_mono (S'.app (ds c)).hom, ← F.map_comp, ← NatTrans.naturality]
  simp only [Category.assoc, F.map_comp, e c]
  rw [S'.naturality, ← Category.assoc, S.naturality, Category.assoc,
    NatTrans.naturality, Iso.inv_hom_id_assoc]


/-- Intertwining with slot restrictions. -/
theorem natRel_res [F.PreservesEpimorphisms]
    (hx : IsPMat r X)
    {u v w z}
    {S₁ : Txn F τ (QSlot X u) (QSlot Y v)}
    {S₂ : Txn F τ (QSlot X w) (QSlot Y z)}
    (hu : Regular X u)
    (h₁ : S.NatRel S₁ (π _ _) (π _ _))
    (h₂ : S.NatRel S₂ (π _ _) (π _ _))
    (r₁ : Restr X u w) (r₂ : Restr Y v z) :
    S₁.NatRel S₂ (res _ _ _ r₁) (res _ _ _ r₂) := by
  apply natRel_of_high_src (hx.toIsSheaf.qslot w).toIsWeak
  filter_upwards [hu.epi_high hx.conc_high] with x h
  rw [← cancel_epi (F.map ((Γmap (π X u)).app x)), ← Category.assoc, ← F.map_comp,
    gamma_pi_res, h₂ x, ← Category.assoc _ (S₁.app x).hom, h₁ x, Category.assoc, gamma_pi_res]

end Txn
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
