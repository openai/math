module

public import OAI.NumberTheory.Langlands.AG.GrassProperties
public import OAI.NumberTheory.Langlands.AG.Grass.Plucker
public import OAI.NumberTheory.Langlands.AG.GrassSegre

/-! # Recovering a Grass quotient from Plücker data -/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG
open Space

variable {k : Type} [CommRing k] {X Y Z : Space k} {A B : CommAlgCat.{0} k}

/-- A candidate preimage of y over the same base, which is universal in
the sense: if any genuine preimage exists, it must be the candidate. -/
@[expose] def Candidate (f : X ⟶ Y) (g : Y ⟶ Z) (y : Y A) : Prop :=
  ∃ x : X A, g.app (f.app x) = g.app y ∧
    ∀ ⦃B⦄ (φ : A ⟶ B) (x' : X B), f.app x' = Y.map φ y → X.map φ x = x'

lemma Candidate.closed {f : X ⟶ Y} {g : Y ⟶ Z} {y : Y A}
    (h : Candidate f g y) (s : Separated g) : ClosedImm (pb.snd f (ofPoint y)) := by
  obtain ⟨x,e,u⟩ := h
  let z : pb g g A := ⟨(f.app x, y), e⟩
  let v := pb.fst f (ofPoint y) ≫ f
  have sq : IsPullback v (pb.snd f (ofPoint y)) (diagonal g) (ofPoint z) := by
    apply Space.isPullback_of_app
    · refine Space.hom_ext ?_
      rintro B ⟨⟨t,φ⟩,h⟩
      refine Subtype.ext (Prod.ext ?_ h)
      change f.app t = Y.map φ (f.app x)
      exact (congrArg f.app (u φ t h)).symm.trans (f.naturality φ x)
    · rintro B ⟨⟨t,φ⟩,h⟩ ⟨⟨t',ψ⟩,h'⟩ _ r
      change φ = ψ at r
      subst ψ
      exact Subtype.ext (Prod.ext ((u φ t h).symm.trans (u φ t' h')) rfl)
    · intro B b φ r
      obtain ⟨p,q⟩ := Prod.mk.inj (congrArg Subtype.val r)
      have d : f.app (X.map φ x) = b := (f.naturality φ x).trans p.symm
      exact ⟨⟨(_,φ), d.trans q⟩, d, rfl⟩
  exact BaseStable.base (P := ClosedImm) s.diagonal sq

lemma candidate_closed (f : X ⟶ Y) (g : Y ⟶ Z) (s : Separated g)
    (s₁ : RelZariski g) (s₂ : RelZariski (f ≫ g))
    (h : ∀ ⦃A⦄ (y : Y A), ZLocal A fun φ => Candidate f g (Y.map φ y)) :
    ClosedImm f :=
  TargetLocal.mk_local (s₂.of_comp s₁) fun _ y => (h y).mono fun _ p => p.closed s

namespace Grass

variable {M : QC X}

/-- A pivot, with functional trivializing the target. -/
@[expose] def Pivot (x : ProjB M A) (m : M.obj x.base) : Prop :=
  ∃ l : M.obj x.base →ₗ[A] A, x.pt.kernel ≤ l.ker ∧ l m = 1

lemma form_map {x : ProjB M A} (φ : A ⟶ B)
    (l : M.obj x.base →ₗ[A] A) (hl : x.pt.kernel ≤ l.ker) :
    ∃ l' : M.obj (X.map φ x.base) →ₗ[B] B,
      ((ProjB M).map φ x).pt.kernel ≤ l'.ker ∧
      ∀ v, l' (M.map φ rfl v) = φ (l v) := by
  let p : A →ₛₗ[(φ.hom : A →+* B)] B := ⟨⟨φ,map_add _⟩, map_mul _⟩
  let l' := (M.isBC φ rfl).lift (p.comp l)
  have e v : l' (M.map φ rfl v) = φ (l v) := (M.isBC φ rfl).lift_apply (p.comp l) v
  refine ⟨l', spanMap_le.mpr fun v hv => ?_, e⟩
  change l' (M.map φ rfl v) = 0
  rw [e, show l v = 0 from hl hv, map_zero]

lemma local_pivot (x : ProjB M A) {ι : Type} (m : ι → M.obj x.base)
    (hm : Submodule.span A (Set.range m) = ⊤) :
    ZLocal A (fun φ => ∃ i, Pivot ((ProjB M).map φ x) (M.map φ rfl (m i))) := by
  intro p
  let K := CommAlgCat.of k (A ⧸ p.asIdeal)
  let φ : A ⟶ K := CommAlgCat.ofHom (Ideal.Quotient.mkₐ k p.asIdeal)
  let y := (ProjB M).map φ x
  let f := (Q M 1).mapL φ (x:=x) rfl
  let g := (q M 1).appL x
  obtain ⟨i,hi⟩ : ∃ i, f (g (m i)) ≠ 0 := by
    by_contra! no
    have eg : ⊤ ≤ (f.comp g).ker := by
      refine hm.ge.trans (Submodule.span_le.mpr ?_)
      rintro _ ⟨i,rfl⟩
      exact no i
    have z (v : (Q M 1).obj y) : v = 0 := by
      induction v using ((Q M 1).isBC (x:=x) φ rfl).inductionOn with
      | mem w =>
        obtain ⟨w,rfl⟩ := surjective_q_app x w
        exact eg (show w ∈ (⊤ : Submodule A _) from trivial)
      | add v w hv hw => rw [hv,hw,add_zero]
      | smul c w hw => rw [hw,smul_zero]
    have : Subsingleton ((Q M 1).obj y) := ⟨fun a b => (z a).trans (z b).symm⟩
    have r := HasRank.of_basis (Module.Basis.empty (ι:=Empty) (R:=K)
      (M:=(Q M 1).obj y))
    simpa using r.unique (hasRank_Q _ _ y)
  have := (hasRank_Q _ _ x).projective
  obtain ⟨d,hd⟩ := not_forall.mp (mt (((Q M 1).isBC _ _).zero_iff_dual _).mpr hi)
  let l := d.comp g
  have hl : x.pt.kernel ≤ l.ker := by
    rw [← ker_q]
    exact LinearMap.ker_le_ker_comp ..
  refine ⟨l (m i), mt (Ideal.Quotient.eq_zero_iff_mem.mpr) hd, ?_⟩
  intro B ψ hu
  obtain ⟨l',hl',e⟩ := form_map ψ l hl
  refine ⟨i, (↑(hu.unit⁻¹) : B) • l', fun v hv => ?_, ?_⟩
  · exact mul_eq_zero_of_right _ (LinearMap.mem_ker.mp (hl' hv))
  · exact (congrArg ((↑(hu.unit⁻¹) : B) * ·) (e _)).trans hu.unit.inv_val

variable {r : ℕ}

noncomputable section

def byMap {x : X A} {V : Type} [AddCommGroup V] [Module A V]
    (h : HasRank A V r) (g : M.obj x →ₗ[A] V) (hg : Function.Surjective g) :
    QuotientPoint A (M.obj x) r :=
  ⟨g.ker, h.equiv (g.quotKerEquivOfSurjective hg).symm⟩

lemma byMap_test {x : X A} {V W : Type} [AddCommGroup V] [Module A V]
    [AddCommGroup W] [Module B W]
    (h : HasRank A V r) (g : M.obj x →ₗ[A] V) (hg : Function.Surjective g)
    (φ : A ⟶ B) (h' : HasRank B W r) (g' : M.obj (X.map φ x) →ₗ[B] W)
    (hg' : Function.Surjective g')
    (e : ∀ z, g z = 0 → g' (M.map φ rfl z) = 0)
    (p : QuotientPoint B (M.obj (X.map φ x)) r)
    (hp : p.kernel ≤ g'.ker) :
    (byMap h g hg).map (M.isBC φ rfl) = p := by
  refine Eq.trans (b:=byMap h' g' hg') (QuotientPoint.eq_of_le ?_) (QuotientPoint.eq_of_le hp).symm
  rw [QuotientPoint.kernel_map, spanMap_le]
  exact fun v hv => e v hv

open Function

private def rows {R W : Type} [CommRing R] [AddCommGroup W] [Module R W]
    (v : Fin r → W) (f : W [⋀^Fin r]→ₗ[R] R) : W →ₗ[R] (Fin r → R) :=
  LinearMap.pi (f.toMultilinearMap.toLinearMap v)

private lemma onto {R W : Type} [CommRing R] [AddCommGroup W] [Module R W]
    {v : Fin r → W} {f : W [⋀^Fin r]→ₗ[R] R} (h : f v = 1) :
    Surjective (rows v f) := by
  rw [← LinearMap.range_eq_top, eq_top_iff,
      ← (Pi.basisFun R (Fin r)).span_eq, Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  refine ⟨v i, ?_⟩
  rw [Pi.basisFun_apply]
  funext j
  change f (update v j (v i)) = _
  by_cases hj : j = i
  · subst j; simp [h]
  · rw [Pi.single_eq_of_ne hj]
    exact f.map_eq_zero_of_eq _ (by rw [update_self, update_of_ne (Ne.symm hj)]) hj

lemma plucker_candidate (y : ProjB (M.exterior r) A)
    (v : Fin r → M.obj y.base) (hv : Pivot y (M.wedge v)) :
    Candidate (plucker M r) (π _ _) y := by
  obtain ⟨l,hl,hn⟩ := hv
  have h (R : Type) [CommRing R] : HasRank R (Fin r → R) r := by simpa using HasRank.pi R (Fin r)
  let g := rows v (l.compAlternatingMap M.wedge)
  have hg : Surjective g := onto hn
  refine ⟨⟨y.base,byMap (h _) g hg⟩,rfl,?_⟩
  rintro B φ ⟨x,p⟩ e
  obtain rfl : x = X.map φ y.base := congrArg Point.base e
  obtain ⟨l',hl',e'⟩ := form_map φ l hl
  let v' := M.map φ rfl ∘ v
  let g' := rows v' (l'.compAlternatingMap M.wedge)
  have val (v) : l' (M.wedge (M.map φ rfl ∘ v)) = φ (l (M.wedge v)) :=
    (congrArg l' (M.exterior_map_wedge φ rfl v).symm).trans (e' _)
  have hg' : Surjective g' := onto (show l' (M.wedge v') = 1 from
    (val v).trans (by rw [hn, map_one]))
  refine congrArg (Point.mk _) (byMap_test (h _) g hg φ (h _) g' hg' ?_ p ?_)
  · intro z hz
    funext i
    have hz' : l (M.wedge (update v i z)) = 0 := congrFun hz i
    have a := val (update v i z)
    rw [comp_update, hz', map_zero] at a
    exact a
  · let x : Grass M r B := ⟨_,p⟩
    have ept : ((plucker M r).app x).pt = ((ProjB (M.exterior r)).map φ y).pt :=
      eq_of_heq (Point.mk.inj e).2
    intro z hz
    apply LinearMap.mem_ker.mpr
    funext i
    change l' (M.wedge (update v' i z)) = 0
    apply hl'
    have hz' : (q M r).app x z = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hz
    have a := (q M r).exterior_app_wedge (x:=x) (update v' i z)
    erw [comp_update, hz'] at a
    have mem : M.wedge (update v' i z) ∈ ((plucker M r).app x).pt.kernel :=
      a.trans ((Q M r).wedge.map_coord_zero i (update_self ..))
    exact ept ▸ mem

lemma Build.plucker_closed (M : QC X) (r : ℕ) : ClosedImm (plucker M r) := by
  refine candidate_closed _ _ (Build.separated (M.exterior r) 1)
    (Build.rep _ _).relZariski (Build.rep M r).relZariski ?_
  intro A y
  refine (local_pivot y (fun v => M.wedge v) (exteriorPower.ιMulti_span ..)).mono ?_
  rintro B φ ⟨v,hv⟩
  exact plucker_candidate _ (M.map φ rfl ∘ v)
    ((M.exterior_map_wedge φ rfl v) ▸ hv)


variable {N : QC X}

private lemma onto_one {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    {f : V →ₗ[R] R} (x : V) (h : f x = 1) : Surjective f :=
  fun r => ⟨r • x, by rw [map_smul,h,smul_eq_mul,mul_one]⟩

private def asPair {x : X A} (s : QuotientPoint A (M.obj x) 1)
    (t : QuotientPoint A (N.obj x) 1) : Pair M N A :=
  ⟨⟨x,s⟩,t⟩

private lemma segre_tmul {x : X A} (s : QuotientPoint A (M.obj x) 1)
    (t : QuotientPoint A (N.obj x) 1) (u : M.obj x) (v : N.obj x)
    (h : u ∈ s.kernel ∨ v ∈ t.kernel) :
    QC.tmul u v ∈ ((segre M N).app (asPair s t)).pt.kernel := by
  change TensorProduct.map s.kernel.mkQ t.kernel.mkQ (QC.tmul u v) = 0
  rw [QC.tmul_def,TensorProduct.map_tmul]
  rcases h with h|h
  · rw [show s.kernel.mkQ u = 0 from (Submodule.Quotient.mk_eq_zero _).mpr h,
        TensorProduct.zero_tmul]
  · rw [show t.kernel.mkQ v = 0 from (Submodule.Quotient.mk_eq_zero _).mpr h,
        TensorProduct.tmul_zero]

lemma segre_candidate (y : ProjB (M.tensor N) A)
    (u : M.obj y.base) (v : N.obj y.base)
    (hv : Pivot y (QC.tmul u v)) :
    Candidate (segre M N) (π _ _) y := by
  obtain ⟨l,hl,hn⟩ := hv
  let g : M.obj y.base →ₗ[A] A := l.comp ((TensorProduct.mk ..).flip v)
  let h : N.obj y.base →ₗ[A] A := l.comp (TensorProduct.mk _ _ _ u)
  refine ⟨asPair (byMap (HasRank.self _) g (onto_one u hn))
    (byMap (HasRank.self _) h (onto_one v hn)),rfl,?_⟩
  rintro B φ ⟨⟨x,s⟩,t⟩ e
  obtain rfl : x = X.map φ y.base := congrArg Point.base e
  have ept : ((segre M N).app (asPair s t)).pt = ((ProjB (M.tensor N)).map φ y).pt :=
    eq_of_heq (Point.mk.inj e).2
  obtain ⟨l',hl',e'⟩ := form_map φ l hl
  have val (a b) : l' (QC.tmul (M.map φ rfl a) (N.map φ rfl b)) = φ (l (QC.tmul a b)) :=
    (congrArg l' (QC.tensor_map_tmul φ rfl a b).symm).trans (e' _)
  let u' := M.map φ rfl u
  let v' := N.map φ rfl v
  have hn' : l' (QC.tmul u' v') = 1 := (val u v).trans (by rw [hn,map_one])
  have van (a b) (h : a ∈ s.kernel ∨ b ∈ t.kernel) : l' (QC.tmul a b) = 0 :=
    hl' (ept ▸ segre_tmul s t a b h)
  refine congrArg₂ asPair
    (byMap_test (HasRank.self _) g (onto_one u hn) φ (HasRank.self _)
      (l'.comp ((TensorProduct.mk ..).flip v')) (onto_one u' hn') ?_ s ?_)
    (byMap_test (HasRank.self _) h (onto_one v hn) φ (HasRank.self _)
      (l'.comp (TensorProduct.mk _ _ _ u')) (onto_one v' hn') ?_ t ?_)
  · intro z hz
    exact (val z v).trans ((congrArg φ hz).trans (map_zero _))
  · exact fun z hz => van z v' (.inl hz)
  · intro z hz
    exact (val u z).trans ((congrArg φ hz).trans (map_zero _))
  · exact fun z hz => van u' z (.inr hz)

theorem segre_closed (M N : QC X) : ClosedImm (segre M N) := by
  have hp : Representable (Pair.π M N) :=
    (Build.rep _ 1).comp (Build.rep M 1)
  refine candidate_closed _ _ (Build.separated (M.tensor N) 1)
    (Build.rep _ _).relZariski hp.relZariski ?_
  intro A y
  let w (uv : M.obj y.base × N.obj y.base) := QC.tmul uv.1 uv.2
  refine (local_pivot y w ?_).mono ?_
  · apply top_unique
    intro z _
    induction z using TensorProduct.inductionOn with
    | add _ _ h h' => exact add_mem (h trivial) (h' trivial)
    | tmul u v => exact Submodule.subset_span ⟨(u,v),rfl⟩
  · rintro B φ ⟨⟨u,v⟩,hv⟩
    exact segre_candidate _ (M.map φ rfl u) (N.map φ rfl v)
      ((congrArg (Pivot _) (QC.tensor_map_tmul φ rfl u v)).mp hv)

end
end Grass
end OAI.NumberTheory.Langlands.AG
