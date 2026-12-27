module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Compatibility
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Defect
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Lengths
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Beach.Output


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits SharedCat _root_.HomologicalComplex HomologicalComplex

section

variable {A : Type*} [Category* A] [Abelian A] [PartialLength A] {U V : A}

/-- Test for consequences of surjectivity.
Implied by surjectivity after an exact functor faithful on finite:
that functor kills g, hence also u. -/
def Covers (f : U ⟶ V) : Prop :=
  ∀ ⦃B K⦄ (g : V ⟶ B), f ≫ g = 0 →
    ∀ (u : K ⟶ B), FinLen K → FinLen B → u ≫ cokernel.π g = 0 → u = 0


lemma covers_epi (f : U ⟶ V) [Epi f] : Covers f := by
  intro B K g h u _ _ k
  have e : g ≫ 𝟙 B = 0 := by rw [Category.comp_id, ← cancel_epi f, h, comp_zero]
  rw [← Category.comp_id u, ← cokernel.π_desc _ _ e, ← Category.assoc, k, zero_comp]

lemma Covers.post {f : U ⟶ V} {V'}
    (h : Covers f) (m : V ⟶ V') [Epi m] : Covers (f ≫ m) := by
  intro B K g z u k b p
  apply h (m ≫ g) (by rwa [← Category.assoc]) u k b
  have e : g ≫ cokernel.π (m ≫ g) = 0 := by
    rw [← cancel_epi m, ← Category.assoc, cokernel.condition, comp_zero]
  rw [← cokernel.π_desc _ _ e, ← Category.assoc,p,zero_comp]


lemma Covers.cost {f : U ⟶ V} (h : Covers f) {N R L X : A}
    (g : V ⟶ N) (z : f ≫ g = 0) (w : R ⟶ N) [Epi w]
    (a : L ⟶ R) (v : L ⟶ V) (s : a ≫ w = v ≫ g)
    (ρ : R ⟶ X) (k : kernelSubobject ρ ≤ imageSubobject a)
    (r : FinLen R) (n : FinLen N) (x : FinLen X) :
    flen N ≤ flen X := by
  have m : image.ι a ≫ w ≫ cokernel.π g = 0 := by
    rw [← cancel_epi (factorThruImage a), image.fac_assoc, ← Category.assoc,
      s, Category.assoc,cokernel.condition,comp_zero,comp_zero]
  have t : kernel.ι ρ ≫ w = 0 := by
    apply h g z _ (r.kernel _ x) n
    rw [Category.assoc, ← kernelSubobject_arrow', ← Subobject.ofLE_arrow k,
      ← imageSubobject_arrow]
    simp only [Category.assoc,m,comp_zero]
  have b : Epi (cokernel.desc _ _ t) :=
    epi_of_epi_fac (cokernel.π_desc _ _ t)
  refine (flen_le_of_epi (cokernel.desc _ _ t)
    ((r.kernel _ x).cokernel _ r) n).trans ?_
  rw [flen_iso (Abelian.coimageIsoImage' ρ)]
  exact flen_le_of_mono (image.ι ρ) (r.image _ x) x


open Formal

variable {D : Type*} [Category* D] [Abelian D]
    (E : D ⥤ A) [E.Additive] [PreservesFiniteLimits E] [PreservesFiniteColimits E]
    {G L R : CochainComplex D ℤ}

/-- Three layers: a actual comparison target, b cutoff bound, f formal hypothesis. -/
lemma tagged_price
    (g : CTags E G) (l : CTags E L) (r : CTags E R)
    {f : G ⟶ L} {q : L ⟶ R}
    {ft : ∀ c, g.child c ⟶ l.child c} {qt : ∀ c, l.child c ⟶ r.child c}
    (rf : g.Relates l ((E.mapHomologicalComplex _).map f) ft)
    (rq : l.Relates r ((E.mapHomologicalComplex _).map q) qt)
    (i : ℤ) {N : D} (p : R.homology i ⟶ N) [Epi p]
    (kill : homologyMap f i ≫ homologyMap q i ≫ p = 0)
    (covers : Covers (homologyMap (ft .f) i))
    (gb : IsIso g.bf) (ra : IsIso r.ba) (rb : IsIso (homologyMap r.bf i))
    (rr : FinLen ((r.child .b).homology i)) (n : FinLen (E.obj N))
    {X : A} (ρ : (r.child .b).homology i ⟶ X)
    (k : kernelSubobject ρ ≤ imageSubobject (homologyMap (qt .b) i)) (x : FinLen X) :
    flen (E.obj N) ≤ flen X := by
  let w := homologyMap r.ba i ≫ (R.mapHomologyIso E i).hom ≫ E.map p
  have : Epi w := by unfold w; infer_instance
  let u := homologyMap (qt .f) i ≫ inv (homologyMap r.bf i) ≫ w
  have s : homologyMap (qt .b) i ≫ w = homologyMap l.bf i ≫ u := by
    unfold u
    rw [← Category.assoc (homologyMap l.bf i), homologyMap_square rq.bf,
      Category.assoc, IsIso.hom_inv_id_assoc]
  refine covers.cost u ?_ w _ _ s ρ k rr n x
  rw [← cancel_epi (homologyMap g.bf i), ← Category.assoc,
    homologyMap_square rf.bf, Category.assoc, ← s, comp_zero]
  unfold w
  rw [← Category.assoc _ (homologyMap r.ba i), homologyMap_square rq.ba,
    Category.assoc, ← Category.assoc, homologyMap_square rf.ba]
  simp only [Category.assoc, mapHomologyIso_hom_naturality_assoc,
    ← E.map_comp, kill, E.map_zero, comp_zero]

end

open Raw Common Formal P4

variable {C : Context} {S : Finset Nat.Primes} (M : FRep (GalS ℚ S))
    (D : Sheet C) (J : Finset ℝ) (i : ℤ) (v : SPlace ℚ S)

local notation "p" => rational_partitions S
local notation "A" => rational S

lemma killed_principal :
    homologyMap ((A).laurentEval D J M v.val) i ≫
      homologyMap ((p).quotAt D J M v) i ≫
      inv ((p).toPrincipal D J M i (i+1) rfl) ≫
      cokernel.π ((A).alpha D J M (i+1)) = 0 := by
  rw [← cancel_epi (mapHomologyIso ((M.obj.loc (A).ref v.val).ambient
    ((A).ref.loc v.val)) D.PW i).inv, ← Category.assoc, ← Atlas.laurentAlpha_fac]
  simp only [Category.assoc, Atlas.Partitions.laurentAlpha_quotAt_assoc,
    IsIso.hom_inv_id_assoc, cokernel.condition, comp_zero]

open scoped Formal.Lengths

variable (C) in
/-- Test hypothesis: surjectivity on formal Laurent cohomology
(or consequence `Covers`), at each sheet, testing on one block. -/
def LaurentOK (N : FRep (GalS ℚ S)) (z : Place ℚ) (j : ℤ) : Prop :=
  ∀ D : Sheet C, ∃ K, Wide C K (j+1) ∧
    Covers (homologyMap (((rational S).L N z).evalC .f D K) j)

variable {M i J} {z : Place ℚ}

lemma LaurentOK.at_block (h : LaurentOK C M z i) (j : Wide C J (i+1)) :
    Covers (homologyMap ((A).laurentEvalC .f D J M z) i) := by
  obtain ⟨K,l,hK⟩ := h D
  let X := (A).L M z
  change Covers (homologyMap (X.evalC .f D J) i)
  have a : J ⊆ J ∪ K := Finset.subset_union_left
  have b : K ⊆ J ∪ K := Finset.subset_union_right
  have u := j.union l.live
  have := X.isIso_omitC .f D a u.live i j.lt
  have := X.isIso_omitC .f D b u.live i l.lt

  have f := hK.post (inv (homologyMap (X.omitC .f D b) i))
  rw [← X.eval_omitC .f D b, homologyMap_comp, Category.assoc, IsIso.hom_inv_id,
    Category.comp_id] at f
  rw [← X.eval_omitC .f D a,homologyMap_comp]
  exact f.post _

lemma LaurentOK.inflate {T : Finset Nat.Primes} (h : LaurentOK C M z i) (e : S ⊆ T) :
    LaurentOK C (inflateRep e M) z i := h

lemma ticket
    (h : LaurentOK C M v.val i) (j : Wide C J (i+1))
    {X : PIP C} (ρ : ((A).principalC .b D J M).homology i ⟶ X)
    (k : kernelSubobject ρ ≤ imageSubobject (homologyMap ((p).quotAtC .b D J M v) i))
    (x : FinLen X) :
    extra C M (i+1) * D.volume ≤ flen X := by
  rw [← (extra_scale D M j).2,flen,← cast_length]
  obtain ⟨rr, rb⟩ := Beach.finite_compare D j.live M i j.lt
  let w := inv ((p).toPrincipal D J M i (i+1) rfl) ≫ cokernel.π ((A).alpha D J M (i+1))
  have : Epi w := by unfold w; infer_instance
  refine tagged_price (castOut C) _ _ _
    ((A).laurentEval_relates D J M v.val)
    ((p).quotAt_relates D J M v) i w
    (killed_principal M D J i v)
    (LaurentOK.at_block D h j) (by infer_instance)
    ((A).principalTag_ba D J M) rb rr ?_ ρ k x
  rw [cast_fin]
  exact (extra_scale D M j).1

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable
