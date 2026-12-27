module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.MarkRead.Column
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spanning.SpanningRefAV


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.MarkRead

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits SharedCat Common Raw Selmer
open _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex

open Spanning

variable {K : Type} [Field K] [NumberField K] [Places K]
    {S : Finset Nat.Primes}
    {B : AV K} {p : Nat.Primes} (h : Ready B p S)
    {n : ℕ} {P : B.pts K}

/-- A specific choice of division point over the algebraic closure. -/
structure Lift (B : AV K) (p : Nat.Primes) (n : ℕ) (P : B.pts K) where
  y : B.pts (AlgebraicClosure K)
  eq : p.val^n • y = B.extend K (AlgebraicClosure K) P

instance : Nonempty (Lift B p n P) := by
  obtain ⟨y, hy⟩ := B.surjective_nsmul (algebraMap K (AlgebraicClosure K))
    (p.val^n) (B.extend K (AlgebraicClosure K) P)
  exact ⟨y, hy⟩

namespace Lift

variable (t : Lift B p n P)

open CRep

def up (z : (h.coeff n).obj.Z1) : (B.torsGalP p n).Z1 :=
  (h.tors n).inflateZ1 (h.inflateIso n) ((h.tors n).abZ1 z)

lemma inflate_mk (z : (h.coeff n).obj.Z1) :
    h.inflate n (H1.mk z) = H1.mk (up h z) := rfl

/-- Lift descends as a cocycle. -/
lemma exists_z : ∃ z : (h.coeff n).obj.Z1, ∀ σ : GalAbs K,
    (z (GalS.proj K S σ)).val = σ • t.y - t.y := by
  obtain ⟨u, hu⟩ := B.exists_kummerMod_cocycle _ P t.y t.eq
  let U : (B.torsGalP p n).Z1 := (B.torsGalP p n).abZ1 u
  let r := Ref.canon K
  have e : (point B p r n P).val = H1.mk U :=
    (point_eq_mk_iff ..).mpr ⟨t.y, t.eq, hu⟩
  obtain ⟨x, -, hx⟩ := (h.range_inflate n r _).mp (point B p r n P).property
  obtain ⟨z, rfl⟩ := H1.mk_surjective x
  rw [inflate_mk, e] at hx
  obtain ⟨a, ha⟩ := (H1.mk_eq_mk_iff _ _).mp hx.symm
  let z' := (h.coeff n).obj.coboundary a + z
  have hz' : up h z' = U :=
    show (B.torsGalP p n).coboundary a + up h z = U by rw [ha, sub_add_cancel]
  exact ⟨z', fun σ => show (up h z' σ).val = _ from hz' ▸ hu σ⟩

/-- Single-column cycle on the unramified group. -/
def z : (h.coeff n).obj.Z1 := (t.exists_z h).choose

lemma z_apply (σ : GalAbs K) :
    (t.z h (GalS.proj K S σ)).val = σ • t.y - t.y :=
  (t.exists_z h).choose_spec σ

def column : Column (h.coeff n) (ZMod (p.val^n)) where
  z := Encoding.multiples _ (t.z h) (Z1.ext fun _ => ntors.smul _)

lemma column_one : (t.column h).z 1 = t.z h := by
  unfold column; dsimp only
  rw [← Int.cast_one (R := ZMod _), Encoding.multiples_cast, one_zsmul]

private lemma test_one {N : ModuleCat ℤ} (f g : Label p n ⟶ N)
    (hg : f (1 : ZMod (p.val ^ n)) = g (1 : ZMod (p.val ^ n))) : f = g := by
  apply ConcreteCategory.hom_ext
  rintro (x : ZMod (p.val ^ n))
  obtain ⟨i, rfl⟩ := ZMod.intCast_surjective x
  rw [← zsmul_one, map_zsmul, map_zsmul, hg]

variable (B p n P) in
abbrev classical (r : Ref K) : Label p n ⟶ classicalSel B p n r :=
  (sequences B p r).one n P

lemma cls (r : Ref K) :
    (t.column h).cls = classical B p n P r ≫
      inv (h.inflateSel n r) ≫ (h.kummer n r).incl := by
  apply test_one
  rw [Column.cls_apply, t.column_one h, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply, show classical B p n P r _ = _ from Spanning.one_one .. ]
  apply (h.coeff n).obj.h1Equiv.injective
  rw [LinearEquiv.apply_symm_apply, Condition.incl_class]
  apply h.injective_inflate
  rw [← Ready.inflateSel_apply, ← ConcreteCategory.comp_apply, IsIso.inv_hom_id,
    ConcreteCategory.id_apply, inflate_mk]
  exact ((point_eq_mk_iff ..).mpr ⟨t.y, t.eq, t.z_apply h⟩).symm

variable (n) in
include h in
lemma quotient_admissible :
    Admissible S (Column.quotient (GalS K S) (ZMod (p.val ^ n))).obj := by
  refine KilledBy.admissible ?_ ((SupportedOn.prime h.mem).pow n)
  intro (x : ZMod (p.val ^ n))
  change p.val ^ n • x = 0
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

lemma extn_admissible : Admissible S (t.column h).extn.obj :=
  (h.admissible n).of_exact (quotient_admissible h n)
    (t.column h).insert.hom.hom (t.column h).proj.hom.hom (t.column h).ses.strict.exact

/-- Kummer value on the edge, in coordinates of the first vertex.
Here `σ` lifts the second tag relative to the first (tag-normalized
label (1, σ)). Such a lift exists by `GalRam.proj_surjective`.
See `Column.chain_edge`, `Column.chain_edgeF`: this specifies the full
edge reading (transported at the window root as in
`Column.value_apply` if different from the first vertex). -/
theorem edge (A : Atlas K S) {F : Finset ℝ} {x : Paint}
    {g : ℝ → GalS K S} (ht : A.glob.Tags F x g)
    {e : Fin 2 → ℝ} (he : ∀ k, e k ∈ F)
    (σ : GalAbs K)
    (hσ : GalS.proj K S σ = g (e 1) * (g (e 0))⁻¹) :
    (((t.column h).value A F (e 0) e x).hom (1 : ZMod _)).val = σ⁻¹ • t.y - t.y := by
  rw [Column.value_first A _ ht he, t.column_one h, ← hσ, ← map_inv]
  exact t.z_apply h _

end Lift

variable {C : P4.Context} {A : Atlas K S} {D : Sheet C} {J : Finset ℝ}

section

variable (cmp : A.Comparison D J) (hJ : 2 ≤ J.card)
    (code : (h.kummer n A.ref).Codes)

variable (n) in
include h cmp hJ in
lemma boundarySource_iso :
    IsIso (Column.boundarySource (ZMod (p.val ^ n)) A D J) := by
  unfold Column.boundarySource
  have := (cmp.mero _ (Lift.quotient_admissible h n)).iso 0 (by unfold localRange; omega)
  infer_instance

variable (P) in
/-- Kummer mark in section kernel (one level of `Spanning.Screen.mark`). -/
def mark : D.PW.obj (Label p n) ⟶ kernel (test A D J code) :=
  D.PW.map (Lift.classical B p n P A.ref) ≫
    (classical_comparison h n cmp hJ code).iso.hom

variable (t : Lift B p n P)

lemma mark_ι :
    mark h P cmp hJ code ≫ kernel.ι _ = (t.column h).image A D J := by
  rw [mark, Category.assoc, Identifies.iso_hom_ι,
    Column.image, t.cls h A.ref, Functor.map_comp, Functor.map_comp]
  simp only [kummerEval, Selmer.eval, Category.assoc]

/-- Under identification of sources (iso above), the connecting map
lands in the section kernel and gives the mark. -/
theorem mark_ι_δ :
    mark h P cmp hJ code ≫ kernel.ι _ =
      Column.boundarySource (ZMod (p.val ^ n)) A D J ≫
        (A.mero_isSES D J (t.column h).ses).δ 0 := by
  rw [mark_ι h cmp hJ code t, Column.image_δ]

/-- Representative in `A.mero`. Edge readings via
`Column.chain_edge`, `Lift.edge`. -/
theorem mark_repr :
    mark h P cmp hJ code ≫ kernel.ι _ =
      (A.mero D J (h.coeff n)).clsHom 1
        ((t.column h).chain A D J) ((t.column h).chain_closed A D J) := by
  rw [mark_ι h cmp hJ code t, Column.chain_image]

end

/- Same, formal convention. -/

section

variable (cmp : A.FComparison D J) (hJ : 2 ≤ J.card)
    (code : (h.kummer n A.ref).Codes)

variable (n) in
include h cmp hJ in
lemma boundarySource_isoF :
    IsIso (Column.boundarySourceF (ZMod (p.val ^ n)) A D J) := by
  unfold Column.boundarySourceF
  have := (cmp.mero _ (Lift.quotient_admissible h n)).iso 0 (by unfold shortRange; omega)
  infer_instance

variable (P) in
def markF : (D.PWC .f).obj (Label p n) ⟶ kernel (PlanF.test A D J code) :=
  (D.PWC .f).map (Lift.classical B p n P A.ref) ≫
    (PlanF.classical_comparison h n cmp hJ code).iso.hom

variable (t : Lift B p n P)

lemma mark_ιF :
    markF h P cmp hJ code ≫ kernel.ι _ = (t.column h).imageF A D J := by
  rw [markF, Category.assoc, Identifies.iso_hom_ι,
    Column.imageF, t.cls h A.ref, Functor.map_comp, Functor.map_comp]
  simp only [PlanF.kummerEval, PlanF.eval, Category.assoc]

theorem mark_ι_δF :
    markF h P cmp hJ code ≫ kernel.ι _ =
      Column.boundarySourceF (ZMod (p.val ^ n)) A D J ≫
        (A.mero_isSESC .f D J (t.column h).ses).δ 0 := by
  rw [mark_ιF h cmp hJ code t, Column.image_δF]

theorem mark_reprF :
    markF h P cmp hJ code ≫ kernel.ι _ =
      (A.meroC .f D J (h.coeff n)).clsHom 1
        ((t.column h).chainF A D J) ((t.column h).chain_closedF A D J) := by
  rw [mark_ιF h cmp hJ code t, Column.chain_imageF]

end

/-- Compatibility with the packaging of marks across levels for
the spanning criterion. -/
lemma actual_mark (cmp : A.Comparison D J) (hJ : 2 ≤ J.card)
    (codes : ∀ n, (h.kummer n A.ref).Codes) :
    (actual cmp hJ h codes).mark n P = mark h P cmp hJ (codes n) := rfl

lemma formal_mark (cmp : A.FComparison D J) (hJ : 2 ≤ J.card)
    (codes : ∀ n, (h.kummer n A.ref).Codes) :
    (formal h cmp hJ codes).mark n P = markF h P cmp hJ (codes n) := rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.MarkRead
