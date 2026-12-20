module
public import OAI.NumberTheory.BSD.RADCOM.EC.H.Atlas
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.AffineOps
import OAI.NumberTheory.BSD.RADCOM.EC.AG.AffineBundle
import Mathlib.RingTheory.Finiteness.Small

/-!
# Affine charts

The nonvanishing or vanishing locus of a line section in an affine
space is affine. Consequences for admissibility and `ChartAffine`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.RADCOM.AG

open CategoryTheory Space Function

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
variable {X Y Z : Space A}
variable {m p q : Type} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
  [Fintype q] [DecidableEq q]
variable {ι κ : Type}


variable {L : Line X} {s : X.Fn}

lemma Line.pair_reg {t : X.Fn} (hs : s ∈ L.sects) (ht : t ∈ (-L).sects) : s*t ∈ X.Reg :=
  Line.mem_zero.mp (add_neg_cancel L ▸ Line.mul_mem hs ht)

/-- The ideal defining the zero locus `V(s)`, for affine spaces. -/
def Line.zeroIdeal (L : Line X) (hs : s ∈ L.sects) : Ideal X.Reg :=
  LinearMap.range ({
    toFun t := ⟨s*t.val,pair_reg hs t.property⟩
    map_add' _ _ := Subtype.ext (mul_add ..)
    map_smul' _ _ := Subtype.ext (mul_left_comm ..)
  } : (-L).sects →ₗ[X.Reg] X.Reg)

lemma Line.mem_zeroIdeal (hs : s ∈ L.sects) (f : X.Reg) :
    f ∈ L.zeroIdeal hs ↔ ∃ t ∈ (-L).sects, s * t = f.val :=
  ⟨fun ⟨t,e⟩ => ⟨t.val,t.property,congrArg Subtype.val e⟩,
   fun ⟨t,ht,e⟩ => ⟨⟨t,ht⟩,Subtype.ext e⟩⟩

namespace Space

private lemma affine_frac (h : X.IsAffine) (U : X.Sub) (f : ι → X.Reg)
    (g : ι → ι → X.Reg) (q : ι → U.space.Reg)
    (eqn : ∀ i j, U.ι.reg (f i) * q j = U.ι.reg (g i j))
    (hg : ∀ {S} (x : X S), ∃ i, IsUnit (evalReg x (g i i)))
    (hf : ∀ {S} (x : X S) i, IsUnit (evalReg x (f i)) → U x) :
    U.space.IsAffine := by
  have := h.small
  let D := Algebra.adjoin A (Set.range U.ι.reg ∪ Set.range q)
  let u : X.Reg →ₐ[A] D := U.ι.reg.codRestrict D fun _ =>
    Algebra.subset_adjoin (.inl ⟨_,rfl⟩)
  let Q (i) : D := ⟨q i,Algebra.subset_adjoin (.inr ⟨_,rfl⟩)⟩
  refine (affine_of_rep D.val (fun S => ⟨?_,?_⟩)).1
  · intro x y e
    exact Subtype.ext ((h.bijective S).1 (congrArg (AlgHom.comp · u) e))
  · intro φ
    obtain ⟨x,e⟩ := (h.bijective S).2 (φ.comp u)
    obtain ⟨i,hi⟩ := hg x
    have k (ψ : D →ₐ[A] S) (hψ : evalReg x = ψ.comp u) (j) :
        evalReg x (f i) * ψ (Q j) = evalReg x (g i j) := by
      rw [hψ,AlgHom.comp_apply,AlgHom.comp_apply,←map_mul]
      exact congrArg ψ (Subtype.ext (eqn i j))
    have un : IsUnit (evalReg x (f i)) :=
      isUnit_of_mul_isUnit_left ((k φ e i).symm ▸ hi)
    let y : U.space S := ⟨x,hf x i un⟩
    refine ⟨y,AlgHom.adjoin_ext ?_⟩
    rintro _ (⟨a,rfl⟩ | ⟨j,rfl⟩)
    · exact DFunLike.congr_fun e a
    · exact un.mul_left_cancel
        ((k ((evalReg y).comp D.val) rfl j).trans (k φ e j).symm)

lemma IsAffine.ideal_eq_top (h : X.IsAffine) (I : Ideal X.Reg)
    (hI : ∀ {S} (x : X S), ∃ f ∈ I, IsUnit (evalReg x f)) : I = ⊤ := by
  have k {S} (x : (Space.closed (X := X) I).space S) : False := by
    obtain ⟨f,hf,u⟩ := hI x.1
    exact u.ne_zero (x.2 f hf)
  have e := h.closed_ker I
  rw [Ideal.span_eq] at e
  rw [←e]
  exact top_unique fun _ _ => RingHom.mem_ker.mpr (Subtype.ext (Fn.ext _ _ (fun x => (k x).elim)))

private lemma dual_unit [Fintype ι] (a b : ι → X.Fn)
    (hab : ∑ i, a i * b i = 1) {S} (x : X S) :
    ∃ i, IsUnit (a i x * b i x) := by
  have e := congrArg (Fn.eval x) hab
  rw [map_sum,map_one] at e
  obtain ⟨i,_,hi⟩ := IsLocalRing.exists_of_isUnit_sum (e.symm ▸ isUnit_one)
  exact ⟨i,hi⟩

lemma IsAffine.exists_unit_sect (h : X.IsAffine) (L : Line X) {S} (x : X S) :
    ∃ s ∈ L.sects, IsUnit (s x) := by
  obtain ⟨_,a,b,ha,_,hab⟩ := h.dual_line L
  obtain ⟨i,hi⟩ := dual_unit a b hab x
  exact ⟨a i,ha i,isUnit_of_mul_isUnit_left hi⟩

lemma IsAffine.D (h : X.IsAffine) (hs : s ∈ L.sects) : (L.D hs).space.IsAffine := by
  obtain ⟨n,a,b,ha,hb,hab⟩ := h.dual_line L
  let U := L.D hs
  let r := U.ι.comap
  have un : IsUnit (r s) := (Fn.isUnit_iff _).mpr (fun x => x.2)
  let t := (un.unit⁻¹).val
  have e : r s * t = 1 := Units.mul_inv un.unit
  have ht := Line.inv_mem_of_mul (L.comap_mem U.ι hs) e
  refine affine_frac h U
    (fun i => ⟨s*b i,Line.pair_reg hs (hb i)⟩)
    (fun i j => ⟨a j*b i,Line.pair_reg (ha j) (hb i)⟩)
    (fun j => ⟨r (a j)*t,Line.pair_reg (L.comap_mem U.ι (ha j)) ht⟩)
    ?_ (fun x => dual_unit a b hab x)
    (fun x i hi => isUnit_of_mul_isUnit_left (show IsUnit (s x * b i x) from hi))
  intro i j
  apply Subtype.ext
  change r (s*b i) * (r (a j)*t) = r (a j*b i)
  rw [map_mul,map_mul,mul_comm (r (a j)) t,mul_mul_mul_comm,e,one_mul,mul_comm]

lemma IsAffine.V_eq (h : X.IsAffine) (hs : s ∈ L.sects) :
    L.V hs = Space.closed (L.zeroIdeal hs : Set X.Reg) := by
  apply le_antisymm
  · intro S x hx f hf
    obtain ⟨t,_,e⟩ := (Line.mem_zeroIdeal hs f).mp hf
    change Fn.eval x f.val = 0
    rw [←e,map_mul,show Fn.eval x s = 0 from hx,zero_mul]
  · intro S x hx
    obtain ⟨t,ht,u⟩ := h.exists_unit_sect (-L) x
    have : s x * t x = 0 := hx ⟨s*t,Line.pair_reg hs ht⟩
      ((Line.mem_zeroIdeal hs _).mpr ⟨t,ht,rfl⟩)
    exact u.mul_right_cancel (this.trans (zero_mul _).symm)

lemma IsAffine.V (h : X.IsAffine) (hs : s ∈ L.sects) : (L.V hs).space.IsAffine := by
  rw [h.V_eq]; exact h.closed _

lemma IsAffine.V_surjective (h : X.IsAffine) (hs : s ∈ L.sects) :
    Surjective (L.V hs).ι.reg := by rw [h.V_eq]; exact h.closed_surjective _

lemma IsAffine.V_ker (h : X.IsAffine) (hs : s ∈ L.sects) :
    RingHom.ker (L.V hs).ι.reg = L.zeroIdeal hs := by
  rw [h.V_eq,h.closed_ker,Ideal.span_eq]

lemma IsAffine.of_basic (h : X.IsAffine) {U : X.Sub} (hu : U.Basic) : U.space.IsAffine := by
  obtain ⟨_,_,_,rfl⟩ := hu
  exact h.D _

lemma ChartAffine.of_affine {φ : A →+* B} {Y' : Space B} (h : Y'.IsAffine)
    (f : Y' ⟶ X.base φ) : ChartAffine f :=
  fun _ hu => h.of_basic ((hu.basic.base φ).pull f)

lemma ChartAffine'.of_affine (h : Y.IsAffine) (f : Y ⟶ X) : ChartAffine' f :=
  ChartAffine.of_affine h _

lemma ChartAffine'.V (hs : s ∈ L.sects) : ChartAffine' (L.V hs).ι :=
  fun U hu => (hu.affine.V (L.comap_mem U.ι hs)).of_iso (U.swapIso (L.V hs))

lemma Sub.Basic.chartAffine {U : X.Sub} (h : U.Basic) : ChartAffine' U.ι :=
  fun V hv => (hv.affine.of_basic (h.pull V.ι)).of_iso (V.swapIso U)

lemma ChartAffine'.D (hs : s ∈ L.sects) : ChartAffine' (L.D hs).ι :=
  (L.basic_D hs).chartAffine

lemma Sub.Basic.admissible [X.Admissible] {U : X.Sub} (h : U.Basic) :
    U.space.Admissible := h.chartAffine.admissible

instance Admissible.D [X.Admissible] (hs : s ∈ L.sects) : (L.D hs).space.Admissible :=
  (ChartAffine'.D hs).admissible

instance Admissible.V [X.Admissible] (hs : s ∈ L.sects) : (L.V hs).space.Admissible :=
  (ChartAffine'.V hs).admissible

lemma Sub.IsChart.inf {U V : X.Sub} (h : U.IsChart) (k : V.Basic) : (U ⊓ V).IsChart :=
  ⟨h.basic.inf k,(h.affine.of_basic (k.pull U.ι)).of_iso (U.infIso V).symm⟩

variable {T : ι → X.Sub} {S : κ → X.Sub}

lemma BasicCover.atlas (h : BasicCover T) (k : X.IsAffine) : Atlas T :=
  ⟨h,fun i => k.of_basic (h.basic i)⟩

lemma Atlas.inf (h : Atlas T) (k : BasicCover S) :
    Atlas (fun ij : ι × κ => T ij.1 ⊓ S ij.2) :=
  ⟨h.toBasicCover.inf k,fun ij => ((h.chart ij.1).inf (k.basic ij.2)).affine⟩

lemma Admissible.bounded (X : Space A) [h : X.Admissible] : X.Bounded := by
  obtain ⟨_,T,hT⟩ := h.exists_atlas
  exact Bounded.of_cover T (@hT.covers) (fun i => (hT.affine i).bounded)

end Space
end OAI.NumberTheory.BSD.RADCOM.AG
