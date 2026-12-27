module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Kummer.Detect
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Kummer.Class
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Locus
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Kummer.FiberTwo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.ChernSpec
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Edge.Dimension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.CD
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Sections
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.NoethPrimary

/-!
# Orientation by a first Chern class

Let μ be the sheaf of p-power roots of unity on the projective
line over a countable algebraically closed field with p invertible.
In degree zero, cohomology classes with coefficients in μ come
from the base. In degree two, they come from evaluating the
Chern class of the hyperplane bundle.
`Orientation.surjective` and `Orientation.injective` give existence
and uniqueness of this decomposition.
-/

/-!
## Darts on irreducible lands
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Moon

namespace Box.Kummer
open CategoryTheory Land Plate Modular.Auto

variable {X : Land} {K : Type} [Field K] [Countable K] [IsAlgClosed K] {A : Box (spec K)}

lemma ac_deg (h : A.RawSingle 0) (t : constant _ ℤ ⟶ A) : Deg 0 t := by
  induction t using hom_induction with
  | add _ _ a b => exact a.add b
  | deg i t d =>
    by_cases e : i = 0
    · exact d.cast e
    · rw [gap_ac h e t d]
      exact deg_zero

variable {p : Nat.Primes}

lemma dart_surj [IrreducibleSpace X.scm] {a : constant X ℤ ⟶ U p X} (d : Deg 0 a) :
    ∃ t, dart p X t = a := by
  obtain ⟨s,d',c,rfl⟩ := exists_resolved d
  obtain ⟨u,e⟩ := (rawSingle_U p X).exists_embed_sec (𝟙 _) d' c
  obtain ⟨x,r⟩ := X.top_surjective (genericPoint X.scm)
  have g (y : X.Pt) : (u x : PMod p) = u y := by
    let v := gl_U p (𝟙 X) (u y)
    apply (u.glPull.eq_locus v x).mp
    have m := (genericPoint_spec X.scm).specializes (Set.mem_univ y.top)
    rw [← r] at m
    exact m.mem_open (openLocus _).isOpen ((u.glPull.eq_locus v y).mpr rfl)
  refine ⟨u x, ?_⟩
  change dcl (pin p X (u x)) = _
  rw [←cancel_mono (dcl (U p X).embed),resolved_embed,
    ← (U p X).closed_embed.dcl_comp (closed_pin ..)]
  congr 1
  apply bijective_atOne.1
  rw [atOne_comp, atOne_fromInt]
  apply sec.ext
  intro y
  change (U p X).embed y ((1 : ℤ) • (u x : PMod p)) = s y
  rw [one_smul,g y]
  exact e y

lemma ac_dart (a : constant (spec K) ℤ ⟶ U p (spec K)) :
    ∃ t, dart p (spec K) t = a := by
  have : IrreducibleSpace (spec K).scm :=
    inferInstanceAs (IrreducibleSpace (PrimeSpectrum K))
  exact dart_surj (ac_deg (rawSingle_U _ _) a)

end Box.Kummer
end BSD.Moon

/-!
## Orientation by the first Chern class
-/

namespace BSD.Moon

namespace Box.Kummer
open CategoryTheory Preadditive Land Plate Modular.Auto

variable {p : Nat.Primes} {X : Land}

lemma tors_cohom {A : Box X} (h : RawPrimary p A) {i} {t : constant X ℤ ⟶ A}
    (d : Deg i t) : Tors p t := by
  obtain ⟨S,a,u,_,rfl⟩ := noeth_factor t d
  have b : RawPrimary p S.sub := fun x => (h x).of_injective (S.monic_ι x)
  obtain ⟨n,_,k⟩ := a.killed b
  have m : p.val ^ n • S.ι = 0 := by
    refine raw.ext' fun x t => ?_
    change _ = 0
    simp only [raw.nsmul_apply]
    change p.val ^ n • (S.ι x t) = 0
    rw [← map_nsmul,(k x t).eq,map_zero]
  exact ⟨n,by rw [Killed,← comp_nsmul,← dcl_nsmul S.closed_ι.cyc,m,dcl_zero,Limits.comp_zero]⟩

namespace Orientation

variable {k : Type} [Field k] [Countable k] [IsAlgClosed k]
  {f : X ⟶ spec k} {x : X ⟶ ruler} (v : (spec k).Inv p)

lemma gap_one (h : IsRuler f x) :
    Gap (Tate (v.pull f) 1) 1 := by
  intro t d
  obtain ⟨n,m⟩ := tors_cohom (rawPrimary_Tate _ _) d
  obtain ⟨s⟩ := Fr.ac v n
  let a := s.pull f
  have l := a.exact.triangle
  obtain ⟨u,g,rfl⟩ := l.middle.lift_deg l.df d (by
    rw [dcl_mul,comp_nsmul,Category.comp_id]; exact m)
  obtain ⟨L,b,e⟩ := a.one_pic g
  obtain ⟨r,rfl⟩ := h.pic_bijective.2 L
  have z : r = 0 := by
    apply nsmul_right_injective (pow_ne_zero n p.property.ne_zero)
    apply h.pic_bijective.1
    dsimp only
    rw [smul_zero, zero_smul, smul_assoc]
    exact b
  dsimp only at e
  rw [z,zero_smul,map_zero] at e
  have w := a.one_inj v (IsP.ribbon ⟨x,h⟩) g deg_zero (by rw [← e,Limits.zero_comp])
  rw [w,Limits.zero_comp]

lemma top_detect (h : IsRuler f x) (q : constant (spec k) ℤ ⟶ U p _)
    (z : pb f q ≫ first (v.pull f) (x.pic ruler.horizon) = 0) : q = 0 := by
  obtain ⟨t,rfl⟩ := ac_dart q
  obtain ⟨n,m⟩ := primary_pmod t
  obtain ⟨a,rfl⟩ := m.multiple
  erw [pb_dart,map_nsmul,nsmul_comp,← comp_nsmul,← map_nsmul (first (v.pull f))] at z
  obtain ⟨L,e⟩ := dart_zero _ (gap_one v h) z
  obtain ⟨r,rfl⟩ := h.pic_bijective.2 L
  have u : (a : ℤ) = p.val ^ n • r := by
    apply h.pic_bijective.1
    dsimp only
    rw [natCast_zsmul, e, smul_assoc]
  rw [← natCast_zsmul,u,smul_assoc,smul_comm,killed_gen.eq,smul_zero,map_zero]

def orient (f : X ⟶ spec k) (x : X ⟶ ruler) :
    (constant (spec k) ℤ ⟶ U p _) × (constant (spec k) ℤ ⟶ Tate v 1) →+
      (constant X ℤ ⟶ Tate (v.pull f) 1) :=
  ((post (first (v.pull f) (x.pic ruler.horizon))).comp (pb f)).coprod (pb f)

lemma injective (h : IsRuler f x) : Function.Injective (orient v f x) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨a,b⟩ e
  change pb f a ≫ first (v.pull f) (x.pic ruler.horizon) + pb f b = 0 at e
  have r := congrArg (part 2) e
  have da := ((ac_deg (rawSingle_U _ _) a).pb f).compL
    (deg_first (v.pull f) (x.pic ruler.horizon))
  erw [map_add,da.eq,((ac_deg (rawSingle_Tate _ _) b).pb f).eq_zero (j := 2) (by decide),
    add_zero,map_zero] at r
  rw [r,zero_add] at e
  refine Prod.ext (top_detect v h a r) ?_
  change b = 0
  obtain ⟨t,_,_⟩ := ac_tate v
  rw [← cancel_mono (inv t),Limits.zero_comp]
  apply top_detect v h
  rw [pb_comp,e,Limits.zero_comp,Limits.zero_comp]

omit [IsAlgClosed k] in
lemma ruler_geometry (h : IsRuler f x) : AlgebraicGeometry.IsIntegral X.scm ∧
    topologicalKrullDim X.scm ≤ 1 := by
  exact ⟨Edge.ruler_integral (f:=f) ⟨x,h⟩,(Edge.ruler_dim (f:=f) ⟨x,h⟩).le⟩

lemma high (h : IsRuler f x) {i} (l : 2 < i) :
    Gap (Tate (v.pull f) 1) i := by
  have b := R_le_isP_ac v (f := f) ⟨x,h⟩ (primary_Tate (v.pull f) 1)
    (rawSingle_Tate _ _).derived.le
  intro t d
  obtain ⟨y,_⟩ := (spec k).top_surjective (default : PrimeSpectrum k)
  apply (adj (A := constant _ ℤ) f).injective
  rw [map_zero]
  apply (ac_globalAt _ y).1
  rw [map_zero]
  exact b y l ((d.adj (A := constant _ ℤ) (f := f)).globalAt y)

omit [IsAlgClosed k] in
lemma low {i} (l : i < 0) : Gap (Tate (v.pull f) 1) i := by
  apply gap_of_ge
  intro j hj x s d _
  rw [(rawSingle_Tate _ _).ge x (hj.trans_lt l) d]
  exact DG.boundary_zero _

lemma surjective (h : IsRuler f x) : Function.Surjective (orient v f x) := by
  obtain ⟨_,dim⟩ := ruler_geometry h
  intro z
  induction z using hom_induction with
  | add _ _ a b =>
    obtain ⟨u,rfl⟩ := a
    obtain ⟨t,rfl⟩ := b
    exact ⟨u+t,map_add _ _ _⟩
  | deg i z d =>
    rcases show i < 0 ∨ i = 0 ∨ i = 1 ∨ i = 2 ∨ 2 < i by omega with l|rfl|rfl|rfl|l
    · rw [low (f:=f) v l z d]; exact ⟨_,map_zero _⟩
    · obtain ⟨t,dt,_⟩ := ac_tate v
      obtain ⟨r,e⟩ := dart_surj (d.compR (dt.pb f).inv₀)
      refine ⟨(0,dart p _ r ≫ t),?_⟩
      change pb f (0 : constant (spec k) ℤ ⟶ U p _) ≫ first (v.pull f) (x.pic ruler.horizon) + pb f (dart p _ r ≫ t) = z
      rw [map_zero,Limits.zero_comp,zero_add,pb_comp,pb_dart,e,Category.assoc,
        IsIso.inv_hom_id,Category.comp_id]
    · rw [gap_one v h z d]; exact ⟨_,map_zero _⟩
    · obtain ⟨n,m⟩ := tors_cohom (rawPrimary_Tate _ _) d
      obtain ⟨L,rfl⟩ := exists_dart _ (brauer h.ft dim) d m
      obtain ⟨r,rfl⟩ := h.pic_bijective.2 L
      refine ⟨(r • dart p _ (PMod.gen n),0),?_⟩
      change pb f (r • dart p _ _) ≫ _ + pb f (0 : constant (spec k) ℤ ⟶ Tate v 1) = _
      rw [map_zero,add_zero,map_zsmul,pb_dart,zsmul_comp,map_zsmul,comp_zsmul]
    · rw [high v h l z d]; exact ⟨_,map_zero _⟩

end Orientation

lemma exists_chern_impl (p : Nat.Primes) : Nonempty (Chern p) :=
  ⟨⟨first,deg_first,pb_first,div_first,fun {_} _ _ _ {_} v {_ _} h =>
    ⟨Orientation.injective v h,Orientation.surjective v h⟩⟩⟩

end Box.Kummer
end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
