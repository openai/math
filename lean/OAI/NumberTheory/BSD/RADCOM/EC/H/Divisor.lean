module
public import OAI.NumberTheory.BSD.RADCOM.EC.H.Boundary
public import OAI.NumberTheory.BSD.RADCOM.EC.H.Chart
import OAI.NumberTheory.BSD.RADCOM.EC.AG.AffineBundle

/-! # Restriction along an effective Cartier divisor -/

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
variable {W : ι → Space A} {u : ∀ i, W i ⟶ X}

namespace Space

/-! Finite disjoint family. -/

private lemma glueFamily [Finite ι]
    (hu : ∀ R, Bijective (fun z : Σ i, W i R => u z.1 z.2)) (t : ∀ i, (W i).Reg) :
    ∃ f : X.Reg, ∀ i, (u i).reg f = t i := by
  let e R := Equiv.ofBijective _ (hu R)
  let f : X.Fn := fun R x =>
    let z := (e R).symm x
    (t z.1).val z.2
  have he (i) : (u i).comap f = (t i).val := Fn.ext _ _ fun {R} y =>
    congrArg (fun z : Σ i, W i R => (t z.1).val z.2) ((e R).symm_apply_apply ⟨i,y⟩)
  refine ⟨⟨f,Line.mem_zero.mp (Line.mem_sects_of_family u ?_ ?_)⟩,
    fun i => Subtype.ext (he i)⟩
  · intro R x
    obtain ⟨⟨i,y⟩,hy⟩ := (hu R).2 x
    exact ⟨i,y,hy⟩
  · intro i
    rw [he,Line.pull_zero,Line.mem_zero]
    exact (t i).property

private lemma affineFamily [Finite ι]
    (hu : ∀ R, Bijective (fun z : Σ i, W i R => u z.1 z.2))
    (hX : X.IsAffine) (i : ι) : (W i).IsAffine := by
  classical
  obtain ⟨f,hf⟩ := glueFamily hu (fun j => if j=i then 1 else 0)
  let U := (0 : Line X).D (Line.mem_zero.mpr f.property)
  have k (j) {R} (y : W j R) : U (u j y) ↔ j=i := by
    change IsUnit (evalReg y ((u j).reg f)) ↔ _
    rw [hf]
    split <;> simp [*]
  let z := U.lift (u i) (fun y => (k i y).mpr rfl)
  refine (hX.D (Line.mem_zero.mpr f.property)).of_iso (z.isoOfBijective ?_).symm
  intro R
  constructor
  · intro x y e
    have : (⟨i,x⟩ : Σ i, W i R) = ⟨i,y⟩ := (hu R).1 (congrArg Subtype.val e)
    cases this; rfl
  · rintro ⟨x,hx⟩
    obtain ⟨⟨j,y⟩,rfl⟩ := (hu R).2 x
    obtain rfl := (k j y).mp hx
    exact ⟨y,rfl⟩

namespace DivisorFamily

lemma zero (h : DivisorFamily s u) (i) {R} (y : W i R) : s (u i y) = 0 :=
  (h.image _).mpr ⟨i,y,rfl⟩

private def into (h : DivisorFamily s u) (hs : s ∈ L.sects) (i) : W i ⟶ (L.V hs).space :=
  (L.V hs).lift (u i) (fun y => h.zero i y)

private lemma bijective (h : DivisorFamily s u) (hs : s ∈ L.sects) (R) :
    Bijective (fun z : Σ i, W i R => h.into hs z.1 z.2) := by
  refine ⟨fun _ _ e => h.injective R (congrArg Subtype.val e), fun x => ?_⟩
  obtain ⟨i,y,e⟩ := (h.image _).mp (show s x.1 = 0 from x.2)
  exact ⟨⟨i,y⟩,Subtype.ext e⟩

lemma affine (h : DivisorFamily s u) (hs : s ∈ L.sects) (hX : X.IsAffine)
    (i : ι) : (W i).IsAffine :=
  have := h.finite
  affineFamily (h.bijective hs) (hX.V hs) i

lemma reg_surjective (h : DivisorFamily s u) (hs : s ∈ L.sects) (hX : X.IsAffine) :
    Surjective (fun f : X.Reg => fun i => (u i).reg f) := by
  have := h.finite
  intro t
  obtain ⟨g,hg⟩ := glueFamily (h.bijective hs) t
  obtain ⟨f,rfl⟩ := hX.V_surjective hs g
  exact ⟨f,funext hg⟩

private lemma reg_div (h : DivisorFamily s u) (hs : s ∈ L.sects) (hX : X.IsAffine)
    (f : X.Reg) (hf : ∀ i, (u i).comap f.val = 0) :
    ∃ g ∈ (-L).sects, s * g = f.val := by
  rw [←Line.mem_zeroIdeal hs, ←hX.V_ker hs, RingHom.mem_ker]
  apply Subtype.ext
  apply Fn.ext
  intro R x
  obtain ⟨⟨i,y⟩,rfl⟩ := (h.bijective hs R).2 x
  exact congrArg (Fn.eval y) (hf i)

lemma restrict (h : DivisorFamily s u) {U : X.Sub} (hU : U.Basic) :
    DivisorFamily (U.ι.comap s) (fun i => U.pullHom (u i)) where
  finite := h.finite
  cartier := h.cartier.restrict hU
  injective R := by
    rintro ⟨i,x,hx⟩ ⟨j,y,hy⟩ e
    have : (⟨i,x⟩ : Σ i, W i R) = ⟨j,y⟩ := h.injective R (congrArg Subtype.val e)
    cases this; rfl
  image := by
    rintro R ⟨x,hx⟩
    change s x = 0 ↔ _
    rw [h.image]
    exact ⟨by rintro ⟨i,y,rfl⟩; exact ⟨i,⟨y,hx⟩,rfl⟩,
      fun ⟨i,y,e⟩ => ⟨i,y.1,congrArg Subtype.val e⟩⟩

lemma chartAffine (h : DivisorFamily s u) (hs : s ∈ L.sects) (i) :
    ChartAffine' (u i) :=
  fun U hu => (h.restrict hu.basic).affine (L.comap_mem U.ι hs) hu.affine i

end DivisorFamily

lemma Divisor.zero {f : Y ⟶ X} (h : Divisor s f) {R} (y : Y R) : s (f y) = 0 :=
  (h.image _).mpr ⟨y,rfl⟩

lemma Divisor.chartAffine {f : Y ⟶ X} (h : Divisor s f) (hs : s ∈ L.sects) :
    ChartAffine' f :=
  h.family.chartAffine hs ()

end Space

namespace Bundle

lemma eq_zero_of_cartier {V : Bundle X m} {v : Matrix m Unit X.Fn}
    (hs : X.Cartier s) (hv : v ∈ V.sects) (e : s • v = 0) : v = 0 := by
  apply Mat.fn_ext
  intro R x
  obtain ⟨S,y,φ,_,rfl,hy⟩ := hs x
  have z : v.map (Fn.eval y) = 0 := by
    ext i j
    exact hy.left (show s y * _ = s y * 0 from
      (congrArg (Fn.eval y) (Matrix.ext_iff.mpr e i j)).trans (mul_zero _).symm)
  have k := mapOne_hom hv φ y
  rw [free_act,Matrix.mul_one,z,Mat.map_zero,Matrix.mul_zero] at k
  exact k

lemma Γmap_injective_of_cartier {V P : Bundle X m}
    (hs : X.Cartier s) (ha : s • 1 ∈ V.hom P) : Injective (Γmap ha) :=
  (injective_iff_map_eq_zero _).mpr fun v hv =>
    Subtype.ext (eq_zero_of_cartier hs v.property (by
      have := congrArg Subtype.val hv
      rw [Γmap_val,Matrix.smul_mul,Matrix.one_mul] at this
      exact this))

private lemma lift_sect (P : Bundle X m) (h : DivisorFamily s u) (hs : s ∈ L.sects)
    (hX : X.IsAffine) (z : ∀ i, (P.pull (u i)).sects) :
    ∃ t : P.sects, ∀ i, t.val.map (u i).comap = (z i).val := by
  obtain ⟨n,f,hf,g,hg,e⟩ := P.retract hX
  have k (i) : g.map (u i).comap * (z i).val ∈ (free (W i) (Fin n)).sects := by
    have w := comap_mem (u i) hg
    rw [pull_free] at w
    exact Bundle.mul_mem w (z i).property
  choose t ht using fun j l => h.reg_surjective hs hX (fun i =>
    ⟨_,mem_free_free.mp (k i) j l⟩)
  let q := Matrix.of fun j l => (t j l).val
  have hq : q ∈ (free X (Fin n)).sects := mem_free_free.mpr fun j l => (t j l).property
  refine ⟨⟨_,Bundle.mul_mem hf hq⟩, fun i => ?_⟩
  have key : q.map (u i).comap = g.map (u i).comap * (z i).val :=
    Matrix.ext fun j l => congrArg Subtype.val (congrFun (ht j l) i)
  change (f*q).map _ = _
  rw [Matrix.map_mul,key,←Matrix.mul_assoc,←Matrix.map_mul,e,Mat.map_one,Matrix.one_mul]

private lemma div_sect (h : DivisorFamily s u) (hs : s ∈ L.sects) (hX : X.IsAffine)
    {P : Bundle X m} (z : P.sects) (hz : ∀ i, z.val.map (u i).comap = 0) :
    ∃ t : (P.twist (-L)).sects, s • t.val = z.val := by
  obtain ⟨n,f,hf,g,hg,e⟩ := P.retract hX
  have k := mem_free_free.mp (Bundle.mul_mem hg z.property)
  have e0 (i) : (g * z.val).map (u i).comap = 0 := by rw [Matrix.map_mul,hz,Matrix.mul_zero]
  choose t ht et using fun j l => h.reg_div hs hX ⟨_,k j l⟩
    (fun i => Matrix.ext_iff.mpr (e0 i) j l)
  have hq : Matrix.of t ∈ ((free X (Fin n)).twist (-L)).sects :=
    (mem_twist_free _).mpr ht
  refine ⟨⟨_,Bundle.mul_mem (twist_mem _ hf) hq⟩, ?_⟩
  have key : s • Matrix.of t = g * z.val := Matrix.ext et
  change s • (f * Matrix.of t) = z.val
  rw [←Matrix.mul_smul,key,←Matrix.mul_assoc,e,Matrix.one_mul]

variable {V P : Bundle X m}

lemma ΓpreOn_one_val (P : Bundle X m) (u : Y ⟶ X) (U : X.Sub) (z : (P.pull U.ι).sects) :
    (ΓpreOn u (P.pull u).one_mem U z).val = z.val.map (U.pullHom u).comap := by
  change (1 : Matrix m m Y.Fn).map (U.pull u).ι.comap * z.val.map (U.pullHom u).comap = _
  rw [Mat.map_one,Matrix.one_mul]

lemma ΓpreFamilyOn_one_val (P : Bundle X m) (u : ∀ i, W i ⟶ X) (U : X.Sub)
    (z : (P.pull U.ι).sects) (i) :
    (ΓpreFamilyOn u (fun i => (P.pull (u i)).one_mem) U z i).val =
      z.val.map (U.pullHom (u i)).comap :=
  ΓpreOn_one_val P (u i) U z

lemma ΓmapOn_smul_one (ha : s • 1 ∈ V.hom P) (U : X.Sub) (z : (V.pull U.ι).sects) :
    (ΓmapOn ha U z).val = U.ι.comap s • z.val := by
  change (s • (1 : Matrix m m X.Fn)).map U.ι.comap * z.val = _
  rw [Mat.map_smul,Mat.map_one,Matrix.smul_mul,Matrix.one_mul]

lemma ChartSESFamily.of_divisor (ha : s • 1 ∈ V.hom P) (h : DivisorFamily s u)
    (hs : s ∈ L.sects) (e : V.twist L = P) :
    ChartSESFamily ha u (fun i => (P.pull (u i)).one_mem) where
  affine := h.chartAffine hs
  injective {U} hu := (injective_iff_map_eq_zero _).mpr fun z hz =>
    Subtype.ext (eq_zero_of_cartier (h.restrict hu.basic).cartier z.property (by
      rw [←ΓmapOn_smul_one ha,hz]; rfl))
  surjective {U} hu z := by
    obtain ⟨t,ht⟩ := lift_sect (P.pull U.ι) (h.restrict hu.basic) (L.comap_mem U.ι hs) hu.affine z
    exact ⟨t,funext fun i => Subtype.ext ((ΓpreFamilyOn_one_val ..).trans (ht i))⟩
  exact {U} hu z := by
    constructor
    · intro hz
      have key := div_sect (h.restrict hu.basic) (L.comap_mem U.ι hs) hu.affine z
        (fun i => by rw [←ΓpreFamilyOn_one_val,hz]; rfl)
      have ee : (P.pull U.ι).twist (-(L.pull U.ι)) = V.pull U.ι := by
        rw [←e,pull_twist,twist_twist,add_neg_cancel,twist_zero]
      rw [ee] at key
      obtain ⟨t,ht⟩ := key
      exact ⟨t,Subtype.ext ((ΓmapOn_smul_one ..).trans ht)⟩
    · rintro ⟨t,rfl⟩
      funext i
      apply Subtype.ext
      have k : (U.pullHom (u i)).comap (U.ι.comap s) = 0 := Fn.ext _ _ fun y => h.zero i y.1
      rw [ΓpreFamilyOn_one_val,ΓmapOn_smul_one,Mat.map_smul,k,zero_smul]
      rfl

end Bundle

lemma Line.chartSESFamily {L M : Line X} (hs : s ∈ (M-L).sects) (h : DivisorFamily s u) :
    Bundle.ChartSESFamily (Line.bundle_hom hs) u
      (fun i => (M.bundle.pull (u i)).one_mem) := by
  suffices ∀ a : Matrix Unit Unit X.Fn, ∀ ha : a ∈ L.bundle.hom M.bundle, a = s • 1 →
      Bundle.ChartSESFamily ha u (fun i => (M.bundle.pull (u i)).one_mem) from
    this _ _ (Matrix.ext fun _ _ => (mul_one _).symm)
  rintro a ha rfl
  exact .of_divisor ha h hs (by rw [Line.twist_bundle,sub_add_cancel])

end OAI.NumberTheory.BSD.RADCOM.AG
