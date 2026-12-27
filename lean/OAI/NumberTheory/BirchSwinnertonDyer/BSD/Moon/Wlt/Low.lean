module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Wlt.Artin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Adic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Unit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.CompactCore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Reach
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.CompactAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Criteria
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Adic.Fin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Triangle
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Embedding
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.LisseTrunc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.LisseTwist
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.FinitePush
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Localization
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Geometric
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Chart
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.TensorExact

/-!
# Low compact vanishing

Testing vanishing at a closed point; cyclic pairing calculation;
mod ℓ fiber test. Induction increasing a uniform lower bound
for compact cohomology. Base change allows us to prove the lower bound over an algebraically closed field.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

public section

namespace BSD.Moon.Wlt

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Box Plate

variable {X Y Z W : Land} {p : Nat.Primes} {d : ℕ} {n : ℤ}

lemma base_affine {i : Z ⟶ X} {f : X ⟶ Y} {g : Z ⟶ W} {b : W ⟶ Y}
    (sq : PB i g f b) (aff : IsAffineHom f.scm)
    (base : IsAffine W.scm) : IsAffine Z.scm := by
  have : IsAffineHom g.scm := MorphismProperty.of_isPullback sq.scm aff
  exact isAffine_of_isAffineHom g.scm

lemma affine_over_spec {k : Type} [Field k] [Countable k] {f : X ⟶ spec k}
    (a : IsAffine X.scm) : IsAffineHom f.scm := by
  have : IsAffine (spec k).scm := inferInstanceAs (IsAffine (Spec _))
  infer_instance

lemma generic_artin [AlgebraicGeometry.IsIntegral Y.scm]
    (v : Y.Inv p) {f : X ⟶ Y} (hf : Chart d f) (aff : IsAffineHom f.scm)
    {A : Box X} (a : Primary p A) (l : A.LE n) :
    ∃ x : Y.Pt, Generic x ∧ ((R f A).stalk x).H.LE (n+d) := by
  apply generic_le hf.sm.ft
  intro K _ _ _ t
  obtain ⟨Z,i,g,sq⟩ := hf.sm.ft.pb t
  have hg := hf.bc sq
  exact ⟨Z,i,g,sq, artin (v.pull t) hg.sm.ft
    (base_affine sq aff (inferInstanceAs (IsAffine (Spec _)))) _
    hg.dim_le (a.pull _) (l.pull _)⟩

lemma ff_spread {k : Type} [Field k] [Finite k] {f : X ⟶ spec k} (hf : Ft f)
    [AlgebraicGeometry.IsIntegral X.scm] {A : Box X} (ha : Adic p A)
    (hg : ∃ y : X.Pt, Generic y ∧ (A.stalk y).H.LE n) :
    ∃ (L : Type) (_ : Field L) (_ : Finite L) (t : spec L ⟶ X),
      (pull t A).LE n := by
  obtain ⟨Z,j,op,zi,hj⟩ := ha.strat (𝟙 _) inferInstance
  obtain ⟨L,lf,lt,⟨t⟩⟩ := (op.ft.comp hf).exists_ff_point
  rw [Category.comp_id] at hj
  refine ⟨L,lf,lt,t ≫ j, LE.pull (A := pull j A) ?_ t⟩
  obtain ⟨y,yg,ly⟩ := hg
  intro z
  obtain ⟨r⟩ : Nonempty (Jet (j z) y) := Jet.exists (yg.specializes (Set.mem_univ _))
  refine op.et.jet_ind z
    (fun x _ => (A.stalk x).H.LE n → (A.stalk (j z)).H.LE n) ?_ y r ly
  intro x u h i hi α dα
  apply (hj u).injective
  rw [map_zero]
  exact h hi (((pull j A).fly u).H.deg₀ dα)

/-! ### Cyclic test -/

private lemma eval_n (A : Box X) (n : ℕ) (x a) : (n • rid A) x a = n • a := by
  simp

private lemma closed_n (A : Box X) (n : ℕ) : (n • rid A).Closed 0 :=
  ⟨by rw [DG.Deg, map_nsmul, (closed_rid A).deg],
   by rw [DG.Cycle, map_nsmul, (closed_rid A).cyc, smul_zero]⟩

private lemma cyclic_triangle (X : Land) {m : ℕ} (hm : 0 < m) :
    ∃ (g : constant X ℤ ⟶ constant X (ZMod m)) (h : _),
      Triangle (m • 𝟙 _) g h := by
  let v := constant.map X (Int.castAddHom (ZMod m))
  have s : (m • rid (constant X ℤ)).SES v := by
    refine ⟨closed_n _ _,constant.closed_map _ _, ?_, ?_, fun _ => ZMod.intCast_surjective⟩
    · intro x a b e
      rw [eval_n, eval_n] at e
      exact (nsmul_right_injective (M:=ℤ) hm.ne') e
    · intro x a
      simp only [Set.mem_range, eval_n]
      change ((a:ℤ) : ZMod m) = 0 ↔ ∃ b : ℤ, m • b = a
      simp [ZMod.intCast_zmod_eq_zero_iff_dvd, dvd_def, eq_comm]
  have h := s.triangle
  rw [dcl_nsmul (closed_rid _).cyc, dcl_rid] at h
  exact ⟨_,_,h⟩

variable {k : Type} [Field k] [Countable k] [IsAlgClosed k] {f : X ⟶ spec k}

private lemma cyclic_ext' (p : Nat.Primes) (X : Land)
    {m : ℕ} (hm : 0 < m)
    (hn : ∀ (A : Box X), Primary p A → A.LE 0 → Gone A n)
    {u : constant X (ZMod m) ⟶ U p X} (du : Deg n u) : u = 0 := by
  obtain ⟨g,h,t⟩ := cyclic_triangle X hm
  obtain ⟨z,dz,rfl⟩ := t.right.desc_deg t.dh du (hn _ (primary_U _ _)
    ((rawSingle_U _ _).derived.le) _ ((t.dg.comp du).cast (by omega)))

  -- z comes from multiplication by m
  let e := closed_n (U p X) m
  have s := (e.ses_ker (by
    intro x a
    obtain ⟨b,rfl⟩ := isDivisible_U p X x m hm.ne' a
    exact ⟨b, eval_n _ _ _ _⟩)).triangle
  rw [dcl_nsmul (closed_rid _).cyc, dcl_rid] at s
  have vanish := hn e.ker.sub (RawPrimary.primary (fun x ↦
      (rawPrimary_U p X x).of_injective (e.ker.monic_ι x)))
    (e.ker.monic_ι.le₀ e.ker.closed_ι.deg (rawSingle_U _ _).le).derived
  obtain ⟨w,rfl⟩ := s.right.lift z (vanish _ ((dz.comp s.dh).cast (by omega)))
  have : w ≫ (m • 𝟙 _) = (m • 𝟙 _) ≫ w := by simp
  rw [this, ← Category.assoc, t.left.zero, zero_comp]

lemma cyclic_pairing (v : (spec k).Inv p)
    (hf : Chart d f) (aff : IsAffine X.scm)
    {m : ℕ} (hm : 0 < m)
    {M : Box (spec k)} {e : constant X (ZMod m) ⟶ pull f M}
    (he : Cocart f e (2*d))
    {i : ℤ} (hi : i < d)
    {t : M ⟶ U p (spec k)} (dt : Deg (-i) t) :
    t = 0 := by
  apply he.ext
  rw [map_zero, comp_zero]
  exact cyclic_ext' p X hm
    (fun _ a l => artin_gone v hf.sm.ft aff d hf.dim_le a l (by omega))
    (he.deg.comp (dt.pb _))

/-! ### Vanishing via a fiber mod p -/

variable {D A : Box X} {u : D ⟶ A} {v : A ⟶ D}
    (t : Triangle u (p.val • 𝟙 A) v)
include t

lemma fiber_finite (ad : Adic p D) (x : X.Pt) : Finite (D.stalk x).H := by
  -- D is killed in D by p²
  obtain ⟨y,ey⟩ := t.left.lift (p.val • 𝟙 D) (by simpa using t.middle.zero)
  have kill : (p.val ^ 2) • 𝟙 D = 0 := by
    have : p.val • v = 0 := by simpa using t.right.zero
    rw [pow_two, mul_smul, ← ey, ← Preadditive.comp_nsmul, this, comp_zero]
  apply (ad.cofin x).finite_of_killed 2
  intro b
  rw [Killed, ← eval_n D.H _ x b, ← Hmap_id, ← map_nsmul, kill, map_zero]
  rfl

lemma fiber_finite_hi (ad : Adic p D) (x : X.Pt) (i : ℤ) :
    Finite (((τle i D).Hi i).stalk x) := by
  have : Finite (D.H.stalk x) := fiber_finite t ad x
  exact Finite.of_injective _
    (((τcut i D).ses.monic.comp (monic_sliceIn _ i)) x)

lemma fiber_ge (a : Primary p A) {i : ℤ} (d : D.GE i) : A.GE i := by
  rw [Box.ge_iff]
  intro j hj
  rw [vanishes_iff_Hi]
  intro x
  have e := t.middle.hi t.df t.dg (add_zero j) (add_zero j) x
  rw [map_nsmul, HiMap_id] at e
  have := vanishes_iff_Hi.mp (d.vanishes hj) x
  have z (b : (A.Hi j).stalk x) (hb : p.val • b = 0) : b = 0 := by
    obtain ⟨c,rfl⟩ := (e b).mp (by rw [eval_n]; exact hb)
    rw [Subsingleton.elim c 0, map_zero]
  constructor
  intro b b'
  rw [← sub_eq_zero]
  generalize b-b' = y
  obtain ⟨m,hy⟩ := (a x).of_injective (monic_sliceIn A.H j x) y
  rw [Killed] at hy
  induction m with
  | zero => simpa using hy
  | succ m ih =>
    apply ih
    apply z
    rwa [← mul_smul, ← pow_succ']

end BSD.Moon.Wlt

end

namespace BSD.Moon.Wlt

open CategoryTheory Limits AlgebraicGeometry Box

variable {X Y : Land} {p : Nat.Primes} {d t : ℕ} {i : ℤ}
variable {k : Type} [Field k] [Countable k]
    {f : X ⟶ spec k} (v : (spec k).Inv p)

private lemma ad_z (p : Nat.Primes) (X : Land) (n : ℕ) :
    Adic p (constant X (ZMod (p.val ^ n))) := by
  exact adic_constant p X (Cofin.of_finite fun x => ⟨n, by simp [Killed, nsmul_eq_mul]⟩)

private def Depth (p : Nat.Primes) (f : X ⟶ spec k) (t : ℕ) : Prop :=
  ∀ {A} {i}, Adic p A → Lisse A → A.GE i → (K! f A).GE (i+t)

include v

section
variable [IsAlgClosed k]

private lemma cyclic_ge (hf : Chart d f) (aff : IsAffine X.scm) (n : ℕ) :
    (K! f (constant X (ZMod (p.val ^ n)))).GE d := by
  have a := (ad_z p X n).primary
  apply (ge_twist v d (a.K f)).mp
  rw [Box.ge_iff]
  intro i hi x
  exact ac_detect x _ ((primary_twist v d _) x) i (fun _ dt =>
    cyclic_pairing v hf aff (pow_pos p.prop.pos n) (bieye_cocart v hf a) hi dt)

private lemma cyclic_cover (hf : Chart d f) (aff : IsAffine X.scm)
    {g : Y ⟶ X} (hg : FinMap g) (eg : Et g) (n : ℕ) :
    let B := push g (constant Y (ZMod (p.val ^ n)))
    Adic p B ∧ Lisse B ∧ (K! f B).GE d := by
  have pr := hg.proper
  have ch := hf.pre_et eg pr.compact.sepMap
  have a := ad_z p Y n
  obtain ⟨m,dm,im⟩ :
      ∃ m : push g (constant Y (ZMod (p.val ^ n))) ⟶ R g (constant Y (ZMod (p.val ^ n))),
        Deg 0 m ∧ IsIso m := by
    exact ⟨_,deg_pushToR _ _,isIso_pushToR_thin hg.thin _⟩
  refine ⟨(adic_iso m).mpr (a.R_proper (v.pull f) pr), ?_, ?_⟩
  · exact (lives_constant _ _).lisse.push eg hg
  apply (((dm.km f).ge_iff₀ _)).mpr
  apply ((((K_proper (v.pull f) pr).deg a.primary).km f).ge_iff₀ _).mp
  apply (((K_comp v hf.compact ch.compact).deg a.primary).ge_iff₀ _).mp
  exact cyclic_ge v ch (isAffine_of_isAffineHom g.scm) n

variable {R : Type} [CommRing R] [Countable R] [IsNoetherianRing R]
    [IsDomain R] [IsIntegrallyClosed R] {g : spec R ⟶ spec k}

private lemma finite_layer (hg : Chart d g) (lt : t < d) (ih : Depth p g t)
    {A : Box (spec R)} (a : Adic p A) (l : Lisse A)
    (s : ∀ x, Finite ((A.Hi i).stalk x)) : (K! g (A.Hi i)).GE ((t:ℤ)+1) := by
  obtain ⟨n,Y,c,hc,ec,u,h,m⟩ := normal_embedding (l.lives_Hi i) (rawSingle_Hi _ _) s
    (p:=p) (fun x => (a.primary x).of_injective (monic_sliceIn A.H i x))
  obtain ⟨b,m',ge⟩ := cyclic_cover v hg (inferInstanceAs (IsAffine (Spec _))) hc ec n
  have z := (h.ses_range m).triangle
  apply (z.km g).ge_left (ge.mono (by omega))
  have q := ih (z.adic_right (a.Hi i) b) (z.lisse_right (l.Hi i) m')
    (h.range.epic_π.ge₀ h.range.closed_π.deg
      ((constant_rawSingle _ _).push c).ge).derived
  simpa using q

private lemma depth_spec (hg : Chart d g) (ht : t ≤ d) : Depth p g t := by
  induction t with
  | zero =>
    intro _ _ _ _ b
    simpa using b.K g
  | succ t ih =>
    intro A i a l b
    have ih : Depth p g t := ih (by omega)
    obtain ⟨D,_,_,z⟩ := ((deg_id A).nsmul p.val).triangle_middle
    have ad := z.adic_left a a
    have ld := z.lisse_left l l
    have bd := z.ge_left b (b.mono (by omega))
    have push := z.km g
    rw [map_nsmul, km_id] at push
    apply fiber_ge push (a.primary.K _)
    have cut := τcut i D
    apply (cut.km g).ge
    · have sg := single_iff.mpr ⟨cut.ge_left bd (cut.boundR.mono (by omega)), cut.boundL⟩
      have := sg.iso_toHi
      apply ((sg.le.deg_toHi.km g).ge_iff _).mpr
      exact (finite_layer v hg ht ih (ad.τle i) (ld.τle i)
        (fun x => fiber_finite_hi z ad x i)).mono (by omega)
    · exact (ih (ad.τgt i) (ld.τgt i) cut.boundR).mono (by omega)

private lemma depth_ac (hf : Chart d f) (aff : IsAffine X.scm) : Depth p f d := by
  rw [← Category.id_comp f]
  refine X.connected_induction (fun _ h => Depth p (h ≫ f) d) ?_ ?_ ?_
  · intro Y h _ _ hem A i _ _ _
    exact GE.K (fun y => isEmptyElim y.top) _
  · intro Y h op cl conn A i a l b
    have ch := hf.pre_et op.et op.compact.sepMap
    obtain ⟨S,_,_,_,u,iso,_,_⟩ := ch.exists_normal conn (isAffine_of_isAffineHom h.scm)
    have sq : PB u (u ≫ h ≫ f) (h ≫ f) (𝟙 _) := .of_horiz_isIso (by simp)
    have ht := depth_spec v (ch.bc sq) le_rfl (a.pull u) (l.pull u) (b.pull u)
    exact (((K_bc v ch.compact sq).deg a.primary).ge_iff₀ _).mpr ht
  · intro Y Z W h i j op _ _ cl op' _ r ih jh A k a l b
    rw [Category.assoc] at ih jh
    obtain ⟨_,_,_,z⟩ := exists_K_triangle v (hf.compact.pre_op op) op' cl r a.primary
    exact z.ge (jh (a.pull j) (l.pull j) (b.pull j)) (ih (a.pull i) (l.pull i) (b.pull i))

end

public lemma low (hf : Chart d f)
    (aff : IsAffine X.scm)
    {A : Box X} (ha : Adic p A) (hl : Lisse A) (hs : A.Single 0) :
    (K! f A).GE d := by
  intro x
  obtain ⟨_,j,_,sq⟩ := hf.sm.ft.pb x.asArrow
  have z := depth_ac (v.pull x.asArrow) (hf.bc sq)
    (base_affine sq (affine_over_spec aff) (inferInstanceAs (IsAffine (Spec _))))
    (ha.pull j) (hl.pull j) (hs.ge.pull j)
  rw [zero_add] at z
  exact (((K_bc v hf.compact sq).deg ha.primary).ge_iff₀ _).mpr z (center x.color)

end BSD.Moon.Wlt

end OAI.NumberTheory.BirchSwinnertonDyer
