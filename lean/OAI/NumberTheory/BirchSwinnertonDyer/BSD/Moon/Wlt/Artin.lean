module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Wlt.Radial
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Patch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.BoxPrimary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Cohom
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.DerivedTrunc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.SpringAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.EtBC
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.LeftDerived
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Sections
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Relative
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Projection
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Localization
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Factor

/-!
# Artin vanishing

The key step is factoring through a truncation after choosing coordinates.

For a primary complex A bounded above by n on affine (d+1)-space
over an algebraically closed field (ℓ invertible), and α a global cohomology class
of degree > n+1, we find coordinates so that under projection
onto affine d-space, α comes from the ≤ (n+2)-truncation
of ordinary pushforward. (Only formalize in the form needed:
if that group always vanishes, then α is zero.)

The induction in `artin_gone` reduces to an affine chart by Noether normalization.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Wlt

open AlgebraicGeometry TopologicalSpace CategoryTheory Limits Box Plate

variable {p : Nat.Primes} {X Y : Land}
variable {k : Type} [Field k] [Countable k] [IsAlgClosed k]
variable {n i : ℤ}

/-- Global cohomology *vanishes* in degree i. -/
@[expose] public def Gone (A : Box X) (i : ℤ) : Prop :=
  ∀ α : constant X ℤ ⟶ A, Deg i α → α = 0

public lemma gone_R (f : X ⟶ Y) (A : Box X) (i : ℤ) :
    Gone (R f A) i ↔ Gone A i := by
  constructor
  · intro h α dα
    exact (map_eq_zero_iff _ (wadj f).injective).mp (h _ (deg_wadj.mpr dα))
  · intro h β dβ
    obtain ⟨α,rfl⟩ := (wadj f).surjective β
    rw [h _ (deg_wadj.mp dβ), map_zero]

public lemma gone_exact {A B C : Box X} {u : A ⟶ B} {v : B ⟶ C}
    {a b : ℤ} (s : Box.Exact u v) (du : Deg a u) (dv : Deg b v)
    (hA : Gone A (i-a)) (hC : Gone C (i+b)) :
    Gone B i := by
  intro β dβ
  obtain ⟨α,dα,rfl⟩ := s.lift_deg du dβ (hC _ (dβ.comp dv))
  rw [hA _ dα, zero_comp]

public lemma gone_ac (A : Box (spec k)) (i : ℤ) :
    Gone A i ↔ A.Vanishes i := by
  constructor
  · intro h x a da
    obtain ⟨s,rfl⟩ := (ac_globalAt A x).surjective a
    rw [← da, part_globalAt, h _ (deg_part _ _), map_zero]
  · intro h s ds
    obtain ⟨x,_⟩ := Land.top_surjective (spec k) (IsLocalRing.closedPoint _)
    apply (ac_globalAt A x).injective
    rw [map_zero]
    exact h x (ds.globalAt _)

public lemma gone_of_R_le (f : X ⟶ spec k) {A : Box X}
    (hA : (R f A).LE n) (h : n < i) : Gone A i :=
  (gone_R f A _).mp ((gone_ac _ _).mpr (hA.vanishes h))

/-- Fiberwise bounds over AC fields imply a generic bound for ordinary push. -/
public lemma generic_le [AlgebraicGeometry.IsIntegral Y.scm]
    {f : X ⟶ Y} (hf : Ft f) (A : Box X) (m : ℤ)
    (bound : ∀ (K : Type) [Field K] [Countable K] [IsAlgClosed K] (t : spec K ⟶ Y),
      ∃ (Z : Land) (i : Z ⟶ X) (g : Z ⟶ spec K), PB i g f t ∧
        (R g (pull i A)).LE m) :
    ∃ x : Y.Pt, Generic x ∧ ((R f A).stalk x).H.LE m := by
  obtain ⟨K,_,_,_,t,td,hbc⟩ := exists_geoBC Y
  obtain ⟨_,_,_,sq,b⟩ := bound K t
  have : IsIso (bcMap sq.w A) := hbc hf sq A
  have lt := ((deg_bcMap sq.w A).le_iff₀ m).mpr b
  obtain ⟨y,_⟩ := Land.top_surjective (spec K) (IsLocalRing.closedPoint _)
  have : Subsingleton (spec K).scm := inferInstanceAs (Subsingleton (Spec _))
  refine ⟨t y, ?_, lt y⟩
  have d := td.denseRange
  change closure {_} = _
  exact (d.mono (by
    rintro _ ⟨z,rfl⟩
    rw [Subsingleton.elim z y.top]
    simp)).closure_eq

public lemma generic_line_le [AlgebraicGeometry.IsIntegral Y.scm]
    (v : Y.Inv p) {A : Box (affine Unit Y)} (a : Primary p A) (l : A.LE n) :
    ∃ x : Y.Pt, Generic x ∧ ((R (axis Unit Y) A).stalk x).H.LE (n+1) :=
  generic_le (axis_sm Unit Y).ft A _ fun _ _ _ _ t =>
    ⟨_,_,_, affineMap_pb Unit t, R_le_axis (v.pull t) (a.pull _) (l.pull _)⟩

/-- If a global cohomology class vanishes on some H stalk, it even
restricts to zero (as a class) along some k-point. -/
private lemma find_zero {q : Y ⟶ spec k} (hq : Ft q)
    {B : Box Y} {β : constant Y ℤ ⟶ B} (dβ : Deg i β)
    {y : Y.Pt} (hy : (B.stalk y).H.Vanishes i) :
    ∃ b : spec k ⟶ Y, b ≫ q = 𝟙 _ ∧ pb b β = 0 := by
  refine (globalEdge β).2.sep (fun _ => _) ?_ y (hy (dβ.globalAt _))
  intro Z g eg z w
  have : Nonempty Z.scm := ⟨w.top⟩
  obtain ⟨t,ht⟩ := (eg.ft.comp hq).exists_section
  refine ⟨t ≫ g, by rw [Category.assoc, ht], ?_⟩
  obtain ⟨x,_⟩ := Land.top_surjective (spec k) (IsLocalRing.closedPoint _)
  apply (ac_globalAt _ x).injective
  rw [map_zero, globalAt_pb]
  exact z (t x)

private lemma killed_via {C B : Box Y} {f : C ⟶ B} (df : Deg 0 f)
    {x : constant Y ℤ ⟶ C} (dx : Deg i x) (l : C.LE n)
    (g : Gone (τle n B) i) :
    x ≫ f = 0 := by
  have s := τcut n B
  obtain ⟨u,du,rfl⟩ := s.middle.lift_deg s.df df
    ((df.comp s.dg).zero_of_bounds l s.boundR (by omega))
  rw [← Category.assoc, g _ ((dx.comp du).cast (by omega)), zero_comp]

private lemma compact_lift_killed (v : Y.Inv p)
    {P Z : Land} {j : X ⟶ P} {ie : Z ⟶ P} {r : P ⟶ Y}
    (hr : IsP r) (hj : Op j) (hi : Cl ie) (hc : Set.range ie = (Set.range j)ᶜ)
    {A : Box X} (a : Primary p A) (l : A.LE n)
    {α : constant X ℤ ⟶ A} (dα : Deg i α)
    (he : pb ie (wadj j α) = 0)
    (g : Gone (τle (n+2) (R (j ≫ r) A)) i) :
    α = 0 := by
  let D := R j A
  let C := left hj.et (pull j D)
  obtain ⟨x,dx,ex⟩ := loc_lift_deg hj hi hc (deg_wadj.mpr dα) he
  have l' : (R r C).LE (n+2) := by
    have : IsIso (rev j A) := isIso_rev_op hj _
    have lp : (pull j D).LE n := ((deg_rev j A).le_iff₀ n).mpr l
    exact R_le_isP v hr ((cocartLeft _ _).primary ((a.R j).pull j)) (lp.left _)
  apply (wadj (j ≫ r)).injective
  rw [map_zero]
  refine (adj_comp (A := constant Y ℤ) j r α).trans ?_
  change adj (A := constant _ ℤ) r (wadj j α) ≫ _ = _
  rw [← ex, adj_naturality_right, Category.assoc]
  exact killed_via (((deg_lev _ _).rm _).comp (deg_rcomp ..))
    (deg_wadj.mpr dx) l' g

/-- Vanishing via truncated pushforward after coordinate shift. -/
public lemma Radial.gone [AlgebraicGeometry.IsIntegral Y.scm] (v : Y.Inv p)
    {q : Y ⟶ spec k} (hq : Ft q)
    {r : affine Unit Y ⟶ affine Unit Y} (hr : Radial q r)
    {A : Box (affine Unit Y)} (a : Primary p A) (l : A.LE n) (hi : n+1 < i)
    (g : ∀ (B : Box (affine Unit Y)), Primary p B → B.LE n →
      Gone (τle (n+2) (R (axis Unit _) B)) i) :
    Gone A i := by
  intro α dα
  obtain ⟨y,_,ly⟩ := generic_line_le v (a.pull r) (l.pull r)
  obtain ⟨b,w,hb⟩ := find_zero hq (deg_wadj.mpr (dα.pb r)) (ly hi)
  obtain ⟨h,h',P,u,j,ie,wh,hu,wj,hj,hie,hc,he⟩ :=
    hr.infinity (fun sq op ↦ bc_et sq op.et) w hb
  have z := compact_lift_killed v hu hj hie hc (a.pull h) (l.pull h) (dα.pb h) he
    (by rw [wj]; exact g _ (a.pull h) (l.pull h))
  suffices pb (𝟙 _) α = 0 by rwa [id_pb] at this
  rw [← wh, comp_pb, z, map_zero]


private lemma primary_monic {A B : Box X} {u : A.raw B}
    (m : u.Monic) (b : RawPrimary p B) : RawPrimary p A :=
  fun x ↦ (b x).of_injective (m x)

private lemma primary_lower {B : Box X} (b : Primary p B) (m : ℤ) :
    Primary p (τle m B) :=
  primary_monic (τcut m B).ses.monic b

private lemma thin_top {B : Box X} {m : ℤ} (x : X.Pt) (h : (B.stalk x).H.Vanishes m) :
    Subsingleton ((((τle m B).Hi m).stalk x)) := by
  have e := (τcut m B)
  let u := (Hmap (τin m B)).comp ((τle m B).H.sliceIn m)
  have mu : u.Monic := e.ses.monic.comp (monic_sliceIn _ _)
  have du := raw.deg_comp e.df.deg_Hmap (deg_sliceIn _ m)
  rw [zero_add] at du
  constructor
  intro a b
  rw [← sub_eq_zero]
  apply mu x
  rw [map_zero]
  refine h ?_
  have hz := DG.iHom.deg_iff.mp (raw.deg_iff.mp du x) (rawSingle_Hi _ _ x (a-b))
  rw [zero_add] at hz; exact hz

/-- A sheaf vanishing generically: for purposes of global
cohomology vanishing, may pass to a proper closed subset. -/
private lemma proper_reduction
    {x : X.Pt} (xg : Generic x) {F : Box X} (f : RawPrimary p F) (l : F.RawLE 0)
    (z : Subsingleton (F.stalk x))
    (proper : ∀ (Z : Land) (c : Z ⟶ X), Cl c → ¬ Function.Surjective c →
      ∀ (G : Box Z), Primary p G → G.LE 0 → Gone G i) :
    Gone F i := by
  intro α dα
  -- factor through Noetherian
  obtain ⟨S,s,β,dβ,rfl⟩ := (DNoeth.constant _ ℤ).factor_id dα
  have patch := s.zero_locus
  suffices β = 0 by rw [this, zero_comp]
  obtain ⟨U,j,y,hj,rfl,jz⟩ := patch.cut xg (S.monic_ι x).subsingleton
  obtain ⟨Z,c,hc,r⟩ := hj.complement
  have ns : ¬ Function.Surjective c := fun e ↦
    (r ▸ (show j y ∈ Set.range c from e _)) ⟨y,rfl⟩
  have supp : ∀ t ∉ Set.range c, Subsingleton (S.sub.stalk t) := fun t ht ↦
    jz (by simpa [r] using ht)

  have : IsIso (runit c S.sub) := by
    apply Supported.isIso_runit _ hc
    intro t ht
    have := supp t ht
    intro x
    obtain ⟨a,_,rfl⟩ := (S.sub.stalk t).exists_cl x
    obtain rfl := Subsingleton.elim a 0
    simp
  rw [← cancel_mono (runit c S.sub), zero_comp]
  apply (gone_R c _ i).mpr ?_ _ ((dβ.comp (deg_runit _ _)).cast (by omega))
  exact proper Z c hc ns _ ((primary_monic S.monic_ι f).primary.pull c)
    ((S.monic_ι.le₀ S.closed_ι.deg l).derived.pull c)

private lemma dim_shrink {b : WithBot ℕ∞} {d : ℕ} (h : b < (d+1 : ℕ)) : b ≤ d := by
  cases b with
  | bot => exact bot_le
  | coe e =>
    rw [← WithBot.coe_natCast, WithBot.coe_lt_coe, Nat.cast_succ] at h
    rw [← WithBot.coe_natCast, WithBot.coe_le_coe]
    exact (ENat.lt_add_one_iff (by simp)).mp h

public lemma affine_affine {Y : Land} (h : IsAffine Y.scm) (I : Type) [Finite I] :
    IsAffine (affine I Y).scm := by
  have := axis_affine I Y
  exact isAffine_of_isAffineHom (axis I Y).scm

private lemma fin_le {f : X ⟶ Y} (hf : FinMap f) {A : Box X} (l : A.LE n) :
    (R f A).LE n := by
  exact l.R_thin hf.thin

public theorem artin_gone (v : (spec k).Inv p) {f : X ⟶ spec k}
    (hf : Ft f) (aff : IsAffine X.scm) (d : ℕ)
    (hd : topologicalKrullDim X.scm ≤ d)
    {A : Box X} (a : Primary p A) (l : A.LE n) (hi : n + d < i) :
    Gone A i := by
  induction d using Nat.strong_induction_on generalizing X n i with
  | h d ih =>
    match d with
    | 0 =>
      exact gone_of_R_le f (fin_le (finite_zero hf aff hd) l) (by omega)
    | 1 =>
      obtain ⟨g,hg,_⟩ := exists_finMap_index hf aff Unit (by simpa using hd)
      exact (gone_R g A i).mp (gone_of_R_le (axis Unit _)
        (R_le_axis v (a.R g) (fin_le hg l)) (by omega))
    | d+2 =>
      let I := Fin (d+1)
      let q := axis I (spec k)
      have qft := (axis_sm I (spec k)).ft
      have vp := v.pull q
      let Y := affine I (spec k)
      have ya : IsAffine Y.scm := affine_affine (inferInstanceAs (IsAffine (Spec _))) I
      have yi : AlgebraicGeometry.IsIntegral Y.scm := affine_integral I
      have yd : topologicalKrullDim Y.scm ≤ (d+1 : ℕ) := by
        simp [Y, I, affine_dim]
      obtain ⟨g,hg,_⟩ := finite_iterated hf aff (d+1) hd
      rw [← gone_R g]
      obtain ⟨r,hr⟩ := radial (spec k) I
      apply hr.gone vp qft (a.R g) (fin_le hg l) (by omega)
      intro B b bl
      let T := τle (n+2) (R (axis Unit Y) B)
      have tp : Primary p T := primary_lower (b.R _) _
      have tl : T.LE (n+2) := (τcut ..).boundL
      apply gone_exact tl.layer.middle (deg_τin _ _) tl.deg_toHi
      · exact ih (d+1) (by omega) qft ya yd (primary_lower tp _) (τcut ..).boundL (by omega)
      · obtain ⟨y,yg,ly⟩ := generic_line_le vp b bl
        apply proper_reduction yg (primary_monic (p:=p) (monic_sliceIn T.H (n+2)) tp)
          (rawSingle_Hi _ _).le (thin_top y (ly (by omega)))
        intro Z c hc ns G gp gl
        exact ih d (by omega) (hc.ft.comp qft) (isAffine_of_isAffineHom c.scm)
          (dim_shrink (hc.dim_lt ns yd)) gp gl (by omega)

/-- Artin vanishing for affine lands of dimension at most d. -/
public theorem artin (v : (spec k).Inv p) {f : X ⟶ spec k}
    (hf : Ft f) (aff : IsAffine X.scm) (d : ℕ)
    (hd : topologicalKrullDim X.scm ≤ d)
    {A : Box X} (a : Primary p A) (l : A.LE n) :
    (R f A).LE (n+d) := by
  rw [Box.le_iff]
  intro i hi
  rw [← gone_ac, gone_R]
  exact artin_gone v hf aff d hd a l hi

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Wlt
