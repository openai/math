module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.ScalarTrace.Contraction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.DerivedBaseChange
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.View
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Base
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.ScalarTrace.Trivialize
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bottom
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Chern
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Localization

/-!
# Diagonal properties give a trace certificate

Geometry `X → S`, endomorphism `F` over S. Here the diagonal class
on Y = X×X is degree two and supported on the diagonal. Its
pullback along each (constant, id) has integral one; along (F, id),
integral N. The certificate will say that N coincides with the alternating
trace on cohomology.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.ScalarTrace

open CategoryTheory Category Preadditive
open Land

variable {p : Nat.Primes} {X Y Z S : Land}

/-! ## Pulling vectors and covectors

We work over a fixed base. Helpers to isolate changes of type.
-/

section

variable {A A' : Box S} {f : X ⟶ S} {g : Y ⟶ S} {k : Y ⟶ X}
  {h : Z ⟶ S} {j : Z ⟶ Y} (e : k ≫ f = g) (d : j ≫ g = h)
  (u : U p X ⟶ pull f A) (v : pull f A ⟶ U p X)

def vec : U p Y ⟶ pull g A :=
  pb k u ≫ reindex e A

def cov : pull g A ⟶ U p Y :=
  reindex e.symm A ≫ pb k v

theorem vec_refl : vec (rfl : k ≫ f = _) u = pb k u := comp_id _
theorem cov_refl : cov (rfl : k ≫ f = _) v = pb k v := id_comp _

theorem cov_id : cov (id_comp f) v = v := by rw [cov, id_pb]; exact id_comp _

theorem pair : pb k (u ≫ v) = vec e u ≫ cov e v := by
  subst g
  rw [vec_refl, cov_refl, pb_comp]

theorem vec_base (a : U p S ⟶ A) : vec e (pb f a) = pb g a := by
  subst g; rw [vec_refl]; exact pb_pb _ _ a

theorem cov_base (a : A ⟶ U p S) : cov e (pb f a) = pb g a := by
  subst g; rw [cov_refl]; exact pb_pb _ _ a

theorem cov_pre (a : A' ⟶ A) :
    cov e (pb f a ≫ v) = pb g a ≫ cov e v := by
  subst g
  rw [cov_refl, cov_refl, pb_comp, pb_pb]

theorem cov_post (a : U p X ⟶ U p X) :
    cov e (v ≫ a) = cov e v ≫ pb k a := by
  subst g
  rw [cov_refl, cov_refl, pb_comp]

theorem vec_vec {l : Z ⟶ X} (jl : j ≫ k = l) (c : l ≫ f = h) :
    vec d (vec e u) = vec c u := by
  subst l g h
  erw [vec_refl, vec_refl, vec, pb_pb j k u]
  exact (comp_id _).symm

theorem cov_cov {l : Z ⟶ X} (jl : j ≫ k = l) (c : l ≫ f = h) :
    cov d (cov e v) = cov c v := by
  subst l g h
  erw [cov_refl, cov_refl, cov, pb_pb j k v]
  exact (id_comp _).symm

theorem const_vec {x : S ⟶ X} (s : x ≫ f = 𝟙 S) (c : (f ≫ x) ≫ f = f) :
    pb f (vec s u) = vec c u :=
  (comp_id _).symm.trans (vec_vec s (comp_id f) u rfl c)

end

/-! ## Core of the argument
-/

section

variable {f : X ⟶ S} {a b : Y ⟶ X} {F : X ⟶ X}
  {A : Box S} {t : A ⟶ U p S}

namespace Frame

variable (B : Frame p f A) {l : U p X ⟶ pull f A}

/-- The action on cohomology realizes pullback along F. -/
def Acts (h : F ≫ f = f) (φ : A ⟶ A) : Prop :=
  pb f φ ≫ B.e = cov h B.e

theorem br_acts {h : F ≫ f = f} {φ : A ⟶ A} (act : B.Acts h φ) (y) :
    B.br (y ≫ φ) = pb F (B.br y) := by
  rw [br_eq, pb_comp, assoc, act, br_eq, pair h, vec_base]

theorem mate {h : F ≫ f = f} {φ : A ⟶ A} (act : B.Acts h φ) (v) :
    B.br (B.L l v ≫ φ) = vec h l ≫ pb f v := by
  rw [B.br_acts act, B.br_L, pair h, cov_base]

variable (sq : PB a b f f)
    {δ : U p Y ⟶ U p Y}
    (key : pb a l ≫ cov (g := a ≫ f) sq.w.symm B.e = δ)
include key

theorem graph (h : F ≫ f = f)
    {g : X ⟶ Y} (u : g ≫ a = F) (v : g ≫ b = 𝟙 X) :
    pb g δ = vec h l ≫ B.e := by
  let c : g ≫ (a ≫ f) = f := by rw [← assoc, u, h]
  let r : a ≫ f = a ≫ f := rfl
  rw [← key, ← vec_refl, pair c, vec_vec r c _ u h,
    cov_cov sq.w.symm c _ v (id_comp _), cov_id]

theorem value_at {x : S ⟶ X} (s : x ≫ f = 𝟙 S)
    {g : X ⟶ Y} (u : g ≫ a = f ≫ x) (v : g ≫ b = 𝟙 X) :
    pb x (l ≫ pb f t) = B.br.symm (pb g δ) ≫ t := by
  have h : (f ≫ x) ≫ f = f := by rw [assoc, s, comp_id]
  erw [pair s, cov_base, id_pb, B.graph sq key h u v, ← const_vec l s h]
  erw [← br_eq, B.br.symm_apply_apply]

variable (bc : Cart (A := pull f A) a (cov (g := a ≫ f) sq.w.symm B.e))
    (dd : Deg 2 δ)
    (support : ∀ z : U p X ⟶ U p X, pb a z ≫ δ = pb b z ≫ δ)
include bc dd support

theorem slide (y) : l ≫ pb f (B.right y) = B.br y ≫ l := by
  apply bc.ext
  rw [pb_comp, pb_comp, assoc, assoc, key, pb_pb,
    ← cov_pre, B.pb_right, cov_post, ← assoc, key,
    support, even_central dd even_two]

omit key

theorem diagonal
    (extpt : ∀ u v : U p X ⟶ U p X, Deg 0 u → Deg 0 v →
      (∀ x, x ≫ f = 𝟙 S → pb x u = pb x v) → u = v)
    (h : F ≫ f = f) {φ : A ⟶ A} (act : B.Acts h φ) (N : ℕ)
    (dt : Deg (-2) t)
    (value : ∀ x, x ≫ f = 𝟙 S →
      ∃ g, g ≫ a = f ≫ x ∧ g ≫ b = 𝟙 X ∧
        B.br.symm (pb g δ) ≫ t = B.m • 𝟙 _)
    (trace : ∃ g, g ≫ a = F ∧ g ≫ b = 𝟙 X ∧
      B.br.symm (pb g δ) ≫ t = B.m • (N • 𝟙 _)) :
    B.Cert φ N := by
  let l : U p X ⟶ pull f A := bc.lift δ
  have dl : Deg 2 l := bc.deg_lift₀ dd
  have key : pb a l ≫ cov (g := a ≫ f) sq.w.symm B.e = δ := bc.lift_fac _
  apply B.contraction ?_ (B.slide sq key bc dd support) dt _ (B.mate act)
  · obtain ⟨g, u, v, e⟩ := trace
    rwa [B.graph sq key h u v] at e
  · refine extpt _ _ (dl.comp (dt.pb f)) ((deg_id _).nsmul _) fun x s => ?_
    obtain ⟨g, u, v, e⟩ := value x s
    erw [B.value_at sq key s u v, e, map_nsmul, pb_id]
    rfl

end Frame

end

/-! ## Check degree-zero U endomorphisms on closed points
-/

section

variable {K : Type} [Field K] [Countable K] [IsAlgClosed K]
    {f : X ⟶ spec K}

open AlgebraicGeometry in
private theorem point (hf : Ft f) (x : X.Pt) :
    ∃ s : spec K ⟶ X, s ≫ f = 𝟙 _ := by
  obtain ⟨z, -, hz⟩ := isClosed_univ.exists_closed_singleton ⟨x.top, trivial⟩
  refine ⟨arrow (pointOfClosedPoint f.scm z hz), arrow_ext ?_⟩
  rw [comp_scm, id_scm, arrow_scm]
  exact pointOfClosedPoint_comp _ _ _

open Modular.Auto

theorem detect
    (hf : Ft f) (u v : U p X ⟶ U p X) (du : Deg 0 u) (dv : Deg 0 v)
    (h : ∀ x, x ≫ f = 𝟙 (spec K) → pb x u = pb x v) : u = v := by
  have sg Y : (U p Y).RawSingle 0 := constant_rawSingle _ _
  obtain ⟨w, cw, eq⟩ := (du.sub dv).exists_dcl (sg X).le (sg X).ge (by decide)
  have vanished x (s : x ≫ f = 𝟙 (spec K)) : rp x w = 0 := by
    have d : (pull x (U p X)).RawZeroD := (sg _).zeroD
    apply d.injective_dcl d
    rw [dcl_zero, ← pb_dcl x cw.cyc, eq, map_sub, h x s, sub_self]
  suffices w = 0 by rwa [this, dcl_zero, eq_comm, sub_eq_zero] at eq
  refine raw.ext' fun x (m : PMod p) => ?_
  have gl : (U p X).Gl (𝟙 X) (fun y => w y m) :=
    w.gl (constant.gl (𝟙 X) m)
  refine (constant.loc gl).ind (𝟙 X) (fun y => w y m = 0) ?_ x
  rintro Y g hg ⟨c, hc⟩ y
  obtain ⟨s, e⟩ := point (hg.ft.comp hf) y
  exact ((hc y).symm.trans (hc (s (f x)))).trans
    (congrArg (fun z : (pull (s ≫ g) (U p X)).raw _ => z (f x) m)
      (vanished (s ≫ g) (by rw [assoc, e])))

end

/-! ## Support rule
-/

section

/-- Two classes which agree on a closed subset pair the same way with any
class supported on that closed set. -/
theorem excision {A B C : Box Y}
    {i : X ⟶ Y} {j : Z ⟶ Y}
    (hi : Cl i) (hj : Op j) (pair : Set.range j = (Set.range i)ᶜ)
    {δ : B ⟶ C} (zero : pb j δ = 0)
    {u v : A ⟶ B} (eq : pb i u = pb i v) :
    u ≫ δ = v ≫ δ := by
  obtain ⟨w, hw⟩ := loc_desc hj hi (by rw [pair, compl_compl]) zero
  rw [← hw, runit_nat_assoc, runit_nat_assoc, eq]

end

/-! ## Apply to Chern class
-/

section

/-- A coherent untwisted Chern class. -/
structure Orient (p : Nat.Primes) (S : Land) where
  c : ∀ {X : Land}, (X ⟶ S) → X.Pic →+ (U p X ⟶ U p X)
  deg : ∀ {X : Land} (f : X ⟶ S) L, Deg 2 (c f L)
  div : ∀ {X : Land} (f : X ⟶ S) L (n : ℕ),
    (∃ a, c f L = p.val ^ n • a) → ∃ M, L = p.val ^ n • M
  natural : ∀ {X Y : Land} (f : X ⟶ S) (g : Y ⟶ X) L,
    pb g (c f L) = c (g ≫ f) (g.pic L)

variable {K : Type} [Field K] [Countable K] [IsAlgClosed K]

theorem exists_orient (v : (spec K).Inv p) (x : (spec K).Pt) :
    Nonempty (Orient p (spec K)) := by
  obtain ⟨r, d, b, -⟩ := trivialize v 1 x
  have := (d.qi_of_bij b).iso
  refine ⟨⟨fun f => (Box.post (pb f (dcl r))).comp (cOne (v.pull f)),
    fun f L => (deg_cOne (v.pull f) L).compR (d.deg_dcl.pb f), ?_, ?_⟩⟩
  · rintro X f L n ⟨a, eq⟩
    refine cOne_div (v.pull f) L n ⟨a ≫ inv (pb f (dcl r)), ?_⟩
    erw [← nsmul_comp, ← eq, AddMonoidHom.comp_apply, post_apply,
      assoc, IsIso.hom_inv_id, comp_id]
    rfl
  · intro X Y f g L
    erw [AddMonoidHom.comp_apply, post_apply, AddMonoidHom.comp_apply, post_apply,
      pb_comp, pb_pb g f (dcl r), pb_cOne]
    rfl

theorem Orient.support {f : X ⟶ S} (o : Orient p S) (sep : SepMap f)
    {a b : Y ⟶ X} (sq : a ≫ f = b ≫ f)
    {L : Y.Pic} (off : ∀ (Z : Land) (j : Z ⟶ Y),
      (∀ z, a (j z) ≠ b (j z)) → j.pic L = 0)
    (z : U p X ⟶ U p X) :
    pb a z ≫ o.c (b ≫ f) L = pb b z ≫ o.c (b ≫ f) L := by
  obtain ⟨_, i, hi, h, eq⟩ := sep.equalizer sq
  obtain ⟨_, j, hj, pair⟩ := hi.complement
  apply excision hi hj pair
  · have hzero : j.pic L = 0 := by
      refine off _ _ (fun z => ?_)
      have mem : j z ∈ Set.range j := ⟨z, rfl⟩
      rwa [pair, eq] at mem
    erw [o.natural, hzero, map_zero]
  · erw [pb_pb i a z, pb_pb i b z, h]

/-- Geometric contraction theorem, starting with the geometric properties
of the diagonal. The degree is prescribed on constant-first slices and
on the graph of the counting endomorphism. -/
theorem Frame.cert (v : (spec K).Inv p) (x : (spec K).Pt)
    {f : X ⟶ spec K} {a b : Y ⟶ X} (sq : PB a b f f)
    (ft : Ft f) (sep : SepMap f) (bc : BC sq.flip.w (U p X))
    {F : X ⟶ X} (h : F ≫ f = f)
    {A : Box (spec K)} (B : Frame p f A) {φ : A ⟶ A} (act : B.Acts h φ)
    (N : ℕ) (L : Y.Pic) (d : X.Pic →+ ℤ)
    (off : ∀ (Z : Land) (j : Z ⟶ Y), (∀ z, a (j z) ≠ b (j z)) → j.pic L = 0)
    (curve : ∀ s, s ≫ f = 𝟙 (spec K) → ∀ g, g ≫ a = f ≫ s →
      g ≫ b = 𝟙 X → d (g.pic L) = 1)
    (fix : ∀ g, g ≫ a = F → g ≫ b = 𝟙 X → d (g.pic L) = N) :
    B.Cert φ N := by
  obtain ⟨o⟩ := exists_orient v x
  obtain ⟨t, dt, measure⟩ := B.integrate (o.c f) d (o.deg f) (o.div f)
  refine B.diagonal sq (bc.cart B.cart) (o.deg _ L) (o.support sep sq.w off)
    (detect ft) h act N dt ?_ ?_
  · intro s sec
    obtain ⟨g, h₁, h₂⟩ := sq.exists_lift (f ≫ s) (𝟙 X) (by rw [assoc, sec, id_comp, comp_id])
    refine ⟨g, h₁, h₂, ?_⟩
    rw [o.natural, ← assoc, h₂, id_comp, measure, curve s sec g h₁ h₂, one_smul]
  · obtain ⟨g, h₁, h₂⟩ := sq.exists_lift F (𝟙 X) (by rw [id_comp, h])
    refine ⟨g, h₁, h₂, ?_⟩
    rw [o.natural, ← assoc, h₂, id_comp, measure, fix g h₁ h₂, natCast_zsmul]

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.ScalarTrace
