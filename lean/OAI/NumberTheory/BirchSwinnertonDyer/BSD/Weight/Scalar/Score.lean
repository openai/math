module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Scalar.Test
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Fr.FrLift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SemiMap

/-!
# From compact to open trace

Keep compact conclusion and additivity as hypotheses here.
Given good models we count the contribution at infinity and upgrade
to the desired open trace formula.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory
open BSD.Common Sch BSD.Plate

set_option backward.isDefEq.respectTransparency false

@[expose] public noncomputable section

namespace BSD.Weight.Scalar

variable {f : Fr} {X U : QP f.R} {ℓ : ℕ} [Fact ℓ.Prime]

abbrev Fix {Y : Sch K} (s : Step Y f.σ) := {x // s.run x = x}

abbrev gen {Y : Sch f.R} (s : Step Y f.σR) := s.bc _ _ f.gen_σR

abbrev sp {Y : Sch f.R} (s : Step Y f.σR) := s.bc _ _ f.red_σR

/-- Finite special fixed points with number given by q times the generic trace. -/
def Scores (χ : (X : QP K) → Step X.space f.σ → ℚ_[ℓ]) (s : Step X.space f.σR) : Prop :=
  Finite (Cold s) ∧ (f.q : ℚ_[ℓ]) * χ (X.bc f.gen) (gen s) = Nat.card (Cold s)

structure Rules (χ : (X : QP K) → Step X.space f.σ → ℚ_[ℓ]) : Prop where
  compact {X : QP f.R} (s : Step X.space f.σR) :
    X.Proj → X.Dim 1 → ConnectedSpace (X.bc f.gen).space.scheme.left → Scores χ s
  gysin {X Y Z : QP K} {s : Step X.space f.σ} {t : Step Y.space f.σ} {r : Step Z.space f.σ}
    {i : Y ⟶ X} {j : Z ⟶ X} :
    t.Over s i.hom → r.Over s j.hom → QP.ClosedCodim i 1 → QP.Complement i j →
    (f.q : ℚ_[ℓ]) * χ X s = χ Y t + f.q * χ Z r
  finite {X : QP K} (s : Step X.space f.σ) :
    Finite (X.space.pt cx) → χ X s = Nat.card (Fix s)
  iso {X Y : QP K} {s : Step X.space f.σ} {t : Step Y.space f.σ} (e : X ≅ Y) :
    s.Over t e.hom.hom → χ X s = χ Y t

variable {χ : (X : QP K) → Step X.space f.σ → ℚ_[ℓ]}

section

variable {A B : Type} {S : Set A} {T : Set B}

private lemma fixed_bij {s : A → A} {t : B → B} {p : A → B}
    (h : Set.BijOn p S T) (stable : Set.MapsTo s S S)
    (w : ∀ x, p (s x) = t (p x)) :
    Set.BijOn p {x | x ∈ S ∧ s x = x} {y | y ∈ T ∧ t y = y} := by
  refine ⟨fun x hx => ⟨h.mapsTo hx.1, (w x).symm.trans (congrArg _ hx.2)⟩,
    fun _ hx _ hy => h.injOn hx.1 hy.1,?_⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := h.surjOn hy.1
  exact ⟨x,⟨hx,h.injOn (stable hx) hx ((w x).trans hy.2)⟩,rfl⟩

private lemma fixed_range {s : A → A} {t : B → B} {p : A → B}
    (h : Function.Injective p) (w : ∀ x, p (s x) = t (p x)) :
    Set.BijOn p {x | s x = x} {y | y ∈ Set.range p ∧ t y = y} := by
  have e := fixed_bij (h.injOn (s := Set.univ)).bijOn_image (Set.mapsTo_univ ..) w
  simpa using e

private lemma split (S T : Set A) (fin : Finite T) :
    Nat.card T = Nat.card {x // x ∈ Sᶜ ∧ x ∈ T} + Nat.card {x // x ∈ S ∧ x ∈ T} := by
  change _ = Nat.card ↑(Sᶜ ∩ T) + Nat.card ↑(S ∩ T)
  have fin : T.Finite := fin
  rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq,Nat.card_coe_set_eq,
    ← Set.ncard_union_eq (disjoint_compl_left.mono Set.inter_subset_left Set.inter_subset_left)
      (fin.inter_of_right _) (fin.inter_of_right _),
    ← Set.union_inter_distrib_right,Set.compl_union_self,Set.univ_inter]

end

section Open

variable {j : U ⟶ X} {s : Step X.space f.σR} {t : Step U.space f.σR}
variable {E : Set (X.space.pt (.id f.R))}

private lemma stable (h : Holes j E) (w : t.Over s j.hom) :
    Set.MapsTo s.run E E := by
  intro x hx
  have e := h.bij f.gen
  have g := run_range f.bijective_σ (w.bc _ _ f.gen_σR) (X.space.map f.gen (f := .id _) rfl x)
  rw [s.run_bc_map] at g
  obtain ⟨y,hy,q⟩ := e.surjOn (mt g.mp (e.mapsTo hx))
  exact X.space.map_injective_sep f.gen_injective _ q ▸ hy

private lemma cold_split [IsOpenImmersion j.hom.scheme.left]
    (h : Holes j E) (w : t.Over s j.hom) (fin : Finite (Cold s)) :
    Finite (Cold t) ∧
    Nat.card (Cold s) = Nat.card {x // x ∈ E ∧ s.run x = x} + Nat.card (Cold t) := by
  have hb := fixed_bij (h.bij f.red) (stable h w) (t := (sp s).run)
    (fun x => (s.run_bc_map _ _ f.red_σR x).symm)
  have ho := fixed_range (j.hom.app_injective_of_mono f.red) (s := (sp t).run)
    (t := (sp s).run) (w.bc _ _ f.red_σR).run
  let T : Set (X.space.pt f.red) := {x | (sp s).run x = x}
  have fT : T.Finite := fin
  exact ⟨ho.finite_iff_finite.mpr (fT.subset (fun _ h => h.2)),
    (split (Set.range (j.hom.app f.red)) T fin).trans
      (congrArg₂ _ (Nat.card_congr (hb.equiv _)).symm (Nat.card_congr (ho.equiv _)).symm)⟩

variable {Y : QP f.R} {i : Y ⟶ X}

private lemma missing (c : QP.Complement i j) {k : Type} [Field k] (a : f.R →+* k) :
    (Set.range (j.hom.app a))ᶜ = Set.range (i.hom.app a) :=
  Set.ext fun _ => by rw [Set.mem_compl_iff,c.field,not_not]

private lemma boundary_step (c : QP.Complement i j)
    (h : Holes j E) (w : t.Over s j.hom) :
    ∃ r : Step (Y.bc f.gen).space f.σ, r.Over (gen s) (i.bc f.gen).hom ∧
      Finite ((Y.bc f.gen).space.pt cx) ∧
      Nat.card (Fix r) = Nat.card {x // x ∈ E ∧ s.run x = x} := by
  have := c.closed
  have := (c.bc f.gen).closed
  obtain ⟨r,v⟩ := closed_step f.bijective_σ (i.bc f.gen).hom (gen s) (by
    intro x
    change _ ∈ Set.range (i.hom.app f.gen) ↔ x ∈ Set.range (i.hom.app f.gen)
    rw [← missing c]
    exact not_congr (run_range f.bijective_σ (w.bc _ _ f.gen_σR) _))
  refine ⟨r,v,?_,?_⟩
  · apply (Set.finite_range_iff (i.hom.app_injective_of_mono (cx.comp f.gen))).mp
    rw [← missing c]
    exact (h.bij _).finite_iff_finite.mp h.fin
  · have b := h.bij f.gen
    rw [missing c] at b
    have hb := fixed_bij b (stable h w) (t := (gen s).run)
      (fun x => (s.run_bc_map _ _ f.gen_σR x).symm)
    have hr := fixed_range (i.hom.app_injective_of_mono f.gen) (s := r.run)
      (t := (gen s).run) v.run
    exact Nat.card_congr ((hr.equiv _).trans (hb.equiv _).symm)

lemma Rules.onOpen [IsOpenImmersion j.hom.scheme.left] (r : Rules χ)
    (dim : X.Dim 1) (h : Holes j E) (w : t.Over s j.hom)
    (k : Scores χ s) :
    Scores χ t := by
  obtain ⟨fin,p⟩ := cold_split h w k.1
  obtain ⟨Z,i,d,c⟩ := h.boundary dim
  obtain ⟨v,e,fz,q⟩ := boundary_step c h w
  have g := r.gysin e (w.bc _ _ f.gen_σR) (d.bc _) (c.bc _)
  rw [k.2,p,Nat.cast_add,r.finite _ fz,q] at g
  exact ⟨fin,add_left_cancel g.symm⟩

end Open

variable {B : QP f.R} {s : Step B.space f.σR} {t : Step X.space f.σR}
variable {i : B ⟶ X} [IsOpenImmersion i.hom.scheme.left]

lemma Rules.onGood (r : Rules χ) (over : s.Over t i.hom) (proj : X.Proj)
    {d : U ⟶ B} (good : Compactifies f.gen f.red i.hom d.hom)
    (conn : ConnectedSpace (U.bc f.gen).space.scheme.left)
    {v : Step U.space f.σR} (w : v.Over s d.hom) :
    Scores χ v := by
  obtain ⟨Y,j,l,p,pun,dim,fin⟩ := good.qp
  have : Y.Proj := by
    unfold QP.Proj
    rw [← Over.w l.hom.scheme]
    infer_instance
  have : IsOpenImmersion j.hom.scheme.left :=
    MorphismProperty.of_isPullback p.scheme.flip (P := @IsOpenImmersion) inferInstance
  obtain ⟨E,h⟩ := holes dim pun
  have c := h.conn dim conn
  obtain ⟨u,_,q⟩ := extend_open_step t c conn l.hom j.hom v (by rw [p.w]; exact w.comp over)
  exact r.onOpen dim h q (r.compact u (by assumption) dim c)

section Label

variable {I : Type} {b : I → B.space.pt (.id f.R)}

abbrev Above {Y : QP K} (d : Y ⟶ B.bc f.gen) (w : Step Y.space f.σ)
    (x : B.space.pt (.id f.R)) :=
  {y // d.hom.app (.id K) y = B.space.map f.gen rfl x ∧ w.run y = y}

variable {d : U ⟶ B} {v : Step U.space f.σR}

private abbrev fibers (d : U ⟶ B) (v : Step U.space f.σR) (x : B.space.pt (.id f.R)) :=
  {y // d.hom.app f.red y = B.space.map f.red rfl x ∧ (sp v).run y = y}

private lemma label (w : v.Over s d.hom)
    (spec : ∀ x, (sp s).run x = x → ∃! j, B.space.map f.red rfl (b j) = x) :
    Nonempty ((Σ j, fibers d v (b j)) ≃ Cold v) := by
  have h (y : U.space.pt f.red) (hy : (sp v).run y = y) :=
    spec (d.hom.app _ y) (((w.bc _ _ f.red_σR).run y).symm.trans (congrArg _ hy))
  refine ⟨Equiv.ofBijective (fun y => ⟨y.2.val,y.2.property.2⟩) ⟨?_,?_⟩⟩
  · rintro ⟨a,⟨x,p,q⟩⟩ ⟨b,⟨y,r,v⟩⟩ t
    have : x = y := congrArg Subtype.val t
    subst y
    have := (h x q).unique p.symm r.symm
    subst b; rfl
  · rintro ⟨x,q⟩
    obtain ⟨a,p⟩ := (h x q).exists
    exact ⟨⟨a,x,p.symm,q⟩,rfl⟩

variable [IsFinite d.hom.scheme.left] [Etale d.hom.scheme.left]
variable {Y : QP K} {p : Y ⟶ B.bc f.gen} {u : Step Y.space f.σ}

private lemma above (w : v.Over s d.hom)
    {e : U.bc f.gen ≅ Y} (g : e.hom ≫ p = d.bc f.gen) (l : (gen v).Over u e.hom.hom)
    {x : B.space.pt (.id f.R)} (fx : s.run x = x) :
    Nonempty (fibers d v x ≃ Above p u x) := by
  have stable : Set.MapsTo v.run {y | d.hom.app _ y = x} {y | d.hom.app _ y = x} :=
    fun y h => (w.run y).trans ((congrArg _ h).trans fx)
  have a := fixed_bij (f.gen_bijOn d.hom rfl x) stable (t := (gen v).run)
    (fun y => (v.run_bc_map _ _ f.gen_σR y).symm)
  have b := fixed_bij (f.red_bijOn d.hom rfl x) stable (t := (sp v).run)
    (fun y => (v.run_bc_map _ _ f.red_σR y).symm)
  let c := isoPt ((QP.toSch _).mapIso e) (.id K)
  refine ⟨(b.equiv _).symm.trans ((a.equiv _).trans (Equiv.subtypeEquiv c ?_))⟩
  intro y
  have q : p.hom.app _ (c y) = d.hom.app f.gen y := congr(($g).hom.app (.id K) y)
  have h : c ((gen v).run y) = u.run (c y) := l.run y
  exact and_congr ⟨fun z => q.trans z,fun z => q.symm.trans z⟩
    ⟨fun z => h.symm.trans (congrArg _ z), fun z => c.injective (h.trans z)⟩

variable [Fintype I]

theorem Rules.base (r : Rules χ) (over : s.Over t i.hom) (proj : X.Proj)
    (fix : ∀ j, s.run (b j) = b j)
    (spec : ∀ x, (sp s).run x = x → ∃! j, B.space.map f.red rfl (b j) = x)
    (good : Compactifies f.gen f.red i.hom d.hom)
    {e : U.bc f.gen ≅ Y} (g : e.hom ≫ p = d.bc f.gen)
    (conn : ConnectedSpace Y.space.scheme.left)
    (pw : u.Over (gen s) p.hom) :
    (f.q : ℚ_[ℓ]) * χ Y u = ∑ j, (Nat.card (Above p u (b j)) : ℚ_[ℓ]) := by
  let m : (U.bc f.gen).space ≅ Y.space := (QP.toSch _).mapIso e
  have c := iso_connected m conn
  obtain ⟨a,l⟩ := iso_step f.bijective_σ m.hom u
  obtain ⟨v,w,rfl⟩ := extend_generic_step s c d.hom a (by
    change a.Over (gen s) (d.bc f.gen).hom
    rw [← g]
    exact l.comp pw)
  obtain ⟨fin,q⟩ := r.onGood over proj good c w
  obtain ⟨z⟩ := label w spec
  have := Finite.of_equiv _ z.symm
  have _ (j : I) : Finite (fibers d v (b j)) :=
    Finite.of_injective (Sigma.mk (β := fun j => fibers d v (b j)) j) sigma_mk_injective
  rw [← r.iso e l,q, ← Nat.card_congr z,Nat.card_sigma,Nat.cast_sum]
  exact Finset.sum_congr rfl fun j _ =>
    congrArg _ (Nat.card_congr (above w g l (fix j)).some)

end Label

/-- A generic cover has a good model. -/
def HasModel {Y : QP K} (p : Y ⟶ U.bc f.gen) : Prop :=
  ∃ (V : QP f.R) (q : V ⟶ U) (e : V.bc f.gen ≅ Y),
    IsFinite q.hom.scheme.left ∧ Etale q.hom.scheme.left ∧
    e.hom ≫ p = q.bc f.gen ∧ Lands q

lemma map_comp {R : Type} [CommRing R] {V X Y : QP R}
    (p : V ⟶ X) (q : X ⟶ Y)
    [IsFinite p.hom.scheme.left] [Etale p.hom.scheme.left]
    [IsFinite q.hom.scheme.left] [Etale q.hom.scheme.left] :
    IsFinite (p ≫ q : V ⟶ Y).hom.scheme.left ∧
    Etale (p ≫ q : V ⟶ Y).hom.scheme.left := by
  rw [QP.comp_hom,scheme_comp,Over.comp_left]
  exact ⟨inferInstance,inferInstance⟩

lemma HasModel.iso {Y : QP K} (p : Y ⟶ U.bc f.gen) [IsIso p] : HasModel p := by
  have := (isIso_scheme_iff (𝟙 U.space)).mpr inferInstance
  refine ⟨U,𝟙 U,(asIso p).symm,?_,?_,IsIso.inv_hom_id p, Lands.id _⟩ <;>
    rw [QP.id_hom] <;> infer_instance

theorem Rules.model (r : Rules χ) (over : s.Over t i.hom) (proj : X.Proj)
    {I : Type} [Fintype I] {b : I → B.space.pt (.id f.R)}
    (fix : ∀ j, s.run (b j) = b j)
    (spec : ∀ x, (sp s).run x = x → ∃! j, B.space.map f.red rfl (b j) = x)
    (d : U ⟶ B) [IsFinite d.hom.scheme.left] [Etale d.hom.scheme.left]
    (good : Compactifies f.gen f.red i.hom d.hom)
    {Y : QP K} {p : Y ⟶ U.bc f.gen} (h : HasModel p)
    (conn : ConnectedSpace Y.space.scheme.left)
    {u : Step Y.space f.σ} (pw : u.Over (gen s) (p.hom ≫ d.hom.bc f.gen)) :
    (f.q : ℚ_[ℓ]) * χ Y u =
      ∑ j, (Nat.card (Above (p ≫ d.bc f.gen) u (b j)) : ℚ_[ℓ]) := by
  obtain ⟨V,q,e,_,_,g,l⟩ := h
  obtain ⟨_,_⟩ := map_comp q d
  exact r.base (d := q ≫ d) (e := e) over proj fix spec (good.extend l)
    (by rw [← Category.assoc,g]; rfl) conn pw

end BSD.Weight.Scalar

end
end OAI.NumberTheory.BirchSwinnertonDyer
