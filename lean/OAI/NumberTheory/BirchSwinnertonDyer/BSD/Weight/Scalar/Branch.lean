module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Scalar.Kummer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Scalar.Holes
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Vectors
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Fr.FrLift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Scalar.Rotate

/-!
# Kummer models along one hole

Pull back to the basic open to see Kummer equation regular off the
branch locus. Along it, pull back by the zero section.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory
open BSD.Common Sch BSD.Plate

set_option backward.isDefEq.respectTransparency false

@[expose] public noncomputable section

namespace BSD.Weight.Scalar

variable {R S : Type} [CommRing R] [CommRing S]

theorem finiteProps {X : QP R} {V : Sch R} (p : V ⟶ X.space)
    (fin : IsFinite p.scheme.left) :
    QProj V ∧ QuasiCompact V.scheme.hom := by
  refine ⟨X.qp.of_affineHom p,?_⟩
  rw [← Over.w p.scheme]
  infer_instance

/-- QP structure via a finite morphism. -/
@[instance_reducible]
def viaFinite (X : QP R) {V : Sch R} (p : V ⟶ X.space)
    (fin : IsFinite p.scheme.left) (sm : Smooth V.scheme.hom) : QP R where
  space := V
  smooth := sm
  qc := (finiteProps p fin).2
  qp := (finiteProps p fin).1

namespace Kummer

variable {X : QP R} {n : ℕ}

structure Clear {X : Sch R} (D : Kummer X n) : Prop where
  pos : 0 < n
  unit : IsUnit (n:R)
  good : D.Unbranched

namespace Clear

variable {D : Kummer X.space n}

lemma finite (h : Clear D) : IsFinite D.proj.scheme.left := D.finite h.pos

lemma etale (h : Clear D) : Etale D.proj.scheme.left :=
  D.etale_unbranched h.pos h.unit h.good

lemma smooth (h : Clear D) : Smooth D.space.scheme.hom := by
  have := h.etale
  rw [← Over.w D.proj.scheme]
  infer_instance

@[instance_reducible]
def obj (h : Clear D) : QP R :=
  viaFinite X D.proj h.finite h.smooth

@[instance_reducible]
def map (h : Clear D) : h.obj ⟶ X :=
  ⟨D.proj⟩

instance (h : Clear D) : IsFinite h.map.hom.scheme.left := h.finite
instance (h : Clear D) : Etale h.map.hom.scheme.left := h.etale

lemma dim {d : ℕ} (h : Clear D) (dim : X.Dim d) : h.obj.Dim d := dim.of_etale h.map

lemma card {k : Type} [Field k] [IsAlgClosed k] (h : Clear D)
    {a : R →+* k} (x : X.space.pt a) :
    Nat.card {z // h.map.hom.app a z = x} = n :=
  D.card h.pos (by simpa using h.unit.map a) (h.good x)

lemma bc (h : Clear D) (a : R →+* S) : Clear (D.bc a) :=
  ⟨h.pos,by simpa using h.unit.map a,fun x => h.good x⟩

lemma regular {d : ℕ} (h : Clear D) (dim : X.Dim d) : D.equation.Regular := by
  let i : h.obj ⟶ X.vectors D.rad.line := ⟨D.equation.ι⟩
  have : IsClosedImmersion i.hom.scheme.left :=
    inferInstanceAs (IsClosedImmersion D.equation.ι.scheme.left)
  have c : QP.ClosedCodim i 1 :=
    .of_dim (h.dim dim) (X.vectors_dim _ dim) rfl
  exact (QP.codim_one_iff (Cut.cutBy_ι D.equation)).mp c

end Clear

private lemma regularAt {W Z : Sch R} (c : Cut Z)
    {k : Type} [Field k] {a : R →+* k} (u : W ⟶ Z) (h : (c.pull u).Regular) (x : W.pt a) :
    c.RegularAt (u.app _ x) :=
  (c.single_at _).mp (.of_pull _ (((c.pull u).single_at _).mpr (h.atPt x)))

lemma regular (D : Kummer X.space n) (hn : 0 < n) (hu : IsUnit (n:R))
    (h : D.cut.Regular) {d : ℕ} (dim : X.Dim d) : D.equation.Regular := by
  constructor
  rintro k _ a ⟨x,v⟩ z
  by_cases g : D.cut.Zero x
  · have t : v = 0 := by
      let e : (D.rad.line.fiber x).Frame := Classical.ofNonempty
      apply e.coord.injective
      rw [map_zero, ← pow_eq_zero_iff hn.ne', ← D.rad.vec_coord, (D.equation_zero ..).mp z, g, map_zero]
    subst v
    exact regularAt D.equation (0 : D.rad.line.Section).hom
      (by rw [D.equation_section hn]; exact h) x z
  let j := X.basicι D.cut
  let r := D.rad.line.vectorPull j.hom
  have s : Clear (D.pull j.hom) := ⟨hn,hu,fun y => y.property⟩
  have c : (D.equation.pull r).Regular := s.regular (dim.of_etale j)
  exact regularAt D.equation r c ⟨⟨x,(D.cut.field _).mpr g⟩,v⟩ z

lemma dim (D : Kummer X.space n) (hn : 0 < n) (hu : IsUnit (n:R))
    (h : D.cut.Regular) {d : ℕ} (dim : X.Dim d) :
    SmoothOfRelativeDimension d D.space.scheme.hom := by
  have : SmoothOfRelativeDimension (d+1) D.rad.line.vectors.scheme.hom :=
    X.vectors_dim _ dim
  simpa only [Nat.add_sub_cancel] using (D.regular hn hu h dim).dim (d+1)

end Kummer

/-- The cut either gives the specified one-point complement, or no
branching is needed. -/
structure Punch {U X : QP R} (j : U ⟶ X) (x : X.space.pt (.id R))
    (c : Cut X.space) : Prop where
  regular : c.Regular
  away : (c.pull j.hom).s.Everywhere
  tip : c.Zero x ∨ c.s.Everywhere

namespace Punch

variable {X U : QP R} {j : U ⟶ X} {x : X.space.pt (.id R)}

lemma one : Punch j x (1 : Cut X.space) :=
  ⟨regular_one,fun _ => Cut.one_good _,.inr fun _ => Cut.one_good _⟩

lemma of_cut {c : Cut X.space} (h : c.Regular)
    (e : Cut.CutBy c.single (mark X x).hom) (w : QP.Complement (mark X x) j) :
    Punch j x c := by
  refine ⟨h,LineBundle.Section.Everywhere.of_field _ ?_,
    .inl ((mark_zero x e _).mpr (X.space.map_id x).symm)⟩
  intro k _ a y
  have n := (w.field (j.hom.app a y)).mp ⟨_,rfl⟩
  rw [mark_range, ← mark_zero x e] at n
  exact n

end Punch

namespace Kummer

variable {f : Fr} {X U : QP f.R} {j : U ⟶ X} {x : X.space.pt (.id f.R)}
variable {n : ℕ} (D : Kummer X.space n)

lemma compactifies (hn : 0 < n) (hu : IsUnit (n:f.R)) (dim : X.Dim 1)
    (g : Holes j {x}) (h : Punch j x D.cut) :
    Compactifies f.gen f.red j.hom (D.pull j.hom).proj := by
  have := D.finite hn
  refine ⟨_,_,_,D.pullback j.hom, punctures_lift (D.pullback _) g.missesOne ?_,
    D.dim hn hu h.regular dim, this⟩
  rcases h.tip with z|every
  · obtain ⟨y,hy⟩ := (D.one_over_zero hn z).exists
    have t {k : Type} [Field k] (a : f.R →+* k) :
        Set.BijOn (D.space.map a rfl) {y} {u | D.proj.app a u = X.space.map a rfl x} := by
      have e : D.proj.app a (D.space.map a rfl y) = X.space.map a rfl x := by
        rw [D.proj.naturality,hy]
      exact ⟨by rintro _ rfl; exact e, fun _ p _ q _ => Set.subsingleton_singleton p q,
        fun _ w => ⟨y,rfl,(D.one_over_zero hn (z.map a rfl)).unique e w⟩⟩
    exact ⟨_,Set.finite_singleton _,t _,t _⟩
  · have t : D.Clear := ⟨hn,hu,every⟩
    have := t.etale
    have e := f.gen_bijOn D.proj (a := .id _) rfl x
    exact ⟨_,e.finite_iff_finite.mpr (Nat.finite_of_card_ne_zero
      (ne_of_eq_of_ne (t.card (X.space.map f.gen rfl x)) hn.ne')),
      e,f.red_bijOn D.proj rfl x⟩

end Kummer

/-! ### Preserving good models under composition -/

variable {f : Fr} {X U V W : QP f.R}
variable {j : U ⟶ X} {p : V ⟶ U} {q : W ⟶ V}

lemma Compactifies.qp (h : Compactifies f.gen f.red j.hom p.hom) :
    ∃ (Y : QP f.R) (k : V ⟶ Y) (r : Y ⟶ X),
      QP.PB k p r j ∧ Punctures f.gen f.red k.hom ∧
      Y.Dim 1 ∧ IsFinite r.hom.scheme.left := by
  obtain ⟨Z,k,r,b,pun,d,fin⟩ := h
  exact ⟨viaFinite X r fin (SmoothOfRelativeDimension.smooth 1 _),
    ⟨k⟩,⟨r⟩,b,pun,d,fin⟩

/-- A cover goes well with all good models of the base. -/
def Lands (p : V ⟶ U) : Prop :=
  ∀ {X : QP f.R} (j : U ⟶ X) [IsOpenImmersion j.hom.scheme.left], X.Dim 1 →
    Punctures f.gen f.red j.hom → Compactifies f.gen f.red j.hom p.hom

lemma Lands.id (U : QP f.R) : Lands (𝟙 U) := by
  intro X j _ dim pun
  refine ⟨_,j.hom,𝟙 X.space,.of (.of_vert_isIso ⟨rfl⟩),pun,dim,?_⟩
  have := (isIso_scheme_iff (𝟙 X.space)).mpr inferInstance
  infer_instance

lemma Compactifies.extend [IsOpenImmersion j.hom.scheme.left]
    (h : Compactifies f.gen f.red j.hom p.hom) (g : Lands q) :
    Compactifies f.gen f.red j.hom (q.hom ≫ p.hom) := by
  obtain ⟨Y,k,r,b,pun,d,fin⟩ := h.qp
  have : IsOpenImmersion k.hom.scheme.left :=
    MorphismProperty.of_isPullback b.scheme.flip (P := @IsOpenImmersion) inferInstance
  obtain ⟨Z,t,v,c,pz,dz,fz⟩ := g k d pun
  refine ⟨Z,t,v ≫ r.hom, .of (c.pb.paste_vert b.pb), pz,dz,?_⟩
  rw [scheme_comp,Over.comp_left]; infer_instance

lemma Lands.comp (g : Lands q) (h : Lands p) : Lands (q ≫ p) := by
  intro X j _ dim pun
  exact (h j dim pun).extend g

lemma Compactifies.via_generic {q : W ⟶ U}
    [IsFinite p.hom.scheme.left] [IsFinite q.hom.scheme.left]
    (conn : ConnectedSpace (V.bc f.gen).space.scheme.left)
    (h : Compactifies f.gen f.red j.hom q.hom)
    (e : V.bc f.gen ≅ W.bc f.gen) (eq : e.hom ≫ q.bc f.gen = p.bc f.gen) :
    Compactifies f.gen f.red j.hom p.hom := by
  let t := (QP.toSch _).mapIso e
  obtain ⟨i,g,-⟩ := finite_iso (approximation f) conn (iso_connected t.symm conn)
    p.hom q.hom t (congrArg QP.Hom.hom eq)
  rw [← g]
  exact h.pre i.hom

/-- To check the extension property over good models, enough to
compactify on one-hole patches, possibly replacing the cover model
by another finite one agreeing generically. -/
lemma lands_mk [IsFinite p.hom.scheme.left] [Etale p.hom.scheme.left]
    (conn : ConnectedSpace (V.bc f.gen).space.scheme.left)
    (h : ∀ {X : QP f.R} (j : U ⟶ X) [IsOpenImmersion j.hom.scheme.left] {x},
      X.Dim 1 → Holes j {x} →
      ∃ (W : QP f.R) (q : W ⟶ U) (e : V.bc f.gen ≅ W.bc f.gen),
        IsFinite q.hom.scheme.left ∧ e.hom ≫ q.bc f.gen = p.bc f.gen ∧
        Compactifies f.gen f.red j.hom q.hom) :
    Lands p := by
  intro _ j _ dim pun
  apply patches dim pun
  intro _ i _ _ dim holes
  obtain ⟨W,q,e,_,eq,c⟩ := h i dim holes
  exact c.via_generic conn e eq

end BSD.Weight.Scalar

end
end OAI.NumberTheory.BirchSwinnertonDyer
