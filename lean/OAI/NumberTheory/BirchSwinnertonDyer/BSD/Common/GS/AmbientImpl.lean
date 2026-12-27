module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.AmbientDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoQuotient
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SemiMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Stable
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.WeilTrace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.TorusMap


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory
open scoped BSD.Common.WeilSep

namespace BSD.Common.GS

namespace NormPush

variable {k K : Type} [Field k] [Field K]

section Quotient
variable {S T G Y B : GS k} {i : S ⟶ G} {p : G ⟶ B}

/-- Pushout by an epimorphism, presented by the quotient by its kernel. -/
structure Square (i : S ⟶ G) (p : G ⟶ B) (n : S ⟶ T) where
  Y : GS k
  j : T ⟶ Y
  π : Y ⟶ B
  seq : FpqcExact j π
  v : G ⟶ Y
  vSeq : FpqcExact (kerι n ≫ i) v
  left : i ≫ v = n ≫ j
  right : v ≫ π = p

variable {n : S ⟶ T} (h : FpqcExact i p)
include h

/-- Compare the quotient of S by ker(n) with the kernel of π on the quotient of G. -/
lemma compare {v : G ⟶ Y} {π : Y ⟶ B} (hv : FpqcExact (kerι n ≫ i) v)
    (e : v ≫ π = p) (u : S ⟶ ker π) (d : u ≫ kerι π = i ≫ v) : FpqcExact (kerι n) u where
  injective _ := Subtype.val_injective
  exact a x := by
    calc
      u.app a x = 0 ↔ v.app a (i.app a x) = 0 := by
        rw [← comp_app, ← d, comp_app]
        exact Subtype.ext_iff
      _ ↔ i.app a x ∈ Set.range ((kerι n ≫ i).app a) := hv.exact _ _
      _ ↔ x ∈ Set.range ((kerι n).app a) :=
        exists_congr fun _ => (h.injective a).eq_iff
  fpqcEpi := by
    have sq : PtPullback i u v (kerι π) := by
      refine ⟨congrArg (forgetSpace k).map d.symm, fun l _ => h.injective _ l, ?_⟩
      intro R _ a x y f
      change v.app a x = y.val at f
      obtain ⟨z,rfl⟩ := (h.exact a x).mp (by rw [← e, comp_app, f]; exact y.property)
      exact ⟨z,rfl,Subtype.ext (congr($(d).app a z) |>.trans f)⟩
    intro _ _ _ x
    exact Sch.FpqcEpi.pullback hv.fpqcEpi sq x

lemma exists_square [G.IsSmooth] [G.FiniteType] (hn : FpqcEpi n) :
    Nonempty (Square i p n) := by
  have := h.closedImmersion
  have := (FpqcExact.ker hn).closedImmersion
  have : IsClosedImmersion (kerι n ≫ i).scheme.left := by
    rw [scheme_comp, Over.comp_left]
    infer_instance
  obtain ⟨Y,v,-,-,hv⟩ := exists_quotient (kerι n ≫ i)
  obtain ⟨π,e⟩ := hv.desc p (by simp [h.comp])
  have epi : FpqcEpi π := by
    rw [← e] at h
    intro _ _ _ y
    exact Sch.FpqcEpi.of_comp v.space h.fpqcEpi y
  obtain ⟨u,d⟩ := (FpqcExact.ker epi).lift (i ≫ v) (by rw [Category.assoc, e, h.comp])
  obtain ⟨t,f⟩ := (FpqcExact.ker hn).exists_iso (compare h hv e u d)
  refine ⟨⟨Y,t.hom ≫ kerι π,π,?_,v,hv,?_,e⟩⟩
  · exact (FpqcExact.ker epi).of_iso t.symm (.refl _) (.refl _) (by simp) (by simp)
  · rw [← Category.assoc n, f, d]

end Quotient

section Envelope

variable {T G Y A B : GS K} {i : T ⟶ G} {p : G ⟶ A} {j : T ⟶ Y} {π : Y ⟶ B}
  {u : G ⟶ Y} {f : A ⟶ B} {g : B ⟶ A}

/-- The kernel description G → Y → B, projecting onto the complement of A. -/
structure Envelope (u : G ⟶ Y) (π : Y ⟶ B) (e : B ⟶ B) : Prop where
  idem : e ≫ e = e
  injective {S : Type} [CommRing S] (a : K →+* S) : Function.Injective (u.app a)
  exact {S : Type} [CommRing S] (a : K →+* S) :
    Function.Exact (u.app a) ((π ≫ e).app a)

lemma envelope [G.FiniteType] [G.IsSmooth] [Y.LocallyFiniteType]
    (h : FpqcExact i p) (h' : FpqcExact j π) (r : f ≫ g = 𝟙 A)
    (l : i ≫ u = j) (d : u ≫ π = p ≫ f) : Envelope u π (𝟙 B - g ≫ f) := by
  have m : Mono u := by
    have c : u ≫ π ≫ g = p := by rw [← Category.assoc, d, Category.assoc, r]; simp
    rw [mono_iff_app]
    intro S _ a
    refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
    obtain ⟨t,rfl⟩ := (h.exact a x).mp (by rw [← c, comp_app, hx, map_zero])
    have : t = 0 := h'.injective _ (by rw [← l, comp_app, hx, map_zero])
    rw [this, map_zero]
  have : IsClosedImmersion u.space.scheme.left := closedImmersion_of_mono u
  refine ⟨by simp [reassoc_of% r], (mono_iff_app _).mp m, ?_⟩
  intro S _ a y
  rw [comp_app, sub_app, sub_eq_zero]
  change π.app a y = f.app a (g.app a (π.app a y)) ↔ _
  constructor
  · intro hy
    obtain ⟨R,_,k,hk,x,hx⟩ := h.fpqcEpi (g.app a (π.app a y))
    apply Sch.range_of_injective u.space y k rfl hk.injective
    change p.app _ x = A.map k _ _ at hx
    obtain ⟨t,ht⟩ := (h'.exact _ (Y.map k rfl y - u.app _ x)).mp (by
      rw [map_sub, π.naturality, ← comp_app, d, comp_app, hx, f.naturality, ← hy, sub_self])
    refine ⟨i.app _ t + x, ?_⟩
    change u.app _ _ = Y.map k _ y
    rw [map_add, ← comp_app, l, ht, sub_add_cancel]
  · rintro ⟨x,rfl⟩
    rw [← comp_app, d, ← comp_app _ g, Category.assoc, r]
    rfl

end Envelope

variable [Algebra k K] [FiniteDimensional k K] [CharZero k]
local notation "η" => algebraMap k K

section Restrict

variable (k)

lemma smooth_res (G : GS K) [G.FiniteType] [G.IsSmooth] : (G.res k).IsSmooth := by
  have := IsSmooth.of_iso (G.resSplit (RingPushout.embeddings k K (AlgebraicClosure k)))
  exact .of_bc _ (algebraMap k (AlgebraicClosure k))

omit [CharZero k] in
lemma fpqcOfGeom {X Y : GS k} [X.FiniteType] [Y.IsSmooth] (q : X ⟶ Y)
    (h : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra k L],
      Function.Surjective ((q.bc (algebraMap k L)).app (.id L))) :
    FpqcEpi q := by
  have : Surjective q.scheme.left := by
    apply Sch.surjective_of_ac q.space
    intro L _ _ a
    let := a.toAlgebra
    exact h L
  intro _ _ _ y
  exact (fpqcExact_of_dom q).fpqcEpi y

lemma surjPi {L : Type} [Field L] {ι : Type} [Finite ι] {X Y : GS L} {A B : ι → GS L}
    (q : X ⟶ Y) (u : X ≅ pi A) (v : Y ≅ pi B) (p : ∀ i, A i ⟶ B i)
    (h : ∀ i, Function.Surjective ((p i).app (.id L)))
    (e : ∀ i, q ≫ v.hom ≫ piπ _ i = (u.hom ≫ piπ _ i) ≫ p i) :
    Function.Surjective (q.app (.id L)) := by
  intro y
  choose z hz using fun i => h i (isoPt v (.id L) y i)
  obtain ⟨x,hx⟩ := (isoPt u (.id L)).surjective z
  refine ⟨x,(isoPt v (.id L)).injective (funext fun i => ?_)⟩
  refine congr($(e i).app (.id L) x) |>.trans ?_
  change (p i).app _ (isoPt u _ x i) = _
  rw [hx, hz]

lemma exact_res {T G A : GS K} [T.FiniteType] [G.FiniteType] [A.FiniteType] [A.IsSmooth]
    {i : T ⟶ G} {p : G ⟶ A} (h : SmoothExact i p) :
    FpqcExact (resMap k i) (resMap k p) where
  injective _ := h.injective _
  exact _ := h.exact _
  fpqcEpi := by
    have := smooth_res k A
    intro _ _ _ y
    refine fpqcOfGeom k (resMap k p) ?_ y
    intro L _ _ _
    have hs := RingPushout.embeddings k K L
    refine surjPi _ (G.resSplit hs) (A.resSplit hs) (fun j => p.bc j.toRingHom)
      (fun j => (h.bc j.toRingHom).surjective_app (.id L)) ?_
    intro j
    rw [resSplit_π, resSplit_π]
    exact G.resMap_resCoord p _ _

end Restrict

variable (K) in
lemma norm_epi (T : GS k) [T.FiniteType] : FpqcEpi (T.resTrace K) := by
  intro _ _ _ y
  have h : Sch.FpqcEpi ((T.resTrace K).space.bc η) := by
    apply Sch.FpqcEpi.of_surjective
    intro _ _ a x
    exact ⟨_, congr($(T.resIncl_resTrace (L := K)).app a x)⟩
  exact Sch.FpqcEpi.of_bc_ff (ff_field _) h y

section Split

omit [CharZero k] in
lemma present (X : GS k) [X.IsSplitSemiAV] :
    ∃ (n : ℕ) (A : AV k) (i : splitTorus k (Fin n) ⟶ X) (p : X ⟶ A.toGS), SmoothExact i p := by
  obtain ⟨T,A,i,p,hT,h⟩ := IsSplitSemiAV.exists_split_extension (G := X)
  obtain ⟨n,⟨e⟩⟩ := hT.split
  exact ⟨n,A,e.inv ≫ i,p,h.of_iso e (.refl _) (.refl _) (by simp) (by simp)⟩

omit [CharZero k] [FiniteDimensional k K] in
lemma split_desc {n : ℕ} {X : GS k} [X.IsSplitSemiAV]
    (a : (splitTorus k (Fin n)).bc η ⟶ X.bc η) :
    ∃ b : splitTorus k (Fin n) ⟶ X, b.bc η = a := by
  obtain ⟨m,A,j,π,h⟩ := present X
  obtain ⟨t,e⟩ := (h.bc η).fpqc.lift a (from_torus_zero _)
  obtain ⟨M,rfl⟩ := torusMap_surjective K t
  refine ⟨torusMap k M ≫ j, ?_⟩
  change (torusMap k M).bc η ≫ j.bc η = a
  rw [bc_torusMap]
  exact e

end Split

section Build

variable (k) in
structure Input (G : GS K) where
  n : ℕ
  A : AV K
  i : (splitTorus k (Fin n)).bc η ⟶ G
  p : G ⟶ A.toGS
  seq : SmoothExact i p

variable {G : GS K} [G.IsSplitSemiAV]

omit [CharZero k] [FiniteDimensional k K] in
lemma hasInput : Nonempty (Input k G) :=
  (present G).elim fun n h => h.elim fun A h => h.elim fun i h =>
    h.elim fun p seq => ⟨⟨n,A,i,p,seq⟩⟩

namespace Input

variable (d : Input k G)

abbrev T : GS k := splitTorus k (Fin d.n)

abbrev c : d.A.toGS ⟶ (d.A.res k).toGS.bc η := d.A.toGS.resIncl k
abbrev r : (d.A.res k).toGS.bc η ⟶ d.A.toGS := d.A.toGS.resEval k

abbrev Out :=
  Square (resMap k d.i) (resMap k d.p) (d.T.resTrace K)

lemma hasOut : Nonempty d.Out :=
  have := smooth_res k G
  exists_square (exact_res k d.seq) (fun y => norm_epi K d.T y)

variable (s : d.Out)

abbrev u : G ⟶ s.Y.bc η := resAdjLeft s.v

lemma left : d.i ≫ d.u s = s.j.bc η := by
  rw [u, ← resAdjLeft_resMap, s.left, resAdjLeft_comp]
  exact congr($(d.T.resIncl_resTrace (L := K)) ≫ s.j.bc η)

lemma right : d.u s ≫ s.π.bc η = d.p ≫ d.c := by
  rw [u, ← resAdjLeft_comp, s.right]
  exact resIncl_resMap _

lemma smooth : SmoothExact s.j s.π := s.seq.smooth

lemma semi : s.Y.IsSplitSemiAV := (d.smooth s).isSplitSemiAV (A := d.A.res k)

lemma envelope_u : Envelope (d.u s) (s.π.bc η) (𝟙 _ - d.r ≫ d.c) :=
  have := d.semi s
  envelope d.seq.fpqc (s.seq.bc η) (resIncl_resEval _) (d.left s) (d.right s)

def result : Ambient k G where
  T := d.T
  A := d.A.res k
  Y := s.Y
  semi := d.semi s
  i := s.j
  π := s.π
  smoothExact := d.smooth s
  e := 𝟙 _ - d.r ≫ d.c
  idem := (d.envelope_u s).idem
  u := d.u s
  injective := (d.envelope_u s).injective
  exact := (d.envelope_u s).exact

lemma universal : (d.result s).IsUniversal := by
  intro X _ f
  obtain ⟨a,rfl⟩ := resAdjLeft.surjective f
  obtain ⟨b,e⟩ := split_desc (d.i ≫ resAdjLeft a)
  have l : resMap k d.i ≫ a = d.T.resTrace K ≫ b := by
    apply resAdjLeft.injective
    rw [resAdjLeft_resMap, resAdjLeft_comp, ← e]
    exact congr($(d.T.resIncl_resTrace (L := K)) ≫ b.bc η).symm
  obtain ⟨g,hg⟩ := s.vSeq.desc a (by rw [Category.assoc, l, ← Category.assoc]; simp)
  refine ⟨g, ?_, ?_⟩
  · exact congr(resAdjLeft $hg)
  · intro g' hg'
    have := s.vSeq.epi
    change (_ : s.Y ⟶ X) = g
    rw [← cancel_epi s.v, hg]
    exact resAdjLeft.injective hg'

end Input
end Build
end NormPush

public def normAmbient (k : Type) {K : Type} [Field k] [Field K] [Algebra k K]
    [FiniteDimensional k K] [CharZero k]
    (G : GS K) [G.IsSplitSemiAV] : {a : Ambient k G // a.IsUniversal} :=
  let d : NormPush.Input k G := NormPush.hasInput.some
  let s := d.hasOut.some
  ⟨d.result s, d.universal s⟩

end BSD.Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer
