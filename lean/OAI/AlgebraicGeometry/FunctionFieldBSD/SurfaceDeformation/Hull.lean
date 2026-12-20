module

public import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.SproutExists
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Dilation
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Sweep

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD


namespace Deformation

variable {k : Type} [Field k] {d : ℕ} {B : Base k}

/-- Compact family over a cover, with projection to the original family. -/
structure Hull (M : Family B.S d) (C : Base k) (r : C.S ⟶ B.S) (δ : Gauge C.S) where
  ne : (δ.good : Set C.S).Nonempty
  X : Scheme.{0}
  f : X ⟶ M.X
  affine : IsAffineHom f
  π : X ⟶ C.S
  F : BFlag X
  sp : Sprout M.F.H M.F.x M.s r δ f π F.x
  over : F.Over π d
  ratio : F.H / F.Hx = π.lineMap δ.L
  paint {T : Scheme} (u : T ⟶ X) :
    δ.pull (u ≫ π) = 1 → M.Painted (F.pull u) (u ≫ f)

lemma Gauge.nonneg {g : Gauge B.S} (h : (g.good : Set B.S).Nonempty) :
    0 ≤ g.L.degree B.β :=
  g.reg.degree_nonneg _ B.dim.le (g.regular h)

namespace Hull

variable {M : Family B.S d} {C : Base k} {r : C.S ⟶ B.S} {δ : Gauge C.S}
  (L : Hull M C r δ)

attribute [instance] affine

instance : Flat L.π := L.over.flat
instance : LocallyOfFiniteType L.π := L.over.lft

lemma ample : ∃ N : L.X.Line, N.IsAmple := by
  have proj : IsProjective (Plane.π B.S ≫ B.β) := by infer_instance
  obtain ⟨N,hN⟩ := ((isProjective_iff_exists_isAmple _).mp proj).2
  have := proj.isProper
  have := QuasiCompact.compactSpace_of_compactSpace (Plane.π B.S ≫ B.β)
  have := M.cover.finite
  exact ⟨_, hN.pull_affine (L.f ≫ M.p)⟩

abbrev dilation : Dilation k d where
  B := C.S
  β := C.β
  integral := C.integral
  smooth := C.relative_dim
  dim := C.dim
  projective := C.projective
  Δ := δ.L
  δ := δ.t
  reg_δ := δ.reg
  nonneg := Gauge.nonneg L.ne
  X := L.X
  ample := L.ample
  π := L.π
  F := L.F
  over := L.over
  ratio := L.ratio

variable {T Y : Scheme.{0}}

lemma fiber {q : Y ⟶ T} {u : Y ⟶ L.X} {p : T ⟶ C.S} (good : δ.pull p = 1)
    (pb : IsPullback u q L.π p) :
    IsPullback (u ≫ L.f) q M.s (p ≫ r) :=
  (L.sp.tbc pb).fiber M.F.reg_x good

lemma hom_ext {u v : Y ⟶ L.X} (good : δ.pull (u ≫ L.π) = 1)
    (f : u ≫ L.f = v ≫ L.f) (w : u ≫ L.π = v ≫ L.π) : u = v := by
  apply L.sp.ext f w
  have g := (L.paint u good).x
  have g' := (L.paint v (w ▸ good)).x
  rw [f] at g
  exact g.trans g'.symm

lemma enter {a : Y ⟶ M.X} {q : Y ⟶ T} {p : T ⟶ C.S} {G : BFlag Y}
    (good : δ.pull p = 1)
    (pb : IsPullback a q M.s (p ≫ r)) (h : M.Painted G a) :
    ∃ u, IsPullback u q L.π p ∧ u ≫ L.f = a ∧ L.F.pull u = G := by
  have sq := IsPullback.of_hasPullback L.π p
  have sq' := L.fiber good sq
  obtain ⟨g,e,w⟩ := sq'.exists_lift _ _ pb.w
  have sq₀ : IsPullback g q (pullback.snd L.π p) (𝟙 T) :=
    .of_right (by rw [e,Category.id_comp]; exact pb) (by simpa) sq'
  have sq₁ := sq₀.paste_horiz sq
  rw [Category.id_comp] at sq₁
  rw [← Category.assoc] at e
  subst a
  exact ⟨_,sq₁,rfl,(L.paint _ (by rw [sq₁.w,Gauge.pull_comp,good,Gauge.pull_one])).unique h⟩

end Hull

lemma hyp {X : Scheme} (F : BFlag X) : (F.ι 1).IsHypersurface F.x := by
  simpa using F.reg_x.thick 1

variable {M : Family B.S d} {C : Base k} {r : C.S ⟶ B.S} {δ : Gauge C.S}

open BFlag

lemma Sprout.over {Y : Scheme} {F : BFlag Y}
    {f : Y ⟶ M.X} {b : Y ⟶ C.S} [IsSFT b] [Flat b]
    (sp : Sprout M.F.H M.F.x M.s r δ f b F.x)
    (rx : ∀ p, IsRegular (F.x p))
    (ha : ∀ i, F.axis i = f.rawMap (M.F.axis i)) :
    F.Over b d := by
  obtain ⟨a,w,pb⟩ := sp.boundary (hyp M.F) (hyp F)
  have sq : IsPullback a (F.onLine b 1) (M.F.onLine M.s 1) (prod.map r (𝟙 _)) := by
    refine .of_bot ?_ ?_ (IsPullback.of_prod_fst_with_id ..).flip
    · rw [onLine_fst,onLine_fst]; exact pb
    apply prod.hom_ext
    · rw [Category.assoc,onLine_fst,pb.w,Category.assoc (F.onLine ..),prod.map_fst,
        ← Category.assoc (F.onLine ..),onLine_fst]
    · rw [Category.assoc,Category.assoc,prod.map_snd,Category.comp_id]
      have e (i) : a.rawMap (M.F.axisD i 1) = F.axisD i 1 := by
        rw [axisD,← raw_comp,w,raw_comp,← ha]
      refine PSpace.HasCoords.unique ?_ (F.onLine_hasCoords _ _)
      simpa only [e] using (M.F.onLine_hasCoords M.s 1).comp a
  have h : IsCover d (M.F.onLine M.s 1) := M.cover.side
  have h' := h.pull sq
  exact ⟨M.two, inferInstance, inferInstance, inferInstance, inferInstance, rx,
    h'.finite,h'.flat,h'.rank⟩

lemma Gauge.factor {S T : Scheme.{0}} {d e : Gauge S} (h : d ∣ e) {i : T ⟶ S}
    (he : e.pull i = 1) : d.pull i = 1 := by
  obtain ⟨g,rfl⟩ := h
  rw [Gauge.pull_eq_one,Gauge.good_mul] at he
  exact (d.pull_eq_one i).mpr (fun x => (he x).1)

instance Family.sft {S : Scheme} (M : Family S d) : IsSFT M.s where

lemma hull_exists [Flat r] [IsFinite r] (dvd : M.ink.pull r ∣ δ)
    (ne : (δ.good : Set C.S).Nonempty) :
    Nonempty (Hull M C r δ) := by
  have : Flat (M.F.ι 1 ≫ M.s) := (inferInstance : Flat M.sD)
  obtain ⟨Y,f,b,x,sp,aff,sft,flat,rx⟩ := sprout_exists M.s r δ (hyp M.F)
    M.F.reg_x M.over.x_regular (δ.regular ne)
  obtain ⟨g,hg⟩ := dvd
  let G := M.F.pull f
  have ratio : G.H / (G.H / b.lineMap δ.L) = b.lineMap δ.L := div_div_cancel _ _
  let F : BFlag Y := { G with
    Hx := G.H / b.lineMap δ.L
    x := x
    reg_x := sp.reg
    mark := fun i j => f.rawMap (M.mark i j) * b.rawMap g.t
    normalize_x := fun p hz hy => by
      have e : f.rawMap M.F.x p = 1 := G.normalize_x p hz hy
      rw [sp.eq] at e
      change (δ.pull b).t p * x p = 1 at e
      have hu : IsUnit ((δ.pull b).t p * x p) := e ▸ isUnit_one
      rwa [(δ.pull b).norm p (IsUnit.mul_iff.mp hu).1, one_mul] at e
    reg_mark := fun i j p hz => by
      change IsUnit ((M.F.pull f).z p) at hz
      rw [pull_z,Scheme.Hom.rawMap_apply,isUnit_map_iff] at hz
      rw [ratio,hg,Gauge.mul_L,Gauge.pull_L,map_mul,← line_comp,← sp.w,line_comp]
      exact ((M.reg_mark i j _ hz).pull f p).mul (g.reg.pull b p) }
  have sp' : Sprout M.F.H M.F.x M.s r δ f b F.x := sp
  refine ⟨ne,Y,f,aff,b,F,sp',sp'.over rx (by rintro (_ | _) <;> rfl), ratio, ?_⟩
  intro T u eu
  have eg : g.pull (u ≫ b) = 1 := Gauge.factor (by rw [hg]; exact dvd_mul_left _ _) eu
  constructor
  · change u.lineMap (_ / _) = _
    rw [map_div, ← line_comp, ← Gauge.pull_L, eu, Gauge.one_L, div_one,line_comp]
    rfl
  · rw [line_comp]; rfl
  · rw [raw_comp,sp.eq,map_mul,← raw_comp,← Gauge.pull_t,eu,Gauge.one_t,one_mul]
    rfl
  · rw [raw_comp]; rfl
  · rw [raw_comp]; rfl
  · intro i j
    change u.rawMap (_ * _) = _
    rw [map_mul,← raw_comp,← raw_comp,← Gauge.pull_t,eg,Gauge.one_t,mul_one]

end Deformation
end OAI.AlgebraicGeometry.FunctionFieldBSD
