module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FinOrder
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.TorsionScheme
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DimImpl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.FiniteHeight

/-!
# Inseparability-free torsion and finite height
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSD.Common

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]


namespace GS

lemma ker_prop {G H : GS R} (u : G ⟶ H) (P : MorphismProperty Scheme.{0})
    [P.IsStableUnderBaseChange] (h : P u.scheme.left) : P (ker u).scheme.hom :=
  (prop_to_trivial P (0 : ker u ⟶ trivial R)).mp (P.of_isPullback (kerSquare u).scheme h)

lemma tors_etale (G : GS R) [G.IsSmooth] {n : ℕ} (hn : IsUnit (n:R)) :
    Etale (G.tors n).scheme.hom :=
  ker_prop (n • 𝟙 G) _ (G.nsmul_etale n hn)


variable {K L : Type} [Field K] [Field L] {G H : GS K} {n : ℕ}

lemma NatHom.finite_lqf (u : G ⟶ H) [G.IsSmooth] [G.FiniteType] [H.LocallyFiniteType]
    (hu : LocallyQuasiFinite u.scheme.left) : IsFinite u.scheme.left :=
  have := ker_ft u
  have := ker_prop u _ hu
  finite_of_ker u (IsFinite.of_locallyQuasiFinite _)

lemma nsmul_finite (G : GS K) [G.IsSmooth] [G.FiniteType] (hn : (n:K) ≠ 0) :
    IsFinite (n • 𝟙 G).scheme.left :=
  have := G.nsmul_etale n (isUnit_iff_ne_zero.mpr hn)
  NatHom.finite_lqf _ (Krull.lqf_unramified _)


lemma finiteFree_tors (G : GS K) [G.IsSmooth] [G.FiniteType] (hn : (n:K) ≠ 0) :
    (G.tors n).FiniteFree :=
  finiteFree_ker_of_finite _ (G.nsmul_finite hn)

lemma nsmul_finiteIsogeny (G : GS K) [G.IsSmooth] [G.GeomConnected] [G.FiniteType]
    (hn : (n:K) ≠ 0) : (n • 𝟙 G).IsFiniteIsogeny :=
  .of_finite (G.nsmul_finite hn) le_rfl


namespace FiniteHeight

lemma iff : G.FiniteHeight ↔ ∀ n : ℕ, 0 < n → (n • 𝟙 G).IsFiniteIsogeny :=
  ⟨fun h n hn ↦ ⟨(h n hn).1,(h n hn).2.1,(h n hn).2.2⟩,
    fun h n hn ↦ ⟨(h n hn).finite,(h n hn).flat,(h n hn).surjective⟩⟩

lemma finiteIsogeny (h : G.FiniteHeight) (hn : 0 < n) : (n • 𝟙 G).IsFiniteIsogeny :=
  iff.mp h n hn

lemma finiteFree (h : G.FiniteHeight) (hn : 0 < n) : (G.tors n).FiniteFree :=
  (h.finiteIsogeny hn).finiteFree

lemma ntors (h : G.FiniteHeight) (hn : 0 < n) (a : K →+* L) :
    Finite (ntors (G.pt a) n) :=
  have := h.finiteFree hn
  (G.tors n).pt_finite a

lemma of_bc {a : K →+* L} (h : (G.bc a).FiniteHeight) : G.FiniteHeight :=
  iff.mpr fun _ hn ↦ .of_bc (a := a) (h.finiteIsogeny hn)


lemma of_iso (e : G ≅ H) (h : G.FiniteHeight) : H.FiniteHeight := by
  refine iff.mpr fun n hn ↦ ?_
  have h₁ := (NatHom.IsFiniteIsogeny.of_iso e.inv).comp
    ((h.finiteIsogeny hn).comp (NatHom.IsFiniteIsogeny.of_iso e.hom))
  simpa using h₁


variable [G.IsSmooth] [G.GeomConnected] [G.FiniteType]

lemma iff_ntors [IsAlgClosed L] (a : K →+* L) :
    G.FiniteHeight ↔ ∀ n : ℕ, 0 < n → Finite (Common.ntors (G.pt a) n) :=
  ⟨fun h _ hn ↦ h.ntors hn a,
    fun h ↦ iff.mpr fun n hn ↦ .of_ker_pt a (h n hn) le_rfl⟩

lemma charZero [CharZero K] : G.FiniteHeight :=
  iff.mpr fun _ hn ↦ G.nsmul_finiteIsogeny (Nat.cast_ne_zero.mpr hn.ne')

end FiniteHeight


section Exact

variable {X Y Z X' Y' Z' : GS R}
    {i : X ⟶ Y} {p : Y ⟶ Z} {i' : X' ⟶ Y'} {p' : Y' ⟶ Z'}
    {u : X ⟶ X'} {v : Y ⟶ Y'} {w : Z ⟶ Z'}

lemma FpqcExact.compare (h : FpqcExact i p) (h' : FpqcExact i' p')
    (hu : i ≫ v = u ≫ i') (hw : p ≫ w = v ≫ p')
    (he : FpqcEpi u) :
    FpqcExact (kerι u ≫ i) (fiberLift p v hw) where
  injective _ _ _ e := Subtype.ext (h.injective _ e)
  exact a y := by
    constructor
    · intro e
      have e₁ := congrArg (fun t => t.val.1) e
      obtain ⟨x,rfl⟩ := (h.exact a y).mp e₁
      have e₂ := congr($(hu).app a x)
      have ex : u.app a x = 0 := h'.injective a
        ((e₂.symm.trans (congrArg (fun t => t.val.2) e)).trans (map_zero _).symm)
      exact ⟨⟨x,ex⟩, rfl⟩
    · rintro ⟨x,rfl⟩
      refine Subtype.ext (Prod.ext ((h.exact a _).mpr ⟨x.val,rfl⟩) ?_)
      exact congr($(hu).app a x.val) |>.trans
        ((congrArg (i'.app a) x.property).trans (map_zero _))
  fpqcEpi := by
    rintro S _ a ⟨⟨z,y'⟩,e⟩
    change w.app a z = p'.app a y' at e
    obtain ⟨T,_,b,hb,y,hy⟩ := h.fpqcEpi z
    change Y.pt _ at y
    change p.app _ y = Z.map b rfl z at hy
    have hwy : w.app _ (p.app _ y) = p'.app _ (v.app _ y) := congr($(hw).app _ y)
    obtain ⟨x',hx'⟩ := (h'.exact _ (Y'.map b rfl y' - v.app _ y)).mp
      (by rw [map_sub, p'.naturality, ← hwy, hy, w.naturality, e, sub_self])
    obtain ⟨U,_,c,hc,x,hx⟩ := he x'
    change X.pt _ at x
    change u.app _ x = X'.map c rfl x' at hx
    have hux : v.app _ (i.app _ x) = i'.app _ (u.app _ x) := congr($(hu).app _ x)
    refine ⟨U,_,c.comp b,ff_comp hb hc,i.app _ x + Y.map c rfl y,Subtype.ext (Prod.ext ?_ ?_)⟩
    · change p.app _ (i.app _ x + Y.map c rfl y) = Z.map (c.comp b) rfl z
      rw [map_add, (h.exact _ _).mpr ⟨x,rfl⟩, zero_add, p.naturality, hy, Z.map_map]
      rfl
    · change v.app _ (i.app _ x + Y.map c rfl y) = Y'.map (c.comp b) rfl y'
      rw [map_add, v.naturality, hux, hx, i'.naturality, hx', map_sub, sub_add_cancel, Y'.map_map]
      rfl


lemma FpqcExact.finiteIsogeny (h : FpqcExact i p) (h' : FpqcExact i' p')
    (hu : i ≫ v = u ≫ i') (hw : p ≫ w = v ≫ p')
    (f : u.IsFiniteIsogeny) (g : w.IsFiniteIsogeny) : v.IsFiniteIsogeny := by
  have hc := h.compare h' hu hw f.exact.fpqcEpi
  have f' : (fiberLift p v hw).IsFiniteIsogeny :=
    ⟨hc.prop _ (GS.ker_prop u _ f.finite), hc.prop _ (GS.ker_prop u _ f.flat), hc.surjective⟩
  have sq := (fiberSquare w p').scheme
  exact f'.comp (v := fiberSnd w p')
    ⟨MorphismProperty.of_isPullback sq g.finite,
     MorphismProperty.of_isPullback sq g.flat,
     MorphismProperty.of_isPullback sq g.surjective⟩


@[instance_reducible]
def kerMap (i : X ⟶ Y) (i' : X' ⟶ Y') (hu : i ≫ v = u ≫ i') :
    ker u ⟶ ker v :=
  kerLift (kerι u ≫ i) (by rw [Category.assoc, hu]; simp)

@[reassoc]
lemma kerMap_ι (hu : i ≫ v = u ≫ i') :
    kerMap i i' hu ≫ kerι v = kerι u ≫ i := rfl


lemma FpqcExact.kernels (h : FpqcExact i p) (h' : FpqcExact i' p')
    (hu : i ≫ v = u ≫ i') (hw : p ≫ w = v ≫ p')
    (he : FpqcEpi u) :
    FpqcExact (kerMap i i' hu) (kerMap p p' hw) := by
  have hc := h.compare h' hu hw he
  refine ⟨fun _ _ _ e ↦ hc.injective _ (congrArg Subtype.val e), ?_, ?_⟩
  · intro S _ a y
    constructor
    · intro e
      obtain ⟨x,hx⟩ := (hc.exact a y.val).mp (Subtype.ext (Prod.ext
        (congrArg Subtype.val e) y.property))
      exact ⟨x,Subtype.ext hx⟩
    · rintro ⟨x,rfl⟩
      exact Subtype.ext ((h.exact a _).mpr ⟨x.val,rfl⟩)
  · intro S _ a z
    obtain ⟨T,_,b,hb,y,hy⟩ := hc.fpqcEpi (f := a)
      ⟨(z.val,0), (show w.app a z.val = 0 from z.property).trans (map_zero (p'.app a)).symm⟩
    have e : v.app _ y = Y'.map b rfl (0 : Y'.pt a) :=
      congrArg (fun t => t.val.2) hy
    rw [map_zero] at e
    exact ⟨T,_,b,hb,⟨y,e⟩,Subtype.ext (congrArg (fun t => t.val.1) hy)⟩

end Exact


lemma FpqcExact.finiteHeight {J : GS K} {i : G ⟶ H} {p : H ⟶ J}
    (h : FpqcExact i p) (hG : G.FiniteHeight) (hJ : J.FiniteHeight) : H.FiniteHeight :=
  FiniteHeight.iff.mpr fun _ hn ↦ h.finiteIsogeny h (by simp) (by simp)
    (hG.finiteIsogeny hn) (hJ.finiteIsogeny hn)


lemma IsTorus.finiteHeight (G : GS K) [h : G.IsTorus] : G.FiniteHeight := by
  let L := AlgebraicClosure K
  let a := algebraMap K L
  refine (FiniteHeight.iff_ntors a).mpr fun n hn ↦ ?_
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨d,⟨e⟩⟩ := h.geometric_split a
  let u := e.hom.app (RingHom.id L)
  have hu : Function.Injective u := (mono_iff_app _).mp inferInstance _
  refine Finite.of_injective
    (fun x i ↦ (⟨(u x.val i).toMul,?_⟩ : rootsOfUnity n L)) ?_
  · change n • (u x.val i) = 0
    exact congrFun ((map_nsmul u n x.val).symm.trans
      ((congrArg u x.property).trans (map_zero _))) i
  · exact fun x y h ↦ Subtype.ext (hu (funext fun i ↦
      congrArg (fun z ↦ Additive.ofMul z.val) (congrFun h i)))


lemma FpqcEpi.of_comp {X Y Z : GS R} {u : X ⟶ Y} {v : Y ⟶ Z}
    (h : FpqcEpi (u ≫ v)) : FpqcEpi v := by
  intro S _ a z
  obtain ⟨T,_,b,hb,x,hx⟩ := h z
  exact ⟨T,_,b,hb,u.app _ x,hx⟩

lemma NatHom.separated_field (u : G ⟶ H) : IsSeparated u.scheme.left :=
  have := G.separated_field
  have : IsSeparated (u.scheme.left ≫ H.scheme.hom) := by rw [Over.w]; infer_instance
  IsSeparated.of_comp _ H.scheme.hom

namespace NatHom.IsIsogeny

lemma fpqc {u : G ⟶ H} (h : u.IsIsogeny) (hH : H.FiniteHeight) :
    FpqcExact (kerι u) u := by
  obtain ⟨n,hn,v,-,e⟩ := h
  have h' : (v ≫ u).IsFiniteIsogeny := e.symm ▸ hH.finiteIsogeny hn
  exact .ker (FpqcEpi.of_comp (u := v) h'.exact.fpqcEpi)

lemma finite {u : G ⟶ H} (h : u.IsIsogeny) (hG : G.FiniteHeight) :
    IsFinite u.scheme.left := by
  obtain ⟨n,hn,v,e,-⟩ := h
  have : IsFinite (u.scheme.left ≫ v.scheme.left) := by
    rw [← Over.comp_left, ← scheme_comp, e]
    exact (hG.finiteIsogeny hn).finite
  have := v.separated_field
  exact IsFinite.of_comp _ v.scheme.left


lemma finiteIsogeny {u : G ⟶ H} (h : u.IsIsogeny) (hG : G.FiniteHeight)
    (hH : H.FiniteHeight) : u.IsFiniteIsogeny :=
  ⟨h.finite hG, (h.fpqc hH).flat, (h.fpqc hH).surjective⟩

end NatHom.IsIsogeny


lemma etale_quasi_inverse {X Y : GS R} [X.IsSmooth] [Y.IsSmooth]
    {u : X ⟶ Y} {v : Y ⟶ X} (e : u ≫ v = n • 𝟙 X) (f : v ≫ u = n • 𝟙 Y)
    (hn : IsUnit (n:R)) :
    Etale u.scheme.left := by
  have h := (NatHom.etale_iff_lie _).mp (X.nsmul_etale n hn)
  have k := (NatHom.etale_iff_lie _).mp (Y.nsmul_etale n hn)
  rw [← e, comp_lie] at h
  rw [← f, comp_lie] at k
  exact u.etale_iff_lie.mpr
    ⟨fun _ _ eq ↦ h.1 (congrArg v.lie eq), fun y ↦ by obtain ⟨z,hz⟩ := k.2 y; exact ⟨_,hz⟩⟩

lemma NatHom.IsIsogeny.etale [CharZero K] [G.IsSmooth] [H.IsSmooth]
    {u : G ⟶ H} (h : u.IsIsogeny) : Etale u.scheme.left := by
  obtain ⟨n,hn,v,e,f⟩ := h
  exact etale_quasi_inverse e f (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn.ne'))


lemma NatHom.IsFiniteIsogeny.etale [G.IsSmooth] [H.IsSmooth] {u : G ⟶ H}
    (h : u.IsFiniteIsogeny) (hn : ((ker u).finOrder : K) ≠ 0) : Etale u.scheme.left := by
  have := h.finiteFree
  obtain ⟨v,e,f⟩ := h.exact.quasi_inverse
  exact etale_quasi_inverse e f (isUnit_iff_ne_zero.mpr hn)


lemma exists_divisor {X Y : GS R} (he : FpqcEpi (n • 𝟙 X)) (u : X ⟶ Y) :
    (∃ v, n • v = u) ↔ torsMap n u = 0 := by
  rw [← cancel_mono (Y.torsι n), torsMap_ι, zero_comp]
  constructor
  · rintro ⟨v,rfl⟩
    rw [Preadditive.comp_nsmul, ← Preadditive.nsmul_comp, torsι_nsmul, zero_comp]
  · intro hu
    obtain ⟨v,hv⟩ := (FpqcExact.ker he).desc u hu
    exact ⟨v,by simpa using hv⟩

lemma FiniteHeight.hom_torsionFree (h : G.FiniteHeight) (H : GS K) :
    IsAddTorsionFree (G ⟶ H) :=
  ⟨fun n hn _ _ e ↦
    have := (h.finiteIsogeny (Nat.pos_of_ne_zero hn)).exact.epi
    (cancel_epi (n • 𝟙 G)).mp (by simpa using e)⟩


lemma hom_ext_ac [G.IsSmooth] [H.LocallyFiniteType] [IsAlgClosed L] {a : K →+* L}
    {u v : G ⟶ H} (h : ∀ x, u.app a x = v.app a x) : u = v := by
  apply bc_injective_ff (ff_field a)
  apply (forgetSpace L).map_injective
  have := (H.bc a).separated_field
  have := SmoothIntegral.reduced (G.bc a).space.scheme.hom
  change (u.bc a).space = (v.bc a).space
  exact Sch.hom_ext_ac h


section Divisor

variable [G.IsSmooth] [G.GeomConnected] [G.FiniteType]
    [H.LocallyFiniteType] [IsAlgClosed L]

lemma exists_divisor_ac (hn : (n:K) ≠ 0) (u : G ⟶ H) (a : K →+* L) :
    (∃ v, n • v = u) ↔ ∀ x : G.pt a, n • x = 0 → u.app a x = 0 := by
  rw [exists_divisor (G.nsmul_finiteIsogeny hn).exact.fpqcEpi u,
    ← cancel_mono (H.torsι n), torsMap_ι, zero_comp]
  have := G.tors_etale (isUnit_iff_ne_zero.mpr hn)
  have : (G.tors n).IsSmooth := ⟨(G.tors n).model,inferInstanceAs (Smooth (G.tors n).scheme.hom)⟩
  exact ⟨fun e x hx ↦ congr($(e).app a ⟨x,hx⟩), fun h ↦
    hom_ext_ac (a := a) (fun x ↦ h _ x.property)⟩


end Divisor

lemma hom_mod_finite (G H : GS K) [G.IsSmooth] [G.GeomConnected] [G.FiniteType]
    [H.IsSmooth] [H.FiniteType] (hn : (n:K) ≠ 0) :
    ∃ S : Set (G ⟶ H), S.Finite ∧ ∀ u, ∃ s ∈ S, ∃ v, n • v = u - s := by
  let a := algebraMap K (AlgebraicClosure K)
  have := G.finiteFree_tors hn
  have := H.finiteFree_tors hn
  have := (G.tors n).pt_finite a
  have := (H.tors n).pt_finite a
  let f (u : G ⟶ H) : (G.tors n).pt a → (H.tors n).pt a := (torsMap n u).app a
  let g (r : Set.range f) := r.property.choose
  refine ⟨Set.range g, Set.finite_range _, fun u ↦ ?_⟩
  let r : Set.range f := ⟨_,u,rfl⟩
  refine ⟨_,⟨r,rfl⟩,(exists_divisor_ac hn _ a).mpr (fun x hx ↦ ?_)⟩
  change u.app a x - (g r).app a x = 0
  exact sub_eq_zero.mpr
    (congrArg Subtype.val (congrFun r.property.choose_spec.symm ⟨x,hx⟩))

end GS

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
