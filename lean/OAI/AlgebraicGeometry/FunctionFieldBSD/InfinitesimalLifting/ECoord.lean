module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.Step
public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.SpCut
public import OAI.NumberTheory.Transcendence.Geo.Point.Sub
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Closed

/-! # Normal equations in a deformation problem -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Function OAI.NumberTheory.Transcendence
open _root_.AlgebraicGeometry.Scheme Hom Topology Filter

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Lift

variable {ι : Type}

lemma coord_of_sq {X Y S T : Scheme.{0}} {a : X ⟶ Y} {b : S ⟶ T}
    {f : X ⟶ S} {g : Y ⟶ T} (sq : a ≫ g = f ≫ b)
    {x : X} (hg : g.SmoothAt (a x))
    {t : ι → Y.Os (a x)} (h : f.Coord x (a.mapOs x ∘ t)) : g.Coord (a x) t := by
  obtain ⟨R, _, _, p, e⟩ : ∃ (R : Type) (_ : CommRing R) (_ : IsLocalRing R)
      (p : X.pt R), p.support = x := ⟨_, _, _, X.ptOs x, pt.support_ptOs x⟩
  subst x
  apply (coord_iff_surjective_tangentEval (a.pt p) hg t).mpr
  intro z
  obtain ⟨v,hv⟩ := h.surjective_tangentEval z
  exact ⟨dPt a b sq rfl v, hv⟩

lemma stalkKer_add {X Y Z : Scheme.{0}} (i : X ⟶ Y) (j : Y ⟶ Z)
    [IsClosedImmersion i] [IsClosedImmersion j]
    (x : X) {K : Ideal (Z.Os (j (i x)))}
    (e : i.ker.stalk (i x) = K.map (j.mapOs (i x))) :
    (i ≫ j).ker.stalk ((i ≫ j) x) = K ⊔ j.ker.stalk (j (i x)) := by
  rw [stalk_ker] at e
  rw [stalk_ker, comp_mapOs, j.stalk_ker]
  exact (congrArg (Ideal.comap _) e).trans
    (Ideal.comap_map_of_surjective' _ (show Function.Surjective (j.mapOs (i x)) from
      j.stalkMap_surjective _) K)

namespace Emb

variable {B A k : Type} [CommRing B] [CommRing A] [Field k]
  [IsLocalRing B] {s : Step B A k} (d : Emb s)

def eps : d.Y.X.Raw := d.Y.π.spCoord s.ε

lemma eps_reg (y : d.Y.X) : d.Y.X.RegAt y d.eps := d.Y.π.regAt_spCoord _ _

structure Equation (y : d.Y.X) (t : ι → d.Y.X.Os y) : Prop where
  coord : d.Y.π.Coord y t
  cut : d.i.ker.stalk y = Ideal.span (Set.range t) ⊔ Ideal.span {d.eps y}

lemma equation (x : d.X.X) : ∃ (ι : Type) (_ : Finite ι) (t : ι → d.Y.X.Os (d.i x)),
    d.Equation (d.i x) t := by
  let c := d.Y.cart (Sp.map s.q)
  let a := c.pb.lift _ _ d.sq
  have fst : a ≫ c.hom = d.i := c.pb.lift_fst _ _ d.sq
  have snd := c.pb.lift_snd _ _ d.sq
  have := MorphismProperty.of_isPullback (P := @IsClosedImmersion) c.pb.flip inferInstance
  have := MorphismProperty.of_isPullback (P := @Smooth) c.pb inferInstance
  have : IsClosedImmersion (a ≫ c.hom) := by rw [fst]; infer_instance
  have : IsClosedImmersion a := IsClosedImmersion.of_comp _ c.hom
  obtain ⟨z, hz, ez⟩ := SmoothAt.exists_coord_closed (i := a) (z := x)
    (by rw [snd]; apply smoothAt) (smoothAt _ (a x))
  choose t ht using fun n =>
    (show Function.Surjective (c.hom.mapOs (a x)) from c.hom.stalkMap_surjective _) (z n)
  have et : c.hom.mapOs (a x) ∘ t = z := funext ht
  rw [show d.i x = c.hom (a x) by rw [← fst]; rfl]
  refine ⟨_, inferInstance, t, coord_of_sq c.over (d.Y.π.smoothAt _) (et.symm ▸ hz), ?_⟩
  conv_lhs => arg 1; rw [← fst]
  refine (stalkKer_add a c.hom x (K := Ideal.span (Set.range t)) (by
    rw [ez, Ideal.map_span, ← Set.range_comp, et])).trans ?_
  rw [stalk_pullback_ker c.pb, s.ker, Ideal.map_span, Set.image_singleton]
  rfl

variable {d} in
lemma Equation.mem {y : d.Y.X} {t : ι → d.Y.X.Os y} (h : d.Equation y t) (n : ι) :
    t n ∈ d.i.ker.stalk y := by
  rw [h.cut]
  exact Ideal.mem_sup_left (Ideal.subset_span ⟨n, rfl⟩)

lemma eps_mem (y : d.Y.X) : d.eps y ∈ d.i.ker.stalk y := by
  have h : (Sp.map s.q).ker.comap d.Y.π ≤ d.i.ker := by
    rw [← IdealSheafData.comap_eq_bot_iff, ← IdealSheafData.comap_comp, d.sq,
      IdealSheafData.comap_eq_bot_iff]
    exact le_ker_comp _ _
  apply IdealSheafData.stalk_mono h y
  rw [stalk_comap_spKer, s.ker, Ideal.map_span, Set.image_singleton]
  exact Ideal.subset_span rfl

lemma j_stalk (z : d.Z.X) :
    d.j.ker.stalk (d.j z) = (IsLocalRing.maximalIdeal B).map (aloc d.Y.π (d.j z)) ⊔
      d.i.ker.stalk (d.j z) := by
  unfold j
  refine stalkKer_add _ _ _ (K := (IsLocalRing.maximalIdeal B).map
    (aloc d.Y.π (d.i (d.red.hom z)))) ?_
  rw [stalk_pullback_ker d.red.pb, Ideal.map_map]
  rw [← Ideal.map_comap_of_surjective s.q s.surj (RingHom.ker s.r), Ideal.map_map, ← s.ρ_ker]
  rw [show (d.i.mapOs _).comp (aloc d.Y.π (d.i (d.red.hom z))) =
      (aloc d.X.π _).comp s.q from RingHom.ext (map_aloc d.sq _)]
  rfl

variable {d} in
lemma Equation.eventually [IsArtinianRing B] [Finite ι]
    {y : d.Y.X} (t : ι → d.Y.X.Raw) (h : d.Equation y (fun n => t n y))
    (hr : ∀ n, d.Y.X.RegAt y (t n)) :
    ∀ᶠ p in 𝓝 y, d.Equation p (fun n => t n p) := by
  have f := (IdealSheafData.fgAt_span hr).sup
    (IdealSheafData.fgAt_span_singleton (d.eps_reg y))
  filter_upwards [h.coord.eventually t hr,
    (d.i.ker.fg.fgAt y).eventually_eq f h.cut] with p c e
  exact ⟨c, e⟩

variable {d} {y : d.Y.X} {t : ι → d.Y.X.Os y} in
lemma Equation.correct (h : d.Equation y t) (c : ι → d.Y.X.Os y) :
    d.Equation y (fun n => t n - c n * d.eps y) := by
  constructor
  · obtain ⟨K, _, p, e⟩ : ∃ (K : Type) (_ : Field K) (p : d.Y.X.pt K), p.support = y := by
      let v := d.Y.X.ptOs y
      exact ⟨_, _, v.map (IsLocalRing.residue _),
        (pt.support_map _ _).trans (pt.support_ptOs y)⟩
    subst y
    apply (coord_iff_surjective_tangentEval p h.coord.smoothAt _).mpr
    intro z
    obtain ⟨u, e⟩ := h.coord.surjective_tangentEval z
    refine ⟨u, Eq.trans ?_ e⟩
    have zsq : d.eps p.support ^ 2 = 0 := by
      change d.Y.π.spStalk p.support s.ε ^ 2 = 0
      rw [pow_two, ← map_mul, s.socle _ s.mem, map_zero]
    have zu : u (d.eps p.support) = 0 := by
      exact u.base _
    have ze : p.evalOs (d.eps p.support) = 0 :=
      sq_eq_zero_iff.mp (by rw [← map_pow, zsq, map_zero])
    funext n
    rw [tangentEval_apply, tangentEval_apply, map_sub, u.leibniz, ze, zu,
      mul_zero, zero_mul, add_zero, sub_zero]
  · apply le_antisymm
    · rw [h.cut]
      refine sup_le (Ideal.span_le.mpr (Set.range_subset_iff.mpr fun n => ?_)) le_sup_right
      rw [← sub_add_cancel (t n) (c n * d.eps y)]
      exact add_mem (Ideal.mem_sup_left (Ideal.subset_span ⟨n, rfl⟩))
        (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)))
    · exact sup_le
        (Ideal.span_le.mpr (Set.range_subset_iff.mpr fun n =>
          sub_mem (h.mem n) (Ideal.mul_mem_left _ _ (d.eps_mem y))))
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (d.eps_mem y)))

end Emb

end OAI.AlgebraicGeometry.FunctionFieldBSD.Lift
