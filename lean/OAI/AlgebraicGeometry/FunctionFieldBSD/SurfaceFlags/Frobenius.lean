module

import OAI.NumberTheory.Transcendence.Geo.Limit.Formal
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Board
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Panel
public import OAI.AlgebraicGeometry.FunctionFieldBSD.RelativeFrobenius.Smooth
public import OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.FrobeniusGerm
public import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD



open OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces Filter

namespace Panel

variable {k : Type} [Field k] {d : ℕ} (P : Panel k d)

private theorem rigid :
    ∃ a : P.X ⟶ PSpace (Fin 3), ∀ f g : P.X ⟶ P.X, f ≫ a = g ≫ a →
      f.rawMap P.F.x = g.rawMap P.F.x ∧ f.rawMap P.F.y = g.rawMap P.F.y ∧
      f.rawMap P.F.w = g.rawMap P.F.w ∧ f.rawMap P.F.z = g.rawMap P.F.z ∧
      f.lineMap P.F.H = g.lineMap P.F.H := by
  let c := ![P.F.z, P.F.y, P.F.x]
  have h : P.F.H.Generates c := by
    constructor
    · intro i; fin_cases i
      · exact P.F.reg_z
      · exact P.F.reg_y
      · simpa only [P.split.hx_eq] using! P.F.reg_x
    · intro p
      by_cases hz : IsUnit (P.F.z p); exact ⟨0,hz⟩
      by_cases hy : IsUnit (P.F.y p); exact ⟨1,hy⟩
      exact ⟨2, show IsUnit (P.F.x p) by rw [P.F.normalize_x p hz hy]; exact isUnit_one⟩
  refine ⟨h.hom, fun f g e => ?_⟩
  have hf := h.hasCoords.comp f
  have hg := h.hasCoords.comp g
  have eq (i) : f.rawMap (c i) = g.rawMap (c i) := by
    funext p
    have eu (j) : IsUnit (c j (f p)) ↔ IsUnit (c j (g p)) := by
      have h1 := hf.mem_chart j p
      rw [e] at h1
      simpa only [Scheme.Hom.rawMap_apply, isUnit_map_iff] using
        (h1.symm.trans (hg.mem_chart j p))

    obtain ⟨j,hjf,hjg⟩ : ∃ j, c j (f p) = 1 ∧ c j (g p) = 1 := by
      by_cases hz : IsUnit (P.F.z (f p))
      · exact ⟨0,P.F.normalize_z _ hz,P.F.normalize_z _ ((eu 0).mp hz)⟩
      have hz' := (eu 0).not.mp hz
      by_cases hy : IsUnit (P.F.y (f p))
      · exact ⟨1,P.F.normalize_y _ hz hy,P.F.normalize_y _ hz' ((eu 1).mp hy)⟩
      exact ⟨2,P.F.normalize_x _ hz hy,P.F.normalize_x _ hz' ((eu 1).not.mp hy)⟩
    simpa only [Pi.mul_apply, Scheme.Hom.rawMap_apply, hjf,hjg,map_one,one_mul,mul_one]
      using congrFun ((hf.eq_iff_cross hg).mp e i j) p
  refine ⟨eq 2, eq 1, ?_, eq 0, ?_⟩
  · rw [show P.F.w = c 0 - c 1 from (add_sub_cancel_left ..).symm,
      map_sub,map_sub,eq,eq]
  · apply (h.pull f).unique
    intro i
    rw [eq]
    exact (h.pull g).1 i

theorem rdim [Smooth P.π] (x : P.X) : P.π.rdim x = 2 := by
  have h := P.π.rdim_eq_dim x
  rw [Scheme.topologicalKrullDim_eq, P.surface.dim] at h
  exact_mod_cast h

variable (p : ℕ) [Fact p.Prime] [CharP k p]

/-- Absolute Frobenius tilt. -/
def absTilt [PerfectField k] [Smooth P.π] (n : ℕ) : P.Tilt (p^n) where
  hom := absPower p P.sch n
  pos := pow_pos (Fact.out : p.Prime).pos n
  raw_x := Scheme.iterateFrobenius_rawMap ..
  raw_y := Scheme.iterateFrobenius_rawMap ..
  raw_w := Scheme.iterateFrobenius_rawMap ..
  raw_z := Scheme.iterateFrobenius_rawMap ..
  line_H := Scheme.iterateFrobenius_lineMap ..
  fix_point _ := rfl
  isFinite := P.π.iterateFrobenius_finite ..
  flat := P.π.iterateFrobenius_flat ..
  surjective := inferInstance
  radicial := inferInstance
  finrank x := by rw [← P.rdim x]; exact P.π.iterateFrobenius_finrank ..


open IsLocalRing

theorem Tilt.contractive_of_eq {r : ℕ} (T : P.Tilt r) (n : ℕ) (hn : 2 ≤ p ^ n)
    (g : P.X ⟶ P.X) (e : T.hom = absPower p P.sch n ≫ g) : T.Contractive := by
  intro x
  change Ideal.map (T.hom.mapOs x) (maximalIdeal _) ≤ maximalIdeal _ ^ 2
  rw [e, Scheme.Hom.comp_mapOs]
  refine Ideal.map_le_iff_le_comap.mpr ?_
  intro a ha
  have hb : g.mapOs x a ∈ maximalIdeal (P.X.Os x) :=
    fun h => ha ((isUnit_map_iff (g.mapOs x) _).mp h)
  change (absPower p P.sch n).mapOs x (g.mapOs x a) ∈ maximalIdeal (P.X.Os x) ^ 2
  have he : (absPower p P.sch n).mapOs x (g.mapOs x a) = g.mapOs x a ^ p ^ n :=
    Scheme.iterateFrobenius_stalkMap ..
  rw [he]
  exact Ideal.pow_le_pow_right hn (Ideal.pow_mem_pow hb _)

variable [FFAlg k]

private theorem high_point (b : BFlag.Mark d) :
    ∀ᶠ n in highly, (highFrob p P.sch n).hom (P.point b) = P.point b := by
  let X : SchFT k := { X := Sp k, π := 𝟙 _ }
  have h := highFrob_over p (X := X) (Y := P.sch) (P.split.σ b) (𝟙 _)
    ((P.split.σ_comp b).trans (Category.id_comp _).symm)
  filter_upwards [h] with n hn
  let x : Sp k := IsLocalRing.closedPoint k
  have he := congrArg (fun f : Sp k ⟶ P.X => f x) hn
  change P.split.σ b ((highFrob p X n).hom x) =
    (highFrob p P.sch n).hom (P.split.σ b x) at he
  exact he.symm.trans (congrArg (P.split.σ b) (Subsingleton.elim ..))


variable [PerfectField k] [Smooth P.π]

/-- Eventually our canonical germ of Frobenius gives a tilt. -/
theorem high_tilt :
    ∀ᶠ n in highly, ∃ T : P.Tilt (p^n),
      T.hom = (highFrob p P.sch n).hom ∧ T.Over ∧ T.Contractive := by
  obtain ⟨a,ha⟩ := P.rigid
  have := Spread.isFP_PSpace (Fin 3)
  have : IsFP P.π := {}
  filter_upwards [highFrob_absolute (p := p) (X := P.sch) a,
    eventually_all.mpr (P.high_point p),
    highFrob_absPower p P.sch,
    (tendsto_iterateFrobenius k p).eventually (OAI.NumberTheory.Transcendence.PeriodRelations.MotivicAction.cart P.π),
    highly_pos] with n he hpt habs sq hn
  rw [← Scheme.iterateFrobenius_Sp] at sq
  have eq : (highFrob p P.sch n).hom = sq.relFrob :=
    sq.hom_ext (habs.trans sq.relFrob_fst.symm)
      ((highFrob p P.sch n).over.trans sq.relFrob_snd.symm)
  obtain ⟨hx,hy,hw,hz,hH⟩ := ha _ _ he
  let A := P.absTilt p n
  let T : P.Tilt (p^n) :=
    { hom := (highFrob p P.sch n).hom
      pos := A.pos
      raw_x := hx.trans A.raw_x
      raw_y := hy.trans A.raw_y
      raw_w := hw.trans A.raw_w
      raw_z := hz.trans A.raw_z
      line_H := hH.trans A.line_H
      fix_point := hpt
      isFinite := by rw [eq]; infer_instance
      flat := by rw [eq]; infer_instance
      surjective := by rw [eq]; infer_instance
      radicial := by rw [eq]; infer_instance
      finrank := by intro x; rw [eq, sq.relFrob_finrank, P.rdim] }
  refine ⟨T, rfl, (highFrob p P.sch n).over, ?_⟩
  let g := OAI.NumberTheory.Transcendence.PeriodRelations.nudge P.π (iterateFrobenius k p n)
  have : IsIso g := sq.isIso_fst_of_isIso (by
    rw [Scheme.iterateFrobenius_Sp]
    have : PerfectRing k p := PerfectField.toPerfectRing _
    have : IsIso (CommRingCat.ofHom (iterateFrobenius k p n)) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr (iterateFrobeniusEquiv k p n).bijective
    unfold Sp.map; infer_instance)
  apply Tilt.contractive_of_eq P p T n _ (inv g)
  · rw [← cancel_mono g, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    exact habs
  · exact one_lt_pow₀ (Fact.out : p.Prime).one_lt hn.ne'

theorem high_board (hs : Smooth (P.ι 1 ≫ P.π)) :
    ∀ᶠ n in highly, ∃ B : Board k d (p^n), B.toPanel = P ∧
      B.Q.hom = (highFrob p B.toPanel.sch n).hom := by
  filter_upwards [P.high_tilt p, highly_pos] with n ht hn
  obtain ⟨T,hT,ho,hc⟩ := ht
  exact ⟨⟨P, inferInstance, hs, one_lt_pow₀ (Fact.out : p.Prime).one_lt hn.ne',
      ⟨p,n,Fact.out,inferInstance,rfl⟩, T, ho, hc⟩, rfl, hT⟩

end Panel
end OAI.AlgebraicGeometry.FunctionFieldBSD
