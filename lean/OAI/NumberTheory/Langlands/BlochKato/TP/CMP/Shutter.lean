module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Render
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Reel

/-!
# Reel: evaluating packets in compact geometric cochains
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

open GroupTheory.Langlands

noncomputable section
open DC Function Finset

open Album Album.Library
open scoped ENNReal Classical

open GC (Row)
variable {S : Finset VPlace}

set_option backward.isDefEq.respectTransparency.types false in
lemma Coat.factor (A : Coat S) {g k} (eq : GS.pi S g = GS.pi S k) :
    A.dye g = A.dye k := by
  let : TopologicalSpace (AddMonoid.End A.M) := ⊥
  let : DiscreteTopology (AddMonoid.End A.M) := ⟨rfl⟩
  let g₀ : AbsGal ℚ → AddMonoid.End A.M := A.dye
  have h₀ : IsLocallyConstant g₀ := A.good.locallyConstant
  let f : AbsGal ℚ →ₜ* AddMonoid.End A.M := {
    toFun := g₀
    map_one' := AddMonoidHom.ext A.good.one
    map_mul' := fun g h => AddMonoidHom.ext (A.good.mul g h)
    continuous_toFun := h₀.continuous }
  let f' := GS.lift S f (fun q h τ t => AddMonoidHom.ext (A.good.unram q h τ t))
  change f g = f k
  simpa [f'] using congrArg f' eq

namespace Venue

variable {E : Point} {W : Nominal E.R} {B : Album W}
variable {h : ℝ}
variable (V : Venue B) (c : Scene S h)
variable (A : Coat S)

def shoot (n : ℕ) : Packets W A n →ₗ[E.R] V.geo c A :=
  ∑ v, (V.pay c A v).f ∘ₗ V.render A h v n ∘ₗ LinearMap.proj v

variable {n : ℕ}

lemma shoot_apply (f : Packets W A n) :
    V.shoot c A n f = ∑ v, (V.pay c A v).f (V.render A h v n (f v)) :=
  LinearMap.sum_apply ..

lemma shoot_p (f : Packets W A n) :
    (V.geo c A).p (n+1) (V.shoot c A n f) = V.shoot c A n f := by
  rw [shoot_apply, map_sum]
  exact sum_congr rfl (fun _ _ => Hom.homog _ (V.render_p A h _))

lemma shoot_d (f : Packets W A n) :
    (V.geo c A).d (V.shoot c A n f) = V.shoot c A (n+1) (Packets.d f) := by
  rw [shoot_apply, map_sum, shoot_apply]
  exact sum_congr rfl (fun _ _ => by rw [Hom.d_f, render_d, Packets.d_apply])

lemma shoot_single (v : ↥S) (f : packet W A.dye v n) :
    V.shoot c A n (Packets.single A v f) = (V.pay c A v).f (V.render A h v n f) := by
  rw [shoot_apply, sum_eq_single v, Packets.single_self]
  · exact fun u _ ne => by rw [Packets.single_other ne, map_zero, map_zero]
  · simp

lemma red_shoot {k} (c' : Scene S k) (le : h ≤ k) (f : Packets W A n) :
    (V.red c A c' le).f (V.shoot c' A n f) = V.shoot c A n f := by
  rw [shoot_apply, map_sum, shoot_apply]
  exact sum_congr rfl (fun _ _ => by rw [red_pay, redL_render])

lemma read_shoot {s : Finset ℕ} (f : Packets W A n) {D : ShortFan h}
    (sub : s ⊆ D.val.face) (size : s.card = n+1) :
    (V.core c A).read Set.univ D s (V.shoot c A n f) =
      (B.curve A.M D.val.test).mkP S _ (fun v => rawValue B A (f v) D s) := by
  rw [shoot_apply, map_sum]
  let t : ∀ v : ↥S, (B.curve A.M D.val.test).L v := fun v => rawValue B A (f v) D s
  change _ = (B.curve _ _).mkP S _ t
  rw [← univ_sum_single t, map_sum]
  refine sum_congr rfl (fun v _ => ?_)
  rw [read_pay, V.read_render A _ sub size]
  rfl

lemma natural (A' : Coat S) (g : A.M →+ A'.M) (hg) (f : Packets W A n) :
    (V.map c A A' g hg).f (V.shoot c A n f) =
      V.shoot c A' n (Packets.map V.exact g hg f) := by
  apply Sys.read_homogeneous _ ((V.map c A A' g hg).homog (V.shoot_p c A f)) (V.shoot_p c A' _)
  intro s _ card D sub
  have size : s.card = n+1 := by omega
  rw [read_map, V.read_shoot c A _ sub size, V.read_shoot c A' _ sub size, V.lib.mapP_mk]
  congr 1
  funext v
  apply Shows.unique _ V.lib.toBasic (V.shows_rawValue A' _ sub size)
  intro k
  refine (V.lib.at_map g (V.shows_rawValue A (f v) sub size k)).trans ?_
  have eq t : g.comp (A.dye t) = (A'.dye t).comp g := AddMonoidHom.ext (hg t)
  rw [V.lib.map_nomL, wireValue, wireValue, ← V.exact.comp, eq, V.exact.comp]
  exact at_refl _

lemma kills (f : Packets W A n) (hf : f.Global) : V.shoot c A n f = 0 := by
  obtain ⟨z,lc,eq,factor,all⟩ := hf
  apply Sys.read_homogeneous _ (V.shoot_p c A f) (map_zero _)
  intro s _ card D sub
  have size : s.card = n+1 := by omega
  rw [V.read_shoot c A f sub size, map_zero, Curve.mkP_zero]

  have glob : OverGlob S D.val.face (imageVal A z D.val.root s) := by
    refine ⟨over_imageVal A lc sub size, fun g k =>
      V.imageVal_mul A z _ _ g k (eq k⁻¹), ?_⟩
    intro g g' e
    unfold imageVal
    rw [A.factor (e D.val.root)]
    congr 1
    apply factor
    simp only [faceRow_map, map_inv, e]
  obtain ⟨x,hx,showing⟩ := V.sky.glob D.val.test _ c D.property glob
  refine ⟨x,hx,fun v => (showing v).unique V.lib.toBasic ?_⟩
  rw [← all v]
  exact V.shows_rawValue A (f v) sub size

abbrev point (h : ℝ) (i : ℕ) : ShortFan h :=
  ⟨Fan.vertex i, by simp [Fan.Short, Fan.leaves, Fan.vertex]⟩

lemma faith (f : Packets W A 0) (hf : V.shoot c A 0 f = 0) : f.Global := by
  let D := point h 0
  have sub : {0} ⊆ D.val.face := le_rfl
  have size : ({0} : Finset ℕ).card = 0+1 := rfl
  have e := (V.read_shoot c A f sub size).symm
  rw [hf, map_zero] at e
  obtain ⟨x,hx,eq⟩ := Curve.mkP_zero.mp e
  have mem : x ∈ (B.nom A.M D.val.test).range := by
    have z : (B.nom A.M D.val.test).range = (B.fil A.M D.val.test).reg 0 :=
      (V.lib.vertex_nom _ 0).2
    rw [z, Curve.Fil.mem_reg]
    intro v
    by_cases hv : v ∈ S
    · let u : ↥S := ⟨v,hv⟩
      change (B.curve _ D.val.test).ev u x ∈ _
      rw [eq]
      exact V.sky.tail_vertex 0 u _ (V.wire_overLoc A (f u) sub size)
    · exact (Curve.Fil.mem_mer _).mp hx v hv
  obtain ⟨t,rfl⟩ := mem
  have val (v : ↥S) (g) : (f v).val (g,()) = W.map (A.dye g) t := by
    have sh := V.shows_rawValue A (f v) sub size (fun _ => g⁻¹)
    rw [← eq, wireValue, faceRow_singleton] at sh
    have z : t = W.map (A.dye g⁻¹) ((f v).val (g,())) := by
      simp only [inv_inv] at sh
      exact V.sky.vertex_at (r := 0) sh
    rw [z, ← V.act_mul, mul_inv_cancel, V.act_one]
  refine ⟨fun y => W.map (A.dye y.1) t,
    (A.good.locallyConstant.comp_continuous continuous_fst).comp (fun z => W.map z t),
    fun g y => V.act_mul A g y.1 t, ?_, fun v => funext fun y => val v y.1⟩
  intro x y p
  have d : GS.pi S x.1 = GS.pi S y.1 := congrArg Prod.fst p
  dsimp only
  rw [A.factor d]

abbrev reel [SysAPI] : Reel W S where
  geo := V.geo c
  map {A B} := V.map c A B
  shoot := V.shoot c
  zero A := (V.core c A).van_zero Set.univ
  id := V.map_id c
  comp {A B C} := V.map_comp c A B C
  short {A B C} := V.map_short c A B C
  p A _ := V.shoot_p c A
  d A _ := V.shoot_d c A
  natural _ {A B} g hg _ := V.natural c A B g hg
  kills A _ := V.kills c A
  faith := V.faith c

end Venue

end
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
