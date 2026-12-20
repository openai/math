module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.UniformRankGap.Level
public import OAI.NumberTheory.Transcendence.Deep.Et.LocalSpec
import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Tilt
import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.LiftRoot
import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.LiftGerb

/-!
# Rigidity of a level

Being killed by an invertible level guarantees unique transport as cochains
under universal homeomorphisms. Thus one level can accompany pushes of
arbitrary size. Also its strict triviality along D implies the same on the
thickenings.
-/

@[expose] public section
open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Board.Level

variable {k : Type} [Field k] {d q : ℕ} {B : Board k d q}

structure Transport (L : B.Level) (f : B.X ⟶ B.X) (L' : B.Level) : Prop where
  g : f.gerbMap L'.g = L.g
  c : f.tlMap L'.c = L.c

lemma Transport.bad {L L' : B.Level} {f : B.X ⟶ B.X} [IsDominant f]
    (h : L.Transport f L') {x : ℤ} (hx : L.Bad x) : L'.Bad x := by
  have := B.surface.integral
  intro he
  have he' := he.pull f
  rw [map_zpow, h.g] at he'
  exact hx he'

variable (L : B.Level)

lemma N_unit {Y : Scheme.{0}} (f : Y ⟶ Sp k) : IsUnit (L.N : Γ(Y, ⊤)) := by
  rw [← map_natCast f.appTop.hom, ← map_natCast (Sp.global (R := k))]
  exact (L.nz.isUnit.map _).map _

variable [EtIntegralBC.{1}]

lemma g_thick (m : ℕ) : (B.ι m).gerbMap L.g = 1 := by
  rcases le_total 1 m with h | h
  · have := Panel.Tilt.thickIncl_surjective B.toPanel h Nat.zero_lt_one
    refine (B.X.thickIncl B.F.x h).gerbMap_root_inj (L.N_unit (B.ι m ≫ B.π)) ?_ ?_
    · rw [← map_pow, L.g_pow, map_one, one_pow]
    · rw [← Scheme.Hom.gerbMap_comp, Scheme.cutIncl_ι, L.g_D, map_one]
  · have e : B.X.thickIncl B.F.x h ≫ B.ι 1 = B.ι m := Scheme.cutIncl_ι ..
    rw [← e, Scheme.Hom.gerbMap_comp, L.g_D, map_one]

lemma c_thick (m : ℕ) : (B.ι m).tlMap L.c = 1 := by
  rcases le_total 1 m with h | h
  · have := Panel.Tilt.thickIncl_surjective B.toPanel h Nat.zero_lt_one
    refine (B.X.thickIncl B.F.x h).tlMap_root_inj (L.N_unit (B.ι m ≫ B.π)) ?_ ?_
    · rw [← map_pow, L.c_pow, map_one, one_pow]
    · rw [← Scheme.Hom.tlMap_comp, Scheme.cutIncl_ι, L.c_D, map_one]
  · have e : B.X.thickIncl B.F.x h ≫ B.ι 1 = B.ι m := Scheme.cutIncl_ι ..
    rw [← e, Scheme.Hom.tlMap_comp, L.c_D, map_one]

lemma exists_transport {r : ℕ} (T : B.Tilt r)
    (comm : T.hom ≫ B.Q.hom = B.Q.hom ≫ T.hom) :
    ∃ L' : B.Level, L.Transport T.hom L' := by
  have hu := L.N_unit B.π
  obtain ⟨g,hg,tg⟩ := T.hom.gerbMap_lift_root (g := 1) (h := L.g) hu
    (by rw [map_one, L.g_pow])
  obtain ⟨c,hc,tc⟩ := T.hom.tlMap_lift_root (L := 1) (T := L.c) hu
    (by rw [map_one, L.c_pow])
  have := T.onD_surjective (m := 1) (n := 1) (Nat.le_mul_of_pos_left _ T.pos) Nat.zero_lt_one
  have hv := L.N_unit (B.ι 1 ≫ B.π)
  refine ⟨⟨L.N,L.nz,g,hg,?_,c,hc,?_,?_⟩,tg,tc⟩
  · refine (T.selfD 1).gerbMap_root_inj hv ?_ ?_
    · rw [← map_pow, hg, map_one, one_pow]
    · rw [← Scheme.Hom.gerbMap_comp, T.onD_ι, Scheme.Hom.gerbMap_comp, tg, L.g_D, map_one]
  · refine (T.selfD 1).tlMap_root_inj hv ?_ ?_
    · rw [← map_pow, hc, map_one, one_pow]
    · rw [← Scheme.Hom.tlMap_comp, T.onD_ι, Scheme.Hom.tlMap_comp, tc, L.c_D, map_one]
  · refine T.hom.gerbMap_root_inj hu ?_ ?_
    · rw [← map_pow, hc, map_one, div_pow, pow_right_comm, ← map_pow, hg, one_pow, map_one, div_one]
    · rw [← Scheme.Hom.curv_tlMap, tc, L.curv, map_div, map_pow, ← Scheme.Hom.gerbMap_comp T.hom,
        comm, Scheme.Hom.gerbMap_comp, tg]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Board.Level
