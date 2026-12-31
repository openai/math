module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Shader.Inlay.Scene

/-!
# Lift a paid operator through a Teichmuller scalar
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Shader.Inlay

open Local
open scoped LiftChain
open Studio DC BKF

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {R : Type} [Ring R]
  {p : ℕ} [Fact p.Prime] {W : Warp R (Paint K)}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {V : Venue p W} {S : Shader p ι} {I J : Gap p} {w : ℤ}


namespace Scene

variable (s : Scene p W ι)
  {n : ℕ} {D D' : Paint K}

open Function

private lemma div_DC {X Y Z : DC R} (i : X ⟶d Y) (hi : Injective i.f) (f : Z ⟶d Y)
    (hf : ∀ z, ∃ x, i.f x = f.f z) :
    ∃ g : Z ⟶d X, ∀ z, i.f (g.f z) = f.f z := by
  choose h hh using hf
  let k : Z →ₗ[R] X := {
    toFun := h
    map_add' := fun x y => hi (by rw [map_add,hh,hh,hh,map_add])
    map_smul' := fun r x => hi (by rw [map_smul,hh,hh,map_smul]; rfl) }
  have e x : i.f (k x) = f.f x := hh x
  exact ⟨⟨k,fun x => hi (by rw [← i.d_f,e,e,f.d_f]),
    fun n x => hi (by rw [← i.p_f,e,e,f.p_f])⟩,e⟩

variable {a : TiltO p}

lemma injective_x (ha : a ≠ 0) (n D) :
    Injective (s.X n D (Light.teich a)).f :=
  (s.g.lxSpeed n).cap_injective (s.g.lxReg n) D a ha

lemma lift_x (ha : a ≠ 0) (small : tv a ≤ s.T * s.b) (n z) :
    ∃ x, (s.X n s.d' (Light.teich a)).f x = (s.up n).f z := by
  let t := s.T * s.b
  have ht : 0 ≤ t := (tv_nonneg a).trans small
  have hg : (W.F n).Guard (panes [s.V.tx] {s.V.cut} t) (s.V.tx t) :=
    (W.F n).guard_mem (Set.mem_insert ..) (map_nonneg _ ht)
  have h := (s.g.lxSpeed n).cap_image (s.g.lxReg n) ⊤ a ha ht
    (fun x _ => (mul_le_of_le_one_left (tv_nonneg a) x.h_le_one).trans small)
    (((W.F n).capUp _ _ s.le).f z) (by rw [Fabric.capEval_up]; exact hg.zero _ s.pay _)
  rw [Sector.ind_top,map_one] at h
  exact h

lemma factor (ha : a ≠ 0) (small : tv a ≤ s.T * s.b) :
    ∃ g : s.Map, ∀ n z,
      (s.X n s.d' (Light.teich a)).f ((g.f n).f z) = (s.up n).f z := by
  let f := s.V.towerUp s.le
  choose k hk using fun n => div_DC _ (s.injective_x ha n s.d') (f.f n) (s.lift_x ha small n)
  refine ⟨⟨k,?_⟩,hk⟩
  intro n m nm z
  apply s.injective_x ha n s.d'
  rw [X,← s.down]
  change ((s.V.towerCap _).down nm).f ((s.X m _ _).f _) = (s.X n _ _).f _
  rw [hk,hk,f.down_f]

end Scene
end OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Shader.Inlay
