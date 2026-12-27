module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord.Mates
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.EB.Bill
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Tau
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Cash

/-!
# Price at home equals integral determinant
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.EB

open Common Common.Hodge

variable {p : Nat.Primes} {V : CRep ℚ_[p] (Gp p)} [IsModuleTopology ℚ_[p] V]

open Module
variable {c : Coord V} {hc : c.Integral} {s : Seed hc} {L : V.ZLattice p}
variable {ι : Type} [Fintype ι]

namespace Home

open Function

/-- Recognizing a unit lattice. -/
structure Ball {X Y : Type} [Norm Y] (f : X → Y) : Prop where
  inj : Injective f
  norm x : ‖f x‖ ≤ 1
  hit {y} : ‖y‖ ≤ 1 → ∃ x, f x = y

local notation "R" => ℤ_[p]
local notation "K" => ℚ_[p]
local notation "σ" => algebraMap ℤ_[p] ℚ_[p]
local notation "E" => c.et 0 (zeroBound p)
local notation "A" => L.T.liveTrio

variable (L c) in
def j : CRep.SHom σ L.T E := L.inc.post c.etIso.hom

lemma coeff_ball (I : Type) [Fintype I] :
    Ball (coeff σ : (I → R) →ₛₗ[σ] (I → K)) where
  inj _ _ e := funext fun i => Subtype.ext (congrFun e i)
  norm x := (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i => (x i).2)
  hit h := ⟨fun i => ⟨_,(norm_le_pi_norm _ i).trans h⟩, rfl⟩

variable (h : c.Mates L) (a : Model s (zeroBound p))

include h

lemma cot (n) : Ball ((j c L).cw n) where
  inj _ _ e := ContinuousMap.ext fun g =>
    L.injective (c.b.equivFun.injective (congrArg (· g) e))
  norm x := boundC zero_le_one fun g i => h.repr_le (x g) i
  hit {y} hy := by
    let f := fun g i => (⟨_, (coeC y g i).trans hy⟩ : R)
    have hf : Continuous f := continuous_pi (fun i =>
      ((continuous_apply i).comp y.continuous).subtype_mk _)
    exact ⟨⟨_, (IsModuleTopology.continuous_of_linearMap h.chart.symm.toLinearMap).comp hf⟩,
      ContinuousMap.ext fun g =>
        congrArg (coeff σ) (h.chart.apply_symm_apply (f g))⟩

lemma one : Ball (j c L).live.f1 := cot h 1

lemma two : Ball (j c L).live.f2 where
  inj _ _ e := Subtype.ext ((cot h 2).inj (congrArg Subtype.val e))
  norm y := (cot h 2).norm y
  hit {z} hz := by
    obtain ⟨y,ey⟩ := (cot h 2).hit (show ‖z.val‖ ≤ 1 from hz)
    have hy : L.T.d 2 y = 0 := (cot h 3).inj (by rw [← CRep.SHom.d_cw, ey, map_zero]; exact z.2)
    exact ⟨⟨y,hy⟩, Subtype.ext ey⟩

/-- Integral shadow of the model. -/
lemma exists_score : ∃ b : Score A s.S s.J, b.Matches a.score (j c L).live := by
  let f := (j c L).live
  let e : (A).X1 →ₗ[R] (s.S → R) := {
    toFun := fun x i => h.chart (x (s.pt i).1) (s.pt i).2
    map_add' x y := funext fun i => congrFun (map_add h.chart ..) _
    map_smul' r x := funext fun i => congrFun (map_smul h.chart ..) _ }
  choose y hy using fun i => (two h).hit (a.y_le i)
  let Y := columns («R» := R) y
  have hY t : f.f2 (Y t) = a.Y (coeff σ t) := by
    rw [show Y = columns y from rfl, columns_apply, map_sum, Model.Y, columns_apply]
    exact Finset.sum_congr rfl fun _ _ => by rw [map_smulₛₗ, hy, coeff_app]
  let ι₀ := Prod.map f.f1 (coeff (S := s.J) σ)
  let ι₁ := Prod.map f.f2 (coeff (S := s.S) σ)
  have comm z : ι₁ (system e Y z) = a.loom (ι₀ z) := Prod.ext (by
    change f.f2 ((A).d1 _ - Y _) = _
    rw [map_sub, hY, ← f.comm1]; rfl) rfl
  refine ⟨⟨e,Y,?_,?_⟩, (fun _ => rfl), hY⟩
  · intro z z' eq
    have ez := a.loom_injective ((comm z).symm.trans (by rw [eq, comm]))
    exact Prod.ext ((one h).inj (congrArg Prod.fst ez)) ((coeff_ball _).inj (congrArg Prod.snd ez))
  · intro z
    obtain ⟨⟨x,t⟩,hz,bz⟩ := a.loom_lift (ι₁ z)
    have bz' : ‖(x,t)‖ ≤ 1 := bz.trans (max_le ((two h).norm _) ((coeff_ball _).norm _))
    obtain ⟨x,rfl⟩ := (one h).hit ((le_max_left ‖x‖ _).trans bz')
    obtain ⟨t,rfl⟩ := (coeff_ball _).hit ((le_max_right _ ‖t‖).trans bz')
    have ez := (comm (x,t)).trans hz
    exact ⟨(x,t), Prod.ext ((two h).inj (congrArg Prod.fst ez)) ((coeff_ball _).inj (congrArg Prod.snd ez))⟩

omit h in
lemma basis_coeff (I : Type) [Fintype I] :
    InTune (Pi.basisFun R I) (Pi.basisFun K I) (coeff σ) := by
  classical
  intro i; ext j
  change σ ((Pi.basisFun R I).repr ((Pi.basisFun R I) i) j) =
    (Pi.basisFun K I).repr ((Pi.basisFun K I) i) j
  rw [Basis.repr_self_apply, Basis.repr_self_apply]
  split <;> simp

lemma exists_music :
    ∃ (m : Music R s.tracks) (g : Music.Map σ m a.music) (b : Trio.Hom m.C A),
      b.Quasi ∧ a.play.comp g.m = (j c L).live.comp b := by
  obtain ⟨b,hb⟩ := exists_score h a
  let m : Music R s.tracks := {
    C := b.trio
    b0 := Basis.ofEquivFun (L.T.to0.symm.trans h.chart)
    b1 := Pi.basisFun _ _
    b2 := Pi.basisFun _ _ }
  refine ⟨m,⟨hb.map,?_,basis_coeff _,basis_coeff _⟩, b.play, b.quasi,hb.comm⟩
  intro i
  apply a.music.b0.repr.injective
  refine Finsupp.ext fun i' => ?_
  change σ (m.b0.repr (m.b0 i) i') = _
  rw [Basis.repr_self_apply, Basis.repr_self_apply]
  split <;> simp

end Home

public lemma origin (a : Model s (zeroBound p)) (hL : c.Mates L)
    (h : (c.et 0 (zeroBound p)).liveTrio.Pure)
    (u : Basis ι ℚ_[p] V.H1) :
    a.bill (u.map c.etHere) = (L.tau u : ℝ) := by
  obtain ⟨m,g,b,hb,comm⟩ := Home.exists_music hL a
  let x := a.frame (u.map c.etHere)
  let e := (LinearEquiv.ofBijective b.h1 hb.bij1).trans L.T.liveH1
  let v := (a.eqv.trans c.etHere.symm).toLinearMap
  have sq z : L.inc.H1 (e z) = v (g.m.h1 z) := by
    apply c.etHere.injective
    have hz := congrArg (fun f => f.h1 z) comm
    dsimp only at hz
    rw [Trio.Map.comp_h1, Trio.Map.comp_h1] at hz
    change _ = c.etHere (c.etHere.symm (a.play.h1 (g.m.h1 z)))
    rw [LinearEquiv.apply_symm_apply, hz]
    apply (CRep.liveH1 _).injective
    rw [c.live_etHere, CRep.SHom.live_H1, Home.j, CRep.SHom.post_H1]
    rfl
  have ex : v ∘ x = ⇑u := funext fun i => by
    change c.etHere.symm (a.eqv (a.frame _ i)) = _
    rw [a.eqv_frame, Basis.map_apply, LinearEquiv.symm_apply_apply]
  have := m.finiteH1
  have we := (ZWeight.based g.lattice_H1 x).weight_transport e v sq (ex.symm ▸ u.linearIndependent)
  have al := alog_congr p ((LinearEquiv.ofBijective b.h2 hb.bij2).trans L.T.liveH2).toEquiv
  rw [ex] at we
  rw [Model.bill, g.lattice_price (a.pure_iff.mpr h), al, CRep.ZLattice.tau, we,
    Int.cast_sub, Int.cast_natCast]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.EB
