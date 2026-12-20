module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Freshness
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Anneal
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.TiltPenalty
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.FlagRules
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Places
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawWasserstein
import OAI.NumberTheory.BSD.RADCOM.C05.Geom.LinkFlag
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Map

namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Filter Topology

variable {W : Coh} [W.Strict]

section Tensor
variable [W.Metric] [W.TensorCompat]
    {v : ℕ → W.Place} (fresh : Pairwise fun i j => (v i).Coprime (v j))
include fresh

lemma tensor_fresh {X Y : W.G.Ob} {A B : W.C.Ob} (a : W.Bundle A) (b : W.Bundle B)
    {n : ℕ} {x : Fin n → X.Flag} {y : Fin n → Y.Flag}
    (hx : ∀ i, W.RFlag A (x i)) (hy : ∀ i, W.RFlag B (y i)) :
    ((W.D (A*B)).tilt (fun i => X.tensorFlag Y (x i) (y i))).slope =
      ((W.D A).tilt x).slope * ((W.D B).tilt y).slope := by
  induction n generalizing A B with
  | zero =>
    simp only [Deg.tilt_empty]
    exact TensorCompat.mul a b
  | succ n ih =>
    let z i := X.tensorFlag Y (x i) (y i)
    refine tendsto_nhds_unique_of_eventuallyEq
      (Anneal.limit z fresh ((hx 0).tensor (hy 0)))
      ((Anneal.limit x fresh (hx 0)).mul (Anneal.limit y fresh (hy 0))) ?_
    refine Eventually.of_forall fun l => ?_
    simp only [z, Anneal.walk_mul (hx 0) (hy 0)]
    have ca := Anneal.walk_comm (hx 0) v l.length l
    have cb := Anneal.walk_comm (hy 0) v l.length l
    exact ih ca.right cb.right (fun i => ca.rFlag (hx i.succ)) (fun i => cb.rFlag (hy i.succ))

lemma tilt_fresh [W.Dense] : W.TiltCompat :=
  TiltCompat.of_dense
    (fun A => {x | W.RFlag A x})
    (fun _ a => a.dense_rFlag rfl)
    (fun a b _ _ _ hx hy => tensor_fresh fresh a b hx hy)

end Tensor

variable {V : Coh} [V.Strict]

namespace Map

lemma infPlaces (F : W.Map V) (h : W.InfPlaces) : V.InfPlaces := by
  obtain ⟨v,fresh⟩ := h
  exact ⟨fun i => F.pushPlace (v i), fun _ _ ne =>
    (F.places_pushPlace _).coprime (F.places_pushPlace _) (fresh ne)⟩

variable [W.Metric] [V.Metric] (F : W.Map V) (fresh : W.InfPlaces)
    (hs : ∀ ⦃A⦄, W.Bundle A → V.slope (F.c.ob A) = W.slope A)
    {X : W.G.Ob} {A : W.C.Ob}
include fresh hs

lemma tilt_rational (a : W.Bundle A) {n : ℕ} {x : Fin n → X.Flag}
    (hx : ∀ i, W.RFlag A (x i)) :
    ((V.D (F.c.ob A)).tilt (fun i => F.g.flag X (x i))).slope =
      ((W.D A).tilt x).slope := by
  induction n generalizing A with
  | zero =>
    simp only [Deg.tilt_empty]
    exact hs a
  | succ n ih =>
    obtain ⟨v,fv⟩ := fresh
    have fw : Pairwise fun i j => (F.pushPlace (v i)).Coprime (F.pushPlace (v j)) :=
      fun _ _ ne => (F.places_pushPlace _).coprime (F.places_pushPlace _) (fv ne)
    let y i := F.g.flag X (x i)
    refine tendsto_nhds_unique_of_eventuallyEq
      (Anneal.limit y fw (F.rFlag (hx 0))) (Anneal.limit x fv (hx 0)) ?_
    refine Eventually.of_forall fun l => ?_
    simp only [y, Anneal.walk_map F (hx 0) (v := v) (fun i => F.places_pushPlace (v i))]
    have c := Anneal.walk_comm (hx 0) v l.length l
    exact ih c.right (fun i => c.rFlag (hx i.succ))

variable [W.Dense]

lemma tilt_all (a : W.Bundle A) {n : ℕ} (x : Fin n → (W.η.ob A).Flag) :
    ((V.D (F.c.ob A)).tilt (fun i => F.g.flag (W.η.ob A) (x i))).slope =
      ((W.D A).tilt x).slope := by
  have via := F.g.via_flag (Sheet.Map.Total.all (W.η.ob A))
  have c : Continuous (fun x : Fin n → (W.η.ob A).Flag => fun i =>
      F.g.flag (W.η.ob A) (x i)) :=
    continuous_pi fun i => via.continuous_map.comp' (continuous_apply i)
  refine congrFun (Continuous.ext_on
    (dense_pi Set.univ (fun _ _ => a.dense_rFlag rfl))
    (((F.bundle a).continuous_slope_tilt (F.eta_ob A)).comp' c)
    (a.continuous_slope_tilt rfl) ?_) x
  exact fun _ h => F.tilt_rational fresh hs a (fun i => h i trivial)

lemma P_fresh (a : W.Bundle A) {n : ℕ} (p : Pens (Fin n) W.G.Cut) (t : ℝ)
    (nn : p.Nonneg) (le : ∀ i, p.tgt i ≤ (W.η.ob A).full) :
    (V.D (F.c.ob A)).P (p.map F.g.cut) t = (W.D A).P p t := by
  have via := F.g.via_flag (Sheet.Map.Total.all (W.η.ob A))
  have nm : (p.map F.g.cut).Nonneg := nn
  rw [((F.bundle a).fullOn' (F.eta_ob A)).P_tilt nm, (a.fullOn' rfl).P_tilt nn,
      p.asFlags_map via.toVia le, F.tilt_all fresh hs a]

end Map

public theorem prove_freshness : Freshness where
  tilt h := by
    obtain ⟨_,h⟩ := h
    exact tilt_fresh h
  push := Map.infPlaces
  P_fin F h hs _ a := F.P_fresh h hs a

end OAI.NumberTheory.BSD.RADCOM.Coh
