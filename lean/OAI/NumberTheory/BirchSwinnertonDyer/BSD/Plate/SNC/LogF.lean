module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SNC.Spiral
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.ToScene
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GlobF

/-!
# Smooth log theory
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

namespace SNC

open BSD.Common CategoryTheory Filter Set _root_.Topology Topology
open scoped BSD.Common.Analytic

variable {R : Type} [CommRing R] (K : SNC R) (r : R →+* ℂ)
  {L : SNC R} {x : K.X.space.pt r} {y : K.U.space.pt r}

/-- Global smooth log forms, directly over the base ring. -/
def coil : (K.air r).dR.Sub where
  carrier := {a | ∀ x, K.Spiral r x a.val}
  zero_mem' := K.spiral_zero r
  add_mem' ha hb := fun x => (ha x).add (hb x)
  neg_mem' ha := fun x => (ha x).neg
  part_mem' _ ha p := fun x => (ha x).part p
  d_mem' _ ha := fun x => (ha x).d

instance : (K.coil r).Linear ℂ where
  smul_mem z _ h x := (h x).smul z

/-- `F` by log forms and High. Direct version. -/
def directF (p : ℤ) : (K.air r).dR.Sub := (K.air r).dRF p ⊓ K.coil r

instance (p) : (K.directF r p).Linear ℂ := by unfold directF; infer_instance

abbrev Hom.airPull {K : SNC R} (u : K ⟶ L) :=
  (K.air r).dRPull _ (u.gust_smooth r)

variable {p q : ℤ}

section
variable {a b : (K.air r).dR}

theorem mem_coil : a ∈ K.coil r ↔ ∀ x, K.Spiral r x a.val := Iff.rfl

theorem mem_directF : a ∈ K.directF r p ↔
    (K.air r).High p a.val ∧ ∀ x, K.Spiral r x a.val := Iff.rfl

theorem directF_anti : Antitone (K.directF r) :=
  fun _ _ h => inf_le_inf_right _ ((K.air r).dRF_anti h)

theorem directF_nonpos (h : p ≤ 0) : K.directF r p = K.coil r := by
  rw [directF,(K.air r).dRF_top h,top_inf_eq]

theorem directF_one (h : p ≤ 0) : 1 ∈ K.directF r p := by
  rw [K.directF_nonpos r h]
  exact K.spiral_one r

theorem directF_mul (ha : a ∈ K.directF r p) (hb : b ∈ K.directF r q) :
    a*b ∈ K.directF r (p+q) :=
  ⟨(K.air r).dRF_mul ha.1 hb.1,fun x => (ha.2 x).mul (hb.2 x)⟩

theorem coil_interior (h : Function.Surjective (K.rise r)) : K.coil r = ⊤ :=
  top_unique fun a _ x => by
    obtain ⟨y,rfl⟩ := h x
    exact (K.spiral_interior r).mpr ((K.air r).dR_good a y)

theorem directF_interior (h : Function.Surjective (K.rise r)) :
    K.directF r = (K.air r).dRF :=
  funext fun _ => by rw [directF,K.coil_interior r h,inf_top_eq]

end

variable {K} in
theorem directF_pull (u : K ⟶ L) {a} (ha : a ∈ L.directF r p) :
    u.airPull r a ∈ K.directF r p :=
  ⟨(K.air r).dRF_pull _ (u.gust_hol r) ha.1,fun x => Spiral.pull u (ha.2 (u.roof r x))⟩

/-- Analytic interior. -/
abbrev airway := inside R ⋙ QP.toScene r
abbrev wind := airway r ⋙ SceneCat.forget

/-- Theory of global smooth forms on the interior. -/
abbrev Air := Glob.pre (wind r)
abbrev airCup := Glob.cup.pre (wind r)

/-- Logarithmic step on global forms. For mixed Hodge structure comparison,
evaluate on *complex* pairs with identity complex embedding.
-/
@[instance_reducible]
def LogF (p : ℤ) : (Air r).Sub where
  obj K := K.directF r p
  pull_mem u := directF_pull r u

theorem logF_obj (p) : (LogF r p).obj K = K.directF r p := rfl

instance (p) : (LogF r p).Linear ℂ where
  obj K := inferInstanceAs ((K.directF r p).Linear ℂ)

theorem logF_anti : Antitone (LogF r) :=
  fun _ _ h K => K.directF_anti r h

theorem logF_cup (p q) :
    (airCup r).Respects (LogF r p) (LogF r q) (LogF r (p+q)) :=
  fun K _ ha _ hb => K.directF_mul r ha hb

theorem directF_le (p) : K.directF r p ≤ (K.air r).dRF p := inf_le_left

theorem directF_le_tail (p) : K.directF r p ≤ (K.air r).dR.tail p :=
  (K.directF_le r p).trans ((K.air r).dRF_le_tail p)

theorem holo_of_directF {p} {a : (K.air r).dR} (h : a ∈ K.directF r p)
    (da : (K.air r).dR.Deg p a) (ca : (K.air r).dR.Cycle a) (y) :
    (K.air r).Holo a.val y :=
  (K.air r).holo_of_dRF h.1 da ca y

theorem logF_le (p) :
    LogF r p ≤ (Glob.F p).pre (airway r) :=
  fun K => K.directF_le r p

variable (D : Dia (SNC R))

theorem logF_eval_le (p) :
    (LogF r p).eval D ≤ (Glob.F p).eval (D.map (airway r)) :=
  Theory.Sub.eval_mono D (logF_le r p)

theorem logF_eval_le_tail (p) (h : ∀ i, 0 ≤ D.deg i) :
    (LogF r p).eval D ≤ (D.eval (Air r)).tail p :=
  (logF_eval_le r D p).trans (Glob.F.eval_le_tail (D.map (airway r)) p h)

end SNC

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
