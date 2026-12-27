module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Pollen.Cusp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Petal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.MotionOne

/-!
# Tube samples at the two expansion points

On large compact sets we have maps into fibers compatible with
the volume and with marked cohomology.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Pollen

open Plate Sing Ad.Door Common.TruncPath Filter _root_.Topology Topology TopologicalSpace
open scoped Common.Analytic

variable {B : Latch} {d : ℕ}

/-- A compact restriction sampling both a cohomology class
and the volume. Later the input class `v` will itself be the volume class. -/
def Sample {Z : Type} [TopologicalSpace Z] (M : Stage Z) (α : M.Form)
    (K : Set Z) (f : Z → ℂ) {p : Specimen d ℂ} (h : p.Good)
    (v : Betti h.space ℂ) (y : Betti Z ℂ) : Prop :=
  ∃ U : Opens Z, K ⊆ U ∧ ∃ (g : U → h.space) (hg : (M.cut U).Smooth h.stage g),
    bPull continuous_subtype_val ℂ y = bPull hg.continuous ℂ v ∧
    ∀ x : U, (M.cut U).pull h.stage g h.volume x = f x • α x

namespace Aux

abbrev axis (B : Latch) : Param B.R B.U :=
  Param.of B.minus.atPoint B.minus.continuous_atPoint_apply

variable (F : Flower B d)

abbrev mid := F.spec B.one
abbrev cone := X (mid F)
abbrev floor := (mid F).Tstage

abbrev vol := (mid F).mist

def reflect : Betti (F.spec_good B.one).space ℂ →ₗ[ℂ] Betti (cone F) ℂ :=
  (bPull_linear ((F.spec_good B.one).cover.pt (.id ℂ)).hom.continuous ℂ ℂ).map

def multiplier (z : ℂ) (x : cone F) :=
  branch ((window F.blue (const (mid F)) (coord (mid F)) 1).eval₂
    ((mid F).T.space.eval x) z)

def visit (U : Opens (cone F)) (t : B.U) (x : U) : (F.spec_good t).space :=
  (F.spec t).launch (mid F) x

variable {F} {U : Opens (cone F)} {t : B.U}

lemma visit_smooth (hn : ∀ x : U, InView (mid F) F t x) :
    ((floor F).cut U).Smooth (F.spec_good t).stage (visit F U t) :=
  fun x => ((floor F).smooth_cut U x).trans
    ((F.spec_good t).launch_hol (mid F) (hn x)).smooth

lemma visit_volume (hn : ∀ x : U, InView (mid F) F t x)
    (z : ℂ) (ht : t.val = 1+z) (x : U) :
    ((floor F).cut U).pull (F.spec_good t).stage (visit F U t) (F.spec_good t).volume x =
      multiplier F z x • vol F x := by
  rw [multiplier, eval _ _ _ _ _ ht, branch, ← pale_inv]
  exact (congrFun ((floor F).pull_fromCut ..) x).trans
    ((F.spec_good t).launch_volume (mid F) x (hn x))

lemma reflect_pull (hc : Continuous (visit F U B.one))
    (v : Betti (F.spec_good B.one).space ℂ) :
    bPull continuous_subtype_val ℂ (reflect F v) = bPull hc ℂ v := by
  change bPull _ ℂ (bPull ((F.spec_good B.one).cover.pt (.id ℂ)).hom.continuous ℂ v) = _
  rw [bPull_bPull]
  apply DFunLike.congr_fun _ v
  exact bPull_congr _ _ _ fun x => ((F.spec_good B.one).launch_self x.val).symm

lemma visit_total (g : Path B.one t)
    (hn : ∀ s, ∀ x : U, InView (mid F) F (g s) x) :
    Continuous (Y := F.Y.total (axis B))
      (fun sx : unitInterval × U => ⟨g sx.1, visit F U (g sx.1) sx.2⟩) :=
  F.work.continuous_launch (axis B) (mid F) (g.continuous.comp continuous_fst)
    (continuous_subtype_val.comp continuous_snd) (fun sx => hn sx.1 sx.2)

lemma sample_step (h : F.Y.Threaded (axis B))
    (g : Path B.one t) (hn : ∀ s, ∀ x : U, InView (mid F) F (g s) x)
    (z : ℂ) (ht : t.val = 1+z) {K : Set (cone F)} (hK : K ⊆ U)
    (v : Betti (F.spec_good B.one).space ℂ) :
    Sample (floor F) (vol F) K (multiplier F z) (F.spec_good t)
      (F.Y.motion (axis B) ℂ g v) (reflect F v) := by
  have hnt : ∀ x : U, InView (mid F) F t x := g.target ▸ hn 1
  have hn1 : ∀ x : U, InView (mid F) F B.one x := g.source ▸ hn 0
  refine ⟨_, hK, _, visit_smooth hnt, (reflect_pull (visit_smooth hn1).continuous v).trans ?_,
    visit_volume hnt z ht⟩
  exact (h.motion_vary ℂ g (visit F U) (visit_smooth hn1).continuous
    (visit_smooth hnt).continuous (visit_total g hn) v).symm

theorem sample_near (h : F.Y.Threaded (axis B))
    {b : B.U} (a : Arc b B.one) {V : Type}
    (ev : ∀ {t : B.U}, Arc b t → V → Betti (F.spec_good t).space ℂ)
    (move : ∀ {t : B.U} (g : Path B.one t) v,
      F.Y.motion (axis B) ℂ g (ev a v) = ev (a.trans (.mk g)) v)
    {K : Set (cone F)} (hk : IsCompact K) :
    ∀ᶠ z : ℂ in 𝓝 0, ∀ v,
      Sample (floor F) (vol F) K (multiplier F z)
        (F.spec_good (auxGerm a z).proj)
        (ev (auxGerm a z).q v) (reflect F (ev a v)) := by
  obtain ⟨U, hK, near⟩ := tube_near (mid F) F rfl a hk
  filter_upwards [near] with z hz v
  obtain ⟨t, g, ht, he, hn⟩ := hz
  rw [he]
  simpa only [move] using! sample_step h g hn z ht hK (ev a v)

end Aux

namespace Cusp

abbrev floor (b : BaseLeaf d Qbar) :=
  ((U b.g).scene qbarComplex.toRingHom).toStage

/-- Reference form dx / σ on the open. -/
def vol (b : BaseLeaf d Qbar) : (floor b).Form :=
  fun x => (U b.g).space.eval x (U.inv b.g) • Rim.vol (floor b) (fun y => y.val) x

def multiplier (b : BaseLeaf d Qbar) (p : Blueprint d Qbar) (z : ℂ) (x : X b) :=
  branch ((base b p).eval₂ ((U b.g).space.eval x) z)

variable {F : Flower B d} {σ : BaseLeaf d B.K} {h : F.Splits σ} {R : ℝ}

abbrev lift (σ : BaseLeaf d B.K) := σ.bc B.K.val.toRingHom

private lemma floor_eq :
    floor (lift σ) = (Flower.Splits.Flask.ground σ).toStage := rfl

private lemma product (t : B.U) (x : X (lift σ)) :
    multiplier (lift σ) F.blue t x *
        (U (lift σ).g).space.eval x (U.inv (lift σ).g) =
    let g := (σ.bc B.σ).g.eval x.val
    (g * pale ((F.spec t).q.eval x.val / g ^ 2))⁻¹ := by
  rw [multiplier, eval, branch, ← pale_inv, U.eval_inv,
    Ring.inverse_eq_inv, ← mul_inv_rev]
  rfl

lemma tube_sample (f : h.Flask R) {K : Set (X (lift σ))} (hk : IsCompact K) :
    ∀ᶠ z : ℂ in 𝓝 0, ∀ t : B.U, z = t.val →
      ∀ (v : Betti (F.spec_good t).space ℂ) (y : Betti (X (lift σ)) ℂ),
      bPull continuous_subtype_val ℂ y = bPull (f.u t).continuous ℂ v →
        Sample (floor (lift σ)) (vol (lift σ)) K
          (multiplier (lift σ) F.blue z) (F.spec_good t) v y := by
  obtain ⟨_, hK, near⟩ := tube_near f.tube hk
  filter_upwards [near] with z hz t e v y eq
  subst z
  unfold vol
  rw [floor_eq]
  refine ⟨f.patch t, hK.trans hz, f.u t, (f.u_hol t).smooth, eq, fun x => ?_⟩
  rw [smul_smul, product]
  exact f.u_volume t x

end Cusp
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Pollen
