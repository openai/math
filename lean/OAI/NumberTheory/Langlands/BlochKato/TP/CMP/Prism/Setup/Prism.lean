module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Bearing
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Sky

/-!
# Rays from invariant columns

Apply finite local interpolation to produce an injection into exams
reflected from one Laurent slot.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

open Function Tower
namespace Prism

variable {p : ℕ} [Fact p.Prime] {ι κ : Type} [Fintype ι] [Fintype κ] {I : Ink p ι κ}
variable {S : Finset VPlace} {v : ↥S} {h : ℝ}
variable {R : Type} [Ring R] {W : Nominal R} {B : Album W}

structure Setup (B : Album W) (S : Finset VPlace) (h : ℝ) (v w : ↥S)
    (I : Ink p ι κ) (r : ℕ) where
  o : B.Operates
  lit : B.Lit
  hs : Scene S h
  hS : 2 ≤ S.card
  hi : I.Good S v
  A : Matrix ι (Fin r) ℤ_[p]
  inv : ∀ k, I.ρ (w.val.loc.galMap k) * A = A
  split : ∃ C : Matrix (Fin r) ι ℤ_[p], C * A = 1

namespace Setup

variable {w : ↥S} {r : ℕ} (s : Setup B S h v w I r)

def dye (n) (g : AbsGal ℚ) : digits p n (Fin r) →+ digits p n ι :=
  (I.a n g).comp (digits.mat n s.A)

lemma twist (n) (g g') : (I.a n g).comp (s.dye n g') = s.dye n (g * g') :=
  AddMonoidHom.ext fun _ => ((s.hi.a n).mul ..).symm


lemma lc (n) : IsLocallyConstant (s.dye n) :=
  (s.hi.a n).locallyConstant.comp fun a => a.comp _

lemma right (n) (g k) : s.dye n (g * w.val.loc.galMap k) = s.dye n g := by
  rw [← s.twist]
  apply AddMonoidHom.ext; intro x
  change I.a n g (digits.mat n _ (digits.mat n s.A x)) = _
  rw [← digits.mat_mul, s.inv]
  rfl

lemma left (n) (g) : ∃ f, AddMonoidHom.comp f (s.dye n g) = AddMonoidHom.id _ := by
  obtain ⟨C, hC⟩ := s.split
  refine ⟨(digits.mat n C).comp (I.a n g⁻¹), ?_⟩
  rw [AddMonoidHom.comp_assoc, s.twist, inv_mul_cancel]
  apply AddMonoidHom.ext; intro x
  change digits.mat n C (I.a n 1 (digits.mat n s.A x)) = x
  rw [(s.hi.a n).one, ← digits.mat_mul, hC, digits.mat_one]

lemma down {m n} (h : m ≤ n) (g) :
    (digits.down p ι h).comp (s.dye n g) = (s.dye m g).comp (digits.down p (Fin r) h) :=
  AddMonoidHom.ext fun _ =>
    (I.a_maps h ..).trans (congrArg _ (digits.down_mat _ h _))

def ray (n i) :=
  B.beam (Fan.vertex i).test w (fun g => s.dye n (g i))

lemma ray_at (n i) (g x) : B.At g (s.ray n i x)
    (B.nomL _ _ _ (W.map (s.dye n (g i)) x)) :=
  (s.lit.vertex_beam i w _ (s.lc n) (s.right n)).1 g x


lemma ray_injective (n i) : Injective (s.ray n i) := by
  intro x y e
  have : B.nomL _ (Fan.vertex i).test w x = B.nomL _ (Fan.vertex i).test w y := by
    refine s.o.at_ext fun g => ?_
    obtain ⟨f, hf⟩ := s.left n (g i)
    have hx := (s.ray_at n i g x).symm
    rw [e] at hx
    have he := s.o.at_map f (hx.trans (s.ray_at n i g y))
    simpa only [s.o.map_nomL, ← s.o.exact.comp, hf, s.o.exact.id] using he
  exact (s.o.vertex_nom _ _).1 ((s.o.good ..).inj w this)

lemma ray_tail (n i x) :
    s.ray n i x ∈ (B.fil _ _).tail w.val 0 :=
  (s.lit.vertex_beam i w _ (s.lc n) (s.right n)).2 x

abbrev source := s.o.exact.seqTower p (Fin r)

def rayHom (i) : s.source ⟶t s.o.laurent p ι (Fan.vertex i).test w where
  f n := s.ray n i
  down_f {m n} d x := by
    refine s.o.at_ext fun g => (s.o.at_map (digits.down p ι d) (s.ray_at ..)).trans ?_
    rw [s.o.map_nomL, ← s.o.exact.comp, s.down, s.o.exact.comp]
    exact (s.ray_at ..).symm

lemma switch_ray_at (n i) {X : Fan} (k : X ≤ Fan.vertex i) (g x) :
    B.At g ((B.switch (I.a n) (Fan.test_mono k)).loc w (s.ray n i x))
      (B.nomL _ _ _ (W.map (s.dye n (g X.root)) x)) := by
  have a := (s.hi.a n).toAction
  refine (s.o.at_switch a _ (s.ray_at ..)).trans ((s.o.switch_at a ..).trans ?_)
  rw [s.o.plain_nomL, s.o.map_nomL, ← s.o.exact.comp, s.twist,
    show (Fan.vertex i).test.root = i from rfl, inv_mul_cancel_right]
  exact Album.at_refl _

def echo (i) :=
  (s.o.lightHom p ι S (Fan.vertex i) w).comp (s.rayHom i)

lemma echo_injective (i n) : Injective ((s.echo i).f n) :=
  ((s.o.good ..).light_inj s.hS w).comp (s.ray_injective ..)

lemma send_echo (n i) {X : Fan} (sh : X.Short h) (k : X ≤ Fan.vertex i) (x) :
    B.send S (I.a n) k ((s.echo i).f n x) =
      (B.fil _ _).light S w
        ((B.switch (I.a n) (Fan.test_mono k)).loc w (s.ray n i x)) := by
  classical
  change B.send _ _ _ ((B.curve _ _).mkP _ _
    (LinearMap.single _ _ w (s.ray n i x))) = (B.curve _ _).mkP _ _ (LinearMap.single _ _ w _)
  rw [s.o.send_mk s.hs (s.hi.a n) sh]
  congr 1
  funext u
  by_cases e : u = w
  · subst u; simp
  · simp [e]


variable (J : Finset ℕ)

def lift : s.source ⟶t s.o.examTower s.hs v s.hi J :=
  (s.o.graded ..).restrict (.prod 0 (.pi fun i : ↥J => s.echo i)) <| by
    intro n x
    refine (B.mem_exam ..).mpr fun X sh i j _ ki kj => ?_
    rw [B.score_apply]
    change B.send _ _ _ ((s.echo _).f _ x) - B.send _ _ _ ((s.echo _).f _ x) -
      (B.fil _ _).light _ _ (B.flash _ _ _ _ _ _ 0) = 0
    rw [s.send_echo _ _ sh, s.send_echo _ _ sh, map_zero, map_zero, sub_zero, sub_eq_zero]
    exact congrArg _ (s.o.at_ext fun g =>
      (s.switch_ray_at n _ kj g x).trans (s.switch_ray_at n _ ki g x).symm)

lemma L_inj (hJ : J.Nonempty) : Injective ((s.lift J).L p) := by
  obtain ⟨i, hi⟩ := hJ
  exact Tower.Hom.L_injective _ _ fun n _ _ e =>
    s.echo_injective i n (congrArg (fun a => a.1.2 ⟨i, hi⟩) e)

lemma reflected (x) :
    s.o.Reflected s.hs v s.hi J w ((s.lift J).L p (s.source.lim.inc p x)) := by
  refine ⟨fun i => (s.rayHom i).lim x, fun i n => s.ray_tail .., ?_⟩
  simp only [Album.Operates.inspect, LinearMap.comp_apply, LinearEquiv.coe_coe,
    Album.Operates.paperEquiv, LinearEquiv.trans_apply, prodL_apply,
    LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply, piL_apply, Tower.Hom.L_inc]
  refine Prod.ext ?_ rfl
  exact map_zero _


end Setup
end Prism
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
