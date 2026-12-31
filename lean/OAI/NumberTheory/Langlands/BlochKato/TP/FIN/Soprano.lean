module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Products
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Altitude
public import OAI.NumberTheory.Langlands.BlochKato.TP.TowerGauge
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Counter

/-!
# Decoding actual p-places into columns

Abstract gauge/depth matrix algebra. All comparisons are isometric,
so no existing lattice estimates have to be redone.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Gauge Function Lab Local BKF

variable {R V I : Type} [Ring R] [AddCommGroup V] [Module R V] [Fintype I]
variable {p : ℕ} [Fact p.Prime]

/--
At a cell: scalar caps with filtered rational stalk, tower gauge,
and action of light at that axis.
-/
structure Soprano (R : Type) [Ring R] (p : ℕ) [Fact p.Prime]
    (V : Type) [AddCommGroup V] [Module R V] where
  fog : ℝ → Submodule R V
  g : Gauge R p V
  act : Light p →+* Module.End R V

namespace Soprano

structure Pure (d : Panel p) (a b : ℝ) (s : Soprano R p V) : Prop where
  active (t) : s.g.Gain s.g 0 (s.act t)
  keep (t) (r : ℝ) : 0 ≤ r → ∀ v ∈ s.fog r, s.act t v ∈ s.fog r
  iso : s.g.IsoBall s.g (s.act d.beatZ)
  up : Climb s.fog (s.act d.beatZ) a b

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module R X] [Module R Y]
  {d : Panel p} {s : Soprano R p V}

structure Reads (s : Soprano R p V) (D : Gauge R p X)
    (F : ℝ → Submodule R X) (f : X ≃ₗ[R] (I → V)) : Prop where
  iso : D.IsoBall (Gauge.pi fun _ => s.g) f.toLinearMap
  fog (r : ℝ) (hr : 0 ≤ r) x : x ∈ F r ↔ ∀ i, f x i ∈ s.fog r


variable (d s) in
def z (f : X ≃ₗ[R] (I → V)) : Module.End R X :=
  f.symm.toLinearMap ∘ₗ Lab.across (s.act d.beatZ) ∘ₗ f.toLinearMap

omit [Fintype I] in
lemma z_eq (f : X ≃ₗ[R] (I → V)) (x) :
    f (s.z d f x) = Lab.across (s.act d.beatZ) (f x) :=
  f.apply_symm_apply _

omit [Fintype I] in
lemma z_apply (f : X ≃ₗ[R] (I → V)) (x i) :
    f (s.z d f x) i = s.act d.beatZ (f x i) :=
  congrFun (z_eq f x) i

omit [Fintype I] in
lemma z_pow (f : X ≃ₗ[R] (I → V)) (x i) (n : ℕ) :
    f ((s.z d f ^ n) x) i = (s.act d.beatZ ^ n) (f x i) := by
  induction n with
  | zero => simp
  | succ n h => rw [pow_succ',pow_succ',Module.End.mul_apply,z_apply,h]; rfl

variable {a b : ℝ} {D : Gauge R p X} {E : Gauge R p Y}
  {F : ℝ → Submodule R X} {N : ℝ → Submodule R Y}
  {f : X ≃ₗ[R] (I → V)} {g : Y ≃ₗ[R] (I → V)}

lemma Reads.unit (r : s.Reads D F f) (x) :
    x ∈ D.unit ↔ ∀ i, f x i ∈ s.g.unit :=
  (r.iso x).symm.trans (pi_unit _ _)


namespace Pure
variable (u : s.Pure d a b) (r : s.Reads D F f)
include u r

lemma iso_z : D.IsoBall D (s.z d f) := by
  intro x
  rw [r.unit,r.unit]
  simp only [z_apply]
  exact forall_congr' fun _ => u.iso _

lemma keep_z {t} (ht : 0 ≤ t) (x) :
    x ∈ F t → s.z d f x ∈ F t := by
  rw [r.fog _ ht,r.fog _ ht]
  intro h i
  rw [z_apply]
  exact u.keep _ _ ht _ (h i)

lemma climb : Climb F (s.z d f) a b where
  pos := u.up.pos
  nonneg := u.up.nonneg
  send n t ht hn x := by
    rw [r.fog _ ht]
    intro i
    rw [z_pow]
    exact u.up.send n t ht hn _
  got n t ht x hx := by
    have tt : 0 ≤ t :=
      le_trans (mul_nonneg (by positivity) u.up.nonneg) ht
    choose y hy using fun i => LinearMap.mem_range.mp
      (u.up.got n t ht ((r.fog _ tt _).mp hx i))
    refine ⟨f.symm y,f.injective <| funext fun i => ?_⟩
    rw [z_pow,f.apply_symm_apply,hy]


end Pure

variable (s f g) in
def dual (H : Matrix I I (Light p)) : Y →ₗ[R] X :=
  f.symm.toLinearMap ∘ₗ via s.act H ∘ₗ g.toLinearMap

lemma dual_eq (H) (y) :
    f (s.dual f g H y) = via s.act H (g y) :=
  f.apply_symm_apply _

lemma dual_comm (H) (y) :
    s.dual f g H (s.z d g y) = s.z d f (s.dual f g H y) := by
  apply f.injective
  rw [z_eq,dual_eq,dual_eq,z_eq]
  exact via_comm ..

lemma Pure.dual_keep (u : s.Pure d a b)
    (r : s.Reads D F f) (q : s.Reads E N g) (H) {t} (ht : 0 ≤ t) (y) :
    y ∈ N t → s.dual f g H y ∈ F t := by
  rw [q.fog _ ht,r.fog _ ht,dual_eq]
  intro h i
  exact via_mem (fun t => u.keep t _ ht) h H i

lemma Pure.dual (u : s.Pure d a b)
    (r : s.Reads D F f) (q : s.Reads E N g) (H) :
    E.Gain D 0 (s.dual f g H) := by
  intro y hy
  rw [ball_zero,r.unit,dual_eq]
  intro i
  exact via_mem (fun t _ => (u.active t).unit) ((q.unit y).mp hy) H i


variable [DecidableEq I] {k : Kit p I} {H : Matrix I I (Light p)}

structure Raised (s : Soprano R p V) (d : Panel p) (k : Kit p I)
    (f : X ≃ₗ[R] (I → V)) (g : Y ≃ₗ[R] (I → V)) (e : X →ₗ[R] Y) : Prop where
  formula (x) : g (e x) = d.next k s.act (f x)

namespace Raised
variable {e : X →ₗ[R] Y} (m : s.Raised d k f g e)
include m

lemma comm (x) : e (s.z d f x) = s.z d g (e x) := by
  apply g.injective
  rw [m.formula,z_eq,z_eq,m.formula]
  exact via_comm ..

variable (h : d.Counter k H)
include h

lemma left (x) : s.dual f g H (e x) = high p (s.z d f) (d.treble k.w) x := by
  apply f.injective
  rw [dual_eq,m.formula,h.left]
  exact (high_comm p f.toLinearMap (z_eq f) ..).symm

lemma right (y) : e (s.dual f g H y) = high p (s.z d g) (d.treble k.w) y := by
  apply g.injective
  rw [m.formula,dual_eq,h.right]
  exact (high_comm p g.toLinearMap (z_eq g) ..).symm

lemma reflects (u : s.Pure d a b) (r : s.Reads D F f) (q : s.Reads E N g)
    {t} (ht : 0 ≤ t) (closed : ∀ x, p • x ∈ F t → x ∈ F t)
    (x) : e x ∈ N t → x ∈ F t := by
  intro hx
  apply reflects_band (u.keep_z r ht) ((u.climb r).deep ht) closed _ h.high_ok
  rw [← m.left h]
  exact u.dual_keep r q H ht _ hx

end Raised
end Soprano


section
open Tower
variable {S T : Tower R} (p : ℕ)

variable (f : I → S ⟶t T) (h : ∀ m, Bijective (LinearMap.pi fun i => (f i).f m))

/-- Rational decoder. -/
def readL (h : ∀ m, Bijective (LinearMap.pi fun i => (f i).f m)) :
    S.L p ≃ₗ[R] (I → T.L p) :=
  (LinearEquiv.ofBijective _ ((Hom.pi f).L_bijective p h)).trans (piL _ p)

omit [Fintype I] in
private lemma proj_pi (i : I) :
    (proj _ i).comp (Hom.pi f) = f i := rfl

lemma readL_apply (x i) :
    readL p f h x i = (f i).L p x := by
  unfold readL
  rw [LinearEquiv.trans_apply,piL_apply]
  rw [← proj_pi f i, Hom.comp_L]; rfl

lemma iso_readL :
    (S.gauge p).IsoBall (Gauge.pi fun _ => T.gauge p) (readL p f h).toLinearMap := by
  intro x
  change readL p f h x ∈ _ ↔ _
  rw [pi_unit]
  constructor
  · intro hx
    choose y hy using hx
    obtain ⟨z,hz⟩ := (piLim (fun _ => T)).surjective y
    obtain ⟨r,hr⟩ := ((Hom.pi f).lim_bijective h).2 z
    refine ⟨r,(readL p f h).injective (funext fun i => ?_)⟩
    rw [← hy,readL_apply,Hom.L_inc,← hz,piLim_apply,← hr,← proj_pi f i]
    rfl
  · intro hx i
    rw [readL_apply]
    exact ((f i).gain_L p).unit hx

end

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
