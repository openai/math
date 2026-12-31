module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.SenseFailure
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.SenseSample

/-!
# Resolving sensing

Sample the comoving label on a finite string of points in the sky. With
more samples than nuisance dimensions, generic labels on each such string
that admits probe coverage satisfy the algebraic safety condition
(`Safe`). This resolves all conflicts, hence yields sensing.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic

set_option autoImplicit false

@[expose] public section

noncomputable section

open Sense Kick Bichar Filter Set Topology
open scoped ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

namespace Lineup

/-- Sky and string parameters. -/
abbrev Plan := (Mat 4 4 × V 3) × (V 3 × V 3) × ℝ

def raw (p v : V 3) (t : ℝ) := p + t • v

def point (a : Plan) (t : ℝ) :=
  a.2.2 • sky a.1.1 a.1.2 (raw a.2.1.1 a.2.1.2 t)

lemma cd {a : Plan} {t} (g : Sliced a.1.1) (n : a.1.2 ≠ 0)
    (p : 0 < skyRate a.1.1 a.1.2 (raw a.2.1.1 a.2.1.2 t)) :
    ContDiffAt ℝ 3 (fun x => point x t) a :=
  contDiffAt_snd.snd.smul (cd_sky contDiffAt_fst.fst contDiffAt_fst.snd
    (contDiffAt_snd.fst.fst.add ((contDiffAt_const (c := t)).smul contDiffAt_snd.fst.snd)) g n p)

lemma same {x y : V 3} (e : dir x = dir y) {i} (h : x i = y i) (n : x i ≠ 0) :
    x = y := by
  have hx : rad x * dir x i = x i := congrFun (rad_smul_dir x) i
  have hy : rad y * dir y i = y i := congrFun (rad_smul_dir y) i
  rw [e] at hx
  have : dir y i ≠ 0 := by intro a; rw [a,mul_zero] at hx; exact n hx.symm
  have r := mul_right_cancel₀ this (hx.trans (h.trans hy.symm))
  calc
    x = rad x • dir x := (rad_smul_dir x).symm
    _ = y := by rw [r,e,rad_smul_dir]

lemma string {p : V 3} (n : p ≠ 0) {U} (h : U ∈ 𝓝 p) (m : ℕ) :
    ∃ v, Function.Injective (fun t => dir (raw p v t)) ∧
      ∀ i : Fin m, raw p v i.val ∈ U := by
  obtain ⟨i,hi⟩ : ∃ i, p i ≠ 0 := by by_contra! k; exact n (funext k)
  obtain ⟨j,hj⟩ := exists_ne i
  let e : V 3 := Pi.single j 1
  have a (t : ℝ) : Tendsto (fun c : ℝ => raw p (c • e) t) (𝓝[≠] 0) (𝓝 p) := by
    have g : Continuous (fun c : ℝ => raw p (c • e) t) := by unfold raw; fun_prop
    simpa [raw] using (g.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have b : ∀ᶠ c : ℝ in 𝓝[≠] 0, ∀ i : Fin m, raw p (c • e) i.val ∈ U :=
    eventually_all.mpr fun _ => (a _).eventually h
  obtain ⟨c,hc,ne⟩ := (b.and self_mem_nhdsWithin).exists
  refine ⟨_,fun t r g => ?_,hc⟩
  have k (u) : raw p (c • e) u i = p i := by simp [raw,e,Ne.symm hj]
  have eq := congrFun (same g ((k t).trans (k r).symm) (by rw [k]; exact hi)) j
  simp [raw,e] at eq
  exact eq.resolve_right ne

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

abbrev Aux (A : Type) := (V 4 × Plan) × A

def size (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] :=
  Module.finrank ℝ (Script.Aux (Aux A)) + 1

def notes (m : ℕ) (a : Plan) (i : Fin m) := point a i.val

def Smooth (m : ℕ) (a : Plan) := ∀ i, ContDiffAt ℝ 3 (fun y => notes m y i) a

def script (m : ℕ) (f : Fin m → (A × V 3) × Phase → ℝ) : Script (Fin m) (Aux A) where
  event x := x.1.1
  launch x := notes m x.1.2
  eqn i y := f i ((y.1.2,notes m y.1.1.2 i),y.2)

omit [FiniteDimensional ℝ A] in
lemma regular {f : (A × V 3) × Phase → ℝ} {x q z} (h : RegularZero f x q z) :
    fderiv ℝ (fun v => f ((x,q),v)) z ≠ 0 := by
  intro eq
  obtain ⟨v,n⟩ := h.2.2
  have d := h.1.differentiableAt.hasFDerivAt.comp z
    ((hasFDerivAt_const ..).prodMk (hasFDerivAt_id _))
  exact n (DFunLike.congr_fun (d.fderiv.symm.trans eq) v)

open Stab Cal

variable [Tracks] {u : Arena} {p : Page}

omit [FiniteDimensional ℝ A] in
lemma hit {m} {a} (sm : Smooth m a) {e} (s : Sampled u p e (notes m a))
    {f} {x : A} (test : ∀ i, RegularZero (f i) x (notes m a i) (u.label p e (notes m a i))) :
    (script m f).Hit u p ((e,a),x) where
  sampled := s
  launch i := (sm i).comp ((e,a),x) contDiffAt_fst.snd
  event := contDiffAt_fst.fst
  cd i := by
    let y := (((e,a),x),u.label p e (notes m a i))
    exact (test i).1.contDiffAt.comp
      (f := fun z => ((z.1.2,notes m z.1.1.2 i),z.2)) y
      ((contDiffAt_fst.snd.prodMk ((sm i).comp y contDiffAt_fst.fst.snd)).prodMk contDiffAt_snd)
  regular i := regular (test i)
  zero i := (test i).2.1

variable [Stadium] [SiteCore] [SiteData] [SiteAssets] [Entrance] [ScreenAPI]
  [Frame.IntrinsicAPI] [Frame.ReadingAPI] [Frame.ZoomAPI] [Hb.MarkAPI]
  (h : u.Good)
include h

lemma sampled_no_regular (f : Fin (size A) → (A × V 3) × Phase → ℝ) :
    ∀ᶠ p in residual Page, ∀ e a, u.Has p → Smooth (size A) a →
      Sampled u p e (notes (size A) a) →
      ∀ x, ¬∀ i, RegularZero (f i) x (notes (size A) a i) (u.label p e (notes (size A) a i)) := by
  filter_upwards [h.sampling (script (size A) f) (by rw [Fintype.card_fin]; exact Nat.lt_succ_self _)]
    with p hp e a has sm s x test using hp has _ (hit sm s test)

def Enough (u : Arena) (p : Page) (d : ℕ) (S : Seats) : Prop :=
  let m := size (Palette d S)
  ∀ e a, Smooth m a → Sampled u p e (notes m a) →
    Safe d S (notes m a) (u.label p e ∘ notes m a)

lemma enough (d) (S) : ∀ᶠ p in residual Page, u.Has p → Enough u p d S := by
  let m := size (Palette d S)
  let tests p (q : Fin m → V 3) z :=
    u.Has p ∧ ∃ e a, Smooth m a ∧ Sampled u p e (notes m a) ∧
      q = notes m a ∧ z = u.label p e ∘ q
  have main : ∀ᶠ p in residual Page, ∀ q z, tests p q z → Safe d S q z := by
    apply safe_generic
    intro f
    filter_upwards [sampled_no_regular h f] with p hp x q z t
    obtain ⟨has,e,a,sm,s,rfl,rfl⟩ := t
    exact hp e a has sm s x
  filter_upwards [main] with p hp has e a sm s
  exact hp _ _ ⟨has,e,a,sm,s,rfl,rfl⟩

lemma all_enough : ∀ᶠ p in residual Page, u.Has p → ∀ d S, Enough u p d S := by
  have count : ∀ᶠ p in residual Page, ∀ d S, u.Has p → Enough u p d S :=
    eventually_countable_forall.mpr fun d => eventually_countable_forall.mpr (enough h d)
  exact count.mono fun _ hp has d S => hp d S has

end Lineup

open Stab Cal

variable [Tracks] {u : Arena} {p : Page}

lemma sampled_of_pool {ι : Type} [Fintype ι] {q : ι → V 3} {e U} (w : Pool u p e U)
    (inj : Function.Injective (dir ∘ q)) (mem : ∀ i, dir (q i) ∈ dir '' U) :
    Sampled u p e q := by
  classical
  have all : ∀ r ∈ cluster q, ∃ i, q i = r := by simp [cluster]
  refine ⟨fun _ _ h => inj (congrArg dir h),w _ ?_ ?_⟩
  · intro x hx y hy eq
    obtain ⟨i,rfl⟩ := all x hx
    obtain ⟨j,rfl⟩ := all y hy
    exact congrArg q (inj eq)
  · intro x hx
    obtain ⟨i,rfl⟩ := all x hx
    exact mem i

namespace Lineup

lemma resolve {W} (ok : ∀ d S, Enough u p d S) (c : Conflict u p W) : W = 0 := by
  obtain ⟨G,k,U,e,c,g,n,ne,pos,w,rfl,lab,full⟩ := c
  let m := size (Palette c.W.depth c.S)
  obtain ⟨b,hb⟩ := ne
  obtain ⟨v,inj,inU⟩ := string (skyRate_ne (pos b (interior_subset hb)))
    (mem_interior_iff_mem_nhds.mp hb) m
  let q (i : Fin m) := sky G k (raw b v i.val)
  let plan (r : ℝ) : Plan := ((G,k),(b,v),r)
  have sm r : Smooth m (plan r) := fun i => cd g n (pos _ (inU i))
  have samp (r : ℝ) (hr : 0 < r) : Sampled u p e (notes m (plan r)) := by
    have eq (i : Fin m) :
        dir (notes m (plan r) i) = dir (raw b v i.val) :=
      (dir_smul hr (q i)).trans (dir_smul (inv_pos.mpr (pos _ (inU i))) _)
    apply sampled_of_pool w
    · intro i j h
      exact Fin.ext (Nat.cast_injective (R := ℝ) (inj ((eq i).symm.trans (h.trans (eq j)))))
    · exact fun i => ⟨_,inU i,(eq i).symm⟩
  refine Clash.zero (q := q) g n ⟨b,hb⟩ full le_rfl (fun i => ⟨_,inU i,rfl⟩) ?_ ?_
  · intro r hr i
    rw [lab]
    exact (Frame.HasLabel.spec ((samp r hr).batch.spot _ (cluster_mem _ i)).has).pos.ne'
  · intro r hr
    rw [lab]
    exact ok _ _ e (plan r) (sm r) (samp r hr)

end Lineup

theorem sensorAPI [Stadium] [SiteCore] [SiteData] [SiteAssets] [Entrance] [ScreenAPI]
    [Frame.IntrinsicAPI] [Frame.ReadingAPI] [Frame.ZoomAPI] [Hb.MarkAPI] [Hb.CellAPI]
    [Hb.TailAPI] [Hb.ReadingAPI] [Hb.BridgeAPI] [Hb.TransferAPI] [Hb.ShrinkAPI]
    [Audio] [SamplerAPI] :
    SensorAPI where
  residual u h := by
    filter_upwards [Lineup.all_enough h, h.detects_of_resolved] with p a b hp
    exact b hp fun _ => Lineup.resolve (a hp)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Generic.sensorAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic
