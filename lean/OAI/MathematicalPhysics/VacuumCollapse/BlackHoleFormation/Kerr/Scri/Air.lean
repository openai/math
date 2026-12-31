module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Scri.Fly
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEParam

/-!
# Smooth convergence of boundary generators

Only the values of the (possibly parameter-dependent) metrics themselves
need converge smoothly after power projection; not their transverse jets.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Scri.Air

set_option autoImplicit false

noncomputable section
open scoped Extensions.Matrix

open Set
open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

open Filter
open scoped ContDiff Topology

open SmoothBranching SmoothBranching.Extensions

variable {k M : ℕ} {J : Set ℝ}
  {ι : Type*} {l : Filter ι}
  {s t : ℝ} {n : V 3}

section Param

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {b : E}
  {g₀ : E → V 4 → Mat 4 4} (h : Air k M (g₀ b) J)
  {f : ι → E → V 4 → Mat 4 4}
  (hf : ∀ a, OK M a → (projects M a) 0 ∈ J → x (projects M a) = 0 →
    TendsCAt k l (fun i (p : E × ℝ × V 3 × ℝ) => f i p.1 (projects M p.2))
      (fun p => g₀ p.1 (projects M p.2)) (b, a))

include h hf

lemma wind_tends_param {p : ℝ × V 3} (ht : p.1 ∈ J) (hp : p.2 ≠ 0) :
    TendsCAt k l (fun i (q : E × ℝ × V 3) => wind (f i q.1) q.2)
      (fun q => wind (g₀ q.1) q.2) (b, p) := by
  have ha := ok_face h.pos hp
  have hx := (x_projects ha).trans (zero_pow h.pos.ne')
  have i := tendsCAt_id (n := (k : ℕ∞ω)) (l := l) (x := (b, p))
  have hg : TendsCAt k l (fun i (q : E × ℝ × V 3) => f i q.1 (face q.2))
      (fun q => g₀ q.1 (face q.2)) (b, p) := by
    rw [← show (projects M ∘ fun p : ℝ × V 3 => (p.1, p.2, 0)) = face
      from funext (projects_face h.pos)]
    exact (i.fst.prodMk (i.snd.fst.prodMk (i.snd.snd.prodMk
      (contDiffAt_const (c := (0 : ℝ))).tendsCAt))).andThen (hf _ ha ht hx)
  exact (i.snd.prodMk hg).andThen (h.windMap_c ht hp).tendsCAt

variable [CompleteSpace E]

lemma fly_tends_param (hs : s ∈ J) (ht : t ∈ J) (hn : n ≠ 0) :
    TendsCAt k l (fun i (p : E × ℝ × ℝ × V 3) =>
        fly (f i p.1) p.2.1 p.2.2.1 p.2.2.2)
      (fun p => fly (g₀ p.1) p.2.1 p.2.2.1 p.2.2.2) (b, s, t, n) := by
  let v := fun a => wind (g₀ a)
  let w := fun i b => wind (f i b)
  let d := fun V : ℝ × V 3 → V 3 => {p | ContDiffAt ℝ 1 V p}
  have hc (u) (hu : u ∈ uIcc s t) :
      TendsCAt k l (fun i => Function.uncurry (w i)) (Function.uncurry v)
        (b, u, fly (g₀ b) s u n) :=
    h.wind_tends_param hf (h.interval.uIcc_subset hs ht hu) (fly_ne hn)
  have curry' (V : E → ℝ × V 3 → V 3) (p : E × ℝ × SmoothBranching.V 3)
      (hp : ContDiffAt ℝ 1 (Function.uncurry V) p) : p.2 ∈ d (V p.1) :=
    hp.comp (f := fun q => (p.1, q)) p.2 (contDiffAt_const.prodMk contDiffAt_id)
  have H := tendsCAt_flowMap_param (v := v) (w := w)
    (D := fun b => d (v b)) (D' := fun i b => d (w i b))
    (h.lives hs ht hn) (.of_forall fun _ => odeC_good _) (.of_forall fun _ => odeC_good _)
    h.order' (by simp)
    (fun u hu => (((hc u hu).contDiffAt.of_le h.order').eventually (by simp)).mono (curry' v))
    (fun u hu => ((hc u hu).eventually_contDiffAt h.order' (by simp)).mono
      fun z => curry' (w z.1) z.2) hc
  have i := tendsCAt_id (n := (k : ℕ∞ω)) (l := l) (x := (b, s, t, n))
  exact (i.fst.prodMk (i.snd.fst.prodMk (i.snd.snd.snd.prodMk i.snd.snd.fst))).andThen H.1

lemma toFace_tends_param (hs : s ∈ J) (ht : t ∈ J) (hn : n ≠ 0) :
    TendsCAt k l (fun i (p : E × ℝ × ℝ × V 3) =>
        toFace (f i p.1) p.2.1 p.2.2.1 p.2.2.2)
      (fun p => toFace (g₀ p.1) p.2.1 p.2.2.1 p.2.2.2) (b, s, t, n) := by
  have i := tendsCAt_id (n := (k : ℕ∞ω)) (l := l) (x := (b, s, t, n))
  have ii := i.fst.prodMk (i.snd.fst.prodMk (i.snd.snd.fst.prodMk
    (i.snd.snd.snd.andThen (contDiffAt_dir hn).tendsCAt)))
  have ig := ii.andThen (h.fly_tends_param hf hs ht (dir_eq_zero.not.mpr hn))
  have cp : ContDiff ℝ k (fun p : ℝ × V 3 => polar p.1 0 p.2) :=
    contDiff_polar contDiff_fst contDiff_const contDiff_snd
  exact (i.snd.snd.fst.prodMk ig).andThen cp.contDiffAt.tendsCAt

end Param

variable {g : V 4 → Mat 4 4} (h : Air k M g J) {f : ι → V 4 → Mat 4 4}
  (hf : ∀ a, OK M a → (projects M a) 0 ∈ J → x (projects M a) = 0 →
    TendsCAt k l (fun i => f i ∘ projects M) (g ∘ projects M) a)

include h hf

lemma fly_tends (hs : s ∈ J) (ht : t ∈ J) (hn : n ≠ 0) :
    TendsCAt k l (fun i (p : ℝ × ℝ × V 3) => fly (f i) p.1 p.2.1 p.2.2)
      (fun p => fly g p.1 p.2.1 p.2.2) (s, t, n) := by
  have H := h.fly_tends_param (g₀ := fun _ => g) (b := (0 : ℝ)) (f := fun i _ => f i) (l := l)
    (fun a ha hu hz =>
      (tendsCAt_id (x := ((0 : ℝ), a))).snd.andThen (hf _ ha hu hz)) hs ht hn
  have i := tendsCAt_id (l := l) (n := (k : ℕ∞ω)) (x := (s, t, n))
  exact ((contDiffAt_const (c := (0 : ℝ))).tendsCAt.prodMk i).andThen H

lemma toFace_tends (hs : s ∈ J) (ht : t ∈ J) (hn : n ≠ 0) :
    TendsCAt k l (fun i (p : ℝ × ℝ × V 3) => toFace (f i) p.1 p.2.1 p.2.2)
      (fun p => toFace g p.1 p.2.1 p.2.2) (s, t, n) := by
  have H := h.toFace_tends_param (g₀ := fun _ => g) (b := (0 : ℝ)) (f := fun i _ => f i) (l := l)
    (fun a ha hu hz =>
      (tendsCAt_id (x := ((0 : ℝ), a))).snd.andThen (hf _ ha hu hz)) hs ht hn
  have i := tendsCAt_id (l := l) (n := (k : ℕ∞ω)) (x := (s, t, n))
  exact ((contDiffAt_const (c := (0 : ℝ))).tendsCAt.prodMk i).andThen H

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Scri.Air
