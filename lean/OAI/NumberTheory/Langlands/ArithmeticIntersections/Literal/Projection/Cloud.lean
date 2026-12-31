module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Projection.Grid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Cluster
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Tate

/-!
# Packets on the interpolating shell

Make grids above any number of residue directions. Anchor fibers
are algebraic; nearby sample fibers remain over uniform finite stages.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal

open Filter Topology

namespace Projection

variable {p : ℕ} [Fact p.Prime]
variable {S : Study (Tilt p (Cp p))} {A : S.Star} {L : Sheet A}
variable (π : Projection L)

structure Cloud (ρ B : ℝ) (m : ℕ) where
  anchor : Fin m → π.Index → SheetDom A
  mem (i k) : anchor i k ∈ π.region ∩ π.collar
  grid (k : ℕ) : π.Grid (Fin m × Fin k)
  bound (k) : (grid k).Bound (B ^ k)
  sep (k i j u) : L.sep ((grid k).x (i,j) u) (anchor i u) ≤ ρ
  over : ∀ᶠ E in stages p, (∀ i u, L.Coord E (anchor i u)) ∧ ∀ k, (grid k).Over E

lemma small_alg {r : ℝ} (hr : 0 < r) :
    ∃ b ∈ algField p, 0 < ‖b‖ ∧ ‖b‖ < r := by
  obtain ⟨x,hx,h⟩ := NormedField.exists_norm_lt (Cp p) hr
  obtain ⟨b,hb,hd⟩ := exists_alg x hx
  exact ⟨b,hb,by rw [Ultra.norm_eq ((dist_comm ..).trans_lt hd)]; exact ⟨hx,h⟩⟩

lemma dist_perturb {a b x y : Cp p} (hx : dist x a < dist a b) (hy : dist y b < dist a b) :
    dist x y = dist a b := by
  rw [dist_eq_norm,dist_eq_norm]
  apply Ultra.norm_eq
  rw [dist_eq_norm, sub_sub_sub_comm, ← dist_eq_norm a b]
  rw [← dist_eq_norm]
  exact (dist_triangle_max _ 0 _).trans_lt (by
    rw [dist_zero_right,dist_zero_left,← dist_eq_norm,← dist_eq_norm]
    exact max_lt hx hy)

private lemma residues (m : ℕ) :
    ∃ v : Fin m → Cp p, (∀ i, v i ∈ algField p) ∧ (∀ i, ‖v i‖ = 1) ∧
      ∀ i j, i ≠ j → dist (v i) (v j) = 1 := by
  classical
  induction m with
  | zero => exact ⟨Fin.elim0,by simp⟩
  | succ m ih =>
    obtain ⟨v,hv,nv,sep⟩ := ih
    obtain ⟨x,hx,h⟩ := avoid (Finset.univ.image v)
    obtain ⟨a,ha,hd⟩ := exists_alg x zero_lt_one
    rw [dist_comm] at hd
    have dz i : dist a (v i) = 1 := by
      have he : dist x (v i) = 1 := by
        rw [dist_eq_norm,h _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)),nv,max_self]
      exact (dist_perturb (hd.trans_eq he.symm) (by rw [he,dist_self]; exact zero_lt_one)).trans he
    refine ⟨Fin.cons a v, Fin.cases ha hv,
      Fin.cases ((Ultra.norm_eq (hd.trans_eq hx.symm)).trans hx) nv,?_⟩
    intro i j hn
    cases i using Fin.cases <;> cases j using Fin.cases
    · contradiction
    · simpa using dz _
    · rw [dist_comm]; simpa using dz _
    · simpa using sep _ _ (fun he => hn (congrArg Fin.succ he))

private lemma anchors (m : ℕ) :
    ∃ v : Fin m → Cp p, (∀ i, v i ∈ algField p) ∧ (∀ i, ‖v i‖ = π.s) ∧
      ∀ i j, i ≠ j → dist (v i) (v j) = π.s := by
  obtain ⟨v,hv,nv,sep⟩ := residues (p := p) m
  refine ⟨fun i => π.α * v i, fun i => mul_mem π.α_alg (hv i), by simp [nv,π.norm_α],?_⟩
  intro i j hn
  rw [dist_eq_norm,← mul_sub,norm_mul,π.norm_α,← dist_eq_norm,sep i j hn,mul_one]

open Cluster

lemma cloud {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ B, 1 ≤ B ∧ ∀ m, Nonempty (π.Cloud ρ B m) := by
  obtain ⟨r,hr,h⟩ := exists_between (lt_min hρ π.d_pos)
  obtain ⟨hrρ,hd⟩ := lt_min_iff.mp h
  obtain ⟨b,hb,pb,h⟩ := small_alg (p := p)
    (lt_min π.s_pos (mul_pos (mul_pos hr π.d_pos) π.d_pos))
  obtain ⟨bs,bd⟩ := lt_min_iff.mp h
  have b1 := (bs.trans π.s_lt).le
  have hB := one_le_rate pb b1
  refine ⟨_,hB,fun m => ?_⟩
  obtain ⟨v,hv,nv,sep⟩ := anchors π m
  have good {a : Cp p} (ha : ‖a‖ = π.s) : π.Good a := ⟨ha.ge,ha.trans_lt π.s_lt⟩
  let F i := (π.fiber (good (nv i))).some
  let w k (u : Fin m × Fin k) := node (v u.1) b u.2
  have dw k u : dist (w k u) (v u.1) ≤ ‖b‖ := close ..
  have nw k u : ‖w k u‖ = π.s :=
    (Ultra.norm_eq ((dw k u).trans_lt (bs.trans_eq (nv u.1).symm))).trans (nv _)
  have sw k (u u' : Fin m × Fin k) (hne : u.1 ≠ u'.1) : dist (w k u) (w k u') = π.s := by
    have he := sep _ _ hne
    exact (dist_perturb ((dw k u).trans_lt (bs.trans_eq he.symm))
      ((dw k u').trans_lt (bs.trans_eq he.symm))).trans he
  have inj k : Function.Injective (w k) := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ he
    obtain rfl|hne := eq_or_ne i i'
    · exact congrArg _ (node_inj pb he)
    exact (dist_pos.mp ((sw k (i,j) (i',j') hne).symm ▸ π.s_pos) he).elim
  choose G dg og using fun k (u : Fin m × Fin k) =>
    (F u.1).move hr.le hd (good (nw k u)) ((dw k u).trans bd.le)
  let g k : π.Grid (Fin m × Fin k) := ⟨w k,inj k,nw k,G k⟩
  refine ⟨fun i => (F i).sample, fun i u => (F i).sample_mem (nv i), g, ?_,
    fun k i j u => (dg k (i,j) u).trans hrρ.le, ?_⟩
  · intro k
    refine ⟨one_le_pow₀ hB,?_⟩
    rintro ⟨i,j⟩ x hx
    refine cluster_bound (w k) π.s_pos π.s_lt.le (fun u => (nw k u).le)
      (g := fun j => (i,j)) (fun _ _ h => congrArg Prod.snd h)
      ((nv i).le.trans π.s_lt.le) pb b1 (fun _ => rfl) j ?_ hx
    rintro ⟨l,t⟩ hn
    exact (sw k (i,j) (l,t) (fun he => hn ⟨t,Prod.ext he rfl⟩)).ge
  · filter_upwards [π.ready, stages_mem hb, eventually_all.mpr (fun i => stages_mem (hv i)),
      eventually_all.mpr (fun i => (F i).stages_over (hv i))] with E hE hb hv hf
    have mw k u : w k u ∈ E := node_mem (hv _) hb _
    exact ⟨fun i => (hf i).sample,
      fun k => ⟨hE,mw k,fun u => og k u hE (hf _) (mw k u)⟩⟩

end Projection

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal
