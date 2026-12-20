module

public import OAI.NumberTheory.EllipticRank.LEX.Roster
public import OAI.NumberTheory.EllipticRank.LEX.Entropy

/-! Seat and batch prices. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField

namespace Env
variable {E : Env}

abbrev bundle (E : Env) {A : Type} (d : Station E.C A) : E.flow.Desk :=
  ⟨_, E.kit.box d⟩

abbrev family (E : Env) {I : Type} [Fintype I] {A : I → Type}
    (d : (i : I) → Station E.C (A i)) : Ctx E.flow :=
  Ctx.ofFamily fun i => E.bundle (d i)

abbrev single (E : Env) {A : Type} (d : Station E.C A) : Ctx E.flow :=
  Ctx.single (E.bundle d)

open Trace

namespace Seat

variable {A : Type} {d : Station E.C A} (x : E.Seat d) {P : Flow.Ports}

def roster : E.Roster (E.single d) :=
  ⟨fun _ => x,fun _ _ _ => Subsingleton.elim (α := Unit) ..⟩

@[simp] lemma roots_roster : x.roster.roots = {x.root} := by
  rw [← Finset.coe_inj,Batch.coe_roots,Finset.coe_singleton]
  change Set.range (fun _ : Unit => x.root) = _
  simp

lemma vec_roster : x.roster.vec = x.sym := rfl

lemma exists_fresh (d : Station E.C A) (s : Finset E.Root) :
    ∃ x : E.Seat d, x.root ∉ s :=
  ⟨⟨s.sup Root.index + 1⟩, fun h => Nat.not_succ_le_self _ (Finset.le_sup (f := Root.index) h)⟩

lemma to_root (t : ℝ) : Test.exact t x.root.sym ≤ Test.exact (P := P) t x.sym :=
  Test.exact_le.mpr fun _ _ a => x.read.injective (a.eq le_rfl)

lemma from_root (t : ℝ) : Test.exact t x.sym ≤ Test.exact (P := P) t x.root.sym :=
  Test.exact_le.mpr fun _ _ a => congrArg x.read (a.eq le_rfl)

lemma good (t : ℝ) : (start {x.root}).Good (tap x.sym t) := by
  rw [← x.roots_roster]
  exact x.roster.good_vec t

lemma q_start (v : E.Mode) (t) :
    (start {x.root}).q v (Test.exact t x.sym) = t * E.rate d :=
  ((x.good t).valid v).q_congr (x.from_root t) (x.to_root t) |>.trans (by
    simpa [tap] using price_single x.root t v)

lemma p_start (t) : (start {x.root}).p (tap x.sym t) = t * E.rate d :=
  q_start x none t

lemma reads (v : E.Mode) (T : Test (E.port v) A) :
    (start {x.root}).q v (Test.exact 0 x.sym + T.pull x.sym) =
      (E.single d).Q v 0 (T.dil E.D) / E.Z := by
  rw [← x.roots_roster]
  exact x.roster.starts_zero v T

lemma entropy {F : Type} (f : A → F) :
    (start {x.root}).H (tap x.sym) (f ∘ x.sym) =
      (E.single d).ent f * (E.D / E.Z) := by
  rw [← x.roots_roster]
  exact x.roster.H_start f

variable {τ : E.Trace} {C : Exact E.Ω}

lemma add_good (g : τ.Good C) (m : x.root ∉ τ.roots) (t) :
    (τ.enlarge {x.root}).Good (C + tap x.sym t) :=
  g.enlarge (x.good t) (by simpa)

lemma add_p (g : τ.Good C) (m : x.root ∉ τ.roots) (t) :
    (τ.enlarge {x.root}).p (C + tap x.sym t) = τ.p C + t * E.rate d := by
  rw [g.enlarge_p (x.good t) (by simpa), x.p_start]

lemma add_q {v} {T} (g : τ.Valid v T) (m : x.root ∉ τ.roots) (t) :
    (τ.enlarge {x.root}).q v (T + Test.exact t x.sym) = τ.q v T + t * E.rate d :=
  (g.enlarge_q ((x.good t).valid v) (by simpa)).trans
    (congrArg (_ + ·) (x.q_start v t))

end Seat

namespace Batch

variable {I : Type} {α : I → Type} {d : ∀ i, Station E.C (α i)}
  (x : E.Batch d)

section Finite
variable [Finite I]

lemma mem_iff {r} : r ∈ x.roots ↔ ∃ i, x.root i = r := by
  rw [← Finset.mem_coe,coe_roots]; rfl

lemma from_roots (t) : tap x.sym t ≤ rootsTest x.roots t :=
  Test.exact_le.mpr fun _ _ a => funext fun i => a.eq
    (((x.seat i).from_root t).trans (Test.le_sum
      (T := fun r : E.Root => tap r.sym t) (x.mem i)))

lemma to_roots (t) : rootsTest x.roots t ≤ tap x.sym t := by
  refine Test.sum_le.mpr fun r m => ?_
  obtain ⟨i,rfl⟩ := x.mem_iff.mp m
  exact ((x.seat i).to_root t).trans
    (Test.exact_le.mpr fun _ _ a => congrFun (a.eq le_rfl) i)

lemma good (t) : (start x.roots).Good (tap x.sym t) :=
  good_start (Based.exact_iff.mpr x.on_roots) (x.to_roots _)

end Finite

section
variable [Fintype I]

abbrev roster : E.Roster (E.family d) := x

lemma reads (v) (T : Test (E.port v) (∀ i, α i)) :
    (start x.roots).q v (Test.exact 0 x.sym + T.pull x.sym) =
      (E.family d).Q v 0 (T.dil E.D) / E.Z :=
  x.roster.starts_zero v T

lemma entropy {F : Type} (f : (∀ i, α i) → F) :
    (start x.roots).H (tap x.sym) (f ∘ x.sym) =
      (E.family d).ent f * (E.D / E.Z) :=
  x.roster.H_start f

lemma sum_roots {G : Type*} [AddCommMonoid G] (f : E.Root → G) :
    ∑ r ∈ x.roots, f r = ∑ i, f (x.root i) := by
  have u : x.roots = Finset.univ.map ⟨x.root,x.inj⟩ := by
    ext a
    simp only [x.mem_iff, Finset.mem_map, Finset.mem_univ, true_and]
    rfl
  rw [u,Finset.sum_map]; rfl

lemma sum_rate : ∑ r ∈ x.roots, r.e = ∑ i, E.rate (d i) := by simp [x.sum_roots,root]

lemma sum_ht : ∑ r ∈ x.roots, r.ht = ∑ i, E.ht (d i) := by simp [x.sum_roots,root]

/-- Separate reads. -/
def taps (s : I → ℝ) := ∑ i, tap (x.seat i).sym (s i)

lemma taps_good (s) : (start x.roots).Good (x.taps s) := by
  refine good_start (Based.sum_iff.mpr fun i _ => Based.exact_iff.mpr
    ((x.seat i).support (x.mem i))) ?_
  rw [rootsTest,x.sum_roots,taps,Test.sum_stamp]
  exact Test.sum_le.mpr fun i m =>
    ((x.seat i).to_root _).trans (Test.le_sum
      (T := fun i => (tap (x.seat i).sym (s i)).stamp 0) m)

lemma price_taps (s) (v) :
    (start x.roots).q v (widen (x.taps s)) = ∑ i, s i * E.rate (d i) := by
  have h := x.roster.start_price v s 0
  rw [add_zero,Test.zero_dil,E.kit.flow_laws.empty,zero_div,zero_add,
    Flow.Ctx.reveals,Test.sum_pull] at h
  rw [taps,map_sum]
  exact h

end
end Batch
end Env
end OAI.NumberTheory.EllipticRank.LEX
