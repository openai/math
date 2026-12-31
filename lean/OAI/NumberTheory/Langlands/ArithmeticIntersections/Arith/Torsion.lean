module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CompletionPersistence
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormComponentTopology
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormInterval
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetricIntegral
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionPart
import OAI.NumberTheory.Langlands.RankedLimit

/-!
# Torsion lattices and unions in a form-complete arithmetic

Part of `amb:completion`.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
open scoped Ac

variable {R : Arith}

private theorem cover_complete [FormComplete R]
    (A : R.Bundle) {X : R.C} [IsTorsion X] {q : Mor A.obj X} (hq : q.Epic) :
    CompleteSpace (Sb X) := by
  have hq0 : R.η.map q = 0 := IsTorsion.zero.eq_to _
  have ex (U : Sb X) : ∃ L : A.form.Component,
      L ≤ A.form.base ∧ A.shadow L.val = q.pull U := by
    have hf : A.fiber (q.pull U) = ⊤ := by
      rw [Bundle.fiber, R.exact.sub_pull, hq0]
      simp [A.iso.hom_epic.range]
    obtain ⟨L, hL, e⟩ := A.exists_shadow _ hf
    exact ⟨⟨L, Form.edist_lt_of_le hL⟩, hL, e⟩
  choose t hle hsh using ex
  have he {U V} : t U ≤ t V ↔ U ≤ V := by
    change (t U).val ≤ (t V).val ↔ _
    rw [← A.shadow_le_shadow (hle U) (hle V), hsh, hsh, hq.pull_le_pull]
  have r : Set.range t = Set.Icc (t ⊥) A.form.base := by
    ext L
    refine ⟨?_, fun ⟨h, h'⟩ => ?_⟩
    · rintro ⟨U, rfl⟩
      exact ⟨he.mpr bot_le, hle U⟩
    · have hk : q.ker ≤ A.shadow L.val := by
        have := (A.shadow_le_shadow (hle ⊥) h').mpr h
        rwa [hsh, Mor.pull_bot] at this
      let U := q.push (A.shadow L.val)
      have e : A.shadow (t U).val = A.shadow L.val :=
        (hsh U).trans (by rw [show U = q.push _ from rfl, Mor.pull_push, sup_eq_left.mpr hk])
      exact ⟨U, le_antisymm ((A.shadow_le_shadow (hle U) h').mp e.le)
        ((A.shadow_le_shadow h' (hle U)).mp e.ge)⟩
  have meet (U V) : t U ⊓ t V = t (U ⊓ V) := by
    obtain ⟨W, e⟩ : t U ⊓ t V ∈ Set.range t := r.symm ▸
      ⟨le_inf (he.mpr bot_le) (he.mpr bot_le), inf_le_left.trans (hle _)⟩
    exact le_antisymm
      (e ▸ he.mpr (le_inf (he.mp (e.le.trans inf_le_left)) (he.mp (e.le.trans inf_le_right))))
      (le_inf (he.mpr inf_le_left) (he.mpr inf_le_right))
  have rate (U) : Ranked.rk (t U) = R.deg q.ker.obj + Ranked.rk U := by
    change (t U).val.deg = _
    rw [← A.deg_shadow (hle U), hsh, R.deg_pull_of_epic hq]
    rfl
  have i : Isometry t := Isometry.of_dist_eq fun U V => by
    rw [dist_eq_rdist, dist_eq_rdist]
    simp only [rdist, gap, meet, rate, add_sub_add_left_eq_sub]
  apply i.isUniformInducing.completeSpace
  rw [r]
  have := RankMetric.orderClosedTopology A.form.Component
  exact isClosed_Icc.isComplete

public theorem FormTorsionCompleteAPI.proved : FormTorsionCompleteAPI where
  complete R _ := ⟨fun X _ => by
    obtain ⟨B, _, hb, h⟩ := R.cover' X
    have : IsBundle B := ⟨hb⟩
    exact cover_complete (.of B) h⟩

open Filter Topology

variable {X Y : R.C}

private theorem rk_range {f : Mor X Y} (h : f.Monic) : R.rk f.range.obj = R.rk X :=
  R.rk_iso (f.range.incl_monic.iso h f.range.range_incl)

private theorem rk_monic {f : Mor X Y} (h : f.Monic) : R.rk X ≤ R.rk Y := by
  rw [R.rk_exact ⟨h, f.exact_range, f.range.proj_epic⟩]
  exact le_add_of_nonneg_right (R.rk_nonneg _)

private theorem rk_diff {U V : Sb X} (h : U ≤ V) :
    R.rk V.obj = R.rk U.obj + R.rk (U.proj.push V).obj := by
  have e := R.rk_exact (V.incl ≫ₐ U.proj).short_factor
  rw [Mor.ker_seq, Mor.range_seq, Sb.range_incl, Sb.ker_proj] at e
  have hk (W : Sb V.obj) :
      R.rk W.obj = R.rk (V.incl.push W).obj := by
    rw [← rk_range (W.incl_monic.seq V.incl_monic), Mor.range_seq, Sb.range_incl]
  rwa [hk, Mor.push_pull, Sb.range_incl, inf_eq_left.mpr h] at e

private theorem top_union {A : ℕ → R.C} {i : ∀ n, Mor (A n) X}
    (mi : ∀ n, (i n).Monic) (hr : ∀ n, R.rk (A n) = R.rk X)
    (hd : Tendsto (fun n => R.deg (A n)) atTop (𝓝 (R.deg X)))
    (U : Sb X) (hu : ∀ n, (i n).range ≤ U) : U = ⊤ := by
  have hur : R.rk U.obj = R.rk X := by
    apply le_antisymm (rk_monic U.incl_monic)
    rw [← hr 0, ← rk_range (mi 0)]
    exact rk_monic (Sb.ofLE_monic (hu 0))
  have hud : R.deg X ≤ R.deg U.obj := le_of_tendsto' hd fun n => by
    rw [← R.deg_range_of_monic (mi n)]
    exact R.deg_le_of_le (hu n) ((rk_range (mi n)).trans ((hr n).trans hur.symm))
  simpa using (R.isIso_of_deg U.incl_monic hur hud).epic.range

private theorem chain_union [Complete R] (U : ℕ → Sb X) (h : Monotone U)
    (hr : ∀ n, R.rk (U n).obj = R.rk (U 0).obj) :
    ∃ V, (∀ n, U n ≤ V) ∧ R.rk V.obj = R.rk (U 0).obj ∧
      Tendsto (fun n => R.deg (U n).obj) atTop (𝓝 (R.deg V.obj)) := by
  -- The interval above U₀ with fixed rank is governed by torsion.
  let Q := U 0
  let T := R.tors Q.quot
  let put : Sb T.obj → Sb X := fun x => Q.proj.pull (T.incl.push x)
  have add (x) : R.deg (put x).obj = R.deg Q.obj + Ranked.rk x := by
    dsimp only [put]
    rw [R.deg_pull_of_epic Q.proj_epic, Sb.ker_proj,
      R.deg_push_of_monic T.incl_monic]; rfl
  have rate {V} (hv : Q ≤ V) : R.rk V.obj = R.rk Q.obj ↔ Q.proj.push V ≤ T := by
    rw [rk_diff hv, add_eq_left, R.rk_eq_zero]
    exact R.le_tors.symm
  let v (n : ℕ) := T.incl.pull (Q.proj.push (U n))
  have recovers (n) : put (v n) = U n := by
    have h0 := h (Nat.zero_le n)
    dsimp only [put, v]
    rw [Mor.push_pull, Sb.range_incl, inf_eq_left.mpr ((rate h0).mp (hr n)),
      Mor.pull_push, Sb.ker_proj, sup_eq_left.mpr h0]
  have mp : Monotone put := Q.proj.pull_mono.comp T.incl.push_mono
  have mv : Monotone v := T.incl.pull_mono.comp (Q.proj.push_mono.comp h)
  let x := ⨆ n, v n
  have grows (n) : U n ≤ put x := (recovers n).symm.trans_le (mp (le_iSup _ n))
  refine ⟨_, grows, (rate (grows 0)).mpr ?_, ?_⟩
  · dsimp only [put]
    rw [Q.proj_epic.push_pull]
    exact (T.incl.push_mono le_top).trans_eq (by simp)
  · simp_rw [add]
    have : SupConvergenceClass (Sb T.obj) := RankMetric.supConvergenceClass _
    have ht : Tendsto v atTop (𝓝 x) := tendsto_atTop_iSup mv
    exact (tendsto_const_nhds.add ((continuous_rk.tendsto _).comp ht)).congr'
      (.of_forall fun n => (add (v n)).symm.trans (by rw [recovers]))

private theorem epic_iso {f : Mor X Y} (e : f.Epic)
    (hr : R.rk X = R.rk Y) (hd : R.deg X = R.deg Y) : f.IsIso := by
  have s : ShortExactA f.ker.incl f := ⟨f.ker.incl_monic, f.exact_ker, e⟩
  rw [R.rk_exact s, add_eq_right, R.rk_eq_zero] at hr
  rw [R.deg_exact s, add_eq_right] at hd
  exact (Mor.monic_iff_ker.mpr (R.eq_bot_of_deg_eq_zero hd)).isIso e

/-- An increasing degree-dense full-rank sequence of subobjects
is a categorical colimit. -/
public theorem glue_chain [Complete R] {A : ℕ → R.C} {i : ∀ n, Mor (A n) X}
    (mi : ∀ n, (i n).Monic) (hr : ∀ n, R.rk (A n) = R.rk X)
    (hd : Tendsto (fun n => R.deg (A n)) atTop (𝓝 (R.deg X)))
    (a : ∀ n, Mor (A n) (A (n+1))) (hi : ∀ n, a n ≫ₐ i (n+1) = i n)
    (f : ∀ n, Mor (A n) Y) (hf : ∀ n, a n ≫ₐ f (n+1) = f n) :
    ∃! g, ∀ n, i n ≫ₐ g = f n := by
  -- Increasing chain of graphs.
  let j n := bip.lift (i n) (f n)
  have mj (n) : (j n).Monic :=
    Mor.Monic.of_seq (g := bip.fst) (by simpa [j] using mi n)
  have step (n) : a n ≫ₐ j (n+1) = j n := by rw [bip.seq_lift, hi, hf]
  let U n := (j n).range
  have grows : Monotone U := monotone_nat_of_le_succ fun n => by
    change (j n).range ≤ _
    rw [← step]
    exact Mor.range_seq_le ..
  have r (n) : R.rk (U n).obj = R.rk X := (rk_range (mj n)).trans (hr n)
  obtain ⟨G, le, rG, lim⟩ := chain_union U grows fun n => (r n).trans (r 0).symm
  have dG : R.deg G.obj = R.deg X :=
    tendsto_nhds_unique (lim.congr (fun n => R.deg_range_of_monic (mj n))) hd
  -- The union projects isomorphically to X.
  have ep : (G.incl ≫ₐ bip.fst).Epic := by
    refine Mor.epic_iff_range.mpr (top_union mi hr hd _ (fun n => ?_))
    have e := bip.fst.push_mono (le n)
    rw [Mor.range_seq, G.range_incl]
    dsimp only [U] at e
    rw [← Mor.range_seq] at e
    simpa [j] using e
  let e := (epic_iso ep (rG.trans (r 0)) dG).iso
  let g := e.inv ≫ₐ G.incl ≫ₐ bip.snd
  have hg (n) : i n ≫ₐ g = f n := by
    obtain ⟨k, hk⟩ := G.incl_monic.exists_lift (j n) (by rw [G.range_incl]; exact le n)
    have e₁ : k ≫ₐ e.hom = i n := by
      simpa [j] using! congrArg (· ≫ₐ bip.fst) hk
    have e₂ : k ≫ₐ G.incl ≫ₐ bip.snd = f n := by
      simpa [j] using congrArg (· ≫ₐ bip.snd) hk
    dsimp only [g]
    rw [← e₁]
    simpa using e₂
  refine ⟨g, hg, fun g' hg' => ?_⟩
  have : (g' - g).ker = ⊤ := top_union mi hr hd _ fun n => by
    rw [Mor.range_le_ker_iff, Mor.seq_sub, hg' n, hg n, sub_self]
  rw [← sub_eq_zero, ← Mor.aid_seq (g' - g), ← Mor.range_le_ker_iff, this]
  exact le_top

namespace Form

variable {P : R.G} {L M N : Form P}

/-- Inclusion on representatives. -/
public noncomputable def arrowOfLE (h : L ≤ M) : Mor L.rep.obj M.rep.obj :=
  M.rep.fromForm (show L ≤ M.rep.form by simpa)

public theorem map_arrowOfLE (h : L ≤ M) :
    L.rep.map M.rep (arrowOfLE h) = aid P :=
  M.rep.map_fromForm _

public theorem arrowOfLE_monic (h : L ≤ M) : (arrowOfLE h).Monic :=
  M.rep.fromForm_monic _

public theorem arrowOfLE_trans (h : L ≤ M) (h' : M ≤ N) :
    arrowOfLE h ≫ₐ arrowOfLE h' = arrowOfLE (h.trans h') := by
  apply L.rep.map_injective N.rep
  rw [Bundle.map_seq L.rep M.rep, map_arrowOfLE, map_arrowOfLE, map_arrowOfLE]
  exact Mor.aid_seq (aid P)

public theorem cauchySeq_of_monotone {x : ℕ → Form P} (h : Monotone x)
    (hb : BddAbove (Set.range (fun n => (x n).deg))) :
    CauchySeq x := by
  have hd : Monotone (fun n => (x n).deg) := deg_mono.comp h
  have hc := (tendsto_atTop_ciSup hd hb).cauchySeq
  rw [EMetric.cauchySeq_iff] at hc ⊢
  intro ε hε
  obtain ⟨n, hn⟩ := hc ε hε
  refine ⟨n, fun m hm k hk => ?_⟩
  have e (i j : ℕ) (hij : i ≤ j) :
      edist (x i) (x j) = edist (x j).deg (x i).deg := by
    rw [edist_of_le (h hij), edist_dist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hd hij))]
  rcases le_total m k with hmk | hkm
  · exact (e m k hmk).trans_lt (hn _ hk _ hm)
  · rw [edist_comm, e _ _ hkm]
    exact hn _ hm _ hk

/-- Increasing sequences of forms bounded above in degree have unions.
Last clause: these really are unions (filtered colimits) on coherent objects,
not just order suprema. -/
public theorem exists_union [FormComplete R] {x : ℕ → Form P} (h : Monotone x)
    (hb : BddAbove (Set.range (fun n => (x n).deg))) :
    ∃ y : Form P, ∃ hy : ∀ n, x n ≤ y,
      IsLUB (Set.range x) y ∧ Tendsto x atTop (𝓝 y) ∧
      ∀ {Z : R.C} (f : ∀ n, Mor (x n).rep.obj Z),
        (∀ n, arrowOfLE (h (Nat.le_succ n)) ≫ₐ f (n+1) = f n) →
        ∃! g, ∀ n, arrowOfLE (hy n) ≫ₐ g = f n := by
  obtain ⟨y, lim⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_monotone h hb)
  have hy (n) : x n ≤ y := ge_of_tendsto lim ((eventually_ge_atTop n).mono fun _ hn => h hn)
  have hlub : IsLUB (Set.range x) y :=
    ⟨by rintro _ ⟨n,rfl⟩; exact hy n, fun _ hu => le_of_tendsto' lim fun n => hu ⟨_, rfl⟩⟩
  refine ⟨y, hy, hlub, lim, fun f hf => ?_⟩
  let := FormTorsionCompleteAPI.proved
  have := FormTorsionCompleteAPI.complete R
  apply glue_chain (fun n => arrowOfLE_monic (hy n)) _
    ((continuous_deg.tendsto _).comp lim) _
    (fun n => arrowOfLE_trans _ _) _ hf
  intro n
  exact (R.rank_iso (x n).rep.iso).trans (R.rank_iso y.rep.iso).symm

end Form
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
