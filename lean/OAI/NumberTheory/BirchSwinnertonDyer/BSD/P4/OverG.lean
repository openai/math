module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Kit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.AQSupport
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Complete
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.SupportRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.RankDecay

/-!
# Armed archimedean and rational windows

First prove formal lemmas on moving tightness to larger rings,
and packing to rational spans (local denominator and, optionally,
an extra tameness requirement). Then specialize:

* On the archimedean side: same rank as arithmetic, complete
  for tame approximation, palette cost-closed.
* Ordinary rational side is a rational span; extra tameness
  checked in the archimedean realization.

Published via `Over`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Pack
open Log

variable {A R : Type*} [Ring A] [Ring R] {L : Plot A} {M : Plot R} {I : Sort*}

lemma Tight.map {rk : Rank A} {rk' : Rank R} {C : I → Cut A}
    (h : Tight L rk C) (f : PlotHom L M) (le : ∀ x, rk'.scalar (f.f x) ≤ rk.scalar x) :
    Tight M rk' (fun i => (C i).map f.f) where
  tame r n := f.map_tame (h.tame r n)
  decay := by
    obtain ⟨k,hk,d⟩ := h.decay
    exact ⟨k,hk,fun i n => by rw [Cut.map_tail]; exact (le _).trans (d i n)⟩

private lemma tame_nsmul {J : Type} {b : Budget J} {x : J → R}
    (h : M.Tame b x) (n : ℕ) :
    M.Tame b (fun j => n • x j) := by
  induction n with
  | zero => simp only [zero_smul]; exact Plot.Tame.zero
  | succ n ih => simpa only [succ_nsmul] using ih.add h

namespace Cut

variable {C : Cut A}

lemma Closed.test (s : Subring A) :
    C.Closed s ↔ (∀ n, C.e n ∈ s) → ∀ X,
      (∀ n, C.e n * X ∈ s) → X ∈ s := by
  refine ⟨fun h he X hx => h he (x := fun n => C.e n * X) ⟨fun n => ?_⟩ hx,
    fun h he _ X hg hx => h he X (fun n => ?_)⟩
  · rw [← mul_assoc,C.idem]
  · rw [hg.piece]
    exact s.mul_mem (he _) (hx _)

lemma Closed.rational {f : A →+* R} (hf : RatSpan.IsSpan f) {s : Subring R}
    (hs : C.Closed (s.comap f))
    (step : ∀ (d : ℕ), 0 < d → ∀ x, d • x ∈ s → x ∈ s) :
    (C.map f).Closed s := by
  rw [test] at *
  intro he X hx
  obtain ⟨d,hd,a,ha⟩ := hf.clr X
  apply step d hd
  rw [ha]
  change a ∈ s.comap f
  apply hs he
  intro n
  rw [Subring.mem_comap,map_mul,← ha,mul_smul_comm]
  exact s.nsmul_mem (hx n) _

/-- Can assemble without tameness requirements. -/
structure Full (C : Cut A) : Prop where
  sep : C.Separates
  has (x : ℕ → A) : C.Has x (C.pack x)

lemma full_iff (D : I → Cut A) :
    (∀ i, (D i).Full) ↔ Builds (Plot.any A) D :=
  ⟨fun h => ⟨fun i => (h i).sep,
     fun _ _ _ _ => ⟨trivial,fun _ => (h _).has _⟩⟩,
   fun h i => ⟨h.sep i, fun x =>
     (h.assembly (J := Unit) 0 (fun _ => i) (fun _ => x) trivial).2 ()⟩⟩

lemma Full.closed_range (h : C.Full) (f : A →+* R)
    (sep : (C.map f).Separates) : (C.map f).Closed f.range := by
  rw [Closed.test]
  intro _ X hx
  choose y hy using hx
  refine ⟨C.pack y, sep (fun n => ?_)⟩
  rw [((h.has y).map f).piece, hy, ← mul_assoc, (C.map f).idem]

variable [Algebra ℚ R]

lemma Separates.rational (h : C.Separates) {f : A →+* R} (hf : RatSpan.IsSpan f) :
    (C.map f).Separates := by
  intro x y hx
  obtain ⟨d,hd,a,ha⟩ := hf.clr (x-y)
  have eq : a = 0 := h fun n => hf.inj (by
    rw [map_mul, ← ha, mul_zero, map_zero, mul_smul_comm, mul_sub]
    have := hx n
    rw [map_e] at this
    rw [this, sub_self, smul_zero])
  exact sub_eq_zero.mp (RatSpan.nsmul_inj d hd (by beta_reduce; rw [ha,eq,map_zero,smul_zero]))

lemma Has.rat_smul {D : Cut R} {x : ℕ → R} {X : R} (hx : D.Has x X) (q : ℚ) :
    D.Has (fun n => q • x n) (q • X) where
  piece n := by rw [mul_smul_comm,mul_smul_comm,hx.piece]

end Cut

/-- Assembly on a rational span reduces to checking non-denominator tameness. -/
theorem Builds.rational [Algebra ℚ R] {C : I → Cut A}
    (h : Builds L C) {f : A →+* R} (hf : RatSpan.IsSpan f)
    (den : ∀ {J b} {x : J → R}, M.Tame b x → LocalDenom f.range b x)
    (reflect : ∀ {J b} {x : J → A}, M.Tame b (fun j => f (x j)) → L.Tame b x)
    (last : ∀ {J : Type} (u : J → ℝ) (r : J → I) (x : J → ℕ → R) (X : J → R),
      M.Tame ((Budget.basic u).comp Prod.fst) (fun jn : J × ℕ => x jn.1 jn.2) →
      (∀ j, ((C (r j)).map f).Has (x j) (X j)) →
      LocalDenom f.range (Budget.basic u) X → M.Tame (Budget.basic u) X) :
    Builds M (fun i => (C i).map f) where
  sep i := (h.sep i).rational hf
  assembly {J} u r x ht := by
    let b := Budget.basic u
    let D j := (C (r j)).map f
    let X j := (D j).pack (x j)
    have local_step (t) : ∃ d : ℕ, 0 < d ∧ ∀ j, b.u j ≤ t →
        (D j).Has (x j) (X j) ∧ d • X j ∈ f.range := by
      obtain ⟨d,hd,c⟩ := den ht t
      refine ⟨d,hd,?_⟩
      intro j hj
      choose y hy using show ∀ n, ∃ a, f a = d • x j n from fun n => c (j,n) hj
      have a := (h.assembly (fun _ : Unit => u j) (fun _ => r j) (fun _ => y)
        (reflect ((tame_nsmul (ht.comp (fun z : Unit × ℕ => (j, z.2))) d).congr
          (fun z => (hy z.2).symm)))).2 ()
      have a' : (D j).Has (x j) ((d : ℚ)⁻¹ • f ((C (r j)).pack y)) :=
        ((a.map f).rat_smul _).congr fun n => by rw [hy,RatSpan.cancel_div d hd]
      refine ⟨a'.to_pack, (C (r j)).pack y, ?_⟩
      unfold X
      rw [a'.eq ((h.sep _).rational hf), smul_comm, RatSpan.cancel_div d hd]
    have hp j : (D j).Has (x j) (X j) :=
      let ⟨_,_,e⟩ := local_step (b.u j)
      (e j le_rfl).1
    refine ⟨last u r x X ht hp ?_, hp⟩
    intro t
    obtain ⟨d,hd,e⟩ := local_step t
    exact ⟨d,hd,fun j hj => (e j hj).2⟩

theorem Builds.tame_has {C : I → Cut A}
    (h : Builds L C) {J : Type} (u : J → ℝ) (r : J → I) (x : J → ℕ → A) (X : J → A)
    (ht : L.Tame ((Budget.basic u).comp Prod.fst) (fun jn : J × ℕ => x jn.1 jn.2))
    (hp : ∀ j, (C (r j)).Has (x j) (X j)) : L.Tame (Budget.basic u) X :=
  (h.assembly u r x ht).1.congr fun j => (hp j).eq (h.sep _)

private lemma Builds.tame_tail {C : I → Cut A}
    (h : Builds L C) {J : Type} (u : J → ℝ) (i : I) (k : J → ℕ) :
    L.Tame (Budget.basic u) (fun j => (C i).tail (k j)) := by
  obtain ⟨ht, hp⟩ := h.assembly u (fun _ => i) (fun j n => if n < k j then 0 else 1)
    (L.bit fun j => by split <;> simp)
  refine ht.congr fun j => h.sep i fun n => ?_
  have e (m) : (C i).e n * (C i).e m = if m = n then (C i).e n else 0 := by
    split
    · subst m
      exact (C i).idem _
    · exact (C i).orth (Ne.symm ‹_›)
  rw [(hp j).piece, Cut.tail, mul_sub, Finset.mul_sum]
  simp only [e, Finset.sum_ite_eq', Finset.mem_range]
  split <;> simp

open _root_.CategoryTheory CategoryTheory P3.Vol Filter Topology

/-- Even cost-closed supports suffice: the tails go to zero in cost
by their tameness and exponential rank decay. -/
private lemma Tight.arch_closed {P : Probe} [P.Saturated]
    {W : Ban ℝ P} {hf : W.Finite} {hd : W.dim = 1} {C : I → Cut (End W)}
    (h : Tight (archPlot W) (W.logRank hf hd) C)
    (s : Subring (End W)) (hs : IsClosed (s : Set (End W))) (i : I) :
    (C i).Closed s := by
  obtain ⟨k, _, d⟩ := h.decay
  have lim : Tendsto (fun n => (C i).tail (k*n)) atTop (𝓝 0) := by
    have t := (h.builds (Ban.complete W hf hd)).tame_tail
      (fun x : Unit × ℕ => |(0:ℝ)| + x.2) i (fun x => k*x.2)
    have a := ScaledWeight.tsum_rank (v := 0) (T := 0) (w := 0)
      (F := fun (_ : Unit) n => ((C i).tail (k*n)).asHom) t
      (fun _ n => (Ban.costRank hf _).toCostShrink.mono
        (by simpa [Ban.logRank_scalar] using d i n))
    exact (a.1 ()).tendsto_atTop_zero
  rw [Cut.Closed.test]
  intro _ X hx
  have l : Tendsto (fun n => (1 - (C i).tail (k*n)) * X) atTop (𝓝 X) := by
    simpa using ((tendsto_const_nhds (x := 1)).sub lim).mul_const X
  refine hs.mem_of_tendsto l (Eventually.of_forall fun _ => ?_)
  rw [Cut.one_sub_tail, Finset.sum_mul]
  exact s.sum_mem (fun _ _ => hx _)

end BSD.P4.Pack

namespace BSD.P4.Pool.Kit
open Log Pack P3.Vol

variable {C : Context} {s : Bead.Spec} (k : Kit C s)

theorem armedArch :
    Armed (archPlot C.R.W.arch) C.R.paletteReal.live
      (fun P : Pool C => (k.win P).map C.R.W.actArchA) := by
  have ht : Tight (archPlot C.R.W.arch)
      (C.R.W.arch.logRank C.R.W.finite C.R.W_dim)
      (rows (fun P => (k.win P).map C.R.W.actArchA)) :=
    k.tight.map (C.R.W.aAQHom.trans C.R.W.archAQHom) fun x => by
      rw [Ban.logRank_scalar, Lat.logRankA_scalar]
      exact le_rfl
  refine ⟨ht.builds (Ban.complete _ _ _), fun _ _ _ => k.armed.e ..,
    fun _ _ => k.armed.d .., fun P S _ t => ht.arch_closed _ ?_ (P,t)⟩
  exact C.R.realSupport_closed _

theorem armedAQ :
    Armed C.R.W.plotAQ C.R.paletteAQ.live (fun P : Pool C => (k.win P).map C.R.W.aAQ) where
  builds := by
    apply k.armed.builds.rational C.R.W.aAQ_isSpan
    · intro J b x ht
      rw [C.R.W.aAQ_range]
      exact ht.2
    · exact fun ht => (C.R.W.plotAQ_tame_aAQ_iff).mp ht
    · intro J u r x X ht hp hd
      rw [C.R.W.aAQ_range] at hd
      exact ⟨k.armedArch.builds.tame_has _ r (fun j n => C.R.W.archAQ (x j n)) _
        ht.1 (fun j => (hp j).map C.R.W.archAQ), hd⟩
  e P t n := k.armed.e P t n
  d P n := k.armed.d P n
  closed P S h t := Cut.Closed.comap C.R.W.archAQ (k.armedArch.closed P S h t)

end BSD.P4.Pool.Kit

end OAI.NumberTheory.BirchSwinnertonDyer
