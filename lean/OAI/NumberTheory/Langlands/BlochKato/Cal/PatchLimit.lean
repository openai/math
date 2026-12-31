module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Calibrated

/-!
# Patch principle

Along an iterated ultrafilter on patches, a spot or randomized spot doesn't have to
be a simple iterated ultrafilter itself. But it is in the limit of single-patch
spot laws; enough to test open bounds on such laws.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal

open Filter _root_.MeasureTheory
open scoped Topology

variable {N I H : Type}

/-- `V` lies above limiting patches: any predicate holding under every good
single-patch ultrafilter from some point on holds under `V`. -/
def PatchLimit (L : UFrame N) (V : UFrame H) (good : N → UFrame H → Prop) : Prop :=
  ∀ {P : H → Prop},
    (∀ᶠ n in L.f, ∀ U, good n U → ∀ᶠ s in U.f, P s) → ∀ᶠ s in V.f, P s

variable {L : UFrame N} {V : UFrame H} {good : N → UFrame H → Prop}

lemma PatchLimit.refine (h : PatchLimit L V good) {Q : H → Prop} (hQ : ∀ᶠ s in V.f, Q s) :
    PatchLimit L V (fun n U => good n U ∧ ∀ᶠ s in U.f, Q s) := by
  intro P hp
  suffices ∀ᶠ s in V.f, Q s → P s from hQ.mp this
  apply h
  filter_upwards [hp] with n hn
  intro U hu
  by_cases hq : ∀ᶠ s in U.f, Q s
  · exact (hn U ⟨hu, hq⟩).mono fun _ hs _ => hs
  · have : ∀ᶠ s in U.f, ¬Q s := Ultrafilter.eventually_not.mpr hq
    exact this.mono fun _ hs hsq => (hs hsq).elim

variable {Y : Type} [TopologicalSpace Y] [LocallyCompactSpace Y]

/-- To check an open bound depending on a limiting pose, check it on
single patches at nearby poses. -/
lemma PatchLimit.tube (h : PatchLimit L V good)
    {f : H → Y} {y : Y} (hf : Tendsto f V.f (𝓝 y))
    {K : Set Y} (hy : K ∈ 𝓝 y)
    {P : H → Prop}
    (hp : ∀ᶠ n in L.f, ∀ U, good n U → ∀ x ∈ K, Tendsto f U.f (𝓝 x) → ∀ᶠ s in U.f, P s) :
    ∀ᶠ s in V.f, P s := by
  obtain ⟨A, hc, ha, hk⟩ := exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.mpr hy)
  have hyA : ∀ᶠ s in V.f, f s ∈ A := hf (mem_interior_iff_mem_nhds.mp ha)
  apply h.refine hyA
  filter_upwards [hp] with n hn
  rintro U ⟨hu, hy'⟩
  obtain ⟨x, hx, hf'⟩ := hc.ultrafilter_le_nhds' (U.ultra.map f) hy'
  exact hn U hu x (interior_subset (hk hx)) hf'

lemma PatchLimit.tendsto (h : PatchLimit L V good) {f : H → ℝ} {x : ℝ}
    (hp : ∀ᶠ n in L.f, ∀ U, good n U → Tendsto f U.f (𝓝 x)) :
    Tendsto f V.f (𝓝 x) :=
  fun _ hs => h (hp.mono fun _ hn U hu => hn U hu hs)

section source

/-- Pull a patch limit back through an observation. -/
lemma patchLimit_comap {f : H → I} {p : Filter I}
    (hf : Tendsto f V.f p)
    {J : Type} {q : Filter J} {view : H → J} {which : H → N}
    (incl : N → J → I)
    (back : ∀ n b s, f s = incl n b → which s = n ∧ view s = b)
    (merge : ∀ Q : I → Prop,
      (∀ᶠ n in L.f, ∀ᶠ b in q, Q (incl n b)) → ∀ᶠ a in p, Q a) :
    PatchLimit L V (fun n U => (∀ᶠ s in U.f, which s = n) ∧ Tendsto view U.f q) := by
  intro P hp
  suffices ∀ᶠ a in p, ∀ s, f s = a → P s from
    (hf.eventually this).mono fun s hs => hs s rfl
  apply merge
  filter_upwards [hp] with n hn
  let F := comap view q ⊓ 𝓟 {s | which s = n}
  have hF : ∀ᶠ s in F, P s := by
    refine mem_iff_ultrafilter.mpr fun u hu => ?_
    obtain ⟨ha, hb⟩ := le_inf_iff.mp hu
    exact hn ⟨u⟩ ⟨le_principal_iff.mp hb, tendsto_iff_comap.mpr ha⟩
  have hq : ∀ᶠ s in comap view q, which s = n → P s :=
    eventually_inf_principal.mp hF
  obtain ⟨S, hs, hS⟩ := mem_comap.mp hq
  filter_upwards [hs] with b hb
  intro s hsb
  obtain ⟨hw, hv⟩ := back n b s hsb
  exact hS (show view s ∈ S from hv.symm ▸ hb) hw

variable {W : UFrame I} {i : H → N × I}

lemma patchLimit_prod (h : Tendsto i V.f (L.prod W).f) :
    PatchLimit L V
      (fun n U => (∀ᶠ s in U.f, (i s).1 = n) ∧ Tendsto (fun s => (i s).2) U.f W.f) :=
  patchLimit_comap h (fun n j => (n,j)) (fun _ _ _ hs => ⟨congrArg Prod.fst hs,
    congrArg Prod.snd hs⟩) (fun _ h => h)

lemma Hits.patchLimit {Ω : I → Type} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ j, Measure (Ω j)}
    {w : ∀ s, Ω (i s).2}
    (h : Hits (L.prod W) (fun j => μ j.2) V i w) :
    PatchLimit L V
      (fun n U => (∀ᶠ s in U.f, (i s).1 = n) ∧ Hits W μ U (fun s => (i s).2) w) := by
  refine patchLimit_comap h (fun n b => ⟨(n,b.1), b.2⟩) ?_ ?_
  · intro n b s hs
    exact ⟨congrArg (fun z => z.1.1) hs,
      congrArg (fun z => (⟨z.1.2,z.2⟩ : Sigma Ω)) hs⟩
  intro Q hQ A ha
  change ∀ᶠ j in (L.prod W).f, μ j.2 {x | ¬ Q ⟨j,x⟩} ∈ A
  rw [UFrame.eventually_prod]
  filter_upwards [hQ] with n hn
  exact hn ha

end source

/-- Convergence via a tube of majorants tending to zero. -/
lemma PatchLimit.squeeze (h : PatchLimit L V good)
    {pose : H → Y} {y : Y} (hf : Tendsto pose V.f (𝓝 y))
    {K : Set Y} (hy : K ∈ 𝓝 y)
    {f : H → ℝ} {a : ℝ}
    (err : Y → ℝ) (he : Tendsto err (𝓝 y) (𝓝 0))
    (hp : ∀ᶠ n in L.f, ∀ U, good n U → ∀ x ∈ K, Tendsto pose U.f (𝓝 x) →
      ∃ g : H → ℝ, Tendsto g U.f (𝓝 (err x)) ∧ (∀ᶠ s in U.f, dist (f s) a ≤ g s)) :
    Tendsto f V.f (𝓝 a) := by
  refine Metric.tendsto_nhds.mpr fun ε heps => ?_
  apply h.tube hf (inter_mem hy (he (gt_mem_nhds heps)))
  filter_upwards [hp] with n hn
  rintro U hu x ⟨hx, hy'⟩ hf'
  obtain ⟨g, hg, hf⟩ := hn U hu x hx hf'
  change err x < ε at hy'
  filter_upwards [hf, hg.eventually (gt_mem_nhds hy')] with s hs he'
  exact lt_of_le_of_lt hs he'

open EN Probability.Langlands.Cov

variable {κ : Type} {E : κ → Type} {W : H → Type} [∀ i, CommRing (W i)] [∀ i, Finite (W i)]
  {X : H → Geo finiteKit} {Ω : H → Type}
  {r : ℝ} {c c' : Tapestry E W X}
  {e : ∀ i, Eye (X i) (Ω i)} {w : ∀ i, Ω i}

/-! ## Congruence helpers -/

lemma Weighs.congr (h : Weighs V.f r c) (eq : ∀ᶠ i in V.f, c i = c' i) :
    Weighs V.f r c' where
  pos := h.pos
  rate := h.rate
  metric S P Q := (h.metric S P Q).congr' (by
    filter_upwards [eq] with s hs using by rw [hs])
  longitude S P Q := (h.longitude S P Q).congr' (by
    filter_upwards [eq] with s hs using by rw [hs])
  thermal S P t := (h.thermal S P t).congr' (by
    filter_upwards [eq] with s hs using by rw [hs])

lemma WeighsAt.congr (h : WeighsAt V.f r c e w) (eq : ∀ᶠ i in V.f, c i = c' i) :
    WeighsAt V.f r c' e w := by
  intro m _ _ S P Q _ _ ht hz
  exact (h S P Q ht hz).congr' (by
    filter_upwards [eq] with s hs using by rw [hs])

variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
  {S : Stack E m} {T : Stack E n} {A B : ∀ i, Matrix n m (W i)}

lemma Binds.congr {M} (h : Binds V.f c S T A M) (eq : ∀ᶠ i in V.f, c i = c' i)
    (e : ∀ᶠ i in V.f, A i = B i) :
    Binds V.f c' S T B M := by
  intro Q
  exact (h Q).congr' (by
    filter_upwards [eq,e] with s hs hs' using by rw [hs,hs'])

lemma RingsAt.congr {M} (h : RingsAt V.f r c e w S T A M) (eq : ∀ᶠ i in V.f, c i = c' i) :
    RingsAt V.f r c' e w S T A M := by
  intro _ ht _ _ ha hz
  exact (h ht ha hz).congr' (by
    filter_upwards [eq] with s hs using by rw [hs])

end OAI.NumberTheory.Langlands.BlochKato.Cal
