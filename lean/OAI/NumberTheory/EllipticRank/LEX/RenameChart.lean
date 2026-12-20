module

public import OAI.NumberTheory.EllipticRank.LEX.Rename
public import OAI.NumberTheory.EllipticRank.LEX.Shuffle

/-! Relabeling charts and their price systems. -/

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

variable {A : Type} {c d : E.Chart} {s : Set E.Root} {a : E.Key}

namespace Perm

variable (π : E.Perm)

def chart (c : E.Chart) : E.Chart := c.map π.spot.toEmbedding

@[simp] lemma mem_chart {p} : π.spot p ∈ π.chart c ↔ p ∈ c :=
  Finset.mem_map' π.spot.toEmbedding

@[simp] lemma key_mem {a} : Spot.key (π.key a) ∈ π.chart c ↔ Spot.key a ∈ c :=
  π.mem_chart (p := .key _)

lemma chart_mul (ρ : E.Perm) (c : E.Chart) :
    (π * ρ).chart c = π.chart (ρ.chart c) := by
  ext p
  obtain ⟨p,rfl⟩ := (π * ρ).spot.surjective p
  rw [mem_chart, spot_mul, mem_chart, mem_chart]

@[simp] lemma chart_one (c) : (1 : E.Perm).chart c = c := by
  ext p
  simpa [spot_one] using (1 : E.Perm).mem_chart (c := c) (p := p)

@[simp] lemma inv_chart_chart (c) : (π⁻¹).chart (π.chart c) = c := by
  rw [← chart_mul, inv_mul_cancel, chart_one]

@[simp] lemma chart_inv_chart (c) : π.chart ((π⁻¹).chart c) = c := by
  rw [← chart_mul, mul_inv_cancel, chart_one]

lemma chart_surjective : Function.Surjective π.chart :=
  fun c => ⟨_,π.chart_inv_chart c⟩

lemma chart_mono (h : c ⊆ d) : π.chart c ⊆ π.chart d := by
  intro p m
  obtain ⟨p,rfl⟩ := π.spot.surjective p
  exact π.mem_chart.mpr (h (π.mem_chart.mp m))

def rename (c : E.Chart) : c.ctx.Rename (π.chart c).ctx where
  key := Equiv.subtypeEquiv π.spot (fun _ => π.mem_chart.symm)
  agrees i := (π.spot_bundle i.val).symm

lemma act_emb (c : E.Chart) :
    π.act ∘ (π.chart c).emb = c.emb ∘ (π.rename c).send.symm := by
  funext x p
  change p.sym (π.act _) = p.sym (c.emb _)
  rw [π.act_at]
  by_cases m : p ∈ c
  · rw [c.emb_at m, Chart.emb_at (π.mem_chart.mpr m)]
    exact ((π.rename c).symm_apply ⟨p,m⟩ x).symm
  · simp only [Spot.sym, Chart.emb, π.mem_chart, m, dite_false]
    cases p <;> rfl

lemma Q_chart (c : E.Chart) (v : E.Mode) (u : ℝ) (T : Test (E.port v) E.Ω) :
    (π.chart c).ctx.Q v (fun _ => u) ((T.pull π.act).pull (π.chart c).emb) =
      c.ctx.Q v (fun _ => u) (T.pull c.emb) := by
  rw [Test.pull_pull, π.act_emb, ← Test.pull_pull]
  exact (π.rename c).reindex_symm ..

lemma uses (f : E.Ω → A) (h : Uses c f) : Uses (π.chart c) (f ∘ π.act) :=
  fun _ _ g => h fun p m => by
    rw [π.act_at, π.act_at, g _ (π.mem_chart.mpr m)]

lemma uses_iff {f : E.Ω → A} : Uses (π.chart c) (f ∘ π.act) ↔ Uses c f := by
  refine ⟨fun h => ?_, π.uses f⟩
  have j := (π⁻¹).uses _ h
  rwa [inv_chart_chart, Function.comp_assoc, act_inv_act, Function.comp_id] at j

end Perm

lemma Key.Legal.perm (π : E.Perm) (h : a.Legal) : (π.key a).Legal where
  nonconst := by
    obtain ⟨x,y,t⟩ := h.nonconst
    obtain ⟨x,rfl⟩ := π.act_surjective x
    obtain ⟨y,rfl⟩ := π.act_surjective y
    exact ⟨x,y,by rw [← π.arg]; exact t⟩
  height := h.height
  capacity c := by
    obtain ⟨c,rfl⟩ := π.chart_surjective c
    rw [← π.arg, π.uses_iff, π.key_mem, ← π.res]
    intro u m
    exact (π.Q_chart c none 0 (.exact 1 a.res)).le.trans (h.capacity _ u m)
  recover c := by
    obtain ⟨c,rfl⟩ := π.chart_surjective c
    rw [← π.arg, π.uses_iff, π.key_mem, ← π.res, ← π.pad]
    intro sc m v u d T
    rw [← (π.rename c).reindex, ← (π.rename c).reindex (t := T + _ + _)]
    have back : π.act ∘ ((π.chart c).emb ∘ (π.rename c).send) = c.emb := by
      rw [← Function.comp_assoc, π.act_emb, Function.comp_assoc, Equiv.symm_comp_self,
        Function.comp_id]
    simp only [Test.add_pull, Test.exact_pull, Function.comp_assoc, back]
    exact h.recover c sc m v u d _

lemma Perm.key_surjective (π : E.Perm) : Function.Surjective π.key :=
  fun a => ⟨(π⁻¹).key a, by rw [← Perm.key_mul, mul_inv_cancel, Perm.key_one]⟩

lemma Chart.Sound.perm (h : c.Sound) (π : E.Perm) : (π.chart c).Sound := by
  intro a
  obtain ⟨a,rfl⟩ := π.key_surjective a
  rw [π.key_mem, ← π.arg, π.uses_iff]
  intro m
  exact ⟨(h a m).1.perm _, (h a m).2⟩

lemma Chart.Within.perm (h : c.Within s) (π : E.Perm) :
    (π.chart c).Within (π.root '' s) := by
  intro r m
  obtain ⟨r,rfl⟩ := π.root.surjective r
  exact ⟨r,h r (π.mem_chart.mp m),rfl⟩

lemma On.perm {f : E.Ω → A} (h : On s f) (π : E.Perm) :
    On (π.root '' s) (f ∘ π.act) := by
  obtain ⟨c,g,w,u⟩ := h
  exact ⟨_,g.perm _,w.perm _,π.uses _ u⟩

lemma Based.perm {P : Flow.Ports} {T : Test P E.Ω} (h : Based s T) (π : E.Perm) :
    Based (π.root '' s) (T.pull π.act) := by
  intro r m
  obtain ⟨_,t,rfl⟩ := Test.mem_pull.mp m
  exact (h _ t).perm _

lemma Perm.tendsto_chart (π : E.Perm) : Tendsto π.chart E.charts E.charts := by
  let C := {c : E.Chart // c.Sound}
  let F (c : C) : C := ⟨_,c.2.perm π⟩
  have h : Tendsto F atTop atTop := by
    refine tendsto_atTop.2 fun c => ?_
    exact (eventually_ge_atTop (⟨_,c.2.perm π⁻¹⟩ : C)).mono fun d l => by
      show c.val ⊆ π.chart _
      rw [← π.chart_inv_chart c.val]
      exact π.chart_mono l
  exact tendsto_map'_iff.mpr (tendsto_map.comp h)

lemma Perm.eventually_chart (π : E.Perm) {P : E.Chart → Prop} :
    (∀ᶠ c in E.charts, P (π.chart c)) ↔ (∀ᶠ c in E.charts, P c) :=
  ⟨fun h => ((π⁻¹).tendsto_chart.eventually h).mono fun _ t => by simpa using t,
   π.tendsto_chart.eventually⟩

end Env
end OAI.NumberTheory.EllipticRank.LEX
