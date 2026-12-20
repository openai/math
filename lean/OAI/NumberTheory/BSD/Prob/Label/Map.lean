module

public import OAI.NumberTheory.BSD.Prob.Label.Basic
public import Mathlib.MeasureTheory.Measure.AEMeasurable
public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated

/-!
# Measurable functions of labels

Data processing. Arguments like measure map; primed lemmas allow
almost everywhere measurable functions (w.r.t. `x.mass`). For
nonmeasurable target event only a cut inequality holds in general,
like `le_map_apply` for measures.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter OAI.NumberTheory.HeckeWeil.AR
open scoped ENNReal Topology

namespace OAI.NumberTheory.BSD

variable {L M : Type*} [RankLat L] [RankLat M]
variable {α : Type*} [MeasurableSpace α]

namespace Label

variable {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
variable {x : Label L α} {f : α → β}

variable (x) {s : Set β}

lemma ev_map' (hf : AEMeasurable f x.mass) (hs : MeasurableSet s) :
    (x.map f).ev s = x.ev (f ⁻¹' s) := by
  suffices ∀ t, MeasurableSet t → (x.map f).ev t = x.ev (f ⁻¹' t) from this _ hs
  refine choose_spec (p := fun y => ∀ t, MeasurableSet t → y.ev t = x.ev (f ⁻¹' t)) ?_
    (h := fun _ => (nonempty_value x).map f)
  let y : Label L β := {
    mass := x.mass.map f
    raw := fun t _ => x.cell (f ⁻¹' t)
    len_raw := fun ht =>
      (x.ofReal_len_ev _).trans (Measure.map_apply_of_aemeasurable hf ht).symm
    raw_mono := fun h => x.cell_mono (preimage_mono h)
    raw_univ := x.cell_univ
    raw_compl := fun ht => x.cell_compl' (hf.nullMeasurableSet_preimage ht)
  }
  exact ⟨y, fun t ht => congrArg Cell.yes (y.raw_eq ht).symm⟩

lemma ev_map (hf : Measurable f) (hs : MeasurableSet s) :
    (x.map f).ev s = x.ev (f ⁻¹' s) :=
  x.ev_map' hf.aemeasurable hs

lemma cell_map' (hf : AEMeasurable f x.mass) (hs : MeasurableSet s) :
    (x.map f).cell s = x.cell (f ⁻¹' s) := by
  refine Cell.ext (x.ev_map' hf hs) ?_
  rw [no_cell _ hs, ev_map' _ hf hs.compl,
    no_cell' _ (hf.nullMeasurableSet_preimage hs), preimage_compl]

lemma cell_map (hf : Measurable f) (hs : MeasurableSet s) :
    (x.map f).cell s = x.cell (f ⁻¹' s) :=
  x.cell_map' hf.aemeasurable hs

lemma mass_map' (hf : AEMeasurable f x.mass) : (x.map f).mass = x.mass.map f :=
  Measure.ext fun s hs => by
    rw [Measure.map_apply_of_aemeasurable hf hs, ← ofReal_len_ev, ev_map' _ hf hs, ofReal_len_ev]

lemma mass_map (hf : Measurable f) : (x.map f).mass = x.mass.map f :=
  x.mass_map' hf.aemeasurable

lemma law_map' (hf : AEMeasurable f x.mass) : (x.map f).law = x.law.map f := by
  rw [law, law, Measure.map_smul _ hf, mass_univ, mass_univ, mass_map' _ hf]

lemma law_map (hf : Measurable f) : (x.map f).law = x.law.map f :=
  x.law_map' hf.aemeasurable

lemma of_ae_map (hf : AEMeasurable f x.mass) {P : β → Prop}
    (h : ∀ᵐ b ∂(x.map f).mass, P b) : ∀ᵐ a ∂x.mass, P (f a) :=
  ae_of_ae_map hf (x.mass_map' hf ▸ h)

lemma cell_map₀ (hf : AEMeasurable f x.mass)
    (hs : NullMeasurableSet s (x.map f).mass) :
    (x.map f).cell s = x.cell (f ⁻¹' s) := by
  rw [← cell_toMeasurable (x.map f), cell_map' _ hf (measurableSet_toMeasurable ..)]
  exact x.cell_congr (x.of_ae_map hf hs.toMeasurable_ae_eq)

lemma ev_map₀ (hf : AEMeasurable f x.mass)
    (hs : NullMeasurableSet s (x.map f).mass) :
    (x.map f).ev s = x.ev (f ⁻¹' s) :=
  congrArg Cell.yes (x.cell_map₀ hf hs)

lemma ae_map_iff (hf : AEMeasurable f x.mass) {P : β → Prop}
    (hp : MeasurableSet {b | P b}) :
    (∀ᵐ b ∂(x.map f).mass, P b) ↔ ∀ᵐ a ∂x.mass, P (f a) := by
  trans (x.map f).ev {b | P b} = ⊤
  · exact ((x.map f).ev_eq_top hp).symm
  rw [x.ev_map' hf hp,
    x.ev_eq_top' (hf.nullMeasurableSet_preimage hp)]
  rfl

lemma le_cell_map (hf : AEMeasurable f x.mass) (s : Set β) :
    x.cell (f ⁻¹' s) ≤ (x.map f).cell s := by
  rw [← cell_toMeasurable (x.map f), cell_map' _ hf (measurableSet_toMeasurable ..)]
  exact x.cell_mono (preimage_mono (subset_toMeasurable ..))

lemma le_ev_map (hf : AEMeasurable f x.mass) (s : Set β) :
    x.ev (f ⁻¹' s) ≤ (x.map f).ev s :=
  (x.le_cell_map hf s).1

lemma comp_aemeasurable {g : β → γ} (hg : AEMeasurable g (x.map f).mass)
    (hf : AEMeasurable f x.mass) : AEMeasurable (g ∘ f) x.mass :=
  AEMeasurable.comp_aemeasurable (x.mass_map' hf ▸ hg) hf

@[simp] lemma map_id : x.map id = x :=
  ext fun _ hs => x.ev_map measurable_id hs

@[simp] lemma map_id' : x.map (fun a => a) = x := x.map_id

lemma map_map' {g : β → γ} (hg : AEMeasurable g (x.map f).mass)
    (hf : AEMeasurable f x.mass) :
    (x.map f).map g = x.map (g ∘ f) := by
  refine ext fun s hs => ?_
  rw [ev_map' _ hg hs, x.ev_map₀ hf (hg.nullMeasurableSet_preimage hs),
    x.ev_map' (x.comp_aemeasurable hg hf) hs, preimage_comp]

lemma map_map {g : β → γ} (hg : Measurable g) (hf : Measurable f) :
    (x.map f).map g = x.map (g ∘ f) :=
  x.map_map' hg.aemeasurable hf.aemeasurable

lemma map_congr (hf : AEMeasurable f x.mass) {g : α → β}
    (h : f =ᵐ[x.mass] g) : x.map f = x.map g := by
  refine ext fun s hs => ?_
  rw [ev_map' _ hf hs, ev_map' _ (hf.congr h) hs]
  exact x.ev_congr (h.mono fun _ h => congrArg (· ∈ s) h)

lemma map_eq_iff' [MeasurableSpace.CountablySeparated β] {g : α → β}
    (hf : AEMeasurable f x.mass) (hg : AEMeasurable g x.mass) :
    x.map f = x.map g ↔ f =ᵐ[x.mass] g := by
  refine ⟨fun h => ?_, x.map_congr hf⟩
  refine EventuallyEq.of_forall_separating_preimage MeasurableSet fun s hs => ?_
  rw [← x.ev_eq_iff' (hf.nullMeasurableSet_preimage hs) (hg.nullMeasurableSet_preimage hs),
    ← x.ev_map' hf hs, ← x.ev_map' hg hs, h]

lemma map_eq_iff [MeasurableSpace.CountablySeparated β] {g : α → β}
    (hf : Measurable f) (hg : Measurable g) :
    x.map f = x.map g ↔ f =ᵐ[x.mass] g :=
  x.map_eq_iff' hf.aemeasurable hg.aemeasurable

@[simp] lemma map_const (b : β) : x.map (fun _ => b) = const b := by
  classical
  refine ext fun s hs => ?_
  rw [x.ev_map measurable_const hs, ev_const hs]
  by_cases h : b ∈ s <;> simp [h]

lemma const_map (a : α) (hf : Measurable f) :
    (const a : Label L α).map f = const (f a) := by
  classical
  refine ext fun s hs => ?_
  rw [ev_map _ hf hs, ev_const hs, ev_const (hf hs)]
  simp

variable {x} {z : Label M α}

lemma All.map' {P : Cell L → Prop} (h : x.All P) (hf : AEMeasurable f x.mass) :
    (x.map f).All P :=
  all_of_meas fun _ hs => x.cell_map' hf hs ▸ h _

lemma All.map {P : Cell L → Prop} (h : x.All P) (hf : Measurable f) : (x.map f).All P :=
  h.map' hf.aemeasurable

lemma Preserves.map' {u : L} (h : x.Preserves u) (hf : AEMeasurable f x.mass) :
    (x.map f).Preserves u :=
  All.map' (P := fun p => p.Preserves u) h hf

lemma Preserves.map {u : L} (h : x.Preserves u) (hf : Measurable f) :
    (x.map f).Preserves u := h.map' hf.aemeasurable

lemma Comm.map_left' {y : Label L γ} (h : x.Comm y) (hf : AEMeasurable f x.mass) :
    (x.map f).Comm y :=
  All.map' (P := fun p => ∀ t, p.Comm (y.cell t)) h hf

lemma Comm.map_left {y : Label L γ} (h : x.Comm y) (hf : Measurable f) :
    (x.map f).Comm y := h.map_left' hf.aemeasurable

lemma Comm.map_right' {y : Label L γ} (h : y.Comm x) (hf : AEMeasurable f x.mass) :
    y.Comm (x.map f) := (h.symm.map_left' hf).symm

lemma Comm.map_right {y : Label L γ} (h : y.Comm x) (hf : Measurable f) :
    y.Comm (x.map f) := (h.symm.map_left hf).symm

variable {δ : Type*} [MeasurableSpace δ]

lemma Comm.map' {y : Label L γ} (h : x.Comm y) {g : γ → δ}
    (hf : AEMeasurable f x.mass) (hg : AEMeasurable g y.mass) :
    (x.map f).Comm (y.map g) := (h.map_left' hf).map_right' hg

lemma Comm.map {y : Label L γ} (h : x.Comm y) {g : γ → δ}
    (hf : Measurable f) (hg : Measurable g) :
    (x.map f).Comm (y.map g) := (h.map_left hf).map_right hg

variable {P : Cell L → Cell M → Prop}

/-- A relation comparing events of labels holds for *all* events,
by taking a simultaneous measurable hull. -/
lemma Rel.all (h : x.Rel P z) (s : Set α) : P (x.cell s) (z.cell s) := by
  let t := toMeasurable x.mass s ∩ toMeasurable z.mass s
  have hs : s ⊆ t := subset_inter (subset_toMeasurable ..) (subset_toMeasurable ..)
  have hx : x.cell s = x.cell t :=
    le_antisymm (x.cell_mono hs)
      ((x.cell_mono inter_subset_left).trans_eq (x.cell_toMeasurable s))
  have hz : z.cell s = z.cell t :=
    le_antisymm (z.cell_mono hs)
      ((z.cell_mono inter_subset_right).trans_eq (z.cell_toMeasurable s))
  rw [hx, hz]
  exact h t ((measurableSet_toMeasurable ..).inter (measurableSet_toMeasurable ..))

lemma Rel.map' (h : x.Rel P z) (hf : AEMeasurable f x.mass) (hfz : AEMeasurable f z.mass) :
    (x.map f).Rel P (z.map f) := by
  intro s hs
  rw [x.cell_map' hf hs, z.cell_map' hfz hs]
  exact h.all _

lemma Rel.map (h : x.Rel P z) (hf : Measurable f) : (x.map f).Rel P (z.map f) :=
  h.map' hf.aemeasurable hf.aemeasurable

/-! ### Functoriality for cut transport -/

variable {g : L → M}

lemma Push.ev (h : x.Push g z) (s : Set α) : z.ev s = g (x.ev s) :=
  Rel.all (P := fun p q => q.yes = g p.yes) h s

lemma Push.no (h : x.Push g z) (s : Set α) : (z.cell s).no = g (x.cell s).no :=
  Rel.all (x := x) (z := z) (P := fun p q => q.no = g p.no)
    (fun _ ht => by dsimp only; rw [x.no_cell ht, z.no_cell ht, h.ev]) s

lemma Push.cell (h : x.Push g z) (s : Set α) : z.cell s = (x.cell s).push g := by
  rw [Cell.push, ← h.no, yes_cell, ← h.ev, ← yes_cell, Cell.split_yes_no]

lemma Push.bot (h : x.Push g z) : g ⊥ = ⊥ := by simpa using (h.ev ∅).symm

lemma Push.top (h : x.Push g z) : g ⊤ = ⊤ := by simpa using (h.ev univ).symm

lemma Push.ac (h : x.Push g z) : z.mass ≪ x.mass := by
  intro s hs
  rw [← z.ev_eq_bot, h.ev, x.ev_eq_bot.mpr hs, h.bot]

lemma Push.map' (h : x.Push g z) (hf : AEMeasurable f x.mass) :
    (x.map f).Push g (z.map f) := by
  intro s hs
  rw [x.ev_map' hf hs, z.ev_map' (hf.mono_ac h.ac) hs, h.ev]

lemma Push.map (h : x.Push g z) (hf : Measurable f) : (x.map f).Push g (z.map f) :=
  h.map' hf.aemeasurable

lemma push_id (x : Label L α) : x.Push id x := fun _ _ => rfl

lemma Push.trans {N : Type*} [RankLat N] {w : Label N α} {k : M → N}
    (h : x.Push g z) (h' : z.Push k w) : x.Push (k ∘ g) w :=
  fun s _ => (h'.ev s).trans (congrArg _ (h.ev s))

lemma Push.unique {w : Label M α} (h : x.Push g z) (hw : x.Push g w) : z = w :=
  ext fun s _ => (h.ev s).trans (hw.ev s).symm

lemma Push.eq_push' (h : x.Push g z) {ne : Nontrivial M → Nonempty α} :
    z = x.push' g ne :=
  h.unique (choose_spec ⟨z,h⟩)

lemma Push.eq_push [Nonempty α] (h : x.Push g z) : z = x.push g := h.eq_push'

/-! ### Measurable embeddings -/

lemma cell_map_embedding (x : Label L α) (hf : MeasurableEmbedding f) (s : Set β) :
    (x.map f).cell s = x.cell (f ⁻¹' s) := by
  symm
  apply Cell.eq_of_le_of_len (x.le_cell_map hf.measurable.aemeasurable s)
  simp only [yes_cell, len_ev, Measure.real, x.mass_map hf.measurable, hf.map_apply]
  exact le_rfl

lemma ev_map_embedding (x : Label L α) (hf : MeasurableEmbedding f) (s : Set β) :
    (x.map f).ev s = x.ev (f ⁻¹' s) :=
  congrArg Cell.yes (x.cell_map_embedding hf s)

lemma map_injective (hf : MeasurableEmbedding f) :
    Function.Injective (fun x : Label L α => x.map f) := by
  intro x y h
  change x.map f = y.map f at h
  refine ext fun s _ => ?_
  rw [← preimage_image_eq s hf.injective, ← x.ev_map_embedding hf, ← y.ev_map_embedding hf, h]

lemma exists_map_embedding {y : Label L β} (hf : MeasurableEmbedding f)
    (hy : ∀ᵐ b ∂y.mass, b ∈ range f) :
    ∃ x : Label L α, x.map f = y := by
  rcases subsingleton_or_nontrivial L with _|_
  · exact ⟨trivial, Subsingleton.elim ..⟩
  have : NeZero y.mass := ⟨fun e => y.mass_univ_pos.ne' (by rw [e]; rfl)⟩
  obtain ⟨_, a, rfl⟩ := hy.exists
  obtain ⟨k,hk,he⟩ := hf.exists_measurable_extend measurable_id (fun _ => ⟨a⟩)
  refine ⟨y.map k, ?_⟩
  rw [map_map _ hf.measurable hk]
  refine (y.map_congr (hf.measurable.comp hk).aemeasurable ?_).trans y.map_id
  filter_upwards [hy] with b hb
  obtain ⟨c,rfl⟩ := hb
  exact congrArg f (congrFun he c)

end Label
end OAI.NumberTheory.BSD
