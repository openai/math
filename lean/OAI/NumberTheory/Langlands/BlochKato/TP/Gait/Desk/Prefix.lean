module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local
public import OAI.NumberTheory.Langlands.BlochKato.TP.Sounds
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Slice
import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.Enters

/-!
# Full prefix readings

Through-stamp readings work, and hit the whole corresponding pulse tuple,
even at temperature. In particular this authenticates the boxes of
the mooring.

The hits come from sections: a pulse can be sent up by bounded rise to
give a stream through-tune; so we don't need to worry about exactness of
temperature on infinite-rank objects.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk

open Studio Scale

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {J : Type} [Fintype J]
  {d : Desk K} {D : Cadre K} {dye : D.Pigment} {B : Braid D dye}
  {T : TanShift D.E} (r : Echo.Radar K J)
  (h : d.Valid) (e : D.b = d.b) (he : B.Endorsed T)
  (x : ℕ) {u : Pole K}

local notation "C" => d.concerto B T r

include h e he

/-- Correctness of the reading on vertex streams.
In particular, this applies to the map used to define the `through`
readings in `moor`: the niceness condition holds there for depths
at least `d.width x` (`Valid.nice_tub`). -/
theorem prefixRead_reads (hu : d.Nice u) :
    d.ReadsPrefix B T r x u (d.prefixRead B T r x u) := by
  unfold prefixRead
  split
  · rename_i hm
    exact hm.choose_spec
  rename_i hm
  refine (hm ?_).elim
  let slice k := d.slicer (B.cut T) x u (d.run k)
  obtain ⟨i,hi⟩ := hu.le_run.exists
  let f := LinearMap.piMap (fun _ : J ↦ slice i) ∘ₗ
    ((C).voice x i).tame.subtype ∘ₗ (C).sing x i
  refine ⟨f.codRestrict _ ?_, ?_⟩
  · intro z
    refine ACloud.pi_tame_finite _ .univ _ (fun j _ ↦ ?_) (by simp)
    exact he.cut_tame (h.slice_split e x hu hi)
      (ACloud.pi_eval _ ((C).tune_eval z.property i) j)
  intro k hk z j
  change slice i (z.val i j) = slice k (z.val k j)
  let m := max i k
  have via l (hl : u ≤ d.run l) (le : l ≤ m) :
      slice l (z.val l j) = slice m (z.val m j) := by
    rw [← ((C).mem_tune.mp z.property).2 le]
    exact h.slicer_trans e he x hu (d.nice_run l) hl (d.run_mono le) _
  rw [via i hi (le_max_left ..), via k hk (le_max_right ..)]

private theorem upload (k : ℕ) :
    ∃ f, (C).sing x k ∘ₗ f = .id := by
  refine Concerto.Enters.enters (rise := fun j _ ↦
    LinearMap.piMap (fun _ : J ↦ B.rise T (d.page x k) (d.page x j))) ?_
  refine ⟨Amp.one_le_w, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun _ _ _ a b _ ↦ funext fun _ ↦ h.snipper_trans e he x a b _
  · intro i le y hy
    refine ACloud.pi_tame_finite _ .univ _ (fun j _ ↦ ?_) (by simp)
    exact he.cut_tame (h.snip_split e x le) (ACloud.pi_eval _ hy j)
  · exact LinearMap.ext fun _ ↦ funext fun _ ↦ he.rise_refl (h.page_high e x k) _
  · intro i j a b y
    funext t
    have ab := (h.snip_split e x a).le
    have bc := (h.snip_split e x b).le
    change d.snipper (B.cut T) x i j (B.rise T (d.page x k) (d.page x j) (y t)) = _
    rw [← he.rise_trans (h.page_high e x k) ab bc]
    exact h.snipper_rise e he x b _
  · intro s
    refine ⟨_, fun y hy j p t ↦
      he.rise_ball (h.page_high e x k) (h.snip_split e x p).le s.coe_nonneg ?_⟩
    rw [Real.toNNReal_coe]
    exact hy t

theorem prefixRead_section (hu : d.Nice u) :
    ∃ f, d.prefixRead B T r x u ∘ₗ f = .id := by
  obtain ⟨k,hk⟩ := hu.le_run.exists
  obtain ⟨f,hf⟩ := upload r h e he x k
  let rise : (d.prefixBox B T J x u).tame →ₗ[T.target.R] ((C).voice x k).tame :=
    (LinearMap.piMap (fun _ : J ↦ B.rise T (d.pad x u) (d.page x k))).restrict (by
      intro y hy
      refine ACloud.pi_tame_finite _ .univ _ (fun j _ ↦ ?_) (by simp)
      exact he.rise_tame (h.pad_high e x hu.1) (h.slice_split e x hu hk).le (ACloud.pi_eval _ hy j))
  refine ⟨f ∘ₗ rise, LinearMap.ext fun y ↦ Subtype.ext (funext fun j ↦ ?_)⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, prefixRead_reads r h e he x hu k hk]
  change d.slicer (B.cut T) x u (d.run k) ((((C).sing x k ∘ₗ f) (rise y)).val j) = _
  rw [hf]
  exact h.slicer_rise e he x hu hk _

theorem preview_surjective {ep : Unit} [Epoch ep] (U : Zoom T.target) (hu : d.Nice u) :
    Function.Surjective (d.preview B T r U x u) := by
  obtain ⟨f,hf⟩ := prefixRead_section r h e he x hu
  intro y
  refine ⟨(d.prefixBox B T J x u).tmap U ((C).tune x) f y, ?_⟩
  rw [preview, ← LinearMap.comp_apply, ← ACloud.tmap_comp, hf, ACloud.tmap_id]
  rfl

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk
