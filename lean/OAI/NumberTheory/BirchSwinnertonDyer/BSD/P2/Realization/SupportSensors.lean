module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Observable
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Driver
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Contract.ContractAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.WorldTransport


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Probe P3.Support P3.CoeffMod Box

namespace Driver

variable {R : Realization} {m : ℕ} {d : Driver R m} {D E F : R.Rect} {X : R.sat.RAb}

-- Pairing of arrows into a rectangle.
private abbrev Paired (d : Driver R m) (f g : X ⟶ (R.labelDiagram (cyc m)).obj D) :=
  d.Pair (f ≫ R.embed D _) (g ≫ R.embed D _)

variable {f g : X ⟶ (R.labelDiagram (cyc m)).obj D}

private theorem paired_exists (h : d.Controls (R.labels D (cyc m))) (f) :
    ∃ g, Paired d (X := X) (D := D) f g := by
  obtain ⟨e,p⟩ := h
  refine ⟨f ≫ e, ?_⟩
  rw [Paired,Category.assoc]
  exact p.comp f

private theorem paired_inc (p : Paired d f g) (h : D ≤ E) :
    Paired d (f ≫ inc _ h) (g ≫ inc _ h) := by
  simp only [Paired,inc,Category.assoc,labelDiagram_embed]
  exact p

private theorem paired_proj {i} (p : Paired d f g) (h : Split i D E F)
    (he : d.Controls (R.labels E (cyc m))) (hf : d.Controls (R.labels F (cyc m))) :
    Paired d (f ≫ h.proj _) (g ≫ h.proj _) := by
  obtain ⟨a,ha⟩ := paired_exists he (f ≫ h.proj _)
  obtain ⟨b,hb⟩ := paired_exists hf (f ≫ h.symm.proj _)
  have q := Pair.add (paired_inc ha h.left) (paired_inc hb h.right)
  rw [← Preadditive.add_comp,← Preadditive.add_comp,
      Category.assoc f,Category.assoc f,←Preadditive.comp_add,
      h.add_proj (R.labelDiagram (cyc m)),Category.comp_id] at q
  have e := Pair.unique p q
  rw [cancel_mono] at e
  rw [e,Preadditive.add_comp,Category.assoc a,Category.assoc b,
    h.left_proj (R.labelDiagram (cyc m)),h.right_proj (R.labelDiagram (cyc m)),Limits.comp_zero,add_zero,Category.comp_id]
  exact ha

private theorem paired_route {s : Set ℝ} {u : Route ℝ Pole}
    (free : ∀ D : R.Rect, D.live ⊆ s → d.Controls (R.labels D (cyc m)))
    (p : Paired d f g) (hD : D.live ⊆ s)
    (hu : u.live ⊆ s) (h : u.Valid D E) :
    Paired d (f ≫ h.eval _) (g ≫ h.eval _) := by
  induction u using route_induction generalizing D with
  | empty => rw [Valid.eval_base]; exact paired_inc p _
  | cons i a u ih =>
    rw [Valid.eval_cons]
    rw [live_append] at hu
    have hi : i ∈ s := hu (.inl (by simp [step]))
    have here b : (D.update i b).live ⊆ s := by
      intro j hj
      obtain rfl|hne := eq_or_ne j i
      · exact hi
      · exact hD (by simpa [Box.update_of_ne _ hne] using hj)
    simp only [← Category.assoc]
    exact ih (paired_proj (paired_inc p _) _ (free _ (here _)) (free _ (here _)))
      (here _) ((Set.union_subset_iff.mp hu).2) _

end Driver

variable {R : Realization} {m : ℕ} {S s : Set ℝ} {I : Type} [Finite I]

private abbrev row (m : ℕ) (w : I → R.Reading S) :=
  biproduct.desc (fun i => R.readAmbient m (w i))

private def Small (s : Set ℝ) (w : R.Reading S) :=
  w.path.live ⊆ s ∧ w.target.live ⊆ s

namespace Driver

variable {w : I → R.Reading S} {d : Driver R m}

private theorem paired_row (free : ∀ D : R.Rect, D.live ⊆ s → d.Controls (R.labels D (cyc m)))
    (hw : ∀ i, Small s (w i)) (x : R.Wmod m ⟶ R.Wmod m)
    (p : d.Pair (R.embed .base _) (x ≫ R.embed .base _)) :
    d.Pair (row m w) (powerMap I x ≫ row m w) := by
  have p₀ : Paired d (D := .base) (𝟙 _) x := by rwa [Paired, Category.id_comp]
  have hp (i) : d.Pair (R.readAmbient m (w i)) (x ≫ R.readAmbient m (w i)) := by
    have h := paired_route free p₀ (by simp) (hw i).1 (w i).valid
    rwa [Paired,Category.id_comp,Category.assoc] at h
  choose k e g using hp
  refine ⟨biproduct.desc k, ?_,?_⟩ <;> apply biproduct.hom_ext' <;> intro i
  · simp [e,row]
  · simp [g,row]

private theorem controls_preserves {A} (c : d.Controls A)
    (x : R.Wmod m ⟶ R.Wmod m) (h : d.Pair (row m w) (powerMap I x ≫ row m w)) :
    Preserves x (A.pull (row m w)) := by
  rw [Preserves,← Subobject.push_le_iff_le_pull,← Subobject.push_comp]
  change imageSubobject (_ ≫ _) ≤ _
  rw [Subobject.image_le_iff]
  apply c.factors (h.comp _)
  rw [← Subobject.image_le_iff]
  exact Subobject.push_le_iff_le_pull.mpr le_rfl

end Driver

/-- Presentation criterion for sensor observability. -/
private structure Localized (R : Realization) (s : Set ℝ) (p : R.B.Privacy) : Prop where
  quiet : R.q ≤ p
  width : ∃ v, p.Width R.q v
  free (t : Set ℝ) : Disjoint s t → p = R.q ∨ R.Free t p
  maps (g : R.Γ) : (∀ i ∈ s, g none i = i) → (R.symm g).Maps p p

variable {p : R.B.Privacy} {w : I → R.Reading S}

private theorem Localized.mono {t} (h : Localized R s p) (hs : s ⊆ t) :
    Localized R t p where
  quiet := h.quiet
  width := h.width
  free r hd := h.free r (hd.mono_left hs)
  maps g hg := h.maps g fun _ hi => hg _ (hs hi)

private theorem Localized.preserve [NeZero m] [R.World]
    (h : Localized R s p) (hw : ∀ i, Small s (w i))
    (t : Set ℝ) (ht : t.Countable) (hd : Disjoint s t)
    (x : End (R.Wmod m)) (hx : Digits.Quiet t x) :
    Preserves x.asHom ((p.up.group R.q.up (cyc m)).pull (row m w)) := by
  obtain ⟨d,e,c⟩ := Driver.extend x ht hx
  refine Driver.controls_preserves ?_ x.asHom (Driver.paired_row ?_ hw _ e)
  · rcases h.free t hd with he|hf
    · rw [he,Stone.Privacy.group_self]
      unfold Driver.Controls
      exact ⟨0,0,by simp⟩
    · exact c _ hf h.width.choose_spec
  · intro D hD
    exact c _ (.rect D fun i hi => by_contra fun hn => Set.disjoint_left.mp hd (hD hn) hi)
      (R.rect_width D)

private theorem Localized.fixed
    (h : Localized R s p) (hw : ∀ i, Small s (w i)) :
    Fixed R.axis ((R.modAction m).power I).subPerm s
      ((p.up.group R.q.up (cyc m)).pull (row m w)) := by
  intro g hg
  let a := (R.modAction m).act g
  let b := ((R.modAction m).power I).act g
  let c := (R.upAction (cyc m)).act g
  have e : c.sub (p.up.group R.q.up (cyc m)) = _ :=
    (R.symmUp_maps_q g).sub_group ((h.maps g hg).up) (cyc m)
  have k : b.conj c (row m w) = row m w := by
    apply biproduct.hom_ext'
    intro i
    have eq : a.conj b (biproduct.ι (fun _ => R.Wmod m) i) = biproduct.ι (fun _ => R.Wmod m) i := a.power_ι i
    rw [←eq,←a.conj_comp,eq,row,biproduct.ι_desc]
    exact R.conj_eval_embed_fixed g _ (w i).valid
      (fun j hj => hg j ((hw i).1 hj)) (fun j hj => hg j ((hw i).2 hj))
  change b.sub _ = _
  rw [b.sub_pull c,e,k]

private theorem Localized.trace [NeZero m]
    (h : Localized R s p) :
    (R.modAnchors m I).Trace
      (Power.coords ((p.up.group R.q.up (cyc m)).pull (row m w))) := by
  have tr : (R.ambientAnchor (cyc m)).Trace ((p.up.group R.q.up (cyc m)).part) :=
    ⟨_,(R.q.transfer_group h.quiet _).symm⟩
  let e := Power.tupleIso (R.Wmod m) I
  rw [Power.coords]
  change Anchor.Trace _ (Subobject.push e.hom _).part
  rw [Subobject.push_iso,← Subobject.pull_comp,Subobject.part_pull]
  apply tr.preimage
  classical
  let := Fintype.ofFinite I
  have eq : row m w = ∑ i, biproduct.π _ i ≫ R.readAmbient m (w i) := by
    rw [← Category.id_comp (row ..), ← biproduct.total]
    rw [Preadditive.sum_comp]
    simp [row]
  rw [eq]
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Limits.comp_zero]; exact Anchor.lift_zero ..
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Preadditive.comp_add,← Category.assoc,Power.tupleIso_inv_π]
    exact ((Anchor.lift_proj (fun _ => R.modAnchor m) i).comp
      ((R.lift_label_eval (cyc m) (w i).valid).comp (R.lift_embed _ _))).add ih

variable [R.World]

private theorem Localized.observable (h : Localized R s p) (cs : s.Countable) (ss : s ⊆ S)
    (m : ℕ) [NeZero m] :
    R.Observable m S (p.up.group R.q.up (cyc m)) := by
  intro I _ w
  let t := s ∪ ⋃ i, (w i).path.live ∪ (w i).target.live
  have ct : t.Countable := cs.union (Set.countable_iUnion fun i =>
    (w i).path.finite_live.countable.union (w i).target.finite_live.countable)
  have ts : t ⊆ S := Set.union_subset ss (Set.iUnion_subset fun i =>
    Set.union_subset (w i).pathLive (w i).targetLive)
  have hw (i) : Small t (w i) := ⟨fun _ hi => .inr (Set.mem_iUnion.mpr ⟨i,.inl hi⟩),
    fun _ hi => .inr (Set.mem_iUnion.mpr ⟨i,.inr hi⟩)⟩
  have ht : Localized R t p := h.mono Set.subset_union_left
  rw [Contract.eq_relations]
  exact R.program.system_mono m ts (R.program.system_iron ct
    ⟨R.paint_finite ht.trace,ht.fixed hw,ht.preserve hw⟩)

variable (R) (m) [NeZero m]

theorem sensor_bot (S : Set ℝ) : R.Observable m S ⊥ := by
  rw [← Stone.Privacy.group_self (q := R.q.up)]
  have h : Localized R ∅ R.q := {
    quiet := le_rfl
    width := ⟨_, Stone.Privacy.width_zero.mpr le_rfl⟩
    free := fun _ _ => .inl rfl
    maps := fun g _ => R.symm_maps_q g }
  intro I _ w
  exact h.observable Set.countable_empty (Set.empty_subset _) m w

theorem sensor_rect (D : R.Rect) (hD : D.live ⊆ S) :
    R.Observable m S (R.labels D (cyc m)) := by
  have h : Localized R D.live (R.rect D) := {
    quiet := R.q_le_rect D
    width := ⟨_,R.rect_width D⟩
    free := fun _ hd => .inr (.rect D fun _ hi => by_contra fun hn =>
      Set.disjoint_left.mp hd hn hi)
    maps := fun g hg => by
      have e : reindex (g none) D = D :=
        (reindex_eq (e' := Equiv.refl _) _ D (fun i => hg i))
      simpa only [e] using R.symm_maps_rect g D }
  intro I _ w
  exact h.observable D.finite_live.countable hD m w

theorem sensor_jet (D : R.Rect) (hD : D.live ⊆ S) {i : ℝ} (hi : i ∈ S)
    (p tag a x t) :
    R.Observable m S ((R.jet D i p tag a x t).up.group R.q.up (cyc m)) := by
  have h : Localized R (insert i D.live) (R.jet D i p tag a x t) := {
    quiet := R.q_le_jet ..
    width := (R.rect_width D).exists_of_le (R.jet_le_rect ..)
    free := fun _ hd => .inr (.jet D i
      (fun _ h => by_contra fun hn => Set.disjoint_left.mp hd (Set.mem_insert_of_mem i hn) h)
      (Set.disjoint_left.mp hd (Set.mem_insert _ _)) ..)
    maps := fun g hg => by
      have e : reindex (g none) D = D :=
        reindex_eq (e' := Equiv.refl _) _ D (fun j hj => hg j (Set.mem_insert_of_mem i hj))
      simpa only [e,hg i (Set.mem_insert _ _)] using R.symm_maps_jet g D i p tag a x t }
  intro I _ w
  exact h.observable (D.finite_live.countable.insert i) (Set.insert_subset hi hD) m w

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
