module

public import OAI.NumberTheory.BSD.Prob.Label

/-! Binary decompositions in a rank lattice. -/

@[expose] public section
noncomputable section

open Set Filter OAI.NumberTheory.HeckeWeil.AR
open scoped Topology

namespace OAI.NumberTheory.BSD.Cell

variable {L : Type*} [RankLat L]
variable {p q r : Cell L} {u v : L}

lemma le_iff : p ≤ q ↔ p.yes ≤ q.yes ∧ q.no ≤ p.no := Iff.rfl

lemma isCompl (p : Cell L) : IsCompl p.yes p.no :=
  .of_eq p.inf_eq_bot p.sup_eq_top

lemma split_eq (h : IsCompl u v) :
    split u v = ⟨u, v, h.inf_eq_bot, h.sup_eq_top⟩ :=
  dite_eq_left ⟨h.inf_eq_bot, h.sup_eq_top⟩

@[simp] lemma split_yes_no (p : Cell L) : split p.yes p.no = p := split_eq p.isCompl

lemma yes_split (h : IsCompl u v) : (split u v).yes = u := by rw [split_eq h]
lemma no_split (h : IsCompl u v) : (split u v).no = v := by rw [split_eq h]

@[simp] lemma compl_bot : (⊥ : Cell L)ᶜ = ⊤ := rfl
@[simp] lemma compl_top : (⊤ : Cell L)ᶜ = ⊥ := rfl
@[simp] lemma compl_compl (p : Cell L) : pᶜᶜ = p := rfl
@[simp] lemma compl_le_compl : pᶜ ≤ qᶜ ↔ q ≤ p := and_comm

@[simp] lemma yes_eq_top : p.yes = ⊤ ↔ p = ⊤ := by
  refine ⟨fun h => Cell.ext h ?_, by rintro rfl; rfl⟩
  simpa [h] using p.inf_eq_bot

@[simp] lemma yes_eq_bot : p.yes = ⊥ ↔ p = ⊥ := by
  refine ⟨fun h => Cell.ext h ?_, by rintro rfl; rfl⟩
  simpa [h] using p.sup_eq_top

lemma len_add (p : Cell L) : len p.yes + len p.no = total L := by
  rw [← len_val, p.inf_eq_bot, p.sup_eq_top, len_bot, zero_add, len_top]

lemma eq_of_le_of_len (h : p ≤ q) (h' : len q.yes ≤ len p.yes) : p = q :=
  Cell.ext (eq_of_len h.1 h') (eq_of_len h.2 (by linarith [p.len_add, q.len_add])).symm

lemma disjoint_of_le (hu : u ≤ p.yes) (hv : v ≤ p.no) : u ⊓ v = ⊥ :=
  (p.isCompl.disjoint.mono hu hv).eq_bot

lemma len_sup (hu : u ≤ p.yes) (hv : v ≤ p.no) :
    len (u ⊔ v) = len u + len v := by
  rw [← len_val, disjoint_of_le hu hv, len_bot, zero_add]

lemma sup_inf_yes (hu : u ≤ p.yes) (hv : v ≤ p.no) : (u ⊔ v) ⊓ p.yes = u := by
  rw [sup_inf_assoc_of_le _ hu, inf_comm, disjoint_of_le le_rfl hv, sup_bot_eq]

lemma sup_inf_no (hu : u ≤ p.yes) (hv : v ≤ p.no) : (u ⊔ v) ⊓ p.no = v := by
  rw [sup_comm]; exact sup_inf_yes (p := pᶜ) hv hu

/-! ### Preserved cuts -/

lemma preserves_sup (hu : u ≤ p.yes) (hv : v ≤ p.no) : p.Preserves (u ⊔ v) := by
  rw [Preserves, sup_inf_yes hu hv, sup_inf_no hu hv]

@[simp] lemma compl_preserves : pᶜ.Preserves u ↔ p.Preserves u := by
  unfold Preserves; rw [sup_comm]; rfl

lemma Preserves.compl (h : p.Preserves u) : pᶜ.Preserves u := compl_preserves.mpr h

@[simp] lemma preserves_top (p : Cell L) : p.Preserves ⊤ := by
  simp only [Preserves, top_inf_eq, sup_eq_top]

@[simp] lemma preserves_bot (p : Cell L) : p.Preserves ⊥ := by simp [Preserves]
@[simp] lemma top_preserves (u : L) : (⊤ : Cell L).Preserves u := by simp [Preserves]
@[simp] lemma bot_preserves (u : L) : (⊥ : Cell L).Preserves u := by simp [Preserves]

lemma preserves_of_le_yes (h : u ≤ p.yes) : p.Preserves u := by
  simpa using preserves_sup h bot_le

lemma preserves_of_le_no (h : u ≤ p.no) : p.Preserves u := by
  simpa using preserves_sup bot_le h

lemma preserves_of_yes_le (h : p.yes ≤ u) : p.Preserves u := by
  rw [Preserves, inf_eq_right.mpr h, inf_comm, ← sup_inf_assoc_of_le _ h,
    p.sup_eq_top, top_inf_eq]

lemma preserves_of_no_le (h : p.no ≤ u) : p.Preserves u :=
  compl_preserves.mp (preserves_of_yes_le h)

lemma Preserves.len_eq (h : p.Preserves u) :
    len u = len (u ⊓ p.yes) + len (u ⊓ p.no) := by
  rw [← len_sup (p := p) inf_le_right inf_le_right, h]

lemma len_add_le (p : Cell L) (u : L) :
    len (u ⊓ p.yes) + len (u ⊓ p.no) ≤ len u := by
  rw [← len_sup (p := p) inf_le_right inf_le_right]
  exact len_mono (sup_le inf_le_left inf_le_left)

lemma preserves_iff_len :
    p.Preserves u ↔ len u ≤ len (u ⊓ p.yes) + len (u ⊓ p.no) := by
  refine ⟨fun h => h.len_eq.le, fun h => eq_of_len (sup_le inf_le_left inf_le_left) ?_⟩
  rwa [len_sup (p := p) inf_le_right inf_le_right]

/-- Image of a cut under projection onto `p.yes`. -/
def image (p : Cell L) (u : L) : L := (u ⊔ p.no) ⊓ p.yes

lemma len_image (p : Cell L) (u : L) : len (p.image u) = len u - len (u ⊓ p.no) := by
  have h := len_val (u ⊔ p.no) p.yes
  rw [sup_assoc, sup_comm p.no, p.sup_eq_top, sup_top_eq, len_top] at h
  unfold image
  linarith [len_val u p.no, p.len_add]

lemma image_le_yes (p : Cell L) (u : L) : p.image u ≤ p.yes := inf_le_right

lemma le_image (p : Cell L) (u : L) : u ⊓ p.yes ≤ p.image u :=
  inf_le_inf_right _ le_sup_left

lemma image_sup_no (p : Cell L) (u : L) : p.image u ⊔ p.no = u ⊔ p.no := by
  rw [image, sup_comm, inf_comm, ← sup_inf_assoc_of_le _ le_sup_right, sup_comm p.no,
    p.sup_eq_top, top_inf_eq]

lemma image_le_iff : p.image u ≤ v ↔ u ≤ v ⊓ p.yes ⊔ p.no := by
  constructor
  · intro h
    refine (le_sup_left (b := p.no)).trans ?_
    rw [← p.image_sup_no]
    exact sup_le_sup (le_inf h (image_le_yes ..)) le_rfl
  · intro h
    calc
      p.image u ≤ (v ⊓ p.yes ⊔ p.no) ⊓ p.yes :=
        inf_le_inf_right _ (sup_le h le_sup_right)
      _ = v ⊓ p.yes := sup_inf_yes inf_le_right le_rfl
      _ ≤ v := inf_le_left

lemma image_gc (p : Cell L) :
    GaloisConnection p.image (fun v => v ⊓ p.yes ⊔ p.no) := fun _ _ => image_le_iff

@[gcongr] lemma image_mono (p : Cell L) : Monotone p.image := p.image_gc.monotone_l

lemma image_sup (p : Cell L) (u v : L) : p.image (u ⊔ v) = p.image u ⊔ p.image v :=
  p.image_gc.l_sup

lemma Preserves.image_eq (h : p.Preserves u) : p.image u = u ⊓ p.yes := by
  symm
  refine eq_of_len (le_image ..) ?_
  rw [len_image, sub_le_iff_le_add]
  exact h.len_eq.le

lemma preserves_iff_image : p.Preserves u ↔ p.image u ≤ u := by
  refine ⟨fun h => h.image_eq ▸ inf_le_left, fun h => preserves_iff_len.mpr ?_⟩
  rw [← sub_le_iff_le_add, ← len_image]
  exact len_mono (le_inf h (image_le_yes ..))

lemma Preserves.image_le (h : p.Preserves u) : p.image u ≤ u := preserves_iff_image.mp h

lemma preserves_dual : p.Preserves u ↔ (u ⊔ p.yes) ⊓ (u ⊔ p.no) = u := by
  rw [preserves_iff_image, sup_inf_assoc_of_le _ le_sup_left, inf_comm]
  exact sup_eq_left.symm

lemma Preserves.sup (hu : p.Preserves u) (hv : p.Preserves v) : p.Preserves (u ⊔ v) := by
  rw [preserves_iff_image, image_sup]
  exact sup_le_sup hu.image_le hv.image_le

lemma Preserves.inf (hu : p.Preserves u) (hv : p.Preserves v) : p.Preserves (u ⊓ v) := by
  rw [preserves_iff_image]
  exact le_inf ((p.image_mono inf_le_left).trans hu.image_le)
    ((p.image_mono inf_le_right).trans hv.image_le)

lemma Preserves.sup_inf_yes (hu : p.Preserves u) (hv : p.Preserves v) :
    (u ⊔ v) ⊓ p.yes = (u ⊓ p.yes) ⊔ (v ⊓ p.yes) := by
  rw [← (hu.sup hv).image_eq, image_sup, hu.image_eq, hv.image_eq]

lemma Preserves.inf_sup_yes (hu : p.Preserves u) (hv : p.Preserves v) :
    (u ⊓ v) ⊔ p.yes = (u ⊔ p.yes) ⊓ (v ⊔ p.yes) := by
  refine eq_of_len (le_inf (sup_le_sup_right inf_le_left _) (sup_le_sup_right inf_le_right _)) ?_
  have h := len_val (u ⊔ p.yes) (v ⊔ p.yes)
  rw [sup_sup_sup_comm, sup_idem] at h
  have h₂ := len_val (u ⊓ p.yes) (v ⊓ p.yes)
  rw [← hu.sup_inf_yes hv, inf_inf_inf_comm, inf_idem] at h₂
  linarith [len_val u v, len_val u p.yes, len_val v p.yes, len_val (u ⊔ v) p.yes,
    len_val (u ⊓ v) p.yes]

/-! ### Commutation -/

@[simp] lemma compl_comm : pᶜ.Comm q ↔ p.Comm q := by simp [Comm]

@[simp] lemma comm_compl : p.Comm qᶜ ↔ p.Comm q := and_comm

lemma Comm.compl_left (h : p.Comm q) : pᶜ.Comm q := compl_comm.mpr h
lemma Comm.compl_right (h : p.Comm q) : p.Comm qᶜ := comm_compl.mpr h

lemma Comm.preserves_yes (h : p.Comm q) : p.Preserves q.yes := h.1
lemma Comm.preserves_no (h : p.Comm q) : p.Preserves q.no := h.2

lemma Comm.preserves_yes' (h : p.Comm q) : q.Preserves p.yes := by
  rw [Preserves, inf_comm, inf_comm p.yes, ← h.1.sup_inf_yes h.2, q.sup_eq_top, top_inf_eq]

@[symm] lemma Comm.symm (h : p.Comm q) : q.Comm p :=
  ⟨h.preserves_yes', h.compl_left.preserves_yes'⟩

lemma comm_symm : p.Comm q ↔ q.Comm p := ⟨.symm, .symm⟩

lemma comm_of_le (h : p ≤ q) : p.Comm q :=
  ⟨preserves_of_yes_le h.1, preserves_of_le_no h.2⟩

@[refl, simp] lemma comm_self (p : Cell L) : p.Comm p := comm_of_le le_rfl
@[simp] lemma bot_comm (p : Cell L) : Comm ⊥ p := comm_of_le bot_le
@[simp] lemma comm_bot (p : Cell L) : Comm p ⊥ := p.bot_comm.symm
@[simp] lemma comm_top (p : Cell L) : Comm p ⊤ := comm_of_le le_top
@[simp] lemma top_comm (p : Cell L) : Comm ⊤ p := p.comm_top.symm

lemma Comm.le_iff (h : p.Comm q) : p ≤ q ↔ p.yes ≤ q.yes := by
  refine ⟨And.left, fun he => ⟨he, ?_⟩⟩
  calc
    q.no = _ := h.2.symm
    _ = q.no ⊓ p.no := by rw [inf_comm, disjoint_of_le he le_rfl, bot_sup_eq]
    _ ≤ p.no := inf_le_right

lemma Comm.eq_of_yes (h : p.Comm q) (he : p.yes = q.yes) : p = q :=
  le_antisymm (h.le_iff.mpr he.le) (h.symm.le_iff.mpr he.ge)

lemma Comm.isCompl_meet (h : p.Comm q) : IsCompl (p.yes ⊓ q.yes) (p.no ⊔ q.no) := by
  apply IsCompl.of_eq
  · rw [inf_comm p.yes, inf_assoc, inf_comm p.yes, (preserves_of_le_no le_rfl).sup_inf_yes h.2,
      inf_comm p.no, p.inf_eq_bot, bot_sup_eq, ← inf_assoc, q.inf_eq_bot, bot_inf_eq]
  · have he := h.symm.1.compl.inf_sup_yes (preserves_of_le_no le_rfl)
    simp only [yes_compl, no_compl] at he
    rw [sup_comm p.no, ← sup_assoc, he]
    rw [q.sup_eq_top, inf_top_eq, sup_right_comm, p.sup_eq_top, top_sup_eq]

lemma Comm.yes_meet (h : p.Comm q) : (p.meet q).yes = p.yes ⊓ q.yes :=
  yes_split h.isCompl_meet

lemma Comm.no_meet (h : p.Comm q) : (p.meet q).no = p.no ⊔ q.no :=
  no_split h.isCompl_meet

lemma Comm.yes_join (h : p.Comm q) : (p.join q).yes = p.yes ⊔ q.yes :=
  h.compl_left.compl_right.no_meet

lemma Comm.no_join (h : p.Comm q) : (p.join q).no = p.no ⊓ q.no :=
  h.compl_left.compl_right.yes_meet

lemma Comm.le_meet (h : p.Comm q) : r ≤ p.meet q ↔ r ≤ p ∧ r ≤ q := by
  simp only [Cell.le_iff, h.yes_meet, h.no_meet, le_inf_iff, sup_le_iff]
  exact and_and_and_comm

lemma Comm.join_le (h : p.Comm q) : p.join q ≤ r ↔ p ≤ r ∧ q ≤ r := by
  simp only [Cell.le_iff, h.yes_join, h.no_join, le_inf_iff, sup_le_iff]
  exact and_and_and_comm

lemma Comm.meet_le_left (h : p.Comm q) : p.meet q ≤ p := (h.le_meet.mp le_rfl).1
lemma Comm.meet_le_right (h : p.Comm q) : p.meet q ≤ q := (h.le_meet.mp le_rfl).2
lemma Comm.left_le_join (h : p.Comm q) : p ≤ p.join q := (h.join_le.mp le_rfl).1
lemma Comm.right_le_join (h : p.Comm q) : q ≤ p.join q := (h.join_le.mp le_rfl).2

lemma meet_comm (p q : Cell L) : p.meet q = q.meet p := by
  unfold meet; rw [inf_comm, sup_comm]

lemma join_comm (p q : Cell L) : p.join q = q.join p := by unfold join; rw [meet_comm]

lemma compl_meet (p q : Cell L) : (p.meet q)ᶜ = pᶜ.join qᶜ := rfl
lemma compl_join (p q : Cell L) : (p.join q)ᶜ = pᶜ.meet qᶜ := rfl

lemma Preserves.meet (hp : p.Preserves u) (hq : q.Preserves u) (h : p.Comm q) :
    (p.meet q).Preserves u := by
  rw [← hq]
  apply Preserves.sup
  · rw [← hp.inf h.1]
    apply preserves_sup
    · rw [h.yes_meet]
      exact le_inf inf_le_right (inf_le_left.trans inf_le_right)
    · exact inf_le_right.trans h.meet_le_left.2
  · exact preserves_of_le_no (inf_le_right.trans h.meet_le_right.2)

lemma Preserves.join (hp : p.Preserves u) (hq : q.Preserves u) (h : p.Comm q) :
    (p.join q).Preserves u :=
  (hp.compl.meet hq.compl h.compl_left.compl_right).compl

lemma Comm.meet_left (hp : p.Comm r) (hq : q.Comm r) (h : p.Comm q) : (p.meet q).Comm r :=
  ⟨hp.1.meet hq.1 h, hp.2.meet hq.2 h⟩

lemma Comm.join_left (hp : p.Comm r) (hq : q.Comm r) (h : p.Comm q) : (p.join q).Comm r :=
  ⟨hp.1.join hq.1 h, hp.2.join hq.2 h⟩

lemma Comm.image_meet (h : p.Comm q) (u : L) :
    (p.meet q).image u = p.image (q.image u) := by
  have he : p.image (q.image u) ≤ (p.meet q).yes := by
    rw [h.yes_meet]
    exact le_inf (image_le_yes ..)
      ((p.image_mono (image_le_yes q u)).trans h.1.image_le)
  have e : p.image (q.image u) ⊔ (p.meet q).no = u ⊔ (p.meet q).no := by
    rw [h.no_meet, ← sup_assoc, p.image_sup_no, sup_right_comm, q.image_sup_no, sup_assoc,
      sup_comm q.no]
  rw [image, ← e, sup_inf_yes he le_rfl]

lemma Comm.image_comm (h : p.Comm q) (u : L) :
    p.image (q.image u) = q.image (p.image u) := by
  rw [← h.image_meet, ← h.symm.image_meet, meet_comm]

/-! ### Metric -/

lemma dist_eq_max (p q : Cell L) :
    dist p q = max (dist p.yes q.yes) (dist p.no q.no) := rfl

lemma dist_yes_le (p q : Cell L) : dist p.yes q.yes ≤ dist p q := le_max_left ..
lemma dist_no_le (p q : Cell L) : dist p.no q.no ≤ dist p q := le_max_right ..

lemma isometry_pair : Isometry (fun p : Cell L => (p.yes, p.no)) :=
  Isometry.of_dist_eq fun _ _ => rfl

instance : CompleteSpace (Cell L) := by
  apply isometry_pair.isUniformInducing.completeSpace
  apply IsClosed.isComplete
  have hr : range (fun p : Cell L => (p.yes, p.no)) =
      {x | x.1 ⊓ x.2 = ⊥} ∩ {x | x.1 ⊔ x.2 = ⊤} := by
    ext x; constructor
    · rintro ⟨p, rfl⟩; exact ⟨p.inf_eq_bot, p.sup_eq_top⟩
    · rintro ⟨h₁, h₂⟩; exact ⟨⟨x.1, x.2, h₁, h₂⟩, rfl⟩
  rw [hr]
  apply IsClosed.inter <;> apply isClosed_eq <;> fun_prop

lemma Comm.dist_no (h : p.Comm q) : dist p.no q.no = dist p.yes q.yes := by
  simp only [dist_eq_d1, d1_eq_sub]
  rw [← h.yes_meet, ← h.yes_join, ← h.no_meet, ← h.no_join]
  linarith [(p.meet q).len_add, (p.join q).len_add]

lemma Comm.dist_eq (h : p.Comm q) : dist p q = dist p.yes q.yes := by
  rw [dist_eq_max, h.dist_no, max_self]

lemma Comm.gap_eq (h : p.Comm q) :
    gap p.yes q.yes = len (p.yes ⊓ q.no) := by
  rw [HeckeWeil.AR.gap_eq]
  linarith [h.symm.1.len_eq]

@[fun_prop] lemma continuous_yes : Continuous (yes : Cell L → L) :=
  isometry_pair.continuous.fst
@[fun_prop] lemma continuous_no : Continuous (no : Cell L → L) :=
  isometry_pair.continuous.snd

instance : OrderClosedTopology (Cell L) where
  isClosed_le' :=
    show IsClosed ({x : Cell L × Cell L | x.1.yes ≤ x.2.yes} ∩ {x | x.2.no ≤ x.1.no}) by
      apply IsClosed.inter <;> apply isClosed_le <;> fun_prop

@[simp] lemma dist_compl_compl (p q : Cell L) : dist pᶜ qᶜ = dist p q :=
  max_comm ..

lemma isometry_compl : Isometry (fun p : Cell L => pᶜ) :=
  Isometry.of_dist_eq dist_compl_compl

@[fun_prop] lemma continuous_compl : Continuous (fun p : Cell L => pᶜ) :=
  isometry_compl.continuous

section
variable {ι : Type*} {l : Filter ι} {f g : ι → Cell L}

lemma tendsto_iff :
    Tendsto f l (𝓝 p) ↔
      Tendsto (fun i => (f i).yes) l (𝓝 p.yes) ∧ Tendsto (fun i => (f i).no) l (𝓝 p.no) := by
  rw [isometry_pair.isUniformInducing.isInducing.tendsto_nhds_iff]
  exact ⟨fun h => ⟨h.fst_nhds, h.snd_nhds⟩, fun h => h.1.prodMk_nhds h.2⟩

lemma _root_.Filter.Tendsto.yes (h : Tendsto f l (𝓝 p)) :
    Tendsto (fun i => (f i).yes) l (𝓝 p.yes) := (tendsto_iff.mp h).1

lemma _root_.Filter.Tendsto.no (h : Tendsto f l (𝓝 p)) :
    Tendsto (fun i => (f i).no) l (𝓝 p.no) := (tendsto_iff.mp h).2

lemma tendsto_compl (h : Tendsto f l (𝓝 p)) :
    Tendsto (fun i => (f i)ᶜ) l (𝓝 pᶜ) :=
  (continuous_compl.tendsto _).comp h

lemma tendsto_meet (hf : Tendsto f l (𝓝 p)) (hg : Tendsto g l (𝓝 q)) (h : p.Comm q)
    (he : ∀ᶠ i in l, (f i).Comm (g i)) :
    Tendsto (fun i => (f i).meet (g i)) l (𝓝 (p.meet q)) := by
  rw [tendsto_iff, h.yes_meet, h.no_meet]
  exact ⟨(hf.yes.inf_nhds hg.yes).congr' (he.mono fun _ h => h.yes_meet.symm),
    (hf.no.sup_nhds hg.no).congr' (he.mono fun _ h => h.no_meet.symm)⟩

lemma tendsto_join (hf : Tendsto f l (𝓝 p)) (hg : Tendsto g l (𝓝 q)) (h : p.Comm q)
    (he : ∀ᶠ i in l, (f i).Comm (g i)) :
    Tendsto (fun i => (f i).join (g i)) l (𝓝 (p.join q)) :=
  tendsto_compl (tendsto_meet (tendsto_compl hf) (tendsto_compl hg)
    h.compl_left.compl_right (he.mono fun _ h => h.compl_left.compl_right))

end

lemma isClosed_preserves : IsClosed {x : Cell L × L | x.1.Preserves x.2} := by
  unfold Preserves
  apply isClosed_eq <;> fun_prop

lemma isClosed_comm : IsClosed {x : Cell L × Cell L | x.1.Comm x.2} :=
  (isClosed_preserves.preimage (continuous_fst.prodMk (continuous_yes.comp continuous_snd))).inter
    (isClosed_preserves.preimage (continuous_fst.prodMk (continuous_no.comp continuous_snd)))

lemma closed_preserves (u : L) : Closed (fun p => p.Preserves u) where
  top := top_preserves u
  compl := Preserves.compl
  meet h hp hq := hp.meet hq h
  isClosed := isClosed_preserves.preimage (continuous_id.prodMk continuous_const)

lemma closed_comm (q : Cell L) : Closed (fun p => p.Comm q) where
  top := top_comm q
  compl := Comm.compl_left
  meet h hp hq := hp.meet_left hq h
  isClosed := isClosed_comm.preimage (continuous_id.prodMk continuous_const)

/-! ### Closed predicates and hulls -/

variable {P Q : Cell L → Prop}

lemma Closed.bot (h : Closed P) : P ⊥ := h.compl h.top

lemma Closed.join (h : Closed P) (hc : p.Comm q) (hp : P p) (hq : P q) : P (p.join q) :=
  h.compl (h.meet hc.compl_left.compl_right (h.compl hp) (h.compl hq))

lemma Closed.and (hp : Closed P) (hq : Closed Q) : Closed (fun p => P p ∧ Q p) where
  top := ⟨hp.top, hq.top⟩
  compl h := ⟨hp.compl h.1, hq.compl h.2⟩
  meet hc h k := ⟨hp.meet hc h.1 k.1, hq.meet hc h.2 k.2⟩
  isClosed := hp.isClosed.inter hq.isClosed

lemma closed_forall {ι : Sort*} {P : ι → Cell L → Prop} (hp : ∀ i, Closed (P i)) :
    Closed (fun p => ∀ i, P i p) where
  top i := (hp i).top
  compl h i := (hp i).compl (h i)
  meet hc h k i := (hp i).meet hc (h i) (k i)
  isClosed := by
    rw [ofPred_forall]
    exact isClosed_iInter fun i => (hp i).isClosed

/-- Closed logical hull of cells. -/
def hull (S : Set (Cell L)) (p : Cell L) : Prop :=
  ∀ P : Cell L → Prop, Closed P → (∀ q ∈ S, P q) → P p

variable {S : Set (Cell L)}

lemma hull_of_mem (hp : p ∈ S) : hull S p := fun _ _ k => k _ hp
lemma closed_hull (S : Set (Cell L)) : Closed (hull S) :=
  closed_forall fun _ => closed_forall fun h => closed_forall fun _ => h

lemma comm_hull (h : ∀ a ∈ S, ∀ b ∈ S, Comm a b) (hp : hull S p) (hq : hull S q) :
    p.Comm q :=
  hp _ (closed_comm q) fun a ha => (hq _ (closed_comm a) fun b hb => h b hb a ha).symm

lemma isClosed_image_yes (h : ∀ a ∈ S, ∀ b ∈ S, Comm a b) (hc : IsClosed S) :
    IsClosed (yes '' S) := by
  have : CompleteSpace S := hc.completeSpace_coe
  have e : Isometry (S.domRestrict yes) :=
    Isometry.of_dist_eq fun a b => (h _ a.2 _ b.2).dist_eq.symm
  simpa using e.isClosedEmbedding.isClosed_range

end OAI.NumberTheory.BSD.Cell
