module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Detector
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Haul.Track.Stunt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Haul.Sticker
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bag
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Virtual


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Haul

open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat BSD.Bound Log Filter

variable {α β I : Type} {b : Budget α}

namespace Track

variable {t : Track b I}
variable {s : I → α → ℝ} {D : OTb b I}

lemma Stunt.invoice (h : t.Stunt s) (hw : t.On s D.width) :
    ∃ d : Span b, Slate (s t.y) d.val ∧ t.Invoice D d.val := by
  have tall : t.On s (D.width + D.width) := hw.add hw
  obtain ⟨_,hd,g⟩ := h.tip (tall _ t.x_mem)
  exact ⟨⟨_,le_sup_right⟩, (hd.add (tall _ t.y_mem)).sup .zero,
    g.mono le_rfl (le_sub_iff_add_le.mpr le_sup_left)⟩

lemma Stunt.detect (h : t.Stunt s) (hw : t.On s D.width) {v} (hv : v ∈ t.ends) :
    ∃ d : Span b, Slate (s v) d.val ∧ t.Detect v D d.val := by
  rcases hv with rfl|rfl
  · obtain ⟨_,e,j⟩ := h.flip.invoice hw.flip
    exact ⟨_,e,.inl ⟨rfl,j⟩⟩
  · obtain ⟨_,e,j⟩ := h.invoice hw
    exact ⟨_,e,.inr ⟨rfl,j⟩⟩


variable [Finite I] {m a : I → Ctrl b.u ℝ}

lemma Funded.thin (h : t.Funded m s a D) {u} (hu : u ∈ t.ends) (l : Lin b.u (s u)) :
    ∃ g : Fringe b, ∃ A N, g.Fan u A N D ∧
      t.Funded m s a A ∧
      (t.pull g.drop).Funded (g.dup ∘ m) (fun v => s v ∘ g.drop)
        (g.dup ∘ a) N ∧
      Slate (s u ∘ g.drop) (N.width u) := by
  obtain ⟨g,A,N,F,W,p⟩ := Fringe.exists_fan (h.le u) l
  have ha : t.Funded m s a A := by
    apply h.same (by simp [F.large])
    intro v
    by_cases e : v = u
    · subst v; rw [W]
    simpa [F.large,e] using h.le v
  refine ⟨g,A,N,F,ha,?_,?_⟩
  · have ha' := ha.pull g.drop
    exact ha'.same (by rw [F.small,Twist.seam_add,Twist.seam_unary,add_zero];rfl)
      (ha'.le.trans (Twist.width_mono F.AN))
  · rw [F.widthN,W]
    exact ((h.on _ hu).add ⟨1,by simpa⟩).reindex g.drop g.lin

end Track


variable [Finite I] [LinearOrder I]
variable {R : Realization} [R.World] {M : Model R} [M.Full] {B : α → AxBlock ℝ I}
variable {w : α → Wrd I} {D : OTb b I}

namespace Load

variable (t : Trip b I) (h : Load M b B w)

/-- Common margin for both vertices. -/
def limit : I → Ctrl b.u ℝ :=
  (h.srcW t).margin ⊔ (h.tgtW t).margin

/-- Lifts at source twist D (target D + fee). -/
def At (D : OTb b I) : Prop :=
  (h.pledge t).Lifts D _ le_rfl

variable {t h}

omit [Finite I] [LinearOrder I] in
lemma stable_src (u : t.Stable (h.limit t) D) : t.Stable (h.srcW t).margin D :=
  u.mono le_sup_left

omit [Finite I] [LinearOrder I] in
lemma stable_tgt (u : t.Stable (h.limit t) D) : t.Stable (h.tgtW t).margin (D + t.fee) :=
  (u.mono le_sup_right).add_unary _ (fun i => (t.pays i).nonneg)

lemma at_contact (u : t.Stable (h.limit t) D) {q} (hq : Contact t.cut q)
    (l : h.At t (D + q.val)) :
    h.At t D :=
  (h.pledge t).of_post _ le_rfl
    ((stable_tgt u).contact (M.paired (h.tgtW t)) hq (add_right_comm D _ q.val))
    ((h.pledge t).pre (le_add_of_nonneg_right q.property) le_rfl l)

lemma at_fan {g : Fringe b} {i A N} (F : g.Fan i A N D)
    (u : t.Stable (h.limit t) D) (a : t.Stable (h.limit t) A)
    (l : (h.pull g.drop).At (t.pull g.drop) N) :
    h.At t D :=
  Catalog.batch_one (h.pledge t) F ((h.pull g.drop).pledge (t.pull g.drop))
    (Track.cut_pull ..) (t.pull_fee _) (stable_src a).wide
    ((stable_src u).split_π (M.paired (h.srcW t)))
    ((stable_tgt u).conc_slot (M.paired (h.tgtW t))) l

end Load

namespace Trip

variable {t : Trip b I} {s : I → α → ℝ}

/-- Marker access throughout the slice. -/
structure Hot (t : Trip b I) (s : I → α → ℝ) (M : Model R) [M.Full]
    (B : α → AxBlock ℝ I) (w : α → Wrd I) : Prop where
  load : Load M b B w
  stunt : t.Stunt s
  cheap : t.On s t.fee.width
  small : t.On s (load.limit t)
  tags : ∃ v ∈ t.ends, ∀ {β : Type} (r : β → α) (d : Span (b.comp r)),
    Slate (s v ∘ r) d.val →
    (t.pull r).Tagged M (B ∘ r) (w ∘ r) v d

namespace Hot

variable (h : t.Hot s M B w)
include h

lemma pull (r : β → α) : (t.pull r).Hot (fun v => s v ∘ r) M (B ∘ r) (w ∘ r) where
  load := h.load.pull r
  stunt := h.stunt.pull r
  cheap := by
    intro v hv
    rw [pull_fee]
    change Slate _ ((t.fee.reindex ..).width v)
    rw [Twist.width_reindex]
    exact (h.cheap v hv).reindex r _
  small := h.small.pull r
  tags :=
    let ⟨_,hv,g⟩ := h.tags
    ⟨_,hv,fun r' d hd => g (r ∘ r') d hd⟩


lemma at_narrow (u : t.Stable (h.load.limit t) D) (n : t.On s D.width) :
    h.load.At t D := by
  obtain ⟨_,hv,g⟩ := h.tags
  obtain ⟨_,p,d⟩ := h.stunt.detect (D := D + t.fee)
    (by rw [Twist.width_add]; exact n.add h.cheap) hv
  exact (Load.stable_tgt u).at_mark _ (h.load.pledge t) d (g id _ p) le_rfl

variable {a : I → Ctrl b.u ℝ}

lemma at_x (u : t.Funded (h.load.limit t) s a D) (x : Slate (s t.x) (D.width t.x)) :
    h.load.At t D := by
  obtain ⟨g,_,_,F,z,u',y⟩ := u.thin t.y_mem (h.stunt.lin _)
  apply Load.at_fan F u.stable z.stable
  apply (h.pull g.drop).at_narrow u'.stable
  rintro v (rfl|rfl)
  · apply Slate.of_le _ (Twist.width_mono F.ND t.x)
    rw [show g.up D = D.reindex g.drop g.lin from rfl, Twist.width_reindex]
    exact x.reindex g.drop g.lin
  · exact y

lemma at_funded (u : t.Funded (h.load.limit t) s a D) :
    h.load.At t D :=
  let ⟨g,_,_,F,z,u',x⟩ := u.thin t.x_mem (h.stunt.lin _)
  Load.at_fan F u.stable z.stable ((h.pull g.drop).at_x u' x)

lemma carries : t.Carries M B w := by
  apply (h.load.pledge t).high
  filter_upwards [t.stable_high (h.load.limit t), h.stunt.funded h.small]
  rintro D u ⟨_,g,_,f⟩
  exact Load.at_contact u g (h.at_funded f)

end Hot
end Trip
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Haul
