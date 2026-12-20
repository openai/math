module
public import OAI.NumberTheory.BSD.C04.First.Profiles.Gap
public import OAI.NumberTheory.BSD.C04.First.Indexed
public import OAI.NumberTheory.BSD.C04.Additivity.Guarantee

import OAI.NumberTheory.BSD.C04.First.Profiles.Residual
import OAI.NumberTheory.BSD.C04.D.Rank
import OAI.NumberTheory.BSD.C04.Down.Flag
import OAI.NumberTheory.BSD.C04.First.ChartExists
import OAI.NumberTheory.BSD.C05.Flags.Scut

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C04.First.Profiles

open RankCircuits RankCircuits.EC ShaFiniteness HeckeWeil.AR
open BSD.C02

abbrev Base.pr (R : Base) := goodPrimes R.E

/-- Data for constructing the first diagram. -/
structure Setup (R : Base) where
  M : Initial R.U R.H R.b.W
  S : SpecSet M.a.L
  Z : Indexed R.E R.pr R.n M S
  C : ℝ
  T : AgeError.Input
  guar : Additivity.Guarantee R.E R.C₀ C T

namespace Setup

variable {R : Base} (P : Setup R)

/-- Threshold for frame estimates at horizontal labels. -/
abbrev T' : AgeError.Input := threshold R.E P.T

lemma cut_mono {i j : R.b.Index R.pr} (hi : 0 ≤ i) (h : i ≤ j) : P.Z.cut i ≤ P.Z.cut j := by
  rw [← sup_eq_right, ← P.Z.sup hi (hi.trans h), sup_eq_right.mpr h]

/-- A valid index of the diagram. -/
structure Node (_P : Setup R) where
  idx : R.b.Index R.pr
  valid : R.b.Valid idx

namespace Node

variable {P} (n : P.Node)

section

abbrev cut := P.Z.cut n.idx
abbrev X := R.b.state n.idx

lemma ok : n.X.Ok := n.valid.2

lemma height : P.M.a.ht n.cut = 0 := P.Z.height n.valid.1

abbrev A := P.M.a.above n.cut n.height
abbrev q : P.M.a.Surj n.A := P.M.a.q n.cut n.height
abbrev spec : SpecSet n.A.L := P.S.above n.cut

lemma cut_le {n' : P.Node} (h : n.idx ≤ n'.idx) : n.cut ≤ n'.cut :=
  P.cut_mono n.valid.1 h

/-! ## Residual models in the index interval -/

abbrev res (c : Chart R.ι) : R.Model c n.X.2 := P.Z.res c n.X.2

abbrev proj {c : Chart R.ι} (hc : c.A = n.X.1) : P.M.a.Surj (n.res c).a :=
  P.Z.proj n.valid c hc

lemma ker {c : Chart R.ι} (hc : c.A = n.X.1) : (n.proj hc).ker = n.cut :=
  P.Z.ker n.valid c hc

/-- The pulled back model. -/
def seat {c : Chart R.ι} (hc : c.A = n.X.1) : Seat R c n.X.2 n.A :=
  .mk ((n.res c).onAbove (n.proj hc) n.cut n.height (n.ker hc))

section

variable {c : Chart R.ι} (hc : c.A = n.X.1)

lemma seat_le {y z} (hz : n.cut ≤ z) (hy : (n.res c).r₁.lim y ≤ (n.proj hc).push z) :
    ((n.seat hc).r.lim y).val ≤ z :=
  (n.res c).onAbove_le (n.proj hc) n.cut n.height (n.ker hc) hz hy

lemma seat_eq {y z} (hz : n.cut ≤ z) (hy : (n.res c).r₁.lim y = (n.proj hc).push z) :
    ((n.seat hc).r.lim y).val = z :=
  (n.res c).onAbove_eq (n.proj hc) n.cut n.height (n.ker hc) hz hy

lemma q_eq_seat {y z} (hy : (n.proj hc).push z = (n.res c).r₁.lim y) :
    n.q.push z = (n.seat hc).r.lim y :=
  ((n.res c).onAbove_eq_q (n.proj hc) n.cut n.height (n.ker hc) hy.symm).symm

lemma q_le_seat {y z} (hy : (n.proj hc).push z ≤ (n.res c).r₁.lim y) :
    n.q.push z ≤ (n.seat hc).r.lim y :=
  (n.res c).onAbove_ge_q (n.proj hc) n.cut n.height (n.ker hc) hy

lemma scut_subprofile (B z β m p) {t : ℝ} (ht : 0 ≤ t) :
    scut (subprofile R.E (n.res c) B z β m p) t =
    (n.res c).r₁.lim (fun i => ((R.sheet c n.X.2 i).down B z p).cut
      (profileSupport (B.h - t) (mask m β))) :=
  ((Seat.mk (n.res c)).rep B z p).scut_profile B.h (mask m β) ht

private lemma high_scut {L : Type*} [RankLat L] {g : F L}
    (hg : 0 ≤ g) {t : ℝ} (ht : t < 0) : scut g t = ⊤ :=
  top_unique ((by rw [scut_zero, ite_eq_left ht] : scut (0 : F L) t = ⊤) ▸ scut_mono hg t)

variable {B : Box} {z : Tint} {β : R.ι → ℝ} {m : Finset R.ι} {p : R.ι → Pt}
  {f : F P.M.a.L}

/-- If a flag projects to a residual profile in the original models,
it also projects to that profile in the model on the node. -/
lemma flag_eq (hf : 0 ≤ f)
    (he : (n.proj hc).flag f = subprofile R.E (n.res c) B z β m p) :
    n.q.flag f = ((n.seat hc).rep B z p).profile B.h (mask m β) := by
  refine scut_ext fun t => ?_
  rcases lt_or_ge t 0 with ht | ht
  · have hq : 0 ≤ n.q.flag f := n.q.flag_zero.ge.trans (n.q.flag_mono hf)
    rw [high_scut hq ht, high_scut (DownRep.profile_nonneg ..) ht]
  rw [n.q.scut_flag, DownRep.scut_profile _ _ _ ht, Seat.rep_cut]
  apply n.q_eq_seat hc
  rw [← (n.proj hc).scut_flag, he, n.scut_subprofile _ _ _ _ _ ht]

lemma support_le_target
    (he : (n.proj hc).flag f ≤ subprofile R.E (n.res c) B z β m p) :
    n.q.push (scut f 0) ≤
      ((n.seat hc).rep B z p).cut (profileSupport B.h (mask m β)) := by
  have h := scut_mono he 0
  rw [(n.proj hc).scut_flag, n.scut_subprofile _ _ _ _ _ le_rfl, sub_zero] at h
  exact n.q_le_seat hc h

end

/-! ## Coherent readings of supports -/

abbrev V (F : NF) := View R.E n.X F

variable {B : Box} {F : NF} {n' : P.Node}

/-- Full representation in a view, at vertical labels in one color. -/
def rep (B : Box) (v : n.V F) (g : F.Gal) : DownRep B.h v.c.spans n.A.L :=
  (n.seat v.hc).rep B ⟨F, g⟩ (v.vert g)

/-- Marked support, across all colors. -/
def val (B : Box) (v : n.V F) (m : Finset R.ι) (β t : ℝ) : n.A.L :=
  (n.seat v.hc).value B F v.p m β t

lemma val_eq (v : n.V F) (m β t) :
    n.val B v m β t = ⨆ g : F.Gal, (n.rep B v g).cut (event m β t) :=
  (n.seat v.hc).value_eq ..

lemma specified (hu : B.m ≤ n.X.2) (v : n.V F) (g : F.Gal)
    {β : R.ι → ℝ} (hb : ∀ i, 0 < β i)
    (hd : v.c.M = 1 ∨ ∀ i j, β i = β j) (m : Finset R.ι) :
    n.spec.flag ((n.rep B v g).profile B.h (mask m β)) := by
  obtain ⟨f, hf, hs, he, -⟩ := P.Z.profile n.valid v.c v.hc B hu ⟨F, g⟩
    β hb hd m (v.vert g) (v.alg g)
  exact ⟨f, hs, n.flag_eq v.hc hf he⟩

variable {m m' : Finset R.ι} {β : ℝ}

/-- Use the lift at the source; its strict level at zero projects to
the given support there, while at the target it projects below the
target support since `hm` passes to vertical labels. -/
lemma color_le (hn : n.idx ≤ n'.idx) (hu : B.m ≤ n.X.2) (hu' : B.m ≤ n'.X.2)
    {v : n.V F} {v' : n'.V F} (hm : v.locus m ⊆ v'.locus m')
    (hb : 0 < β) (g : F.Gal) :
    ((n.rep B v g).cut (event m β B.h)).val ≤
    ((n'.rep B v' g).cut (event m' β B.h)).val := by
  obtain ⟨f, hf, -, he, h⟩ := P.Z.profile n.valid v.c v.hc B hu ⟨F, g⟩
    (fun _ => β) (fun _ => hb) (.inr fun _ _ => rfl) m (v.vert g) (v.alg g)
  have hx : n.q.push (scut f 0) = (n.rep B v g).cut (event m β B.h) := by
    rw [← n.q.scut_flag, n.flag_eq v.hc hf he, DownRep.scut_profile_zero]
    rfl
  rw [← hx]
  have h' := h n'.valid v'.c v'.hc hu' (.inr fun _ _ => rfl)
    m' (v'.vert g) (v'.alg g) (v.vertical_sub hm g)
  exact le_trans (sup_le_sup le_rfl (n.cut_le hn) :
      (n.q.push (scut f 0)).val ≤ (n'.q.push (scut f 0)).val)
    (n'.support_le_target v'.hc h')

lemma val_le_same (hn : n.idx ≤ n'.idx) (hu : B.m ≤ n.X.2) (hu' : B.m ≤ n'.X.2)
    {v : n.V F} {v' : n'.V F} (hm : v.locus m ⊆ v'.locus m')
    (hb : 0 < β) :
    (n.val B v m β B.h).val ≤ (n'.val B v' m' β B.h).val := by
  let y := n'.val B v' m' β B.h
  change n.val B v m β B.h ≤ (⟨y.val, (n.cut_le hn).trans y.2⟩ : n.A.L)
  rw [n.val_eq]
  apply iSup_le
  intro g
  refine (n.color_le hn hu hu' hm hb g).trans ?_
  change (n'.rep B v' g).cut _ ≤ n'.val B v' m' β B.h
  rw [n'.val_eq]
  exact le_iSup_of_le g le_rfl

section
variable [Hub.VDownAPI] [Hub.RepAPI]

lemma val_raise (hu : B.m ≤ n.X.2) (v : n.V F) {F' : NF} (h : F ≤ F') (m β t) :
    n.val B v m β t = n.val B (v.raise h) m β t :=
  (n.seat v.hc).value_raise hu v.hp h m β t

lemma val_le (hn : n.idx ≤ n'.idx) (hu : B.m ≤ n.X.2) (hu' : B.m ≤ n'.X.2)
    {F' : NF} {v : n.V F} {v' : n'.V F'} (hm : v.locus m ⊆ v'.locus m')
    (hb : 0 < β) :
    (n.val B v m β B.h).val ≤ (n'.val B v' m' β B.h).val := by
  rw [n.val_raise hu v (le_sup_left (b := F')), n'.val_raise hu' v' (le_sup_right (a := F))]
  exact n.val_le_same hn hu hu' hm hb

end

/-- A coherent value on represented loci. Given an exact representative
the join is superfluous. -/
def locusValue (B : Box) (s : Set (R.ι → Pt)) (β : ℝ) : n.A.L :=
  ⨆ (F : NF) (v : n.V F) (m), ⨆ (_ : v.locus m ⊆ s), n.val B v m β B.h

lemma le_locusValue {v : n.V F} {s} (h : v.locus m ⊆ s) :
    n.val B v m β B.h ≤ n.locusValue B s β :=
  le_iSup₂_of_le F v (le_iSup₂_of_le m h le_rfl)

lemma locusValue_eq [Hub.VDownAPI] [Hub.RepAPI]
    (hu : B.m ≤ n.X.2) (hb : 0 < β)
    {v : n.V F} {s} (h : v.locus m = s) :
    n.locusValue B s β = n.val B v m β B.h := by
  subst s
  refine le_antisymm ?_ (n.le_locusValue Set.Subset.rfl)
  refine iSup₂_le fun _ _ => iSup₂_le fun _ hs => ?_
  exact n.val_le le_rfl hu hu hs hb

/-! ## Generators -/

lemma cut_inc {e : R.b.Index R.pr} (he : 0 ≤ e) :
    n.cut ≤ P.Z.cut (n.idx + e) :=
  P.cut_mono n.valid.1 (le_add_of_nonneg_right he)

/-- Generator value for valid symbols. -/
def genValid : (z : TapeSym R.ι R.pr) → z.Valid R.E n.X → n.A.L
| .inc e, he => ⟨P.Z.cut (n.idx + e), n.cut_inc he⟩
| .age I t, h => n.locusValue ⟨I, t, h.1⟩ Set.univ 1
| .pt I v p β t, h => n.locusValue ⟨I, t, h.2.2.2.1⟩ (fiber v p) β

open Classical in
def gen (z : TapeSym R.ι R.pr) : n.A.L :=
  if h : z.Valid R.E n.X then n.genValid z h else ⊥

lemma invalid (z : TapeSym R.ι R.pr) (h : ¬ z.Valid R.E n.X) : n.gen z = ⊥ :=
  dite_eq_right h

lemma gen_valid {z : TapeSym R.ι R.pr} (h : z.Valid R.E n.X) :
    n.gen z = n.genValid z h :=
  dite_eq_left h

lemma inc {e} (he : 0 ≤ e) :
    (n.gen (.inc e)).val = P.Z.cut (n.idx + e) := by
  rw [n.gen_valid (z := .inc e) he]; rfl

lemma wall (w) {t : ℚ} (ht : 0 ≤ t) :
    (n.gen (.wall w t)).val = P.Z.cut (n.idx + TIndex.wall w t) :=
  n.inc ((TIndex.wall_nonneg ..).mpr ht)

lemma age (hu : B.m ≤ n.X.2) :
    n.gen (.age B.band B.h) = n.locusValue B Set.univ 1 :=
  n.gen_valid (z := .age B.band B.h) ⟨B.pos, hu⟩

section
variable {a : Col R.ι} {p : Pt}

lemma pt (hu : B.m ≤ n.X.2) (ha : a.Allowed)
    (hp : p ∈ Algebraic R.E) (hb : 0 < β) :
    n.gen (.pt B.band a p β B.h) = n.locusValue B (fiber a p) β :=
  n.gen_valid (z := .pt B.band a p β B.h) ⟨ha, hp, hb, B.pos, hu⟩

lemma neg (hu : B.m ≤ n.X.2) (ha : a.Allowed)
    (hp : p ∈ Algebraic R.E) (hb : 0 < β) :
    n.gen (.pt B.band (-a) (-p) β B.h) = n.gen (.pt B.band a p β B.h) := by
  rw [n.pt hu ha hp hb, n.pt hu ha.neg ((Algebraic _).neg_mem hp) hb, fiber_neg]

lemma view : ∃ F, Nonempty (n.V F) :=
  ⟨Classical.ofNonempty, View.nonempty R.E n.ok _⟩

lemma view_pt (a : Col R.ι) (hp : p ∈ Algebraic R.E) :
    ∃ (F : NF) (v : n.V F), v.locus {R.j} = fiber a p := by
  obtain ⟨F, hF⟩ := commonField_one hp
  obtain ⟨c, hc, rfl⟩ := Chart.exists_v n.ok.1 R.j a
  exact ⟨F, _, View.locus_constant hc hF R.j⟩

section
variable [Hub.VDownAPI] [Hub.RepAPI]

lemma age_val (hu : B.m ≤ n.X.2) (v : n.V F) :
    n.gen (.age B.band B.h) = n.val B v ∅ 1 B.h :=
  (n.age hu).trans (n.locusValue_eq hu zero_lt_one v.locus_empty)

lemma pt_val (hu : B.m ≤ n.X.2) (ha : a.Allowed)
    (hp : p ∈ Algebraic R.E) (hb : 0 < β)
    {v : n.V F} (h : v.locus m = fiber a p) :
    n.gen (.pt B.band a p β B.h) = n.val B v m β B.h :=
  (n.pt hu ha hp hb).trans (n.locusValue_eq hu hb h)

lemma projection (hn : n.idx ≤ n'.idx) (z : TapeSym R.ι R.pr) (hz : z.IsProfile)
    (h : z.Valid R.E n.X) (h' : z.Valid R.E n'.X) :
    (n.gen z).val ≤ (n'.gen z).val := by
  cases z with
  | inc => cases hz
  | age I t =>
    let B : Box := ⟨I, t, h.1⟩
    obtain ⟨_, ⟨v⟩⟩ := n.view
    obtain ⟨_, ⟨v'⟩⟩ := n'.view
    change (n.gen (.age B.band B.h)).val ≤ (n'.gen (.age B.band B.h)).val
    rw [n.age_val (B := B) h.2 v, n'.age_val (B := B) h'.2 v']
    exact n.val_le (B := B) hn h.2 h'.2 (by simp) zero_lt_one
  | pt I a p β t =>
    obtain ⟨ha, hp, hb, ht, hu⟩ := h
    let B : Box := ⟨I, t, ht⟩
    have hu' : B.m ≤ n'.X.2 := h'.2.2.2.2
    obtain ⟨_, v, hv⟩ := n.view_pt a hp
    obtain ⟨_, v', hv'⟩ := n'.view_pt a hp
    change (n.gen (.pt B.band a p β B.h)).val ≤ (n'.gen (.pt B.band a p β B.h)).val
    rw [n.pt_val (B := B) hu ha hp hb hv, n'.pt_val hu' ha hp hb hv']
    exact n.val_le (B := B) hn hu hu' ((hv.trans hv'.symm).subset) hb

variable {t : ℝ}

lemma age_extend (hu : B.m ≤ n.X.2) (ht : 0 < t) (hh : t ≤ B.h)
    (v : n.V F) :
    n.gen (.age B.band t) = n.val B v ∅ 1 t :=
  (n.age_val (B := ⟨B.band, t, ht⟩)
    ((mul_le_mul_of_nonneg_right hh B.band.ell_pos.le).trans hu) v).trans
    ((n.seat v.hc).value_extend (B := ⟨B.band, t, ht⟩) hu v.hp rfl hh _ _)

lemma pt_extend (hu : B.m ≤ n.X.2) (hh : t ≤ B.h) (ha : a.Allowed)
    (hp : p ∈ Algebraic R.E) (hb : 0 < β)
    {v : n.V F} (h : v.locus m = fiber a p) :
    n.gen (.pt B.band a p β t) = n.val B v m β t := by
  rcases le_or_gt t 0 with ht | ht
  · exact (n.invalid (.pt B.band a p β t) (fun he => ht.not_gt he.2.2.2.1)).trans
      ((n.seat v.hc).value_nonpos m β ht).symm
  exact (n.pt_val (B := ⟨B.band, t, ht⟩)
    ((mul_le_mul_of_nonneg_right hh B.band.ell_pos.le).trans hu) ha hp hb h).trans
    ((n.seat v.hc).value_extend (B := ⟨B.band, t, ht⟩) hu v.hp rfl hh _ _)

end
end

/-! ## Frames -/

section

variable {α : Type} [Fintype α] {a : α → Col R.ι} {Q : α → Pt}
    (f : Fit R.E n.X a F Q) (g : F.Gal)

/-- Restricted representation on the frame. -/
def restricted (B : Box) :
    DownRep B.h (fun i => n.X.span (a i)) n.A.L :=
  (n.rep B f.v g).resTo f.e f.span

lemma restricted_spec (hu : B.m ≤ n.X.2)
    (w : α → ℝ) (hw : ∀ i, 0 ≤ w i) :
    n.spec.flag ((n.restricted f g B).profile B.h w) := by
  obtain ⟨γ, m, hg, hd, h₁, h₂⟩ := f.weights w hw
  rw [restricted, DownRep.resTo_profile _ _ _ h₁ h₂]
  refine n.specified hu f.v g hg (hd.imp_right ?_) m
  rintro ⟨_, h⟩ i j
  exact (h i).trans (h j).symm

variable [Hub.VDownAPI]

lemma restricted_est (hu : B.m ≤ n.X.2) :
    Fit.Estimates n.X B (n.restricted f g B) n.A.ht R.E P.C P.T' F Q :=
  f.estimates g (n.rep B f.v g)
    (Seat.estimates P.guar (n.seat f.v.hc) f.v.hc hu (z := ⟨F, g⟩) (f.v.defined g) f.e) f.span

lemma restricted_top (hu : B.m ≤ n.X.2) :
    (n.restricted f g B).cut ⊤ = (n.seat f.v.hc).cell B ⟨F, g⟩ :=
  (n.seat f.v.hc).rep_top hu (z := ⟨F, g⟩) (f.v.defined g)

variable [Hub.CellAPI] [Hub.RepAPI]

def colors (hu : B.m ≤ n.X.2) (ha : ValidFrame n.X.1 a) :
    FrameColors R.E P.C P.T' n.X n.A n.spec n.gen B a F Q where
  rep g := n.restricted f g B
  mass g := by
    rw [n.restricted_top f g hu]
    exact (n.seat f.v.hc).len_cell f.v.hc hu ⟨F, g⟩
  indep := by
    rw [funext (fun g => n.restricted_top f g hu)]
    exact (n.seat f.v.hc).cell_indep F hu
  age ht hh := by
    rw [n.age_extend hu ht hh f.v, n.val_eq, event_empty]
    rfl
  pt i _ _ hb _ hh := by
    rw [n.pt_extend hu hh (ha.allowed i) (f.labels_alg i) hb (f.locus_single i), n.val_eq]
    exact iSup_congr fun _ => by rw [restricted, DownRep.resTo_cut, pull_pt]
  specified g := n.restricted_spec f g hu
  cost g := (n.restricted_est f g hu).1
  add g := (n.restricted_est f g hu).2

end

/-- Two-axis constant-weight support in a frame: belongs below the
sum-column point-profile generator by fiber inclusion. -/
lemma restricted_sum {a : Bool → Col R.ι} {Q : Bool → Pt}
    (f : Fit R.E n.X a F Q) (hu : B.m ≤ n.X.2)
    {w : Col R.ι} (hw : w.Allowed) (hs : ∀ i, w i = a false i + a true i)
    (g : F.Gal) (hb : 0 < β) :
    (n.restricted f g B).cut (profileSupport B.h (fun _ => β)) ≤
      n.gen (.pt B.band w (Q false + Q true) β B.h) := by
  rw [n.pt hu hw ((Algebraic _).add_mem (f.labels_alg _) (f.labels_alg _)) hb,
    restricted, DownRep.resTo_cut, pull_all]
  refine le_trans ?_ (n.le_locusValue (locus_pair_sub f hs))
  rw [n.val_eq]
  exact le_iSup_of_le g le_rfl

def frames [Hub.CellAPI] [Hub.VDownAPI] [Hub.RepAPI] :
    TapeFrames R.E P.C P.T' n.X n.A n.spec n.gen := by
  have : Nonempty R.ι := ⟨R.j⟩
  exact {
    colors := fun _ hu _ ha _ _ hQ => n.colors (Fit.make n.ok ha hQ) hu ha
    pt_add := fun _ hu _ ha _ _ hQ _ hw hs g _ hb =>
      n.restricted_sum (Fit.make n.ok ha hQ) hu hw hs g hb
  }

/-! ## Triangle witness -/

lemma spec_cut (x : n.A.L) (hx : P.S.cut x.val) : n.spec.cut x := by
  obtain ⟨f, hf, he⟩ := hx
  refine ⟨n.q.flag f, ⟨f, hf, rfl⟩, ?_⟩
  rw [n.q.scut_flag, he]
  exact Subtype.ext (sup_eq_left.mpr x.2)

lemma len_cut (x : n.A.L) : len x = len x.val - len n.cut := len_Ici x

lemma witness : WitnessRule n.X n.gen n.spec.cut := by
  intro u v w h T ht ht'
  obtain ⟨x, hx, hs, hr, hw, hsup⟩ := P.Z.triangle n.valid h T ht ht'
  refine ⟨⟨x, hx⟩, n.spec_cut _ hs, ?_, ?_, ?_⟩
  · rw [n.len_cut]
    exact hr
  · exact hw.trans_eq (n.wall w ht.le).symm
  · intro s h₁ h₂
    change x ≤ (n.gen _).val ⊔ (n.gen _).val
    rw [n.wall u h₁, n.wall v (sub_nonneg.mpr h₂)]
    exact hsup s h₁ h₂

end

variable {B : Box} {a : Col R.ι} {β : ℝ} {F : NF} {c : Chart R.ι}

/-! ## Subdivision -/

lemma part_mass (hu : B.m ≤ n.X.2) {r : Finset Band}
    (hr : Band.Parts r B.band.lo B.band.hi) (I : r) :
    Box.m ⟨I.val, B.h, B.pos⟩ ≤ n.X.2 :=
  le_trans (Box.m_mono (C := B) ⟨hr.sub I.property, le_rfl⟩) hu

section
variable [Hub.VDownAPI] [Hub.RepAPI]

lemma age_parts (hu : B.m ≤ n.X.2) {r : Finset Band}
    (hr : Band.Parts r B.band.lo B.band.hi) :
    n.gen (.age B.band B.h) = ⨆ I : r, n.gen (.age I B.h) := by
  obtain ⟨_, ⟨v⟩⟩ := n.view
  rw [n.age_val hu v, val, Seat.value_parts _ hu v.hp hr]
  exact iSup_congr fun I => (n.age_val (n.part_mass hu hr I) v).symm

lemma pt_parts (hu : B.m ≤ n.X.2) (ha : a.Allowed)
    {p : Pt} (hp : p ∈ Algebraic R.E) (hb : 0 < β)
    {r : Finset Band} (hr : Band.Parts r B.band.lo B.band.hi) :
    n.gen (.pt B.band a p β B.h) = ⨆ I : r, n.gen (.pt I a p β B.h) := by
  obtain ⟨_, v, hv⟩ := n.view_pt a hp
  rw [n.pt_val hu ha hp hb hv, val, Seat.value_parts _ hu v.hp hr]
  exact iSup_congr fun I => (n.pt_val (n.part_mass hu hr I) ha hp hb hv).symm

lemma pt_constant (hc : c.A = n.X.1) {j : R.ι} (he : c.v j = a)
    (hu : B.m ≤ n.X.2) (ha : a.Allowed)
    {p : Pt} (hp : p ∈ Defined R.E F.field) (hb : 0 < β)
    {t : ℝ} (hh : t ≤ B.h) :
    n.gen (.pt B.band a p β t) =
      (n.seat hc).value B F (fun _ => p) {j} β t :=
  n.pt_extend (v := View.constant hc hp) hu hh ha (Defined.algebraic _ hp) hb
    ((View.locus_constant hc hp j).trans (by rw [he]))

lemma pt_single (hc : c.A = n.X.1) {j : R.ι} (he : c.v j = a)
    (hu : B.m ≤ n.X.2) (ha : a.Allowed)
    {p : Pt} (hp : p ∈ Defined R.E F.field) (hb : 0 < β)
    {t : ℝ} (hh : t ≤ B.h) :
    n.gen (.pt B.band a p β t) =
      (n.seat hc).value B F (Pi.single j p) {j} β t := by
  let v : n.V F := ⟨c, hc, _, based_single j hp⟩
  have he' : v.locus {j} = fiber a p := by simp [v, View.locus_single, he]
  exact n.pt_extend (v := v) hu hh ha (Defined.algebraic _ hp) hb he'

end

/-! ## Local rules -/

lemma prime (hc : c.A = n.X.1) (p : R.pr) {u : ℝ} (hu : 0 ≤ u) :
    n.gen (.prime p u) = (n.seat hc).prim p u := by
  have he := (TIndex.prime_nonneg (ι := R.ι) p u).mpr hu
  apply Subtype.ext
  rw [TapeSym.prime, n.inc he, Seat.prim]
  symm
  apply n.seat_eq hc (n.cut_inc he)
  exact (P.Z.prime n.valid c hc p u hu).symm

section

variable [Hub.CellAPI] [Hub.VDownAPI] [Hub.RepAPI]

lemma box (hu : B.m ≤ n.X.2) (v : n.V F) :
    n.gen (.box B) = (n.seat v.hc).box B :=
  (n.age_val hu v).trans ((n.seat v.hc).value_empty hu v.hp 1)

lemma period (s : Sector) (hs : R.E.Good s.p)
    {h : ℝ} (hh : 0 < h) (ha : h * logp s.p ≤ n.X.2)
    (r : Finset Band) (hr : (r : Set Band).Pairwise Band.Apart)
    (hfit : ∃ x, ∀ I ∈ r, x ≤ I.lo ∧ I.hi ≤ x + logp s.p) :
    iSupIndep (fun I : r => n.gen (.age I h)) ∧
    TapeIndep n.A.overlap s (fun I : r => n.gen (.age I h)) := by
  obtain ⟨_, ⟨v⟩⟩ := n.view
  have he (I : r) : n.gen (.age I h) = (n.seat v.hc).box ⟨I.val, h, hh⟩ :=
    n.box (usable_of_active hs ⟨I.val, h, hh⟩ ha) v
  rw [funext he]
  exact (n.seat v.hc).period s hs hh ha r hr hfit

lemma prime_incl (s : Sector) (hs : s.p ∈ R.pr) (B : Box)
    {u : ℝ} (hu : B.h * logp s.p < u) (hw : u < n.X.2) :
    TapeIncl n.A.overlap s (B.band.lower * (u - B.h * logp s.p))
      (n.gen (.box B)) (n.gen (.prime ⟨s.p, hs⟩ u)) := by
  have hg : R.E.Good s.p := hs
  have ha := (hu.trans hw).le
  have hp := ((mul_pos B.pos (logp_pos s.p)).trans hu).le
  obtain ⟨_, ⟨v⟩⟩ := n.view
  rw [n.box (usable_of_active hg B ha) v, n.prime v.hc _ hp]
  exact (n.seat v.hc).box_prime s hg B ha u

variable (s : Sector) (hg : R.E.Good s.p) {B' : Box}

include hg

lemma age_cross (j : ℤ) (hb : B'.band = B.band.shift (- (j : ℝ) * logp s.p))
    (hh : B.h < B'.h) (ha' : B'.h * logp s.p ≤ n.X.2) :
    TapeIncl n.A.overlap s
      ((B'.h - B.h) * logp s.p * min B.band.lower B'.band.lower)
      (n.gen (.box B)) (n.gen (.box B')) := by
  have ha := (mul_le_mul_of_nonneg_right hh.le (logp_pos s.p).le).trans ha'
  obtain ⟨F, hun, h₀, -⟩ := dyad_field hg 0 0
  obtain ⟨c, hc⟩ := Chart.exists_chart n.ok.1
  rw [TapeSym.box, TapeSym.box,
      n.age_val (usable_of_active hg B ha) (View.constant hc h₀),
      n.age_val (usable_of_active hg B' ha') (View.constant hc h₀)]
  exact (n.seat hc).cross s hg ha ha' hun j hb h₀ (tapeFrob_zero R.E s j) ∅ 1

lemma pt_cross (j : ℤ) (hb : B'.band = B.band.shift (- (j : ℝ) * logp s.p))
    (hv : a.Allowed) {p q : Dyad} (hf : TapeFrob R.E s j p q) (hβ : 0 < β)
    (hh : B.h < B'.h) (ha' : B'.h * logp s.p ≤ n.X.2) :
    TapeIncl n.A.overlap s
      ((B'.h - B.h) * logp s.p * min B.band.lower B'.band.lower)
      (n.gen (.pt B.band a p β B.h)) (n.gen (.pt B'.band a q β B'.h)) := by
  have ha := (mul_le_mul_of_nonneg_right hh.le (logp_pos s.p).le).trans ha'
  obtain ⟨F, hun, hp, hq⟩ := dyad_field hg p q
  obtain ⟨c, hc, he⟩ := Chart.exists_v n.ok.1 R.j a
  rw [n.pt_constant hc he (usable_of_active hg B ha) hv hp hβ le_rfl,
      n.pt_constant hc he (usable_of_active hg B' ha') hv hq hβ le_rfl]
  exact (n.seat hc).cross s hg ha ha' hun j hb hp hf {R.j} β

lemma pt_contact (hun : Unram s.F s.p) (hv : a.Allowed)
    {p q : Pt} (hp : p ∈ Defined R.E s.F) (hq : q ∈ Defined R.E s.F)
    (hc : 0 < contact R.E s.v.world p q)
    {t : ℝ} (hh : t < B.h) (ha : B.h * logp s.p ≤ n.X.2) :
    TapeIncl n.A.overlap s
      ((B.h - t) * contact R.E s.v.world p q * B.band.lower)
      (n.gen (.pt B.band a p 1 t)) (n.gen (.pt B.band a q 1 B.h)) := by
  have hu := usable_of_active hg B ha
  have hl := le_promote s.F
  have hu' := unram_promote _ (by have := hg.1; omega) hun
  obtain ⟨c, hc', he⟩ := Chart.exists_v n.ok.1 R.j a
  rw [n.pt_single hc' he hu hv (Defined.mono hl hp) zero_lt_one hh.le,
      n.pt_single hc' he hu hv (Defined.mono hl hq) zero_lt_one le_rfl]
  exact (n.seat hc').contact_step s hg ha hu' hl hp hq hc t R.j

end

/-! ## Mixed independence -/

lemma total_eq : total n.A.L = n.X.rank :=
  total_Ici.trans (P.Z.rank n.valid.1)

lemma len_inc {e : R.b.Index R.pr} (he : 0 ≤ e) :
    len (n.gen (.inc e)) = n.X.rank - (n.X - e.deg).rank := by
  rw [n.len_cut, n.inc he, X, ← GRW.state_add,
    ← P.Z.rank n.valid.1, ← P.Z.rank (add_nonneg n.valid.1 he),
    sub_sub_sub_cancel_left]

lemma len_wall_le (v : Col R.ι) (l : ℤ) {t : ℚ} (ht : 0 ≤ t) :
    len (n.gen (.wall (v.wall l) t)) ≤ total n.A.L * ((t : ℝ) / n.X.span v) := by
  rw [TapeSym.wall, n.len_inc ((TIndex.wall_nonneg ..).mpr ht),
    TIndex.deg_wall, n.ok.rank_wall, n.total_eq]
  exact mul_le_mul_of_nonneg_left (min_le_right ..) n.ok.rank_pos.le

section
variable {α κ : Type} [Fintype α] [Fintype κ] (m : Mix R.E n.X α κ)

lemma patch_eq {j : R.ι} (he : c.v j = m.v) (k : κ) (B : Box) (z : Tint) :
    (n.res c).r₁.lim (fun i => (R.sheet c n.X.2 i).patch m j (R.n i) (.inr k) B z) =
      wallPatch R.E (n.res c) R.n B z j (m.j k) (m.a k) := by
  rw [wallPatch, he]
  refine congrArg (n.res c).r₁.lim (funext fun i => ?_)
  rw [Sheet.patch, iSup_subtype, Finset.sup_eq_iSup]
  refine iSup_congr fun _ => iSup_congr fun _ => ?_
  rw [Sheet.piece, m.wt_wall]
  rfl

/-- The actual diagram cuts at the symbols of a mixed test satisfy
the hypotheses of the residual independence lemma. In particular:

* Positive-thickness wall patch at each fixed tint and box: included
  below the diagram wall, by detection (`Indexed.wall`) and the
  pullback.
* Wall ranks: from the diagram index rank laws. -/
lemma seated [Hub.VDownAPI] [Hub.RepAPI]
    (hc : c.A = n.X.1) {j : R.ι} (he : c.v j = m.v) :
    (n.seat hc).Mixed m j (fun i => n.gen (m.symbol i)) := by
  have hs : n.X.span m.v = (c.a j : ℝ) := by
    rw [State.span, ← he, ← c.span, hc]
  refine ⟨hs, ?_, fun k => n.len_wall_le m.v (m.j k) (m.ha k), ?_⟩
  · intro i F hF
    exact n.pt_constant hc he m.hu m.hv (hF i) m.hβ (m.ht i).2
  intro k ha B hu z
  have hspan : m.a k ≤ c.a j :=
    Rat.cast_le (K := ℝ) |>.mp ((m.depth_le (.inr k)).trans_eq hs)
  change ((n.seat hc).r.lim _).val ≤ (n.gen (.wall (m.v.wall (m.j k)) (m.a k))).val
  rw [n.wall _ ha.le]
  apply n.seat_le hc (n.cut_inc ((TIndex.wall_nonneg ..).mpr ha.le))
  rw [n.patch_eq m he, ← he]
  exact P.Z.wall n.valid c hc j _ _ ha hspan B hu z

lemma mixed [Hub.CellAPI] [Hub.VDownAPI] [Hub.RepAPI] :
    iSupIndep (fun i => n.gen (m.symbol i)) ∧
      ∀ s : Sector, s.p ∈ R.pr → m.B.h * logp s.p ≤ n.X.2 → TapeSplit R.E s.p m.P →
        TapeIndep n.A.overlap s (fun i => n.gen (m.symbol i)) := by
  obtain ⟨_, hc, he⟩ := Chart.exists_v n.ok.1 R.j m.v
  exact (n.seated m hc he).independent

end

/-! ## Completing the diagram -/

theorem tape [Hub.CellAPI] [Hub.VDownAPI] [Hub.RepAPI] :
    FirstTape R.E P.C P.T' n.X n.A n.spec n.gen where
  invalid := n.invalid
  neg _ hu _ ha _ hp _ hb := n.neg hu ha hp hb
  age_parts _ hu _ hr := n.age_parts hu hr
  pt_parts _ hu _ ha _ hp _ hb _ hr := n.pt_parts hu ha hp hb hr
  period := n.period
  mixed_indep B hu v hv Q hQ hi b hb t ht j hj d hd hs :=
    n.mixed ⟨B, hu, v, hv, Q, hQ, hi, b, hb, t, ht, j, hj, d, hd, hs⟩
  prime_incl := n.prime_incl
  age_cross s hs j _ I I' e t t' ht htt ha :=
    n.age_cross (B := ⟨I, t, ht⟩) (B' := ⟨I', t', ht.trans htt⟩) s hs j e htt ha
  pt_cross s hs j _ I I' e _ hv _ _ hf _ hb t t' ht htt ha :=
    n.pt_cross (B := ⟨I, t, ht⟩) (B' := ⟨I', t', ht.trans htt⟩) s hs j e hv hf hb htt ha
  pt_contact s hs hun I _ hv _ _ hp hq hc _ t' ht htt ha :=
    n.pt_contact (B := ⟨I, t', ht.trans htt⟩) s hs hun hv hp hq hc htt ha
  frames := ⟨n.frames⟩
  witness := n.witness

end Node

open Classical in
def gen (i : R.b.Index R.pr) : TapeSym R.ι R.pr → Set.Ici (P.Z.cut i) :=
  if h : R.b.Valid i then (⟨i, h⟩ : P.Node).gen else fun _ => ⊥

lemma gen_at {i} (hi : R.b.Valid i) : P.gen i = (⟨i, hi⟩ : P.Node).gen :=
  dite_eq_left hi

def diagram [Hub.CellAPI] [Hub.VDownAPI] [Hub.RepAPI] :
    FirstDiagram R.E R.pr P.C P.T' R.b P.M.a P.S where
  cut := P.Z.cut
  zero := P.Z.zero
  sup := P.Z.sup
  height := P.Z.height
  rank := P.Z.rank
  gen := P.gen
  inc {i} hi _ he := by
    rw [P.gen_at hi]
    exact (⟨i, hi⟩ : P.Node).inc he
  projection {i j} hi hj hij z hz h h' := by
    rw [P.gen_at hi, P.gen_at hj]
    exact (⟨i, hi⟩ : P.Node).projection (n' := ⟨j, hj⟩) hij z hz h h'
  specified := P.Z.specified
  tapes {i} hi := by
    rw [P.gen_at hi]
    exact (⟨i, hi⟩ : P.Node).tape

end Setup

/-- First diagram construction from specifying test recipe limits. -/
public theorem firstGap [IndexedGap] [Hub.CellAPI] [Hub.VDownAPI] [Hub.RepAPI]
    [Additivity.AddAPI] : FirstGap := by
  constructor
  intro E C₀ hC₀
  obtain ⟨C, hC, T, hT⟩ := Additivity.guarantee E C₀ hC₀
  refine ⟨C, hC, threshold E T, ?_⟩
  intro b I U hf K n hh H M S hc
  have hpr : ∀ p ∈ goodPrimes E, 2 < p.val := by
    intro p hp
    have := (hp : E.Good p).1
    omega
  obtain ⟨Z⟩ := IndexedGap.obtain_indexed E _ hpr hh H M S hc
  let R : Base := ⟨E, C₀, b, I, U, hf, K, n, hh, H⟩
  exact ⟨(⟨M, S, Z, C, T, hT⟩ : Setup R).diagram⟩

end OAI.NumberTheory.BSD.C04.First.Profiles
