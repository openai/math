module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.Roll
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.Ports
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.PadBridge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Kernel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.Scan

/-!
# Full-band representation and arbitrary restrictions

For expanding bands this uses convergence of gap and metric on
rated representatives. For arbitrary subbands, to circumvent
non-nested views we expand the surrounding band as much as needed,
varying with each index, so as to get arbitrary fibrewise accuracy
of the restricted view.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.Filter Filter Topology

namespace BSD.Ad.Macro.Roll.Projector

open World Pad Obj

variable {I : Type} {e : Macro I} {J K : Span}
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

variable (x y : e.Roll J α) (z : e.Roll J β)
variable {A : Strip (I × ℕ) α} {P Q : e.full.Flock A.L}

def Wide (e : Macro I) (A : Strip (I × ℕ) α) : Prop :=
  ∀ᶠ i in e.filter, Tendsto (fun n => A (i,n)) atTop atTop

def Shows (P : e.full.Flock A.L) : Prop :=
  ∀ᶠ i in e.filter, (x.p i).Rated (fun n => P (i,n))

lemma shows_views (h : Wide e A) : Shows x (x.views A) :=
  h.mono fun i => (x.loc i).rated_view

lemma peek_def : x.peek A = Flock.obj (x.views A) := (x.projector A).property

lemma dense_self : e.dense (fun i => (x.p i).gap (x.p i)) = 0 := by
  rw [← e.dense_const (J.width * (Fintype.card α * Rotor.wing 0))]
  refine e.dense_congr (Eventually.of_forall fun i => ?_)
  have h := (x.round i).gap_dilate (x.loc i) 0
  rwa [dilate_zero] at h

namespace Shows
variable {x y}

lemma wide (h : Shows x P) : Wide e A :=
  h.mono fun _ hi => hi.wide

lemma bounded (h : Shows x P) : P.Bounded :=
  ⟨J.lo, J.hi, e.eventually_full (h.mono fun _ hi => hi.bounded)⟩

lemma gap (h : Shows x P) (k : Shows y Q) :
    P.gap Q = e.dense (fun i => (x.p i).gap (y.p i)) :=
  e.full_scale_eq_dense ((h.and k).mono fun _ hi => hi.1.gap_lim hi.2)

lemma near (h : Shows x P) (k : Shows x Q) : P.Near Q :=
  ⟨(h.gap k).trans (dense_self x), (k.gap h).trans (dense_self x)⟩

lemma valid (h : Shows x P) : P.Valid :=
  (h.near h).valid h.bounded

lemma rep (h : Shows x P) : (x.peek A).Rep P := by
  rw [peek_def]
  exact Flock.transfer (shows_views x h.wide).valid.rep h.bounded ((shows_views x h.wide).near h)

end Shows

lemma rep_of_rated
    (h : ∀ᶠ i in e.filter, (x.p i).Rated (fun n => P (i,n))) :
    (x.peek A).Rep P := Shows.rep h

lemma D_wide (h : Wide e A) :
    (x.peek A).D (y.peek A) = e.dense (fun i => (x.p i).gap (y.p i)) :=
  ((shows_views y h).rep.defect (shows_views x h).rep (Wire.id _)).trans
    ((shows_views x h).gap (shows_views y h))

lemma d2_wide (h : Wide e A) :
    (x.peek A).d2 (y.peek A) = e.dense (fun i => dist (x.p i) (y.p i) ^ 2) := by
  rw [(shows_views x h).rep.d2 (shows_views y h).rep]
  exact e.full_scale_eq_dense (((shows_views x h).and (shows_views y h)).mono
    fun _ hi => (hi.1.dist_lim hi.2.toConv).pow _)

omit [DecidableEq α] in
lemma wide_film : Wide e (film I α) :=
  Eventually.of_forall fun _ => tendsto_window α

lemma len_full :
    x.full.len = x.len + e.full.scale (fun j => J.baseLen (film I α j)) := by
  rw [← sub_eq_iff_eq_add, Roll.full, (shows_views x wide_film).rep.len, ← scale_sub]
  exact e.full_scale_eq_dense ((shows_views x wide_film).mono fun _ hi => hi.len_lim)

lemma D_full :
    x.full.D y.full = e.dense (fun i => (x.p i).gap (y.p i)) :=
  D_wide x y wide_film

lemma d2_full :
    x.full.d2 y.full = e.dense (fun i => dist (x.p i) (y.p i) ^ 2) :=
  d2_wide x y wide_film

lemma rep_film : x.full.Rep (x.views (film I α)) :=
  (shows_views x wide_film).rep

lemma full_low : (x.low y).full = x.full ⊓ y.full := by
  refine Rep.unique (rep_of_rated (x.low y) ?_) ((rep_film x).low (rep_film y))
  exact Eventually.of_forall fun i => (x.loc i).rated_window.low (y.loc i).rated_window

lemma full_high : (x.high y).full = x.full ⊔ y.full := by
  refine Rep.unique (rep_of_rated (x.high y) ?_) ((rep_film x).high (rep_film y))
  exact Eventually.of_forall fun i => (x.loc i).rated_window.high (y.loc i).rated_window

lemma full_clip (h : K ≤ J) :
    (x.clip h).full = x.full.clip K.lo K.hi := by
  refine Rep.unique (rep_of_rated (x.clip h) ?_) ((rep_film x).clip K)
  exact Eventually.of_forall fun i => (x.loc i).rated_window.clip h

variable (A)

lemma eventually_uniform {ι : Type} {p : ι → ℕ → Prop} (h : ∀ i, ∀ᶠ n in atTop, p i n) :
    ∀ᶠ m in (atTop : Filter (ι → ℕ)), ∀ i, p i (m i) := by
  choose n hn using (fun i => eventually_atTop.1 (h i))
  exact (eventually_ge_atTop n).mono fun _ hm i => hn i _ (hm i)

abbrev screen (α : Type) (m : I × ℕ → ℕ) : Strip (I × ℕ) α :=
  fun j => window α (m j)

omit [DecidableEq α] in
lemma eventually_wide : ∀ᶠ m in atTop, Wide e (screen α m) := by
  filter_upwards [eventually_ge_atTop Prod.snd] with m hm
  exact Eventually.of_forall fun i => (tendsto_window α).comp (tendsto_atTop_mono
    (fun n => hm (i,n)) tendsto_id)

lemma caps_views : ∀ᶠ j in e.full.filter, (x.views A j).Caps J.lo J.hi :=
  Eventually.of_forall fun j => (x.p j.1).caps_view _

lemma eventually_rep :
    ∀ᶠ m in atTop, e.full.Fits A (screen α m) ∧
      ((x.peek (screen α m)).digits A).Rep (x.views A) := by
  obtain ⟨U,hU,hrep⟩ := Flock.neighborhoods ⟨_, _, caps_views x A⟩
  have hf (j) : ∀ᶠ n in atTop, A j ≤ window α n :=
    (tendsto_window α).eventually (eventually_ge_atTop _)
  have hn (j : I × ℕ) :
      ∀ᶠ n in atTop, ((x.p j.1).view (window α n)).restrict (A j) ∈ U j :=
    (x.p j.1).val.window_conv.restrict_lim (A j) (hU j)
  filter_upwards [eventually_wide (e := e) (α := α), eventually_uniform hf, eventually_uniform hn]
    with m hw hf' hn'
  have h : e.full.Fits A (screen α m) := Eventually.of_forall hf'
  exact ⟨h, hrep (Eventually.of_forall hn') ((shows_views x hw).rep.digits h)⟩

lemma rep_peek : (x.peek A).Rep (x.views A) := by
  obtain ⟨_,_,h⟩ := (eventually_rep x A).exists
  rw [peek_def]
  exact h.valid.rep

lemma caps_peek : (x.peek A).Caps J.lo J.hi :=
  (rep_peek x A).caps (caps_views x A)

lemma eventually_digits :
    ∀ᶠ m in atTop, e.full.Fits A (screen α m) ∧
      (x.peek (screen α m)).digits A = x.peek A :=
  (eventually_rep x A).mono fun _ h => ⟨h.1, h.2.unique (rep_peek x A)⟩

lemma digits_peek {A B : Strip (I × ℕ) α} (h : e.full.Fits B A) :
    (x.peek A).digits B = x.peek B := by
  obtain ⟨_,⟨k,hA⟩,_,hB⟩ := ((eventually_digits x A).and (eventually_digits x B)).exists
  rw [← hA,← hB,digits_comp _ k h]

lemma D_peek_le : (x.peek A).D (y.peek A) ≤ x.full.D y.full := by
  obtain ⟨_,hw,⟨k,hx⟩,_,hy⟩ := ((eventually_wide (e := e) (α := α)).and
    ((eventually_digits x A).and (eventually_digits y A))).exists
  rw [← hx,← hy, D_full, ← D_wide x y hw]
  exact (digits_lens k).D_le ..

lemma d2_peek_le : (x.peek A).d2 (y.peek A) ≤ x.full.d2 y.full := by
  obtain ⟨_,hw,⟨k,hx⟩,_,hy⟩ := ((eventually_wide (e := e) (α := α)).and
    ((eventually_digits x A).and (eventually_digits y A))).exists
  rw [← hx,← hy, d2_full, ← d2_wide x y hw]
  exact (digits_lens k).d2_le ..

lemma peek_ten (B : Strip (I × ℕ) (α ⊕ β)) :
    ((x.peek B.left).tensor (z.peek B.right)).Iso (Wire.bundle B) ((x.ten z).peek B) := by
  refine ⟨Wire.bij_bundle .., Rep.unique ?_ (rep_peek _ _)⟩
  exact ((rep_peek x _).tensor (rep_peek z _)).perm (Eventually.of_forall fun j =>
    ⟨(Labels.bundle (B j)).toEquiv, fun _ => rfl, (view_ten _ (x.p _) (z.p _)).symm⟩)

lemma peek_perm (a : α ≃ β) (B : Strip (I × ℕ) β) :
    (x.peek (fun j => B j ∘ a)).Iso (Wire.relabel a B) ((x.perm a).peek B) := by
  refine ⟨Wire.bij_relabel .., Rep.unique ?_ (rep_peek _ _)⟩
  exact (rep_peek x _).perm (Eventually.of_forall fun j =>
    ⟨(Labels.relabel a (B j)).toEquiv, fun _ => rfl, (view_perm a _ (x.p _)).symm⟩)

lemma peek_act {A B : Strip (I × ℕ) α} {g : I → Matrix α α ℝ}
    (h : e.full.Carries A B (fun j => g j.1)) :
    (x.peek A).Iso (Wire.run A B (fun j => g j.1)) ((x.act g).peek B) := by
  refine ⟨h.bij, Rep.unique ((rep_peek x A).perm ?_) (rep_peek _ _)⟩
  filter_upwards [h,h.passes.run_eq] with j hj hj'
  exact ⟨hj.map.toEquiv, fun t => (hj' t).symm, (view_act hj (x.p _)).symm⟩

end BSD.Ad.Macro.Roll.Projector

end OAI.NumberTheory.BirchSwinnertonDyer
