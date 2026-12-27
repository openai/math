module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ModelMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Laurent.Model.Prefix

/-!
# Punctured prefix presentation

For a high pole with uniform depth d on the open places except at
one place (depth k ≤ d), obtain the exact sequence

  E → band[k,d) → Y.head d.

Here d is integral above the model head, k integral. We deduce
the splitting from the general tail SES by cutting at d and
identifying the single surviving window. All operations are tame.

* `M.punctureOut v k d` formula from band to prefix.
  Its naturality is independent of exactness.
* `M.Puncture b v k d` geometry condition: high pole, with
  depth k at v, d at all other opens; closed poles exactly
  matching the model. d ≥ model head and k ≤ d.
* `M.punctureSplit F e`: Splitting on coreMap read, punctureOut.
  Here F is a frame on X.
* Alternate versions (prime): propositionally equal real lower
  band endpoint.
* `Model.Tame` lemmas.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Laurent.Model
open CategoryTheory Depth Depth.DSeq Wide _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {C : Type*} [Category* C] [Preadditive C]
  [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]

variable {V : Type}

section

variable {X X' : Wide V C} {c : X.Coords} {c' : X'.Coords}
  {s : Finset V} {a a' b : Pole V}
  (M : Model c s a) (N : Model c' s a')
  (v : s) {k d k' d' : ℤ}

/-- From a local band onto the prefix (under further hypotheses). -/
def punctureOut (v : s) (k d : ℤ) : core ((X.band v).B k d) ⟶ M.Y.head d :=
  (c.band v).incl k d ≫ σι (X.areas s) v ≫ M.proj ≫ M.Y.proj _

lemma punctureOut_col {U : C} (t : core U ⟶ (X.band v).LA) (ht : t.Allows 0 k)
    (hd : M.H ≤ d) :
    (t ≫ (c.band v).proj k d) ≫ M.punctureOut v k d =
      t ≫ σι (X.areas s) v ≫ M.proj ≫ M.Y.proj _ := by
  have h : (σι (X.areas s) v ≫ M.proj).Allows d d :=
    ((σι_drop (X.areas s) v).allows (by simp)).comp (M.proj_allows hd)
  let L := (X.band v).LA
  have e : L.mask (L.mid k d) = L.mask (L.ge k) ≫ L.mask (L.lt d) :=
    (mask_comp ..).symm
  rw [punctureOut, Category.assoc, Band.Coords.proj_incl_assoc, e,
    Category.assoc, ← Category.assoc t, (col_allows_iff t).mp ht,
    ← Category.assoc (σι (X.areas s) v), h.head]

lemma punctureOut_natural (f : X ⟶ X')
    (hoff : f.AllowsOff s a a')
    (ht : (M.actY N f).Allows d d') (hd' : N.H ≤ d')
    (hl : (f.localMap v).Allows k k') (hr : (f.localMap v).Allows d d') :
    M.punctureOut v k d ≫ M.Y.incl _ ≫ M.actY N f ≫ N.Y.proj _ =
      coreMap ((f.localMap v).app hl hr) ≫ N.punctureOut v k' d' := by
  rw [punctureOut, Category.assoc, Category.assoc, Category.assoc, proj_incl_assoc, ht.head,
    M.proj_actY_assoc N hoff, f.σι_LA_assoc,
    ← (f.localMap v).laurent_app (c.band v) (c'.band v) hl hr,
    ← Category.assoc ((c.band v).incl k d), ← Category.assoc ((c.band v).incl k d)]
  exact (N.punctureOut_col v _
    (((c.band v).incl_allows k d).comp (hl.laurent _ _)) hd').symm

/-- Variant at a propositionally equal starting depth. -/
def punctureOut' (v : s) (k d : ℤ) {l : ℝ} (e : l = k) :
    core ((X.band v).B l d) ⟶ M.Y.head d := e.symm ▸ M.punctureOut v k d

lemma punctureOut'_natural (f : X ⟶ X')
    (hoff : f.AllowsOff s a a')
    (ht : (M.actY N f).Allows d d') (hd' : N.H ≤ d')
    {l l' : ℝ} (e : l = k) (e' : l' = k')
    (hl : (f.localMap v).Allows l l') (hr : (f.localMap v).Allows d d') :
    M.punctureOut' v k d e ≫ M.Y.incl _ ≫ M.actY N f ≫ N.Y.proj _ =
      coreMap ((f.localMap v).app hl hr) ≫ N.punctureOut' v k' d' e' := by
  subst l l'
  exact M.punctureOut_natural N v f hoff ht hd' hl hr

end

namespace Single

/-! A generic cut calculation. -/

structure Window (X B : DSeq C) (p : X.ι → Prop) where
  lift : B ⟶ X
  window : X ⟶ B
  round : lift ≫ window = 𝟙 _
  mask : window ≫ lift = X.mask p

namespace Window

attribute [reassoc] round mask

variable {A B X Y : DSeq C}

section
variable {p q : X.ι → Prop} (w : Window X B p)

@[reassoc] lemma lift_mask (h : ∀ x, p x → q x) :
    w.lift ≫ X.mask q = w.lift := by
  rw [← Category.id_comp w.lift, ← w.round]
  simp only [Category.assoc, w.mask, mask_comp_of_le _ _ _ h]

@[reassoc] lemma mask_window (h : ∀ x, p x → q x) :
    X.mask q ≫ w.window = w.window := by
  rw [← Category.comp_id w.window, ← w.round, w.mask_assoc, mask_comp_of_ge_assoc _ _ _ h]

def restr (h : ∀ x, p x → q x) (r : (X.restr q).ι → Prop)
    (hr : ∀ x, p x.1 ↔ r x) : Window (X.restr q) B r where
  lift := w.lift ≫ X.proj q
  window := X.incl q ≫ w.window
  round := by rw [Category.assoc, proj_incl_assoc, w.mask_window h, w.round]
  mask := by
    rw [Category.assoc, w.mask_assoc]
    apply ιCore_ext; intro x
    rw [ιCore_incl_assoc]
    by_cases hx : r x
    · rw [ιCore_mask_assoc _ _ ((hr x).mpr hx), ιCore_proj _ _ x.2, ιCore_mask _ _ hx]
    · simp [hr, hx]

end

open Limits Preadditive

variable {d : ℤ} {f : A ⟶ X} {g : X ⟶ Y} (w : Window X B (X.lt d)) (e : Splitting f g)

def split (hg : g.Allows d d) (hr : X.mask (X.lt d) ≫ e.r = e.r) (hs : e.s.Allows d d)
    {p : A ⟶ B} {q : B ⟶ Y.head d} (hp : f ≫ w.window = p)
    (hq : w.lift ≫ g ≫ Y.proj _ = q) :
    Splitting p q where
  r := w.lift ≫ e.r
  s := Y.incl _ ≫ e.s ≫ w.window
  zero := by
    rw [← hp, ← hq, Category.assoc, w.mask_assoc, hg.head, e.zero_assoc, zero_comp]
  i_r := by rw [← hp, Category.assoc, w.mask_assoc, hr, e.i_r]
  s_p := by
    rw [← hq, Category.assoc, Category.assoc, w.mask_assoc, hg.head, e.s_p_assoc,
      incl_proj]
  total := by
    have h : Y.mask (Y.lt d) ≫ e.s ≫ w.window = e.s ≫ w.window := by
      rw [← w.mask_window (q := X.lt d) (fun _ => id), hs.mask_head_assoc]
    rw [← hp, ← hq]
    simp only [Category.assoc, proj_incl_assoc, h]
    rw [← comp_add, ← Category.assoc e.r, ← Category.assoc g, ← add_comp,
      e.total, Category.id_comp, w.round]

end Window

variable {X : Wide V C} (c : X.Coords) {s : Finset V}

/-- Predicate for the exceptional single-place window. -/
def one (X : Wide V C) {s : Finset V} (v : s) (k d : ℤ) (x : (X.LA s).ι) : Prop :=
  x.1 = v ∧ k ≤ x.2 ∧ x.2 < d

/-- Band window on the whole LA sequence. -/
def frame (v : s) (k d : ℤ) :
    Window (X.LA s) (core ((X.band v).B k d)) (one X v k d) where
  lift := (c.band v).incl k d ≫ σι (X.areas s) v
  window := σπ (X.areas s) v ≫ (c.band v).proj k d
  round := by rw [Category.assoc, σι_σπ_assoc, Band.Coords.incl_proj]
  mask := by
    rw [Category.assoc, Band.Coords.proj_incl_assoc]
    apply ιCore_ext
    rintro ⟨w,i⟩
    by_cases h : w = v
    · subst w
      conv_lhs => rw [← ιCore_σι (X.areas s), Category.assoc, σι_σπ_assoc]
      by_cases a : (X.band v).LA.mid k d i
      · rw [ιCore_mask_assoc _ _ a, ιCore_mask, ιCore_σι]
        exact ⟨rfl,a⟩
      · rw [ιCore_mask_zero_assoc _ _ a, Limits.zero_comp, ιCore_mask_zero]
        exact fun e => a e.2
    · rw [ιCore_mask_zero, ← ιCore_σι (X.areas s), Category.assoc, σι_σπ_ne_assoc _ h]
      · simp
      · exact fun e => h e.1

end Single

open Single

variable {T : TameSys C} [T.Law] {I : Type} {u : I → ℝ} {h : V → ℝ}
  {X : I → Wide V C} {c : ∀ i, (X i).Coords}
  {s : I → Finset V} {a : I → Pole V} {M : ∀ i, Model (c i) (s i) (a i)}
  {k d : I → ℤ}

namespace Tame

variable (hM : Tame T h u M)
include hM

private lemma area (v : ∀ i, s i) :
    Band.Coords.Tame T u (fun i => (c i).band (v i)) :=
  hM.coords.band (hM.ms.mem (v := fun i => v i) (fun i => (v i).2))

private lemma all_areas :
    RTame T (fun e : Σ i, s i => u e.1) (fun e => (X e.1).areas (s e.1) e.2) :=
  ((hM.reindex Sigma.fst).area (fun j : Σ i, s i => j.2)).LA

lemma one_lift (v : ∀ i, s i) (mk : Moderate u fun i => k i) (md : Moderate u fun i => d i) :
    DSeq.Tame T u (fun i => (frame (c i) (v i) (k i) (d i)).lift) :=
  ((hM.area v).incl mk md).comp
    ((DSeq.Tame.σι hM.LA hM.all_areas).reindex fun i => ⟨i,v i⟩)

lemma one_window (v : ∀ i, s i) (mk : Moderate u fun i => k i) (md : Moderate u fun i => d i) :
    DSeq.Tame T u (fun i => (frame (c i) (v i) (k i) (d i)).window) :=
  ((DSeq.Tame.σπ hM.LA hM.all_areas).reindex fun i => ⟨i,v i⟩).comp
    ((hM.area v).proj mk md)

lemma punctureOut (v : ∀ i, s i) (mk : Moderate u fun i => k i) (md : Moderate u fun i => d i) :
    DSeq.Tame T u (fun i => (M i).punctureOut (v i) (k i) (d i)) :=
  ((hM.one_lift v mk md).comp (hM.proj.comp (.proj hM.Y (fun i => (M i).Y.lt (d i))))).congr
    (fun _ => Category.assoc ..)

lemma punctureOut' (v : ∀ i, s i) (mk : Moderate u fun i => k i) (md : Moderate u fun i => d i)
    {l : I → ℝ} (e : ∀ i, l i = k i) :
    DSeq.Tame T u (fun i => (M i).punctureOut' (v i) (k i) (d i) (e i)) := by
  obtain rfl : l = (fun i => (k i:ℝ)) := funext e
  exact hM.punctureOut v mk md

end Tame
end BSD.P4.Laurent.Model

/-! ## Single-window exactness -/

namespace BSD.P4.Laurent.Model
open CategoryTheory Depth Depth.DSeq Wide _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Single

variable {C : Type*} [Category* C] [Preadditive C]
  [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]

variable {V : Type}

section

variable {X : Wide V C} {c : X.Coords} {s : Finset V} {a : Pole V}

/-- One finite open interval left below the prefix. -/
structure Puncture (M : Model c s a) (b : Pole V) (v : s) (k d : ℤ) : Prop where
  depth : M.H ≤ d
  le : k ≤ d
  high : X.High b
  edge : (k : ℝ) = -b v
  others (w : s) : w ≠ v → (d : ℝ) = -b w
  closed {w} : w ∉ s → b w = a w

namespace Puncture

variable {M : Model c s a} {b : Pole V} {v : s} {k d : ℤ} (e : M.Puncture b v k d)

open Classical in
def notch (_ : M.Puncture b v k d) (w : s) : ℤ := if w = v then k else d

lemma notch_self : e.notch v = k := _root_.ite_eq_left rfl

lemma notch_le (w) : e.notch w ≤ d := by
  unfold notch; split
  · exact e.le
  · exact le_rfl

lemma notch_eq (w) : (e.notch w : ℝ) = -b w := by
  by_cases h : w = v
  · rw [h, notch_self, e.edge]
  · rw [notch, _root_.ite_eq_right h, e.others w h]

abbrev shelf (e : M.Puncture b v k d) (x : (X.LA s).ι) : Prop :=
  e.notch x.1 ≤ x.2

abbrev seq (e : M.Puncture b v k d) := (X.LA s).restr e.shelf

lemma inside (x) (h : one X v k d x) : e.shelf x := by
  rw [shelf, h.1, notch_self]
  exact h.2.1

lemma only (x : e.seq.ι) : one X v k d x.1 ↔ e.seq.lt d x := by
  obtain ⟨⟨w,n⟩,h⟩ := x
  change e.notch w ≤ n at h
  refine ⟨fun g => g.2.2, fun g => ?_⟩
  by_cases f : w = v
  · subst w
    rw [notch_self] at h
    exact ⟨rfl,h,g⟩
  · rw [notch, _root_.ite_eq_right f] at h
    exact (h.not_gt g).elim

def band (e : M.Puncture b v k d) :
    Window e.seq (core ((X.band v).B k d)) (e.seq.lt d) :=
  (Single.frame c v k d).restr e.inside _ e.only

lemma reads :
    (c.expandAll s e.high ≫ (X.LA s).proj _) ≫ e.band.window =
      coreMap (X.read v (d:ℝ) e.high e.edge.le) := by
  change (_ ≫ _) ≫ (X.LA s).incl _ ≫ (Single.frame c v k d).window = _
  rw [Category.assoc, proj_incl_assoc, Window.mask_window _ e.inside]
  change _ ≫ σπ (X.areas s) v ≫ _ = _
  rw [Coords.expandAll_σπ_assoc, c.expand_proj _ _ e.edge.le]

lemma outputs :
    e.band.lift ≫ ((X.LA s).incl _ ≫ M.proj) ≫ M.Y.proj (M.Y.lt d) = M.punctureOut v k d := by
  change ((Single.frame c v k d).lift ≫ (X.LA s).proj _) ≫ _ = _
  rw [Category.assoc, Category.assoc, proj_incl_assoc,
    Window.lift_mask_assoc _ e.inside]
  exact Category.assoc ..

lemma asEdge : M.Edge b e.notch :=
  ⟨e.high, fun _ => e.closed, e.notch_eq⟩

lemma head_r (F : X.Frame) :
    e.seq.mask (e.seq.lt d) ≫ (M.tailSplit F e.asEdge).r = (M.tailSplit F e.asEdge).r := by
  apply ιCore_ext
  rintro ⟨x,i⟩
  by_cases h : e.seq.lt d ⟨x,i⟩
  · rw [ιCore_mask_assoc _ _ h]
  · rw [ιCore_mask_zero_assoc _ _ h, Limits.zero_comp]
    have t : d ≤ x.2 := le_of_not_gt h
    exact (M.tailSplit_r_tail F e.asEdge x (e.depth.trans t) i).symm

lemma out_allows : (M.tailOut e.notch).Allows d d :=
  ((incl_drop (X.LA s) e.shelf).allows (by simp)).comp (M.proj_allows e.depth)

end Puncture

variable (M : Model c s a) {b : Pole V} {v : s} {k d : ℤ}

/-- Splitting of the single-place low exact sequence. -/
def punctureSplit (F : X.Frame) (e : M.Puncture b v k d) :
    Splitting (coreMap (X.read v (d:ℝ) e.high e.edge.le)) (M.punctureOut v k d) :=
  e.band.split (M.tailSplit F e.asEdge) e.out_allows (e.head_r F)
    (M.tailSplit_s_allows F e.asEdge (M.pos.trans_le e.depth) e.notch_le)
    e.reads e.outputs

/-- Variant at a propositionally equal lower endpoint. -/
def punctureSplit' (F : X.Frame) (e : M.Puncture b v k d) {l : ℝ} (h : l = k) :
    Splitting (coreMap (X.read v (d:ℝ) e.high (h.trans e.edge).le))
      (M.punctureOut' v k d h) := by
  subst l; exact M.punctureSplit F e

end

variable {T : TameSys C} [T.Law] {I : Type} {u : I → ℝ} {h : V → ℝ}
  {X : I → Wide V C} {c : ∀ i, (X i).Coords}
  {s : I → Finset V} {a : I → Pole V} {M : ∀ i, Model (c i) (s i) (a i)}
  {k d : I → ℤ}

namespace Tame

variable (hM : Tame T h u M)
include hM

variable {F : ∀ i, (X i).Frame} {b : I → Pole V} {v : ∀ i, s i}
variable (hF : Frame.Tame T h u F) (mb : SmallPole h u b)
  (mk : Moderate u fun i => k i) (md : Moderate u fun i => d i)
  (e : ∀ i, (M i).Puncture (b i) (v i) (k i) (d i))
include hF mb mk md

lemma punctureSplit : Splitting.LiteralTame T u (fun i => (M i).punctureSplit (F i) (e i)) := by
  have t := hM.tailSplit hF mb (fun i => (e i).asEdge)
  have dl : DSeq.Tame T u (fun i => (e i).band.lift) :=
    (hM.one_lift v mk md).comp (.proj hM.LA _)
  have dw : DSeq.Tame T u (fun i => (e i).band.window) :=
    (DSeq.Tame.incl hM.LA _).comp (hM.one_window v mk md)
  exact {
    incl := (t.incl.comp dw).congr (fun i => (e i).reads)
    proj := hM.punctureOut v mk md
    r := dl.comp t.r
    s := (.comp (.incl hM.Y _) (t.s.comp dw))
  }

lemma punctureSplit' {l : I → ℝ} (hl : ∀ i, l i = k i) :
    Splitting.LiteralTame T u (fun i => (M i).punctureSplit' (F i) (e i) (hl i)) := by
  obtain rfl : l = (fun i => (k i:ℝ)) := funext hl
  exact hM.punctureSplit hF mb mk md e

end Tame
end BSD.P4.Laurent.Model

end OAI.NumberTheory.BirchSwinnertonDyer
