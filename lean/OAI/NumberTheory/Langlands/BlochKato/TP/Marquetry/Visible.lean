module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry.Lens
public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Tint
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Deck
public import OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry.Test

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry

section Slice
/-! Slices of a seam and detection. -/

open Function Studio Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {R I : Type} [Ring R]

open Fabric

structure Slice (s : Splint K) where
  E : Seam K
  nn : 0 ≤ E
  small : E ≤ s.E

def Splint.full (s : Splint K) : Slice s where
  E := s.E
  nn := s.nn
  small := le_rfl

def Splint.hue (s : Splint K) (P : GField) (σ : P.G) : Slice s where
  E := s.E.piece P σ
  nn := Seam.piece_nonneg s.nn P σ
  small := Seam.piece_le s.nn P σ

namespace Slice

variable {s : Splint K} (u : Slice s)

theorem compact : HasCompactSupport u.E := by
  apply s.cp.mono
  intro z hz
  change s.E z ≠ 0
  exact ((lt_of_le_of_ne (u.nn z) (Ne.symm hz)).trans_le (u.small z)).ne'

abbrev splint : Splint K :=
  ⟨s.x,s.y,s.ne,u.E,u.nn,u.compact⟩

abbrev cuts := u.splint.cuts

variable (F : Fabric R (Paint K))

theorem covers : F.Covers s.cuts u.cuts :=
  Armor.edgeCover F _ _ u.nn u.small

abbrev shade (d) : Cloth F s.cuts d →ₗ[R] Cloth F u.cuts d :=
  ((u.covers F).map d).cycles 0

theorem shade_trim (d x) : u.shade F d (trim F _ d x) = trim F _ d x :=
  Subtype.ext ((F.to_res (Set.empty_subset _) d).map_trans ((u.covers F).to d) x.val)

theorem shade_full (d x) : s.full.shade F d x = x :=
  Subtype.ext (To.map_self ((s.full.covers F).to d) x.val)

variable {F} [Stabilizers K] [SecondCountableTopology K] [HasContact K]

private theorem blend (elite : F.Elite) (v : Slice s)
    (apart : ∀ z, u.E z = 0 ∨ v.E z = 0) (d : Paint K) {x : F.A}
    (a : x ∈ (F.w (d - u.splint.cut)).space)
    (b : x ∈ (F.w (d - v.splint.cut)).space) :
    x ∈ (F.w (d - seam s.x s.y (u.E + v.E))).space := by
  have m : F.Monic {v.splint.cut} u.splint.cut :=
    elite.disjoint s.ne u.nn v.nn u.compact v.compact apart
  have h := (F.monic_iff u.splint.ncut _).mp m d
  rw [F.den_singleton v.splint.ncut,F.den_singleton v.splint.ncut] at h
  rw [map_add, ← sub_sub]
  exact h (show x ∈ _ from ⟨a,b⟩)

variable (P : GField)

private theorem shade_kernel (elite : F.Elite) (d : Paint K) (x : F.A)
    (wide : x ∈ (F.w d).space)
    (h : ∀ σ, x ∈ (F.w (d - (s.hue P σ).splint.cut)).space) (L : Finset P.G) :
    x ∈ (F.w (d - seam s.x s.y (∑ σ ∈ L, s.E.piece P σ))).space := by
  classical
  induction L using Finset.induction_on with
  | empty => rw [Finset.sum_empty,map_zero,sub_zero]; exact wide
  | @insert σ L hn ih =>
    rw [Finset.sum_insert hn]
    have nn (τ) := Seam.piece_nonneg s.nn P τ

    let v : Slice s := {
      E := ∑ τ ∈ L, s.E.piece P τ
      nn := Finset.sum_nonneg (fun _ _ => nn _)
      small := le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => nn _)) (s.E.sum_piece P).le
    }
    refine blend (s.hue P σ) elite v ?_ d (h σ) ih
    intro z
    refine or_iff_not_imp_left.mpr fun hz => ?_
    have e := s.E.monoHue_piece P σ z hz
    change Seam.eval z (∑ τ ∈ L, s.E.piece P τ) = 0
    rw [map_sum]
    refine Finset.sum_eq_zero fun τ ht => ?_
    by_contra ne
    have e' := s.E.monoHue_piece P τ z ne
    exact hn ((e'.symm.trans e) ▸ ht)

theorem detect (elite : F.Elite) (d) (x : Cloth F s.cuts d)
    (h : ∀ σ, (s.hue P σ).shade F d x = 0) : x = 0 := by
  refine Subtype.ext ?_
  change x.val = 0
  obtain ⟨a,eq⟩ := F.rf_surj _ _ x.val
  rw [← eq,F.rf_zero,F.den_singleton s.ncut]
  have w (σ) : a.val ∈ (F.w (d - (s.hue P σ).splint.cut)).space := by
    have e := congrArg ((s.hue P σ).covers F |>.map d).f eq
    have k : (F.rf _ _).f a = 0 := e.trans (congrArg Subtype.val (h σ))
    rw [F.rf_zero,F.den_singleton (s.hue P σ).splint.ncut] at k
    exact k
  simpa only [Seam.sum_piece] using shade_kernel P elite d a.val a.property w Finset.univ

end Slice

end Slice

section Visible
/-! Visibility on the slice of a seam. -/

open Function Studio Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {R I : Type} [Ring R]

variable {F G H : Fabric R (Paint K)} {M : Ob R} [Fintype I]
  (A : Paper F M) (S : F.Spokes G I)

namespace Paper
variable {s : Splint K}

/-- Slice image of a scalar seam-slot section represented by a pulse. -/
def Track (u : Slice s) {a : Panel K} (x : Cloth F s.cuts (rect a)) (w : M) : Prop :=
  ∃ z, A.jot a z = w ∧ trim F u.cuts _ z = u.shade F _ x

namespace Track

variable {A} {u : Slice s} {a : Panel K}
  {x y : Cloth F s.cuts (rect a)} {v w : M}

theorem van (t : A.Track u x w) :
    u.shade F _ x = 0 ↔ w ∈ A.j s.x s.y u.E := by
  obtain ⟨z,rfl,eq⟩ := t
  rw [← eq]
  exact (A.stroke u.splint a z).symm

theorem add (t : A.Track u x v) (r : A.Track u y w) :
    A.Track u (x+y) (v+w) := by
  obtain ⟨g,rfl,e⟩ := t
  obtain ⟨h,rfl,f⟩ := r
  exact ⟨_, map_add _ g h, by rw [map_add,map_add,e,f]⟩

theorem sub (t : A.Track u x v) (r : A.Track u y w) :
    A.Track u (x-y) (v-w) := by
  obtain ⟨g,rfl,e⟩ := t
  obtain ⟨h,rfl,f⟩ := r
  exact ⟨_, map_sub _ g h, by rw [map_sub,map_sub,e,f]⟩

theorem whole (t : A.Track s.full x v) :
    ∃ z, A.jot a z = v ∧ trim F s.cuts _ z = x := by
  obtain ⟨z,rfl,e⟩ := t
  exact ⟨z,rfl,e.trans (Slice.shade_full ..)⟩

theorem slice (t : A.Track s.full x v) (u : Slice s) :
    A.Track u x v := by
  obtain ⟨z,rfl,rfl⟩ := t.whole
  exact ⟨_,rfl,(u.shade_trim ..).symm⟩

end Track
end Paper

namespace Lens

variable (L : Lens G H) {s : Splint K} {d e : Paint K}

/--
A patch seam-slot section is visible with value v on the slice,
if, for all large rectangles after peeking, the corresponding
scalar seam-slot sections are represented by pulse sections
with v as their values, to the extent seen on the slice.
-/
def Visible (u : Slice s) (x : Cloth H s.cuts d) (v : I → M) : Prop :=
  ∀ᶠ a in atTop, ∃ h : d + L.fee ≤ rect a,
    ∀ i, A.Track u (aisle S _ _ i (L.gaze s.cuts h x)) (v i)

namespace Visible

variable {A S L} {u : Slice s}
  {x y : Cloth H s.cuts d} {v w : I → M}

theorem add (t : L.Visible A S u x v) (r : L.Visible A S u y w) :
    L.Visible A S u (x+y) (v+w) := by
  apply (t.and r).mono
  rintro a ⟨⟨h,p⟩,_,q⟩
  exact ⟨h,fun i => by rw [map_add,map_add]; exact (p i).add (q i)⟩

theorem sub (t : L.Visible A S u x v) (r : L.Visible A S u y w) :
    L.Visible A S u (x-y) (v-w) := by
  apply (t.and r).mono
  rintro a ⟨⟨h,p⟩,_,q⟩
  exact ⟨h,fun i => by rw [map_sub,map_sub]; exact (p i).sub (q i)⟩

theorem slice (t : L.Visible A S s.full x v) (u : Slice s) :
    L.Visible A S u x v := by
  refine t.mono ?_
  rintro a ⟨h,p⟩
  exact ⟨h,fun i => (p i).slice u⟩

theorem loosen (t : L.Visible A S u x v) (h : d ≤ e) (he : Plain e) :
    L.Visible A S u (loosen H _ h x) v := by
  apply (t.and (L.ample he)).mono
  rintro a ⟨⟨_,p⟩,k⟩
  exact ⟨k,fun i => by rw [pre]; exact p i⟩

theorem of_loosen {h : d ≤ e} (t : L.Visible A S u (Marquetry.loosen H _ h x) v) :
    L.Visible A S u x v := by
  apply t.mono
  rintro a ⟨k,p⟩
  rw [pre] at p
  exact ⟨_,p⟩

theorem mirror {H' : Fabric R (Paint K)} {U : Lens G H'} {g : H.Op H' ∅ 0}
    (t : L.Visible A S u x v) (hd : Plain d) (m : L.Mirror U g) :
    U.Visible A S u (rise g _ _ x) v := by
  apply (t.and (U.ample hd)).mono
  rintro a ⟨⟨i,p⟩,j⟩
  exact ⟨j,fun k => by rw [m.gaze _ i j]; exact p k⟩

theorem null (t : L.Visible A S u x v) (hx : x = 0) :
    ∀ i, v i ∈ A.j s.x s.y u.E := by
  obtain ⟨a,k,p⟩ := t.exists
  exact fun i => (p i).van.mp (by rw [hx,map_zero,map_zero,map_zero])

theorem ker (t : L.Visible A S s.full x v) (ok : L.OK) (firm : Firm H s.cuts)
    (hd : Plain d) : x = 0 ↔ ∀ i, v i ∈ A.j s.x s.y s.E := by
  refine ⟨t.null, fun h => ?_⟩
  obtain ⟨a,k,p⟩ := t.exists
  apply L.gaze_inj _ ok firm hd (plain_rect _) k
  refine aisle_ext S _ _ fun i => ?_
  rw [map_zero,map_zero]
  exact (Slice.shade_full ..).symm.trans ((p i).van.mpr (h i))

end Visible

theorem detect [Stabilizers K] [SecondCountableTopology K] [HasContact K]
    (ok : L.OK) (firm : Firm H s.cuts) (elite : F.Elite)
    (hd : Plain d) (x : Cloth H s.cuts d)
    (P : GField) (v : P.G → I → M)
    (t : ∀ σ, L.Visible A S (s.hue P σ) x (v σ)) :
    x = 0 ↔ ∀ σ i, v σ i ∈ A.j s.x s.y (s.hue P σ).E := by
  refine ⟨fun h σ => (t σ).null h, fun h => ?_⟩
  obtain ⟨a,p,k⟩ := ((eventually_all.mpr t).and (L.ample hd)).exists
  apply L.gaze_inj _ ok firm hd (plain_rect _) k
  refine aisle_ext S _ _ fun i => ?_
  rw [map_zero,map_zero]
  exact Slice.detect P elite _ _ fun σ => ((p σ).choose_spec i).van.mpr (h σ i)

private theorem trim_move {r} (g : F.Op G ∅ r) (k : Set (Paint K)) (h : d+r ≤ e) (x) :
    (((g.cut (Set.empty_subset k)).map h).cycles 0) (trim F _ _ x) =
      trim G k _ ((((g.cut (Set.empty_subset ∅)).map h).cycles 0) x) := by
  have eq : g.cut (Set.empty_subset ∅) = g := g.restrict_refl _
  rw [eq]
  exact Subtype.ext (g.cut_res_apply (Set.empty_subset k) h x.val)

theorem gaze_trim (k) (h : d + L.fee ≤ e) (x) :
    L.gaze k h (trim H _ _ x) = trim G k _ (L.gaze ∅ h x) :=
  trim_move L.probe.peek k h x

theorem aisle_trim (k i) (x : Cloth G ∅ d) :
    aisle S k _ i (trim G _ _ x) = trim F k _ (aisle S ∅ _ i x) :=
  trim_move (S.proj i) k _ x

theorem ink_visible (s : Splint K) (hd : Plain d) (x) :
    L.Visible A S s.full (trim H _ _ x) (L.ink A S d x) := by
  refine (L.ample hd).mono fun a k => ⟨k,fun i => ?_⟩
  rw [gaze_trim, aisle_trim, L.ink_spec A S k]
  exact ⟨_,rfl,(Slice.shade_full ..).symm⟩

end Lens

end Visible

section Traverse
/-! Visibility under west (color) travel. -/

open Function Studio Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {R I : Type} [Ring R]

open Fabric

variable {F G H : Fabric R (Paint K)} {M : Ob R} [Fintype I]
  (A : Paper F M) (S : F.Spokes G I)

variable {s : Splint K} {u : Slice s} {f d e : Paint K}

/-- Slice calibration by a single integer. -/
structure Tone (u : Slice s) (g : F.Op F s.cuts f) (z : ℤ) : Prop where
  nn : 0 ≤ f
  tone : g.restrict (u.covers F) = z • (Op.id F u.cuts).pay nn

theorem Tone.shade {g : F.Op F s.cuts f} {z : ℤ} (t : Tone u g z)
    (i : d + f ≤ e) (j : d ≤ e) (x) :
    u.shade F e ((g.map i).cycles 0 x) =
      z • loosen F _ j (u.shade F d x) := by
  have h := g.restrict_map_apply (u.covers F) (u.covers F) i x.val
  rw [t.tone, Op.zsmul_map, Op.pay_map, DC.Hom.zsmul_f, LinearMap.smul_apply] at h
  exact Subtype.ext h.symm

theorem trim_loosen (k) (j : d ≤ e) (x) :
    trim F k _ (loosen F _ j x) = loosen F _ j (trim F k _ x) :=
  Subtype.ext (F.res_up (Set.empty_subset _) j x.val)

theorem Paper.Track.tone {a b : Panel K} {x : Cloth F s.cuts (rect a)} {w}
    (r : A.Track u x w) {g : F.Op F s.cuts f} {z} (t : Tone u g z) (k : rect a + f ≤ rect b) :
    A.Track u ((g.map k).cycles 0 x) (z • w) := by
  obtain ⟨y,rfl,eq⟩ := r
  have j : a ≤ b := rect_le_rect.mp ((le_add_of_nonneg_right t.nn).trans k)
  refine ⟨z • loosen F _ (rect_le_rect.mpr j) y, ?_, ?_⟩
  · rw [map_zsmul,A.even j]
  · rw [map_zsmul,trim_loosen,eq,t.shade k (rect_le_rect.mpr j)]

theorem Paper.Track.sum {a : Panel K} (x : I → Cloth F s.cuts (rect a)) (w : I → M)
    (r : ∀ i, A.Track u (x i) (w i)) :
    A.Track u (∑ i, x i) (∑ i, w i) := by
  choose y eq eq' using r
  exact ⟨∑ i, y i, by simp only [map_sum,eq], by simp only [map_sum,eq']⟩

variable (V : Matrix I I (F.Op F s.cuts f))

theorem aisle_block (k : d + f ≤ e) (x) (i) :
    aisle S _ _ i (((S.block S V).map k).cycles 0 x) =
      ∑ j, ((V i j).map k).cycles 0 (aisle S _ _ j x) := by
  have h := S.slot_map S (S.block S V) k x.val i
  rw [S.entry_block] at h
  apply Subtype.ext
  rw [Submodule.coe_sum]
  exact h

namespace Lens

variable {H' : Fabric R (Paint K)} (L : Lens G H) (U : Lens G H')
  {r : Paint K} (g : H.Op H' s.cuts r)

/-- Travel calibrated on slice. -/
def Cross (u : Slice s) (Z : Matrix I I ℤ) : Prop :=
  ∃ (f : Paint K) (V : Matrix I I (F.Op F s.cuts f)), Plain f ∧
    (∀ i j, Tone u (V i j) (Z i j)) ∧
    ((U.peek s.cuts).comp g).Matches ((S.block S V).comp (L.peek s.cuts))

private theorem combine {a b : Paint K}
    (m : ((U.peek s.cuts).comp g).Matches ((S.block S V).comp (L.peek s.cuts)))
    (h : d+r ≤ e) (i : e+U.fee ≤ b) (j : d+L.fee ≤ a) (k : a+f ≤ b) (x) :
    U.gaze s.cuts i ((g.map h).cycles 0 x) =
      ((S.block S V).map k).cycles 0 (L.gaze s.cuts j x) := by
  have hh : d + (r + U.fee) ≤ b := by
    rw [← add_assoc]
    exact (add_le_add_left h _).trans i
  have jj : d + (L.fee + f) ≤ b := by
    rw [← add_assoc]
    exact (add_le_add_left j _).trans k
  have e := m.map hh jj
  rw [Op.comp_map _ _ h i,Op.comp_map _ _ j k] at e
  exact Subtype.ext (congrArg (fun y => DC.Hom.f y x.val) e)

variable {A S L U g}

theorem Visible.cross {x : Cloth H s.cuts d} {v}
    (t : L.Visible A S u x v) {Z} (c : L.Cross S U g u Z)
    (h : d+r ≤ e) (plain : Plain e) :
    U.Visible A S u ((g.map h).cycles 0 x) (apply Z v) := by
  obtain ⟨a,j,track⟩ := t.exists
  obtain ⟨f,V,p,tone,m⟩ := c
  apply ((U.ample plain).and ((plain_rect a).add p).large).mono
  rintro b ⟨i,k⟩
  refine ⟨i,fun i' => ?_⟩
  rw [combine S V L U g m h i j k,aisle_block]
  exact Paper.Track.sum A _ _ (fun j' => Paper.Track.tone A (track j') (tone i' j') k)

end Lens

omit [Fintype I] in
theorem tone_tinted {p n : ℕ} [Fact p.Prime] {ρ : AbsGal ℚ → Matrix I I ℤ_[p]}
    (t : Armor.Tinted n ρ V) (P : GField) (Z : P.G → Matrix I I ℤ)
    (h : ∀ τ i j, PadicInt.toZModPow n (ρ τ i j) = (Z (P.proj τ) i j : ZMod (p^n))) (σ i j) :
    Tone (s.hue P σ) (V i j) (Z σ i j) := by
  let u := s.hue P σ
  refine ⟨(t i j).nn, (t i j).paint u.nn u.small _ fun z hz => ?_⟩
  have e : P.proj (TimeGroup.gal K z) = σ := s.E.monoHue_piece P σ z hz
  exact (h (TimeGroup.gal K z) i j).trans (by rw [e])

end Traverse

end OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry
