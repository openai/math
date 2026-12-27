module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Read.Interpolate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XTide.Factor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic

/-!
# Interpolation coherence from decay on sections
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XTide

universe v u₀
open CategoryTheory BSD.Bound Wide

variable {V : Type} [Nontrivial V] {v : V}
variable {C : Type u₀} [Category.{v} C] [Preadditive C]

open BSD.Depth BSD.P3.Vol

/-- Allowed cutoffs (typically just one, or all sufficiently large)
and starting depths (all, or from some tail onwards). -/
structure Scope where
  Time : Type
  val : Time → ℝ
  starts : ℝ → Prop
  mono : Monotone starts

noncomputable def Scope.join (s : Scope) (t u : s.Time) : s.Time :=
  if s.val t ≤ s.val u then u else t

theorem Scope.val_join (s : Scope) (t u : s.Time) :
    s.val (s.join t u) = max (s.val t) (s.val u) := by
  unfold join; split <;> simp [*,le_of_not_ge]

structure Page (s : Scope) (X : XTide v C) where
  t : s.Time
  a : Pole V
  high : (X.X (s.val t)).High a
  starts : s.starts (-a v)

namespace Page

variable {s : Scope} {X : XTide v C}

abbrev cutoff (p : Page s X) := s.val p.t
abbrev obj (p : Page s X) := (X.X p.cutoff).E p.a

structure Precedes (p p' : Page s X) : Prop where
  val : p.cutoff ≤ p'.cutoff
  pole : p.a ≤ p'.a

def move {p p' : Page s X} (e : p.Precedes p') : p.obj ⟶ p'.obj :=
  (X.X _).inc p.high e.pole ≫ X.alpha e.val (p.high.mono e.pole) p'.high

def ht (h : V → ℝ) (p : Page s X) : ℝ := |p.cutoff| + ell (height h p.a)


theorem ht_poly {I : Type} {h : V → ℝ} {u : I → ℝ}
    {s : I → Scope} {X : I → XTide v C} {p : ∀ i, Page (s i) (X i)} :
    Poly u (fun i => (p i).ht h) ↔
    Poly u (fun i => (p i).cutoff) ∧ SmallPole h u (fun i => (p i).a) := by
  refine ⟨fun m => ⟨m.of_le' (fun _ => le_add_of_nonneg_right (ell_nonneg _)), ?_⟩,
    fun e => e.1.abs.add e.2.moderate.ell⟩
  exact m.of_le' fun _ => by rw [abs_of_nonneg (ell_nonneg _)]; exact le_add_of_nonneg_left (abs_nonneg _)

end Page

structure Table (s : Scope) (X : XTide v C) (L : DSeq C) where
  col (p : Page s X) : Read.Col p.obj L
  compat {p p' : Page s X} (e : p.Precedes p') (j) :
    Page.move e ≫ col p' j = col p j
  exact {Y} (p : Page s X) (g : Y ⟶ p.obj) (n : ℤ) :
    Read.Through n (Read.pre g (col p)) 0 →
    g ≫ (X.X _).read v n p.high le_rfl = 0

attribute [reassoc (attr := simp)] Table.compat

def Table.book (h : V → ℝ) {s X L} (t : Table (v := v) (C := C) s X L) : Read.Book L :=
  ⟨_, Page.obj, t.col, Page.ht h⟩


namespace Page
variable {I : Type} {h : V → ℝ} {u : I → ℝ}
    {s : I → Scope} {X : I → XTide v C} {p q : ∀ i, Page (s i) (X i)}
    {T : TameSys C}

theorem move_tame [T.Law] (mX : Test T h u X) (mp : Poly u (fun i => (p i).ht h))
    (mq : Poly u (fun i => (q i).ht h)) (e : ∀ i, (p i).Precedes (q i)) :
    T.GoodMap u (fun i => move (e i)) :=
  let ⟨fp,bp⟩ := ht_poly.mp mp
  let ⟨fq,bq⟩ := ht_poly.mp mq
  ((mX.frame fp).obj.inc bp bq _ _).comp (mX.alpha fp fq _ bq _ _)

/-- Common chamber at both cutoffs, even after lowering the archimedean
pole so that the origin is n (or later if already later). -/
private theorem joint (mX : Test T h u X) (mp : Poly u (fun i => (p i).ht h))
    (mq : Poly u (fun i => (q i).ht h)) {n} (mn : Moderate u n) :
    ∃ (r : ∀ i, Page (s i) (X i)) (a : I → Pole V),
    Poly u (fun i => (r i).ht h) ∧ SmallPole h u a ∧
    (∀ i, (p i).Precedes (r i)) ∧ (∀ i, (q i).Precedes (r i)) ∧
    (∀ i, Bump v (a i) (r i).a) ∧
    (∀ i, -(a i v) = max (-((r i).a v)) (n i)) ∧
    ∀ i, ((X i).X (r i).cutoff).High (a i) := by
  obtain ⟨fp,bp⟩ := ht_poly.mp mp
  obtain ⟨fq,bq⟩ := ht_poly.mp mq
  let d i := (p i).a ⊔ (q i).a
  have md := bp.sup bq
  let t i := (s i).join (p i).t (q i).t
  let l i := max (-(d i v)) (n i)
  have ft : Poly u (fun i => (s i).val (t i)) :=
    (fp.max fq).congr (fun i => ((s i).val_join ..).symm)
  have mvd : Moderate u (fun i => d i v) := md.eval _
  have ml := mvd.neg.max mn
  let k i := ((X i).X ((s i).val (t i))).ceil + d i v + l i
  let b i := raiseTo (k i) (d i) (other v)
  have mb : SmallPole h u b :=
    md.raiseTo (((mX.frame ft).obj.ceil.add mvd).add ml) (.const ..)
  have bv i : b i v = d i v := ((raiseTo_bump ..).away (other_ne v).symm).symm
  let a i := anchor (b i) v (l i)
  have bump i : Bump v (a i) (b i) :=
    Bump.of_update (by rw [bv]; exact neg_le.mp (le_max_left ..))
  have high i : ((X i).X ((s i).val (t i))).High (a i) := by
    unfold Data.High a anchor
    rw [deg_update, bv]
    have : k i ≤ deg (b i) := raiseTo_deg ..
    unfold k at this
    linarith
  have e i : d i ≤ b i := (raiseTo_bump ..).le
  let r (i) : Page (s i) (X i) := ⟨t i, b i, (high i).mono (bump i).le, by
    rw [bv]
    change (s i).starts (-max ((p i).a v) ((q i).a v))
    rcases max_choice ((p i).a v) ((q i).a v) with h | h
    · rw [h]; exact (p i).starts
    · rw [h]; exact (q i).starts⟩
  refine ⟨r,a,ht_poly.mpr ⟨ft,mb⟩,mb.anchor (.const ..) ml,
    fun i => ⟨?_,le_sup_left.trans (e i)⟩,
    fun i => ⟨?_,le_sup_right.trans (e i)⟩,bump,fun i => ?_,high⟩
  · exact (le_max_left ..).trans ((s i).val_join ..).ge
  · exact (le_max_right ..).trans ((s i).val_join ..).ge
  · change -(anchor _ _ _ v) = max (-(b i v)) _
    rw [anchor.same,bv,neg_neg]

end Page


section Lower
variable {s : Scope} {X : XTide v C} {L : DSeq C} {Z : C}
    (t : Table s X L)

private abbrev Page.lower (p : Page s X) {a} (b : Bump v a p.a) (ha : (X.X p.cutoff).High a) :
    Page s X :=
  ⟨p.t,a,ha,s.mono (neg_le_neg (b.le v)) p.starts⟩

private theorem lower_out (p : Page s X) {a} (b : Bump v a p.a)
    (ha : (X.X p.cutoff).High a)
    (g : Z ⟶ p.obj) (n : ℤ) (e : -(a v) = max (-(p.a v)) n)
    (z : Read.Through n (Read.pre g (t.col p)) 0) :
    (g ≫ ((X.frame _).bump ha b).r) ≫
      Page.move (p := Page.lower p b ha) (p' := p) ⟨le_rfl,b.le⟩ = g := by
  have z' : g ≫ (X.X _).read v (-(a v)) p.high le_rfl = 0 := by
    rw [e]
    rcases max_choice (-(p.a v)) (n:ℝ) with h|h
    · rw [h,Data.short_read _ _ _ _ le_rfl, Limits.comp_zero]
    · rw [h]; exact t.exact _ _ _ z
  have eq : g ≫ ((X.frame _).bump ha b).r ≫ (X.X _).inc ha b.le = g := by
    simpa [Preadditive.comp_add,← Category.assoc g _ ((X.frame _).bump ha b).s, z'] using
      g ≫= ((X.frame _).bump ha b).total
  simpa only [Page.move,Tide.alpha_refl,Category.comp_id,Category.assoc] using eq

end Lower

variable [CostCat C] {I : Type} {h : V → ℝ} {u r K : I → ℝ}
    {s : I → Scope} {X : I → XTide v C} {L : I → DSeq C} {Y : I → C}
    (t : ∀ i, Table (s i) (X i) (L i))

/-- Coherence criterion. Compare at a common page, then lower its
pole: agreement of two expansion columns through depth `n` means
their difference already comes from that late start. -/
theorem Table.gradated (F : ∀ i, ℤ → ∀ p : Page (s i) (X i), p.obj ⟶ Y i)
    (mX : Tame (tameSys C) h u X)
    (comp : ∀ {J : Type} {w : J → ℝ} (e : J → I), Poly w (fun j => u (e j)) →
      ∀ n m : J → ℤ, Moderate w (fun j => n j) → Moderate w (fun j => m j) → n ≤ m →
      ∀ p q : ∀ j, Page (s (e j)) (X (e j)),
      Poly w (fun j => (p j).ht h) → Poly w (fun j => (q j).ht h) →
      ∀ l : ∀ j, (p j).Precedes (q j),
      Accord w (fun j => Read.decay (r (e j)) (K (e j)) (n j))
        (fun j => F _ (m j) (p j)) (fun j => Page.move (l j) ≫ F _ (n j) (q j)))
    (late : ∀ {J : Type} {w : J → ℝ} (e : J → I), Poly w (fun j => u (e j)) →
      ∀ n : J → ℤ, Moderate w (fun j => n j) →
      ∀ p : ∀ j, Page (s (e j)) (X (e j)),
      Poly w (fun j => (p j).ht h) → (∀ j, (n j : ℝ) ≤ -((p j).a v)) →
      Weight w (fun j => Read.decay (r (e j)) (K (e j)) (n j))
        (fun j => F _ (n j) (p j))) :
    Read.Gradated (weightSys C) u r K (fun i => (t i).book h) F := by
  intro J w e me n mn m mm nm p q mp mq Z g g' mg mg' z
  unfold Table.book at *
  have tx : Test _ h w (fun j => X (e j)) := mX e me
  obtain ⟨b,a,mb,ma,pb,qb,B,k,H⟩ := Page.joint tx mp mq mn
  let diff j := g j ≫ Page.move (pb j) - g' j ≫ Page.move (qb j)
  have md : (tameSys C).GoodMap w diff := by
    have wp : (tameSys C).GoodMap w g := mg
    have wq : (tameSys C).GoodMap w g' := mg'
    exact (wp.comp (Page.move_tame tx mp mb pb)).sub (wq.comp (Page.move_tame tx mq mb qb))
  have through j : Read.Through (n j) (Read.pre (diff j) ((t (e j)).col (b j))) 0 := by
    intro i hi
    unfold diff
    rw [Read.pre,Preadditive.sub_comp,Category.assoc,Category.assoc,Table.compat,Table.compat]
    exact sub_eq_zero.mpr (z j i hi)
  obtain ⟨fb,bb⟩ := Page.ht_poly.mp mb
  have bump := ((tx.frame fb).bump (v := fun _ => v) (.const ..) ma bb H B).r
  let s j := (b j).lower (B j) (H j)
  have sb j : (s j).Precedes (b j) := ⟨le_rfl,(B j).le⟩
  have ms : Poly w (fun j => (s j).ht h) := Page.ht_poly.mpr ⟨fb,ma⟩
  have osc := comp e me _ _ mn mn le_rfl s b ms mb sb
  have err := osc.weight
  have val := late e me n mn s ms (fun j => (le_max_right ..).trans (k j).ge)
  have price := (md.comp bump).weight.comp (val.sub err)
  refine Accord.trans ((comp e me _ _ mn mm nm p b mp mb pb).pre (e := g) mg)
    (Accord.trans ?_ ((comp e me _ _ mn mn le_rfl q b mq mb qb).pre (e := g') mg').symm)
  refine (price.of_le (fun _ => (zero_add _).le)).congr fun j => ?_
  rw [sub_sub_cancel, ← Category.assoc,
      lower_out (t (e j)) _ _ _ _ (n j) (k j) (through j)]
  simp [diff]



/-- Single cutoff (Laurent stream). -/
abbrev Scope.one (q : ℝ) : Scope where
  Time := Unit
  val _ := q
  starts _ := True
  mono _ _ _ _ := trivial

/-- All large cutoffs, starting at a designated depth (Betti tail). -/
abbrev Scope.tail (r i : ℝ) : Scope where
  Time := {t : ℝ // r ≤ t}
  val := Subtype.val
  starts x := i ≤ x
  mono _ _ e h := h.trans e

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XTide
