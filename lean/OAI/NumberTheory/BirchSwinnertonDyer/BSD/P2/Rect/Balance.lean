module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Ranks
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Allowance
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Bands

/-!
# Compensated rank equivalence

`Balance`: boxes have same widths and pins. `Matches`: ranks agree
at all balanced boxes (in particular invariant under width-preserving
anchor translations).

`Excellent`: ranks match the ones after shifting by each effective
null tuple (reading them through its kernel).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Rect

open Arc
variable {C : Type*} [Category* C]
variable {I : Type*}

attribute [local instance 2000] Preorder.smallCategory

open SharedCat
open BirchSwinnertonDyer.CategoryTheory.Subobject
open _root_.CategoryTheory.Subobject hiding inf inf_le_left inf_le_right le_inf sup sInf sInf_le le_sInf sSup sSup_le le_sSup
variable [Abelian C]


structure Balance (o : I → ℝ) (B : I → Pole) (o' : I → ℝ) (D : I → Pole) : Prop where
  width : ∀ i, mass (B i) + o i = mass (D i) + o' i
  pin : ∀ i, (B i).pin = (D i).pin

structure Matches (o : I → ℝ) (R : Ranks I) (o' : I → ℝ) (R' : Ranks I) : Prop where
  eq {B D} : Balance o B o' D → R B = R' D

variable {V W : Net (I → Pole) C} {B D E : I → Pole} {i j : I} {o : I → ℝ}
variable {a b : Pole} {x y : Tick} {p q : Profile} {s t : SeamTuple I Seam}
variable {o' o'' : I → ℝ} {R R' R'' : Ranks I}

theorem exists_anchor (x : ℝ) : ∃ a : Pole, a.IsAnchor ∧ mass a = x :=
  ⟨x • Pole.band 0 1,(Pole.isAnchor_band _ _).smul _,by simp⟩

theorem exists_anchor_nonneg {x : ℝ} (hx : 0 ≤ x) :
    ∃ a : Pole, 0 ≤ a ∧ a.IsAnchor ∧ mass a = x :=
  ⟨Pole.band 0 x,Pole.band_nonneg _ _,Pole.isAnchor_band _ _,
    by simp [posPart_eq_self.mpr hx]⟩

namespace Balance

theorem self : Balance o B o B := ⟨fun _ => rfl,fun _ => rfl⟩

theorem symm (h : Balance o B o' D) : Balance o' D o B :=
  ⟨fun _ => (h.width _).symm,fun _ => (h.pin _).symm⟩

theorem trans (h : Balance o B o' D) (k : Balance o' D o'' E) : Balance o B o'' E :=
  ⟨fun _ => (h.width _).trans (k.width _),fun _ => (h.pin _).trans (k.pin _)⟩

theorem anchor (h : Balance o B o' D) (i) : (D i - B i).IsAnchor := by
  intro x; have e := congrArg (fun p : Pole => p (.inl x)) (h.pin i)
  exact sub_eq_zero.mpr e.symm

theorem mass_diff (h : Balance o B o' D) (i) :
    mass (D i - B i) = o i - o' i := by
  rw [map_sub]; linarith [h.width i]

theorem translate (h : Balance o B o' D) (A) :
    Balance o (B+A) o' (D+A) :=
  ⟨fun i => by rw [Pi.add_apply, Pi.add_apply, width_add,width_add,h.width],
   fun i => by rw [Pi.add_apply, Pi.add_apply, Pole.pin_add,Pole.pin_add,h.pin]⟩

theorem add (h : Balance o B o' D) (g) :
    Balance (o+g) B (o'+g) D :=
  ⟨fun i => by rw [Pi.add_apply,Pi.add_apply,← add_assoc,← add_assoc,h.width], h.pin⟩

theorem sub (h : Balance o B o' D) (g) :
    Balance (o-g) B (o'-g) D := by
  rw [sub_eq_add_neg,sub_eq_add_neg]; exact h.add _

theorem reflect (h : Balance o B o' D) (A : I → Pole) :
    Balance (-o) (A-B) (-o') (A-D) :=
  ⟨fun i => by rw [Pi.sub_apply, Pi.sub_apply, Pi.neg_apply,Pi.neg_apply,map_sub,map_sub]
               linarith only [h.width i],
   fun i => by rw [Pi.sub_apply, Pi.sub_apply, Pole.pin_sub,Pole.pin_sub,h.pin]⟩

theorem of_diff (B) {A : I → Pole} (ha : ∀ i, (A i).IsAnchor)
    (m : ∀ i, mass (A i) = o i - o' i) :
    Balance o B o' (B+A) :=
  ⟨fun i => by rw [Pi.add_apply,width_add,m]; ring,
    fun i => by rw [Pi.add_apply,Pole.pin_add,(ha i).pin_eq,add_zero]⟩

theorem puts {J : Type*} (e : J ↪ I) {X Y : J → Pole}
    (h : Balance (o ∘ e) X (o' ∘ e) Y)
    (width : ∀ i, i ∉ Set.range e → mass (B i) + o i = mass (D i) + o' i)
    (pin : ∀ i, i ∉ Set.range e → (B i).pin = (D i).pin) :
    Balance o (puts e B X) o' (puts e D Y) := by
  constructor <;> intro i
  · by_cases g : i ∈ Set.range e
    · obtain ⟨j,rfl⟩ := g; rw [puts_apply,puts_apply]; exact h.width j
    rw [puts_out _ _ _ g, puts_out _ _ _ g]; exact width i g
  · by_cases g : i ∈ Set.range e
    · obtain ⟨j,rfl⟩ := g; rw [puts_apply,puts_apply]; exact h.pin j
    rw [puts_out _ _ _ g, puts_out _ _ _ g]; exact pin i g

end Balance

theorem balance (o : I → ℝ) (B) (o' : I → ℝ) : ∃ D, Balance o B o' D := by
  choose A h m using fun i => exists_anchor (o i - o' i)
  exact ⟨_,.of_diff B h m⟩

namespace Matches

theorem symm (h : Matches o R o' R') : Matches o' R' o R :=
  ⟨fun b => (h.eq b.symm).symm⟩

theorem trans (h : Matches o R o' R') (k : Matches o' R' o'' R'') :
    Matches o R o'' R'' := by
  refine ⟨fun {B D} b => ?_⟩
  obtain ⟨E,c⟩ := balance o B o'
  exact (h.eq c).trans (k.eq (c.symm.trans b))

theorem of_some (h : Matches o R o R)
    (k : ∀ D, ∃ B, Balance o B o' D ∧ R B = R' D) :
    Matches o R o' R' := by
  refine ⟨fun {B D} b => ?_⟩
  obtain ⟨E,c,e⟩ := k D
  exact (h.eq (b.trans c.symm)).trans e

/-- If each single-axis anchor translation preserves ranks. -/
theorem of_single [Finite I]
    (h : ∀ B i A, A.IsAnchor → mass A = (0 : ℝ) →
      R B = R (put i B (B i + A))) :
    Matches o R o R := by
  classical
  cases nonempty_fintype I
  refine ⟨fun {B D} b => ?_⟩
  let X (s : Finset I) (i : I) := if i ∈ s then D i else B i
  suffices ∀ s, R B = R (X s) by simpa [X] using this Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => simp [X]
  | @insert i s hi ih =>
    rw [ih,h (X s) i (D i-B i) (b.anchor _) (by rw [b.mass_diff,sub_self])]
    have : X s i = B i := _root_.ite_eq_right hi
    rw [this,add_sub_cancel]
    congr 1; funext j; by_cases g : j = i <;> simp [g,X]

end Matches


variable [Length C]

variable [Length.Complete C]
  {C' : Type*} [Category* C'] [Abelian C'] [Length C'] [Length.Complete C'] in
abbrev RankEq (o : I → ℝ) (V : Net (I → Pole) C) (o' : I → ℝ) (U : Net (I → Pole) C') :=
  Matches o (ranks V) o' (ranks U)

theorem Matches.volume [Length.Complete C]
    {C' : Type*} [Category* C'] [Abelian C'] [Length C'] [Length.Complete C']
    {U : Net (I → Pole) C'} {c : ℝ}
    [Finite I] (h : RankEq o V o' U) (m : VolumeLaw o c V) :
    VolumeLaw o' c U := by
  intro D
  obtain ⟨B,b⟩ := balance o' D o
  rw [← ranks_top,h.symm.eq b,ranks_top,m _,vol_congr b.width]

theorem Matches.sliceRank [Length.Complete C]
    {C' : Type*} [Category* C'] [Abelian C'] [Length C'] [Length.Complete C']
    {U : Net (I → Pole) C'} {J : Type*}
    (h : RankEq o V o' U) (e : J ↪ I)
    (width : ∀ i, i ∉ Set.range e → mass (B i) + o i = mass (D i) + o' i)
    (pin : ∀ i, i ∉ Set.range e → (B i).pin = (D i).pin) :
    RankEq (o ∘ e) (slice V e B) (o' ∘ e) (slice U e D) :=
  ⟨fun b => by rw [ranks_slice,ranks_slice,h.eq (b.puts e width pin)]⟩

variable [Length.Complete C]
  {C' : Type*} [Category* C'] [Abelian C'] [Length C'] [Length.Complete C']
  {U : Net (I → Pole) C'}

/-- Matches to itself after imposing tests. -/
abbrev ShiftGood (o : I → ℝ) (V : Net (I → Pole) C) (s : SeamTuple I Seam) :=
  Matches o (ranks V) (o - s.offset) (stamp V s)

/-- Ranks match after shifting by any effective null tuple. -/
def Excellent (o : I → ℝ) (V : Net (I → Pole) C) : Prop :=
  ∀ s : SeamTuple I Seam, 0 ≤ s → s.Null → ShiftGood o V s

theorem Matches.stamped (h : RankEq o V o' U) (s) :
    Matches (o - s.offset) (stamp V s) (o' - s.offset) (stamp U s) := by
  refine ⟨fun b => stamp_eq (h.eq ?_) s⟩
  simpa using b.add s.offset

theorem Matches.shiftGood (h : RankEq o V o' U) (v : ShiftGood o V s) :
    ShiftGood o' U s :=
  h.symm.trans (v.trans (h.stamped s))

theorem Excellent.transfer (v : Excellent o V) (h : RankEq o V o' U) :
    Excellent o' U :=
  fun s hs ns => h.shiftGood (v s hs ns)

@[simp] theorem shiftGood_zero :
    ShiftGood o V 0 ↔ RankEq o V o V := by simp [ShiftGood,RankEq]

theorem Excellent.self (v : Excellent o V) : RankEq o V o V :=
  shiftGood_zero.mp (v 0 le_rfl .zero)

theorem Excellent.of_ranks (v : Excellent o V) (e : ranks V = ranks U) : Excellent o U :=
  v.transfer (show Matches .. from e ▸ v.self)

variable {c : ℝ}

theorem Matches.propagate {p q g} {hg : 0 ≤ g} {θ}
    (h : RankEq o V o' U) (v : Propagates o V i j p q hg θ) :
    Propagates o' U i j p q hg θ := by
  refine v.transfer (fun D => ?_)
  obtain ⟨B,b⟩ := balance o' D o
  exact ⟨B,b.symm.width,1,by rw [one_smul,h.symm.eq b]⟩

/-- Full kernel length for a given seam tuple. -/
def Full (o : I → ℝ) (c : ℝ) (V : Net (I → Pole) C) (s : SeamTuple I Seam) : Prop :=
  ∀ B, size (seamKernel V B s) = c * vol (o - s.offset) B

theorem Matches.full [Finite I] (h : ShiftGood o V s) (m : VolumeLaw o c V) :
    Full o c V s := by
  intro D
  obtain ⟨B,b⟩ := balance (o-s.offset) D o
  rw [← stamp_top,h.symm.eq b,ranks_top,m _,vol_congr b.width]

theorem Excellent.kernel [Finite I] (v : Excellent o V) (m : VolumeLaw o c V) :
    KernelLaw o c V :=
  fun B s hs ns => (v s hs ns).full m B

variable {J : Type*}

theorem Matches.sliceGood (e : J ↪ I) {t : SeamTuple J Seam}
    (h : ShiftGood o V (t.extend e)) (B) :
    ShiftGood (o ∘ e) (slice V e B) t := by
  refine ⟨fun b => ?_⟩
  rw [ranks_slice,stamp_slice]
  refine congrArg _ (h.eq (Balance.puts e ?_ ?_ (fun _ _ => rfl)))
  · rwa [show (o-(t.extend e).offset) ∘ e = o ∘ e - t.offset from
      funext fun i => by simp]
  exact fun i hi => by rw [Pi.sub_apply,t.offset_extend_outside e hi,sub_zero]

theorem Excellent.slice (v : Excellent o V) (e : J ↪ I) (B) :
    Excellent (o ∘ e) (slice V e B) :=
  fun _ ht nt => (v _ (SeamTuple.extend_nonneg e ht) (nt.extend e)).sliceGood e B


/-- A binary, measured and excellent net. -/
structure Superb (o : I → ℝ) (c : ℝ) (V : Net (I → Pole) C) : Prop extends Measured o c V where
  excellent : Excellent o V

namespace Superb

theorem self [Finite I] (h : Superb o c V)
    : RankEq o V o V := h.excellent.self

theorem shift [Finite I] (h : Superb o c V)
    {s : SeamTuple I Seam} (hs : 0 ≤ s) (ns : s.Null) : ShiftGood o V s :=
  h.excellent s hs ns

theorem of_ranks [Finite I] (h : Superb o c V)
    (e : ranks V = ranks U) (b : BoxLaw o U) :
    Superb o c U :=
  ⟨⟨b,by intro B; rw [← ranks_top,← e,ranks_top,h.volume _]⟩,h.excellent.of_ranks e⟩

variable [Finite I] (h : Superb o c V)
include h

theorem kernel : KernelLaw o c V := h.excellent.kernel h.volume

theorem transfer (r : RankEq o V o' U) (b : BoxLaw o' U) :
    Superb o' c U :=
  ⟨⟨b,r.volume h.volume⟩,h.excellent.transfer r⟩

theorem of_iso (e : W ≅ V) : Superb o c W :=
  h.of_ranks (ranks_iso e.symm) (h.box.of_iso e)

theorem slice (e : J ↪ I) (B) :
    Superb (o ∘ e) (c * rest o B (Set.range e)) (slice V e B) :=
  ⟨h.toMeasured.slice e B,h.excellent.slice e B⟩

end Superb
end BSD.P2.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
