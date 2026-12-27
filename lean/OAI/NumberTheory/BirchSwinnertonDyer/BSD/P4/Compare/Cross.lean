module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Compare.Package
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Flow

/-!
# Crossing from mixed to nonnegative depths
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Category Preadditive
open BSD.P3.Paired BSD.P4.Rec

namespace BSD.P4.Compare


open BSD.Depth BSD.Bound BSD.P3.Vol Returns

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]


abbrev unmixObj (A : MixedCat C) : PropCat C := A.seq.prop
abbrev Shallow (A : MixedCat C) := A.seq.toShape.Nonneg

variable [Linear ℝ C] [CostLinear ℝ C] {A B D : MixedCat C}

abbrev unmix (ha : Shallow A) (f : A ⟶ B) :
    unmixObj A ⟶ unmixObj B := mixedProp f ha

omit [Linear ℝ C] [CostLinear ℝ C] in
lemma unmix_inj (ha : Shallow A) {f g : A ⟶ B} (h : unmix ha f = unmix ha g) :
    f = g := by
  ext i j
  exact congrArg (fun k => k.mat.ent i j) h

lemma unmix_comp (ha : Shallow A) (hb : Shallow B)
    (f : A ⟶ B) (g : B ⟶ D) :
    unmix ha (f ≫ g) = unmix ha f ≫ unmix hb g := rfl

lemma unmix_eqToHom (ha : Shallow A) (e : A = B) :
    unmix ha (eqToHom e) = eqToHom (congrArg _ e) := by subst e; rfl

lemma unmix_pow (ha : Shallow A) (f : End A) (n : ℕ) :
    unmix ha (f ^ n) = ((show End (unmixObj A) from unmix ha f) ^ n) := by
  induction n with
  | zero => simp; rfl
  | succ n ih => rw [pow_succ,End.mul_def,unmix_comp ha ha,ih,pow_succ,End.mul_def]


abbrev unmixFrame (ha : Shallow A) (hb : Shallow B) (hd : Shallow D)
    (s : SumFrame A B D) :
    SumFrame (unmixObj A) (unmixObj B) (unmixObj D) where
  fst := unmix hd s.fst
  snd := unmix hd s.snd
  inl := unmix ha s.inl
  inr := unmix hb s.inr
  inl_fst := congrArg (unmix ha) s.inl_fst
  inl_snd := congrArg (unmix ha) s.inl_snd
  inr_fst := congrArg (unmix hb) s.inr_fst
  inr_snd := congrArg (unmix hb) s.inr_snd
  total := congrArg (unmix hd) s.total

structure ClearSlots (P : Slots (MixedCat C)) : Prop where
  lane i : Shallow (P.lane i)
  term i : Shallow (P.term i)

namespace ClearSlots

variable {P : Slots (MixedCat C)} (p : ClearSlots P)

@[instance_reducible]
def light : Slots (PropCat C) where
  lane i := unmixObj (P.lane i)
  sum i := (unmixFrame (p.lane _) (p.lane _) (p.term _) (P.sum i).fixed).bin


lemma echo_eq (i : ℤ) :
    unmix (p.lane i) (echo P.sum i) = echo p.light.sum i := by
  rw [echo,echo,unmix_comp _ (p.lane _),unmix_eqToHom]
  rfl

lemma πecho_eq (i : ℤ) :
    unmix (p.term _) (πecho P.sum i) = πecho p.light.sum i := by
  rw [πecho,πecho,unmix_comp _ (p.lane _),unmix_eqToHom]
  rfl

lemma d0_eq (i : ℤ) :
    unmix (p.term i) (P.d0 i) = p.light.d0 i := by
  rw [Slots.d0_eq, Slots.d0_eq, unmix_comp _ (p.lane _),echo_eq]
  rfl

lemma turn_eq (d : ∀ i, P.term i ⟶ P.term (i+1)) (sq) (sq') (i : ℤ) :
    unmix (p.lane i) (turn (P.pair d sq) i) =
      turn (p.light.pair (fun i => unmix (p.term i) (d i)) sq') i := by
  have e := p.πecho_eq i
  exact congrArg (fun r =>
    𝟙 _ - (p.light.sum i).inr ≫ unmix (p.term i) (d i) ≫ r) e

end ClearSlots


section

omit [Linear ℝ C] [CostLinear ℝ C]

abbrev ClearSlotsMap (X Y : ℤ → PropCat C) :=
  Clear X Y lane (fun _ => 0)

variable {X Y Z : ℤ → PropCat C}
    {f f' : ∀ i, X i ⟶ Y i} {g : ∀ i, Y i ⟶ Z i}

lemma ClearSlotsMap.comp (h : ClearSlotsMap X Y f) (k : ClearSlotsMap Y Z g) :
    ClearSlotsMap X Z (fun i => f i ≫ g i) := by
  simpa using Fuel.comp h k (by simp)

lemma ClearSlotsMap.next (h : ClearSlotsMap X Y f) :
    ClearSlotsMap (fun i => X (i+1)) (fun i => Y (i+1)) (fun i => f (i+1)) :=
  (h.reindex (· + 1)).mono (((Poly.refl lane).add (.const _ 1)).congr fun _ => by simp [lane])

lemma FastSlots.congr (h : FastSlots X Y f) (e : ∀ i, f i = f' i) :
    FastSlots X Y f' := funext e ▸ h

lemma FastSlots.clear (h : FastSlots X Y f) : ClearSlotsMap X Y f :=
  let ⟨_,ha,h⟩ := h
  h.relax (fun _ => ha.le) (fun _ => le_rfl)

lemma FastSlots.post (h : FastSlots X Y f) (k : ClearSlotsMap Y Z g) :
    FastSlots X Z (fun i => f i ≫ g i) :=
  let ⟨_,ha,h⟩ := h
  ⟨_,ha,by simpa using h.comp k (by simpa using ha.le)⟩


lemma FastSlots.pre (k : FastSlots Y Z g) (h : ClearSlotsMap X Y f) :
    FastSlots X Z (fun i => f i ≫ g i) :=
  let ⟨_,ha,k⟩ := k
  ⟨_,ha,by simpa using Fuel.comp h k (by simp)⟩

lemma FastSlots.neg (h : FastSlots X Y f) : FastSlots X Y (fun i => -f i) :=
  let ⟨_,ha,h⟩ := h; ⟨_,ha,h.neg⟩

/-- Pivot estimate from strict perturbation. -/
lemma fast_turn (P : Slots (PropCat C))
    (d : ∀ i, P.term i ⟶ P.term (i+1)) (sq)
    (hs : Nonneg P.lane)
    (hi : ClearSlotsMap P.lane P.term (fun i => (P.sum i).inr))
    (hp : ClearSlotsMap (fun i => P.term (i+1)) P.lane (πecho P.sum))
    (h : FastSlots P.term (fun i => P.term (i+1)) (fun i => d i - P.d0 i)) :
    Fast P.lane (turn (P.pair d sq)) := by
  refine ⟨hs,((h.pre hi).post hp).neg.congr fun i => ?_⟩
  change _ = 𝟙 _ - (P.sum i).inr ≫ d i ≫ πecho _ i
  simp [Slots.d0_eq]
  rfl

end

omit [Linear ℝ C] [CostLinear ℝ C] in
lemma fast_unmix {X Y : ℤ → MixedCat C} {f : ∀ i, X i ⟶ Y i}
    (h : Flow X Y lane f)
    (hx : ∀ i, Shallow (X i)) (hy : ∀ i y, (Y i).seq.d y = 0) :
    FastSlots _ _ (fun i => unmix (hx i) (f i)) := by
  obtain ⟨l,ha,_,hk,h⟩ := h.strict 1 hx hy
  exact ⟨1,zero_lt_one,l,fun i => (ha i).ge, by simpa using hk,h⟩

namespace Bridge

variable {R : Stack (MixedCat C)} {r : Reactor R} {V : Vertical r}
variable (B : Bridge V) (S : Seats V.P)

/-- Input estimates for crossing from mixed to positive depths.
Only the last field involves G; all others have arithmetic counterparts.
-/
structure Window : Prop where
  port : ClearSlots S.slots
  pin : ClearSlotsMap port.light.lane port.light.term
    (fun i => (port.light.sum i).inr)
  echo : ClearSlotsMap (fun i => port.light.term (i+1)) port.light.lane
    (πecho port.light.sum)
  shallow i : Shallow (V.slot.term i)
  core i y : ((R.slot V.start).term i).seq.d y = 0
  low i : Shallow ((R.slot V.start).term i)
  inl : ClearSlotsMap port.light.term _ (fun i => unmix (port.term i) (V.rep i).inl)
  inr : ClearSlotsMap _ _ (fun i => unmix (low i) (V.rep i).inr)
  fst : ClearSlotsMap _ port.light.term (fun i => unmix (shallow i) (V.rep i).fst)
  fst_d0 i : (V.rep i).fst ≫ S.slots.d0 i = V.slot.d0 i ≫ (V.rep _).fst
  strict : FastSlots _ _ (fun i => unmix (shallow i) (V.d i - V.slot.d0 i))
  flow : Flow _ _ lane B.shear


namespace Window

variable {B S} (W : Window B S)

lemma shear_fast :
    FastSlots _ _ (fun i => unmix (W.port.term i) (B.shear i)) :=
  fast_unmix W.flow W.port.term W.core

lemma strict_d :
    FastSlots W.port.light.term (fun i => W.port.light.term (i+1))
      (fun i => unmix (W.port.term i) (B.d i) - W.port.light.d0 i) := by
  have hl : ClearSlotsMap _ _
      (fun i => unmix (W.port.term i) (B.frame i).inl) :=
    W.inl.add (W.shear_fast.clear.comp W.inr)
  apply FastSlots.congr ((W.strict.post W.fst.next).pre hl)
  intro i
  rw [← W.port.d0_eq]
  have : (B.frame i).inl ≫ (V.d i - V.slot.d0 i) ≫ (V.rep _).fst =
      B.d i - S.slots.d0 i := by
    have e : (B.frame i).inl ≫ (V.rep i).fst = 𝟙 _ := (B.frame i).inl_fst
    rw [sub_comp,comp_sub, ← W.fst_d0,reassoc_of% e]
    rfl
  exact congrArg (unmix (W.port.term i)) this

@[instance_reducible]
def kernel : Pair (PropCat C) ℤ :=
  W.port.light.pair (fun i => unmix (W.port.term i) (B.d i))
    (fun i => congrArg (unmix (W.port.term i)) (B.sq i))

lemma fast : Fast W.kernel.R (turn W.kernel) :=
  fast_turn W.port.light _ _ W.port.lane W.pin W.echo W.strict_d

lemma turn_eq (i : ℤ) :
    unmix (W.port.lane i) (turn (B.kernel S) i) = turn W.kernel i :=
  W.port.turn_eq _ _ _ _

lemma turn_pow_eq (i : ℤ) (k : ℕ) :
    unmix (W.port.lane i) (turn (B.kernel S) i ^ k) = turn W.kernel i ^ k := by
  rw [unmix_pow,turn_eq]

variable {Y : Pair (PropCat C) ℤ} (f : Y ⟶ W.kernel)
    (h : Ticket Y.R W.kernel.R (turn Y) (turn W.kernel) f.f)

def cross (f : Y ⟶ W.kernel)
    (h : Ticket Y.R W.kernel.R (turn Y) (turn W.kernel) f.f) :
    ArchPackage W.port.light _ _
      (fun i => unmixFrame (W.port.term i) (W.low i) (W.shallow i) (V.rep i))
      (fun i => unmix (W.low i) (r.d V.start i))
      (fun i => unmix (W.shallow i) (V.d i)) Y where
  shear i := unmix (W.port.term i) (B.shear i)
  d i := unmix (W.port.term i) (B.d i)
  sq i := congrArg (unmix (W.port.term i)) (B.sq i)
  π_chain i := by
    have e := B.d_π V.start i
    rw [← snd,← snd] at e
    exact congrArg (unmix (W.shallow i)) e
  kernel_chain i := congrArg (unmix (W.port.term i)) (B.d_inl i)
  shear_fast := W.shear_fast
  strict := W.strict_d
  f := f
  ticket := h

lemma cross_snd (i : ℤ) :
    ((W.cross f h).frame i).snd = unmix (W.shallow i) (B.π V.start i) :=
  congrArg (unmix (W.shallow i)) (B.snd i)

end Window
end Bridge
end BSD.P4.Compare

end OAI.NumberTheory.BirchSwinnertonDyer
