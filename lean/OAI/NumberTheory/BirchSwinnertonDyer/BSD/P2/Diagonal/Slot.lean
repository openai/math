module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sheet.Gap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Operators
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.WiresDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Bands

/-!
# Anchor slots

Arrange that the slot is represented at the narrowest pole p possible:
its width is exactly that of the anchor decrement d, so our slot is just
`W(p)`. At any larger pole q that agrees on the anchor, the slot is then
read by projection along `W(q-d)`.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

public noncomputable section

namespace BSD.P2.Diagonal
open _root_.CategoryTheory CategoryTheory Limits SharedCat SharedCat.FM

variable {C : Type*} [Category* C] [Abelian C] [Length C]

abbrev Op (V : C) := Module.End (R C) (El V)

structure Slot (W : Wire C) (p : Pole) where
  d : Pole
  nonneg : 0 ≤ d
  anchor : d.IsAnchor
  width : d.width = p.width
  wire : ∃ f, W.HasLengths f

namespace Slot
variable {W : Wire C} {p : Pole} (s : Slot W p)

theorem exists_slot {r} (hl : W.HasLengths r) (hp : 0 ≤ p.width) : Nonempty (Slot W p) :=
  ⟨⟨Pole.band 0 p.width, Pole.band_nonneg _ _, Pole.isAnchor_band _ _,
    by simp [Pole.width_band, posPart_eq_self.mpr hp], _, hl⟩⟩

include s in
lemma wide : 0 ≤ p.width := s.width ▸ Pole.width_nonneg s.nonneg

/-- A larger pole compatible with the slot. -/
structure Fits (q : Pole) : Prop where
  le : p ≤ q
  agree : ∀ x, s.d x ≠ 0 → q x = p x

lemma fits_base : s.Fits p := ⟨le_rfl,fun _ _ => rfl⟩

lemma sub_le (q : Pole) : q-s.d ≤ q := sub_le_self _ s.nonneg

variable {s} {q r : Pole}

lemma Fits.add (h : s.Fits q) {c : Pole} (hc : 0 ≤ c) (hc' : c.IsPin) : s.Fits (q+c) := by
  refine ⟨h.le.trans (le_add_of_nonneg_right hc), ?_⟩
  rintro (x|x) hd
  · exact absurd (s.anchor x) hd
  · simp [h.agree _ hd,hc' x]

lemma Fits.sup (h : s.Fits q) (k : s.Fits r) : s.Fits (q ⊔ r) :=
  ⟨h.le.trans le_sup_left, fun x hd => by simp [h.agree x hd,k.agree x hd]⟩

lemma Fits.ingress (h : s.Fits q) (k : s.Fits r) :
    W.span q ⊓ W.span (r-s.d) ≤ W.span (q-s.d) := by
  rw [← W.span_inf]
  apply W.span_mono
  intro x
  by_cases hd : s.d x = 0
  · simp [hd]
  · simp [h.agree x hd,k.agree x hd]

lemma Fits.inf (h : s.Fits q) : W.span p ⊓ W.span (q-s.d) = ⊥ := by
  apply bot_unique
  apply (s.fits_base.ingress h).trans
  apply le_of_eq
  obtain ⟨_,hw⟩ := s.wire
  rw [← Sheet.Patch.size_eq_zero,W.size_span,hw,Pole.width_sub,s.width]
  simp

lemma Fits.split_patch (h : s.Fits q) {A : Pole → W.Patch} {b : ℝ}
    (hA : Monotone A) (hle : ∀ r, A r ≤ W.span r)
    (hlen : ∀ r, (A r).size = b * r.width⁺) :
    A p ⊔ A (q-s.d) = A q := by
  apply Sheet.Patch.eq_of_le_of_size_le (sup_le (hA h.le) (hA (s.sub_le q)))
  have hei : A p ⊓ A (q-s.d) = ⊥ :=
    bot_unique ((inf_le_inf (hle p) (hle _)).trans h.inf.le)
  have he := Sheet.Patch.size_inf_add_size_sup (A p) (A (q-s.d))
  rw [hei, Sheet.Patch.size_bot, zero_add] at he
  have hw := Pole.width_le_width h.le
  rw [he,hlen,hlen,hlen,Pole.width_sub,s.width,
    posPart_eq_self.mpr (sub_nonneg.mpr hw),
    posPart_eq_self.mpr s.wide,posPart_eq_self.mpr (s.wide.trans hw)]
  exact le_of_eq (by ring)

lemma Fits.split (h : s.Fits q) : W.span p ⊔ W.span (q-s.d) = W.span q := by
  obtain ⟨_,hw⟩ := s.wire
  exact h.split_patch W.span_mono (fun _ => le_rfl) fun r =>
    (W.size_span _).trans (hw r)

variable (s)

/-- The kernel at the anchor on the compatible union. -/
def tiny : Submodule (R C) W.Union where
  carrier := {f | ∃ q, s.Fits q ∧ f ∈ W.span (q-s.d)}
  zero_mem' := ⟨_,s.fits_base,zero_mem _⟩
  smul_mem' := by
    rintro a _ ⟨_,h,hf⟩; exact ⟨_,h,SMulMemClass.smul_mem _ hf⟩
  add_mem' := by
    rintro f g ⟨_,h,hf⟩ ⟨_,k,hg⟩
    exact ⟨_,h.sup k,add_mem
      (W.span_mono (sub_le_sub le_sup_left le_rfl) hf)
      (W.span_mono (sub_le_sub le_sup_right le_rfl) hg)⟩

/-- This section represents this slot element. -/
@[expose] def Rep (f : W.Union) (a : El (W.obj p)) : Prop :=
  f - W.emb p a ∈ s.tiny

lemma rep_emb (a) : s.Rep (W.emb p a) a := by simp [Rep]
lemma rep_zero : s.Rep 0 0 := by simpa using s.rep_emb 0

variable {s} {f g : W.Union} {a b : El (W.obj p)}

lemma Fits.tiny_iff (h : s.Fits q) (hf : f ∈ W.span q) :
    f ∈ s.tiny ↔ f ∈ W.span (q-s.d) :=
  ⟨by rintro ⟨_,k,hf'⟩; exact h.ingress k ⟨hf,hf'⟩, fun hf => ⟨_,h,hf⟩⟩

lemma Rep.add (ha : s.Rep f a) (hb : s.Rep g b) : s.Rep (f+g) (a+b) := by
  rw [Rep,map_add,add_sub_add_comm]
  exact add_mem ha hb

lemma Rep.sub (ha : s.Rep f a) (hb : s.Rep g b) : s.Rep (f-g) (a-b) := by
  rw [Rep,map_sub,sub_sub_sub_comm]
  exact sub_mem ha hb

lemma Rep.smul (ha : s.Rep f a) (x : R C) : s.Rep (x • f) (x • a) := by
  rw [Rep,map_smul,← smul_sub]
  exact s.tiny.smul_mem x ha

lemma Rep.unique (ha : s.Rep f a) (hb : s.Rep f b) : a = b := by
  have h := ha.sub hb
  rw [Rep,sub_self,zero_sub, neg_mem_iff] at h
  obtain ⟨_,k,hf⟩ := h
  rw [← sub_eq_zero, ← W.emb_inj,map_zero]
  exact k.inf.le ⟨W.emb_mem_span _, hf⟩

lemma Rep.of_zero (ha : s.Rep f a) (hf : f = 0) : a = 0 := by
  subst f; exact ha.unique s.rep_zero

lemma Rep.somewhere (ha : s.Rep f a) : ∃ q, s.Fits q ∧ f ∈ W.span q := by
  obtain ⟨q,h,hf⟩ := ha
  exact ⟨_,h,by
    simpa using add_mem (W.span_mono (s.sub_le q) hf)
      (W.span_mono h.le (W.emb_mem_span a))⟩

lemma Fits.rep (h : s.Fits q) (hf : f ∈ W.span q) : ∃ a, s.Rep f a := by
  rw [← h.split, Sheet.Patch.mem_sup] at hf
  obtain ⟨_,hx,_,hy,rfl⟩ := hf
  obtain ⟨a,rfl⟩ := (W.mem_span ..).mp hx
  exact ⟨a,q,h,by simpa⟩

lemma Fits.add_rep (h : s.Fits q) (ha : s.Rep f a)
    (hg : g ∈ W.span (q-s.d)) : s.Rep (f+g) a := by
  simpa using ha.add (show s.Rep g 0 from ⟨_,h,by simpa⟩)

/-- Categorical quotient map to our slot. -/
def project (h : s.Fits q) : W.obj q ⟶ W.obj p :=
  let val x := (h.rep (W.emb_mem_span x)).choose
  have hv x : s.Rep (W.emb q x) (val x) := (h.rep (W.emb_mem_span x)).choose_spec
  ofEl { toFun := val
         map_add' := fun x y => (hv _).unique (by rw [map_add]; exact (hv x).add (hv y))
         map_smul' := fun a x => (hv _).unique (by rw [map_smul]; exact (hv x).smul a) }

lemma rep_project (h : s.Fits q) (x) : s.Rep (W.emb q x) (ap (project h) x) := by
  rw [project,ap_ofEl]
  exact (h.rep (W.emb_mem_span x)).choose_spec

lemma incl_project (h : s.Fits q) :
    W.incl h.le ≫ project h = 𝟙 _ := by
  apply ap_ext
  intro a
  simp only [ap_comp,ap_id]
  exact (rep_project h _).unique (by rw [W.emb_incl]; exact s.rep_emb a)

lemma kernel_project (h : s.Fits q) :
    kernelSubobject (project h) = W.cut (s.sub_le q) := by
  rw [FM.ext_iff]
  intro x
  rw [mem_kernelSubobject, ← W.emb_mem_put, W.put_cut, ← h.tiny_iff (W.emb_mem_span x)]
  have hx := rep_project h x
  exact ⟨fun e => by simpa [Rep,e] using hx, fun h => hx.unique (by simpa [Rep])⟩

/-- The specified endomorphism is induced by the union operator. -/
@[expose] def Acts (s : Slot W p) (E : W.Operator) (α : Op (W.obj p)) : Prop :=
  ∀ ⦃f a⦄, s.Rep f a → s.Rep (E f) (α a)

variable {E F : W.Operator} {α β : Op (W.obj p)}

lemma Acts.unique (h : s.Acts E α) (k : s.Acts E β) : α = β :=
  LinearMap.ext fun a => (h (s.rep_emb a)).unique (k (s.rep_emb a))

lemma Acts.one : s.Acts 1 1 := fun _ _ => id

lemma Acts.mul (h : s.Acts E α) (k : s.Acts F β) :
    s.Acts (E*F) (α*β) := fun _ _ hr => h (k hr)

lemma Acts.absorb (h : s.Acts E α) (k : s.Acts F β) (e : E*F = E) :
    α*β = α := (h.mul k).unique (e.symm ▸ h)

lemma Acts.comm (h : s.Acts E α) (k : s.Acts F β) (e : Commute E F) :
    Commute α β := (h.mul k).unique (by rw [e.eq]; exact k.mul h)

lemma Acts.cross {ι : Type*} {I : Finset ι} {f : ι → W.Operator} {g}
    (h : ∀ i ∈ I, s.Acts (f i) (g i)) :
    s.Acts (cross I f) (cross I g) :=
  cross.rel s.Acts Acts.one (fun _ _ _ _ => Acts.mul) h

lemma Acts.fixed (h : s.Acts E α) (e : E (W.emb p a) = W.emb p a) : α a = a :=
  (h (s.rep_emb a)).unique (by rw [e]; exact s.rep_emb a)

/-- Action on representatives means intertwining by projection. -/
lemma Acts.intertwine (h : s.Acts E α) (hq : s.Fits q) (hr : s.Fits r)
    (hc : Sheet.Sends E q r) :
    project hq ≫ ofEl α = hc.restrict ≫ project hr := by
  apply ap_ext
  intro x
  simp only [ap_comp,ap_ofEl]
  exact (h (rep_project hq x)).unique (by simpa using rep_project hr (ap hc.restrict x))

variable (s)

lemma acts_cost {c} (hc : Sheet.Cost E c) (hn : 0 ≤ c) (hp : c.IsPin) :
    ∃ α, s.Acts E α := by
  have k := s.fits_base.add hn hp
  use (ap (project k)).comp (ap (hc p).restrict)
  rintro f a ⟨q,hq,h⟩
  have ha := rep_project k (ap (hc p).restrict a)
  rw [Sheet.emb_ap_restrict] at ha
  have hg : E f - E (W.emb p a) ∈ W.span (q+c-s.d) := by
    rw [← map_sub, add_sub_right_comm]
    exact hc _ h
  simpa using (hq.add hn hp).add_rep ha hg

variable {s} in
lemma Rep.sum {ι : Type*} {I : Finset ι} {u : ι → W.Union} {v : ι → El (W.obj p)}
    (h : ∀ i ∈ I, s.Rep (u i) (v i)) :
    s.Rep (∑ i ∈ I, u i) (∑ i ∈ I, v i) := by
  rw [Rep,map_sum,← Finset.sum_sub_distrib]
  exact sum_mem h

/-! ### Disjoint slots -/

lemma fits_fresh (hp : 0 ≤ p) (hle : p ≤ q) (hf : s.d ⊓ q = 0) :
    s.Fits q := by
  refine ⟨hle,fun x hx => le_antisymm ?_ (hle x)⟩
  have h : min (s.d x) (q x) ≤ 0 := hf.le x
  exact ((min_le_iff.mp h).resolve_left
    (lt_of_le_of_ne (s.nonneg x) hx.symm).not_ge).trans (hp x)

omit [Length C] in
private lemma total {ι : Type*} (d : ι → Pole)
    (hw : ∀ i, 0 ≤ d i) (hd : Pairwise fun i j => d i ⊓ d j = 0)
    (hf : f ∈ W.span q) (hv : ∀ i, f ∈ W.span (q - d i)) (I : Finset ι) :
    f ∈ W.span (q - ∑ i ∈ I, d i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa
  | @insert i I hi ih =>
    suffices (q - d i) ⊓ (q - ∑ j ∈ I, d j) ≤ q - ∑ j ∈ insert i I, d j from
      W.span_mono this (by rw [W.span_inf]; exact ⟨hv i,ih⟩)
    intro x
    simp only [Finset.sum_insert hi,Pole.inf_apply,Pole.sub_apply,Pole.add_apply,
      Pole.sum_apply,min_le_iff]
    by_cases hx : d i x = 0
    · right; simp [hx]
    left
    have he j (hj : j ∈ I) : d j x = 0 := by
      have h : min (d j x) (d i x) ≤ 0 := (hd (ne_of_mem_of_not_mem hj hi)).le x
      exact le_antisymm ((min_le_iff.mp h).resolve_right
        (lt_of_le_of_ne (hw i x) (Ne.symm hx)).not_ge) (hw j x)
    simp [Finset.sum_eq_zero he]

lemma joint_zero {ι : Type*} [Fintype ι] (S : ι → Slot W p)
    (h : ∀ i, (S i).Fits q) (hd : Pairwise fun i j => (S i).d ⊓ (S j).d = 0)
    (hc : Fintype.card ι * p.width = q.width) {b} (hl : W.HasLengths b)
    {x} (hv : ∀ i, ap (project (h i)) x = 0) : x = 0 := by
  have hspan i : W.emb q x ∈ W.span (q - (S i).d) := by
    rw [← (h i).tiny_iff (W.emb_mem_span x)]
    simpa [Rep,hv] using rep_project (h i) x
  have hz : W.span (q - ∑ i, (S i).d) = ⊥ := by
    rw [← Sheet.Patch.size_eq_zero,W.size_span,hl,Pole.width_sub,Pole.width_sum]
    simp [Slot.width,hc]
  rw [← W.emb_inj,map_zero]
  exact hz.le (total _ (fun i => (S i).nonneg) hd (W.emb_mem_span _) hspan Finset.univ)

end Slot
end BSD.P2.Diagonal

end

/-!
# Simultaneous ranks of finite rows of arrows

The rank of a finite row is at most the sum of the ranks, with
equality iff the readings are independent (one can lift one at a time
while setting all the others to zero).
-/

public noncomputable section

namespace BSD.P2.Diagonal.Row
open _root_.CategoryTheory CategoryTheory Limits SharedCat SharedCat.FM

variable {C : Type*} [Category* C] [Abelian C] {V B : C}
variable {ι : Type*} {Y : ι → C} (f : ∀ i, V ⟶ Y i)

private def nullOn (I : Finset ι) : Subobject V :=
  I.inf fun i => kernelSubobject (f i)

private lemma mem_nullOn (I) (x) :
    x ∈ nullOn f I ↔ ∀ i ∈ I, ap (f i) x = 0 := by
  simp [nullOn,mem_finset_inf]

private lemma nullOn_insert [DecidableEq ι] (I) (i) :
    nullOn f (insert i I) = nullOn f I ⊓ kernelSubobject (f i) := by
  simp [nullOn,inf_comm]

/-- Independence on S, without injectivity. -/
@[expose] def Independent (S : Subobject V) : Prop :=
  ∀ i x, x ∈ S → ∃ y ∈ S,
    ap (f i) y = ap (f i) x ∧ ∀ j ≠ i, ap (f j) y = 0

section
variable [Length C]

private lemma rank_insert [DecidableEq ι] (I) (i) (S : Subobject V) :
    dirDist S (nullOn f (insert i I)) =
      size ((S ⊓ nullOn f I).push (f i)) + dirDist S (nullOn f I) := by
  rw [nullOn_insert, size_push_eq_dirDist]
  simp only [dirDist,← inf_assoc]
  ring

private lemma rank_le (I) (S : Subobject V) :
    dirDist S (nullOn f I) ≤ ∑ i ∈ I, size (S.push (f i)) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [nullOn]
  | @insert i I hi ih =>
    rw [rank_insert, Finset.sum_insert hi]
    exact add_le_add (size_mono (Subobject.push_mono _ inf_le_left)) ih

private lemma rank_eq (I) {S : Subobject V} (h : Independent f S) :
    dirDist S (nullOn f I) = ∑ i ∈ I, size (S.push (f i)) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [nullOn]
  | @insert i I hi ih =>
    rw [rank_insert, Finset.sum_insert hi, ih]
    suffices (S ⊓ nullOn f I).push (f i) = S.push (f i) by rw [this]
    refine le_antisymm (Subobject.push_mono _ inf_le_left) ?_
    rw [FM.le_iff]
    intro z
    simp only [mem_push,FM.mem_inf,mem_nullOn]
    rintro ⟨x,hx,rfl⟩
    obtain ⟨y,hy,e,k⟩ := h i x hx
    exact ⟨y, ⟨hy, fun j hj => k j (ne_of_mem_of_not_mem hj hi)⟩, e⟩

end
variable [Fintype ι]

/-- Kernel of a row. -/
def null := nullOn f Finset.univ

@[simp] lemma mem_null (x) : x ∈ null f ↔ ∀ i, ap (f i) x = 0 := by
  simp [null, mem_nullOn]

lemma null_eq_bot : null f = ⊥ ↔ ∀ x, (∀ i, ap (f i) x = 0) → x = 0 := by
  rw [← le_bot_iff, FM.le_iff]
  simp

section
variable [Length C] {S : Subobject V}

lemma sum_bound (S) : dirDist S (null f) ≤ ∑ i, size (S.push (f i)) := rank_le ..

variable {f}

lemma Independent.sum_eq (h : Independent f S) :
    dirDist S (null f) = ∑ i, size (S.push (f i)) := rank_eq _ _ h

lemma independent_of_le (h : ∑ i, size (S.push (f i)) ≤ dirDist S (null f)) :
    Independent f S := by
  classical
  intro i x hx
  rw [null, ← Finset.insert_erase (Finset.mem_univ i), rank_insert,
    Finset.sum_insert (Finset.notMem_erase _ _)] at h
  let I := Finset.univ.erase i
  have e : (S ⊓ nullOn f I).push (f i) = S.push (f i) :=
    eq_of_le_of_size_le (Subobject.push_mono _ inf_le_left)
      ((add_le_add_iff_right _).mp (h.trans (add_le_add le_rfl (rank_le f I S))))
  have hx' : ap (f i) x ∈ (S ⊓ nullOn f I).push (f i) := by
    rw [e,mem_push]; exact ⟨_,hx,rfl⟩
  simpa [mem_push, I, mem_nullOn, and_assoc, and_left_comm, and_comm] using hx'

lemma detecting (h : ∀ x ∈ S, (∀ i, ap (f i) x = 0) → x = 0) :
    size S ≤ ∑ i, size (S.push (f i)) := by
  have : S ⊓ null f = ⊥ := by
    rw [← le_bot_iff,FM.le_iff]
    intro x; simpa using h x
  exact le_trans (by simp [dirDist,this]) (sum_bound f S)

lemma push_top_rank (g : V ⟶ B) : size (Subobject.push g ⊤) = rk g := by
  rw [Subobject.push_top]; rfl

lemma Independent.sum_total (h : Independent f ⊤) :
    size (null f) + ∑ i, rk (f i) = len V := by
  simpa [h.sum_eq,push_top_rank] using size_inf_add_dirDist ⊤ (null f)

lemma independent_of_sum (h : ∑ i, rk (f i) ≤ len V) (hz : null f = ⊥) :
    Independent f ⊤ :=
  independent_of_le (by simpa [hz,push_top_rank] using h)

end

variable {f}

omit [Fintype ι] in
/-- Interpolation on a commuting operator's image. -/
lemma Independent.image (h : Independent f ⊤)
    (g : V ⟶ V) (e : ∀ i x, ap (f i) x = 0 → ap (f i) (ap g x) = 0) :
    Independent f (imageSubobject g) := by
  intro i x hx
  obtain ⟨x,rfl⟩ := (mem_imageSubobject ..).mp hx
  obtain ⟨y,-,hy,hz⟩ := h i x (by simp)
  refine ⟨ap g y, by simp, ?_, fun j h => e j _ (hz j h)⟩
  simpa [sub_eq_zero] using e i (y - x) (by simp [hy])

lemma elm_ext (h : null f = ⊥) {x y}
    (e : ∀ i, ap (f i) x = ap (f i) y) : x = y :=
  sub_eq_zero.mp ((null_eq_bot _).mp h (x-y) (by simp [e]))

lemma hom_ext (h : null f = ⊥) {a b : B ⟶ V}
    (e : ∀ i, a ≫ f i = b ≫ f i) : a = b :=
  ap_ext fun x => elm_ext h fun i => by rw [← ap_comp,e,ap_comp]

/-- For a complete system of independent epi readings, there are
coordinate insertions. -/
lemma Independent.insert (h : Independent f ⊤) (hz : null f = ⊥)
    (i : ι) [Epi (f i)] :
    ∃ g : Y i ⟶ V, g ≫ f i = 𝟙 _ ∧ ∀ j ≠ i, g ≫ f j = 0 := by
  have aux (x) : ∃ y, ap (f i) y = x ∧ ∀ j ≠ i, ap (f j) y = 0 := by
    obtain ⟨x,rfl⟩ := surjective_ap (f i) x
    simpa using h i x (by simp)
  choose g hg h0 using aux
  refine ⟨ofEl { toFun := g, map_add' := ?_, map_smul' := ?_ }, ?_, ?_⟩
  · intro x y
    apply elm_ext hz; intro j
    by_cases e : j = i
    · subst j; simp [hg]
    · simp [h0 _ _ e]
  · intro x y
    apply elm_ext hz; intro j
    by_cases e : j = i
    · subst j; simp [hg]
    · simp [h0 _ _ e]
  · apply ap_ext; intro x; simp [hg]
  · intro j e; apply ap_ext; intro x; simp [h0 _ _ e]

/-- Hence total reconstruction, with orthogonal idempotents. -/
lemma Independent.projectors (h : Independent f ⊤) (hz : null f = ⊥)
    [∀ i, Epi (f i)] :
    ∃ g : ∀ i, Y i ⟶ V, ∑ i, (f i ≫ g i) = 𝟙 V ∧
      (∀ i, (f i ≫ g i) ≫ (f i ≫ g i) = f i ≫ g i) ∧
      Pairwise (fun i j => (f i ≫ g i) ≫ (f j ≫ g j) = 0) := by
  choose g hg h0 using fun i => h.insert hz i
  refine ⟨g, ?_, fun i => ?_, fun i j e => ?_⟩
  · apply hom_ext hz; intro i
    rw [Preadditive.sum_comp, Finset.sum_eq_single i]
    · simp [hg]
    · intro j _ e; simp [h0 _ _ e.symm]
    · simp
  · rw [Category.assoc, ← Category.assoc (g i), hg, Category.id_comp]
  · dsimp only; rw [Category.assoc, ← Category.assoc (g i), h0 i j e.symm, zero_comp, comp_zero]

section single
variable {D : C}

lemma lift_through (i : D ⟶ V) [Mono i] (g : B ⟶ V)
    (h : imageSubobject g ≤ imageSubobject i) :
    ∃ k, k ≫ i = g := by
  refine ⟨_, Abelian.monoLift_comp i g (ap_ext fun x => ?_)⟩
  rw [ap_comp,ap_zero]
  obtain ⟨y,e⟩ := (mem_imageSubobject ..).mp (mem_of_le h
    (show ap g x ∈ imageSubobject g by simp))
  rw [← e, ← ap_comp, cokernel.condition,ap_zero]

lemma descend_through (e : V ⟶ D) [Epi e] (g : V ⟶ B)
    (h : kernelSubobject e ≤ kernelSubobject g) :
    ∃ k, e ≫ k = g := by
  refine ⟨_, Abelian.comp_epiDesc e g (ap_ext fun x => ?_)⟩
  rw [ap_comp,ap_zero, ← mem_kernelSubobject]
  apply mem_of_le h
  rw [mem_kernelSubobject, ← ap_comp,kernel.condition,ap_zero]

/-- Turn an idempotent reading into a retraction onto a section D. -/
lemma retract [Length C] (i : D ⟶ V) (r : V ⟶ V) (hr : r ≫ r = r)
    (fills : ∀ x, ∃ y, ap (i ≫ r) y = ap r x) (hle : rk r = len D) :
    ∃ e : V ⟶ D, i ≫ e = 𝟙 D ∧ r ≫ e = e ∧ e ≫ i ≫ r = r := by
  have le : imageSubobject r ≤ imageSubobject (i ≫ r) := by
    rw [FM.le_iff]; intro x
    simp only [mem_imageSubobject]
    rintro ⟨x,rfl⟩
    exact fills x
  have hi : Mono (i ≫ r) :=
    (rk_eq_len_source_iff _).mp ((rk_le_len_source _).antisymm (hle.ge.trans (size_mono le)))
  obtain ⟨e,he⟩ := lift_through _ _ le
  exact ⟨e, (cancel_mono (i ≫ r)).mp (by simp [he]),
    (cancel_mono (i ≫ r)).mp (by simp [he,hr]), he⟩

end single

section
variable [Length C]

/-- The sum of reading ranks on im g is the entire rank of g. -/
lemma sum_transferred {r : ι → (V ⟶ V)} (g : V ⟶ V)
    (he : ∀ i, g ≫ r i = r i ≫ g)
    (h : Independent r ⊤) (hz : null r = ⊥) :
    rk g = ∑ i, rk (g ≫ r i) := by
  have ih := h.image g (by intro i x hx; rw [← ap_comp,he,ap_comp,hx,map_zero])
  have hsum := ih.sum_eq
  rw [hz] at hsum
  simpa only [dirDist, inf_bot_eq, size_bot, sub_zero, ← Subobject.image_comp] using! hsum

end
end BSD.P2.Diagonal.Row

end
end OAI.NumberTheory.BirchSwinnertonDyer
