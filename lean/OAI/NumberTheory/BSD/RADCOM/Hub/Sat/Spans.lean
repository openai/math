module
public import OAI.NumberTheory.BSD.RADCOM.Hub.Expr.Defs
public import OAI.NumberTheory.BSD.RADCOM.Hub.Sat.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Realization
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Interval
import OAI.NumberTheory.BSD.RADCOM.Cat.FactorIso

/-!
# Using interval presentations

If a family of *κ* bundles generates the rest by saturated prefix,
then quotient, up to isomorphism, and each has at most *κ* generic
cuts, then weight is at most *κ*.

Applied to a carpet realization, using its `Spans` property. Also
induction over bundle presentations in such realizations.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet

namespace Coh
variable (W : Coh)
variable {A K B : W.C.Ob} {i p : W.C.Arr}

lemma via_prefix (h : W.Bundle A)
    (hi : i :ₒ K ⟶ A) (mi : i.Mono) (si : W.Saturated A i.im) :
    ∃ x, W.Reg A x ∧ ∃ f, (f :ₒ W.pre A x ⟶ K) ∧ f.Iso := by
  let x := W.η.cut i.im
  have hx : W.Reg A x := h.reg si.le
  refine ⟨x,hx,(W.inc A x).into i, by wt,
    Arr.iso_into (by wt) mi (by wt) ?_⟩
  rw [inc, Ob.im_incl hx.sat_le]
  exact si.sat_eq rfl

lemma via_suffix (h : W.Bundle A) (b : W.Bundle B)
    (hp : p :ₒ A ⟶ B) (ep : p.Epi) :
    ∃ y, W.Reg A y ∧ ∃ f, (f :ₒ W.post A y ⟶ B) ∧ f.Iso := by
  let y := W.η.cut p.ker
  have s := b.saturated_ker hp
  have hy : W.Reg A y := h.reg s.le
  refine ⟨y,hy,p.outOf (W.proj A y), by wt,
    Arr.iso_outOf ep (by wt) (by wt) ?_⟩
  rw [proj, Ob.ker_proj hy.sat_le]
  exact (s.sat_eq rfl).symm

/-- Isomorphic to a suffix of a prefix. -/
@[expose] def IsInterval (A B : W.C.Ob) : Prop :=
  ∃ x y, W.Reg A x ∧ W.Reg (W.pre A x) y ∧
    ∃ f, (f :ₒ W.post (W.pre A x) y ⟶ B) ∧ f.Iso

lemma via_interval (h : W.Bundle A) (b : W.Bundle B)
    (hi : i :ₒ K ⟶ A) (mi : i.Mono) (si : W.Saturated A i.im)
    (hp : p :ₒ K ⟶ B) (ep : p.Epi) :
    W.IsInterval A B := by
  obtain ⟨x,hx,f,hf,h'f⟩ := W.via_prefix h hi mi si
  obtain ⟨y,hy,r⟩ := W.via_suffix hx.bundle_pre b (p := p ⊚ f) (by wt) (by wt)
  exact ⟨x,y,hx,hy,r⟩

lemma interval_of_iso (h : W.Bundle A)
    (hp : p :ₒ A ⟶ B) (ep : p.Iso) :
    W.IsInterval A B :=
  W.via_interval h (h.of_iso hp ep) (i := A.id) (by wt) (by wt)
    (by rw [Ob.im_id]; exact W.saturated_full A) hp ep.epi

open Cardinal hiding mk

@[expose] def cutSize (A : W.C.Ob) : Cardinal.{1} := #(Set.Iic (W.η.ob A).full)

lemma cutSize_mono (hi : i :ₒ K ⟶ A) (mi : i.Mono) :
    W.cutSize K ≤ W.cutSize A := by
  have hm := W.η.mono_arrT mi
  let f := W.η.arr i
  have hs : f.src = W.η.ob K := by simp [f,hi.src]
  have ht : f.tgt = W.η.ob A := by simp [f,hi.tgt]
  unfold cutSize
  rw [← hs, ← ht]
  refine Cardinal.mk_le_of_injective (f := fun x => ⟨f.map x.val, f.map_le_full _⟩) ?_
  intro x y e
  exact Subtype.ext ((hm.map_inj x.property y.property).mp <| congrArg Subtype.val e)

lemma cutSize_epi (hp : p :ₒ A ⟶ B) (ep : p.Epi) :
    W.cutSize B ≤ W.cutSize A := by
  have hm := W.η.epi_arrT ep
  let f := W.η.arr p
  have hs : f.src = W.η.ob A := by simp [f,hp.src]
  have ht : f.tgt = W.η.ob B := by simp [f,hp.tgt]
  unfold cutSize
  rw [← hs, ← ht]
  refine Cardinal.mk_le_of_injective (f := fun x => ⟨f.comap x.val, f.comap_le_full _⟩) ?_
  intro x y e
  exact Subtype.ext ((hm.comap_inj x.property y.property).mp <| congrArg Subtype.val e)

lemma cutSize_pre (A x) :
    W.cutSize (W.pre A x) ≤ W.cutSize A :=
  W.cutSize_mono (W.inc_on A x) (by wt)

lemma cutSize_reg (A) : #{x // W.Reg A x} ≤ W.cutSize A :=
  Cardinal.mk_subtype_mono (fun _ hx => hx.le)

lemma IsInterval.cutSize_le {W : Coh} {A B} (h : W.IsInterval A B) :
    W.cutSize B ≤ W.cutSize A := by
  obtain ⟨x,y,hx,hy,f,hf,h'f⟩ := h
  exact (W.cutSize_epi hf h'f.epi).trans <|
    (W.cutSize_epi (W.proj_on (W.pre A x) y) (by wt)).trans (W.cutSize_pre ..)


variable {k : Cardinal.{1}}

/-- Weight shortcut if isomorphism-class cover with bounded cut lattices. -/
lemma weight_of_iso {I : Type 1}
    (g : I → W.C.Ob) (size : #I ≤ k) (b : ∀ i, W.Bundle (g i))
    (cut : ∀ i, W.cutSize (g i) ≤ k)
    (cover : ∀ B, W.Bundle B → ∃ i f, (f :ₒ g i ⟶ B) ∧ f.Iso) :
    W.Weight k where
  cut B h := by
    obtain ⟨i,f,hf,h'f⟩ := cover _ h
    exact (W.cutSize_epi hf h'f.epi).trans (cut i)
  bundle := by
    refine ⟨Set.range g, mk_range_le.trans size, Set.forall_mem_range.mpr b, ?_⟩
    intro B h
    obtain ⟨i,f,hf,h'f⟩ := cover _ h
    exact ⟨_,Set.mem_range_self i,f.inv, by wt,h'f.inv⟩

/-- Weight shortcut via interval cover. -/
lemma weight_of_intervals (hk : ℵ₀ ≤ k) {I : Type 1}
    (g : I → W.C.Ob) (size : #I ≤ k) (cut : ∀ i, W.cutSize (g i) ≤ k)
    (cover : ∀ B, W.Bundle B → ∃ i, W.IsInterval (g i) B) :
    W.Weight k where
  cut B h := by
    obtain ⟨i,hi⟩ := cover _ h
    exact hi.cutSize_le.trans (cut i)
  bundle := by
    refine ⟨⋃ i, ⋃ x : {x // W.Reg (g i) x},
      Set.range (fun y : {y // W.Reg (W.pre (g i) x) y} => W.post (W.pre (g i) x) y),
      ?_, ?_, ?_⟩
    · have union {J : Type 1} (s : J → Set W.C.Ob) (a : #J ≤ k) (b : ∀ j, #(s j) ≤ k) :
          #(⋃ j, s j) ≤ k :=
        (mk_iUnion_le s).trans <| (mul_le_mul' a (ciSup_le' b)).trans (Cardinal.mul_eq_self hk).le
      apply union _ size
      intro i
      apply union _ ((W.cutSize_reg _).trans (cut i))
      intro x
      exact mk_range_le.trans <| (W.cutSize_reg _).trans <| (W.cutSize_pre ..).trans (cut i)
    · intro B h
      obtain ⟨i,h⟩ := Set.mem_iUnion.mp h
      obtain ⟨x,y,rfl⟩ := Set.mem_iUnion.mp h
      exact y.property.bundle_post
    · intro B h
      obtain ⟨i,x,y,hx,hy,f,hf,h'f⟩ := cover _ h
      refine ⟨_, Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨⟨x,hx⟩,⟨y,hy⟩,rfl⟩⟩,
        f.inv, by wt, h'f.inv⟩

end Coh

namespace Carpet.Realization

variable {S : Studio} {P : Carpet S} {W : Coh} (R : P.Realization W)

/-- Bundles at two rendering links of the same symbol are isomorphic,
compatibly with the comparison of generic fibers. -/
lemma alias_iso {a} (l m : R.Link a) :
    ∃ f, (f :ₒ R.bun l ⟶ R.bun m) ∧ f.Iso ∧ W.η.arr f = R.arr l m (S.id a) := by
  have eq (l m : R.Link a) :
      R.arr m l (S.id a) ⊚ R.arr l m (S.id a) = (R.ob l).id := by
    rw [← R.arr_comp, S.id_comp, R.arr_id]
  have hiso : (R.arr l m (S.id a)).Iso := by
    constructor
    · exact Arr.mono_of_left_inv ((eq l m).trans (by rw [(R.arr_on ..).src]))
    · exact Arr.epi_of_right_inv ((eq m l).trans (by rw [(R.arr_on ..).tgt]))
  have hid : P.Integral (S.id a) := by
    rw [← R.integral l l, R.arr_id, ← R.eta]
    exact ⟨R.bundle l, R.bundle l, by wt, _, by wt, W.η.arr_idT (R.bun l)⟩
  obtain ⟨f,hf,e⟩ := ((R.integral l m _).mpr hid).lift
  exact ⟨f,hf,(R.bundle l).iso hf (e.symm ▸ hiso) (by rw [R.d, R.d]),e⟩

variable {R}

universe u

lemma Spans.interval_of_cover (h : R.Spans)
    {I : Type u} (g : I → W.C.Ob)
    (cover : ∀ a, ∃ l : R.Link a, ∃ j f, (f :ₒ R.bun l ⟶ g j) ∧ f.Iso)
    {B} (b : W.Bundle B) :
    ∃ j, W.IsInterval (g j) B := by
  obtain ⟨a,l,K,i,p,_,hi,mi,si,hp,ep⟩ := h b
  obtain ⟨m,j,f,hf,h'f⟩ := cover a
  obtain ⟨f',hf',h'f',_⟩ := R.alias_iso l m
  have hm : f ⊚ f' :ₒ R.bun l ⟶ g j := by wt
  have him : (f ⊚ f').Iso := by wt
  refine ⟨j, W.via_interval ((R.bundle l).of_iso hm him) b
    (i := (f ⊚ f') ⊚ i) (by wt) (by wt) ?_ hp ep⟩
  rw [Arr.im_comp]
  exact si.map_of_iso hm him

lemma Spans.interval (h : R.Spans) (s : ∀ a, R.Link a)
    {B} (b : W.Bundle B) :
    ∃ a, W.IsInterval (R.bun (s a)) B :=
  h.interval_of_cover _ (fun a => ⟨s a,a,(R.bun (s a)).id, by wt, by wt⟩) b

/-- To check a property on bundles. Can choose links. -/
lemma Spans.induction (h : R.Spans) (s : ∀ a, R.Link a)
    (Q : W.C.Ob → Prop)
    (base : ∀ a, Q (R.bun (s a)))
    (pre : ∀ ⦃A x⦄, W.Reg A x → Q A → Q (W.pre A x))
    (post : ∀ ⦃A x⦄, W.Reg A x → Q A → Q (W.post A x))
    (iso : ∀ ⦃A B f⦄, W.Bundle A → (f :ₒ A ⟶ B) → f.Iso → Q A → Q B)
    {B} (b : W.Bundle B) : Q B := by
  obtain ⟨a,x,y,hx,hy,f,hf,h'f⟩ := h.interval s b
  exact iso hy.bundle_post hf h'f (post hy (pre hx (base a)))

open Cardinal hiding mk

lemma Spans.weight (h : R.Spans) {k} (hk : ℵ₀ ≤ k)
    {I : Type 1} (g : I → W.C.Ob) (size : #I ≤ k)
    (cut : ∀ j, W.cutSize (g j) ≤ k)
    (cover : ∀ a, ∃ l : R.Link a, ∃ j f, (f :ₒ R.bun l ⟶ g j) ∧ f.Iso) :
    W.Weight k :=
  W.weight_of_intervals hk g size cut (fun _ b => h.interval_of_cover g cover b)

lemma cutSize_bun (R : P.Realization W) {a} (l : R.Link a) :
    W.cutSize (R.bun l) = #(P.Cut a) := by
  rw [Coh.cutSize, R.eta, ← R.cut_top]
  let f : P.Cut a → Set.Iic (R.cut l ⊤) :=
    fun x => ⟨R.cut l x,(R.cut_le_cut l x ⊤).mpr le_top⟩
  symm
  refine Cardinal.mk_congr (Equiv.ofBijective f ⟨?_,?_⟩)
  · intro x y e
    have e' : R.cut l x = R.cut l y := congrArg Subtype.val e
    exact le_antisymm ((R.cut_le_cut ..).mp e'.le) ((R.cut_le_cut ..).mp e'.ge)
  · rintro ⟨x,hx⟩
    replace hx : x ≤ (R.ob l).full := by rw [← R.cut_top]; exact hx
    obtain ⟨y,hy⟩ := R.cut_surj l hx
    exact ⟨y,Subtype.ext hy⟩

lemma Spans.weight_all (h : R.Spans) {k} (hk : ℵ₀ ≤ k)
    (size : #S.Obj ≤ k) (cut : ∀ a, #(P.Cut a) ≤ k) : W.Weight k :=
  W.weight_of_intervals hk _ size
    (fun a => by rw [R.cutSize_bun]; apply cut)
    (fun _ b => h.interval R.pick b)

end Carpet.Realization
end OAI.NumberTheory.BSD.RADCOM

namespace OAI.NumberTheory.BSD.RADCOM.Log

open Cardinal hiding mk
open Sheet

lemma card_expr {I : Type 1} {k : Cardinal.{1}} (hk : ℵ₀ ≤ k) (h : #I ≤ k) :
    #(Expr I) ≤ k := by
  let step (s : Set (Expr I)) :=
    ({0,1} ∪ Set.range Expr.atom) ∪
      ((fun p => p.1 ⊞ p.2) '' (s ×ˢ s) ∪ (fun p => p.1 * p.2) '' (s ×ˢ s))
  have mono : Monotone step := by
    intro a b hab
    have prod : a ×ˢ a ⊆ b ×ˢ b := Set.prod_mono hab hab
    exact Set.union_subset_union Set.Subset.rfl (Set.union_subset_union
      (Set.image_mono prod) (Set.image_mono prod))
  let s (n : ℕ) := step^[n] ∅
  have ss (n) : s (n+1) = step (s n) := Function.iterate_succ_apply' ..
  have ms : Monotone s :=
    monotone_nat_of_le_succ (by
      intro n
      induction n with
      | zero => exact Set.empty_subset _
      | succ n ih => simpa only [ss] using mono ih)

  have size (n) : #(s n) ≤ k := by
    induction n with
    | zero => change #((∅ : Set (Expr I))) ≤ k; simp
    | succ n ih =>
      rw [ss]
      have union {a b : Set (Expr I)} (ha : #a ≤ k) (hb : #b ≤ k) : #↥(a ∪ b) ≤ k :=
        (mk_union_le ..).trans <| (add_le_add ha hb).trans (Cardinal.add_eq_self hk).le
      have prod : #↥(s n ×ˢ s n) ≤ k := by
        have e : #↥(s n ×ˢ s n) = #(s n) * #(s n) := by simp
        rw [e]
        exact (mul_le_mul' ih ih).trans (Cardinal.mul_eq_self hk).le
      exact union (union (mk_le_aleph0.trans hk) (mk_range_le.trans h))
        (union (mk_image_le.trans prod) (mk_image_le.trans prod))
  have hit (x : Expr I) : ∃ n, x ∈ s n := by
    induction x with
    | atom i =>
      refine ⟨0+1, ?_⟩; rw [ss]; exact Or.inl (Or.inr ⟨i,rfl⟩)
    | zero | one =>
      refine ⟨0+1, ?_⟩; rw [ss]; exact Or.inl (Or.inl (by simp))
    | plus x y ih ig =>
      obtain ⟨m,hm⟩ := ih
      obtain ⟨n,hn⟩ := ig
      refine ⟨max m n + 1, ?_⟩
      rw [ss]
      exact Or.inr (Or.inl ⟨(x,y), ⟨ms (le_max_left ..) hm,ms (le_max_right ..) hn⟩,rfl⟩)
    | mul x y ih ig =>
      obtain ⟨m,hm⟩ := ih
      obtain ⟨n,hn⟩ := ig
      refine ⟨max m n + 1, ?_⟩
      rw [ss]
      exact Or.inr (Or.inr ⟨(x,y), ⟨ms (le_max_left ..) hm,ms (le_max_right ..) hn⟩,rfl⟩)
  have e : (⋃ n, s n) = Set.univ := Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr (hit x)
  have b := mk_iUnion_le_lift s
  rw [e] at b
  simp at b
  exact b.trans <| (mul_le_mul' hk (ciSup_le' size)).trans (Cardinal.mul_eq_self hk).le

end OAI.NumberTheory.BSD.RADCOM.Log
