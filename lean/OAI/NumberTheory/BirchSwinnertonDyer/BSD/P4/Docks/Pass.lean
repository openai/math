module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Laurent.ModelTame

/-!
# The compact port algebra
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Docks

universe v u₀
open CategoryTheory BSD.Bound Wide

variable {V : Type}
variable {C : Type u₀} [Category.{v} C] [Preadditive C]

open Depth Laurent

section
variable [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]

/-- Betti comparison and cheap identification. -/
structure Pass (A B : DSeq C) where
  β : A ≅ B
  δ : A ≅ B
  bh : β.hom.Drop 0
  bi : β.inv.Drop 0
  dh : δ.hom.Drop 0
  di : δ.inv.Drop 0

namespace Pass
variable {X : Wide V C} {c : X.Coords} {s : Finset V} {a : Pole V}
variable {L : Layout X s a} (M : Content c L)
variable {B : DSeq C} (P : Pass (X.LA s) B)

section
variable (L)
abbrev t := L.Y.mask (L.Y.ge L.H)
abbrev k := L.Y.mask (L.Y.lt L.H)

lemma tk : t L + k L = 𝟙 _ := DSeq.tail_head_add ..

@[reassoc (attr := simp)]
lemma t_t : t L ≫ t L = t L := DSeq.mask_idem ..
@[reassoc (attr := simp)]
lemma k_k : k L ≫ k L = k L := DSeq.mask_idem ..

@[reassoc (attr := simp)]
lemma t_k : t L ≫ k L = 0 := by
  rw [← add_right_inj (t L), add_zero]
  nth_rw 1 [← t_t]
  rw [← Preadditive.comp_add, tk, Category.comp_id]

@[reassoc (attr := simp)]
lemma k_t : k L ≫ t L = 0 := by
  rw [← add_right_inj (t L), add_zero]
  nth_rw 1 [← t_t]
  rw [← Preadditive.add_comp, tk, Category.id_comp]
end


@[reassoc]
lemma tail_proj_sec :
    (X.LA s).mask ((X.LA s).ge L.H) ≫ M.proj ≫ M.sec =
    (X.LA s).mask ((X.LA s).ge L.H) := by
  unfold DSeq.mask
  rw [Category.assoc]
  congr 1
  refine DSeq.ιCore_ext fun (x : L.tail.ι) => ?_
  rw [DSeq.ιCore_incl_assoc,DSeq.ιCore_incl,M.proj_col_assoc x,M.via_sec]

/-- Transport a tail operator, preserving the core. -/
def castTail (f : X.LA s ⟶ X.LA s) : L.Y ⟶ L.Y :=
  t L ≫ M.sec ≫ f ≫ M.proj + k L

section
variable (f g : X.LA s ⟶ X.LA s)

@[simp]
lemma castTail_id : castTail M (𝟙 _) = 𝟙 _ := by simp [castTail, tk]

@[reassoc (attr := simp)]
lemma t_castTail : t L ≫ castTail M f = t L ≫ M.sec ≫ f ≫ M.proj := by
  simp [castTail]

@[reassoc (attr := simp)]
lemma k_castTail : k L ≫ castTail M f = k L := by
  simp [castTail]

variable {f} (h : f.Allows L.H L.H)
include h

@[reassoc]
lemma castTail_t : castTail M f ≫ t L = t L ≫ M.sec ≫ f ≫ M.proj := by
  simpa [castTail] using ((M.sec_allows L.pos).comp (h.comp (M.proj_allows le_rfl))).mask_tail

@[reassoc]
lemma castTail_k : castTail M f ≫ k L = k L := by
  simpa [castTail] using ((M.sec_allows L.pos).comp (h.comp (M.proj_allows le_rfl))).mask_zero_cut

@[reassoc]
lemma castTail_t_sec : castTail M f ≫ t L ≫ M.sec = t L ≫ M.sec ≫ f := by
  rw [castTail_t_assoc M h, ← Category.assoc M.sec f]
  have hh := ((M.sec_allows L.pos).comp h)
  exact ((hh.mask_tail_assoc _).symm.trans (by rw [tail_proj_sec M]; exact hh.mask_tail))

@[reassoc]
lemma castTail_comp : castTail M f ≫ castTail M g = castTail M (f ≫ g) := by
  nth_rw 2 [castTail]
  rw [Preadditive.comp_add,castTail_k M h,castTail_t_sec_assoc M h,castTail]
  simp
end



lemma bd (d : ℤ) : (P.β.hom ≫ P.δ.inv).Allows d d :=
  (P.bh.comp P.di).allows (by simp)
lemma db (d : ℤ) : (P.δ.hom ≫ P.β.inv).Allows d d :=
  (P.dh.comp P.bi).allows (by simp)

lemma castTail_allows {d : ℤ} {f : X.LA s ⟶ X.LA s}
    (hd : L.H ≤ d) (h : f.Allows d d) : (castTail M f).Allows d d :=
  (((L.Y.mask_drop _).allows (by simp : (d:ℝ) ≤ d - 0)).comp
    ((M.sec_allows (L.pos.trans_le hd)).comp (h.comp (M.proj_allows hd)))).add
    ((L.Y.mask_drop _).allows (by simp))

/-- Betti quotient-comparison operator on the arithmetic coordinates. -/
def eta : L.Y ≅ L.Y where
  hom := castTail M (P.β.hom ≫ P.δ.inv)
  inv := castTail M (P.δ.hom ≫ P.β.inv)
  hom_inv_id := by rw [castTail_comp M _ (P.bd _)]; simp
  inv_hom_id := by rw [castTail_comp M _ (P.db _)]; simp


lemma eta_allows {d : ℤ} (hd : L.H ≤ d) : (P.eta M).hom.Allows d d :=
  castTail_allows M hd (P.bd _)
lemma eta_inv_allows {d : ℤ} (hd : L.H ≤ d) : (P.eta M).inv.Allows d d :=
  castTail_allows M hd (P.db _)

@[reassoc (attr := simp)]
lemma k_eta : k L ≫ (P.eta M).hom = k L := k_castTail ..
@[reassoc (attr := simp)]
lemma eta_k : (P.eta M).hom ≫ k L = k L := castTail_k M (P.bd _)
@[reassoc]
lemma t_eta : t L ≫ (P.eta M).hom = (P.eta M).hom ≫ t L :=
  (t_castTail ..).trans (castTail_t M (P.bd _)).symm

def incl := M.incl ≫ P.β.hom
def ret := P.β.inv ≫ M.ret
def proj := P.β.inv ≫ M.proj ≫ (P.eta M).hom
def sec := (P.eta M).inv ≫ M.sec ≫ P.β.hom

@[reassoc (attr := simp)]
lemma beta_proj : P.β.hom ≫ P.proj M = M.proj ≫ (P.eta M).hom := by simp [proj]
@[reassoc (attr := simp)]
lemma eta_sec : (P.eta M).hom ≫ P.sec M = M.sec ≫ P.β.hom := by simp [sec]

@[reassoc (attr := simp)]
lemma incl_proj : P.incl M ≫ P.proj M = 0 := by simp [incl]
@[reassoc (attr := simp)]
lemma incl_ret : P.incl M ≫ P.ret M = 𝟙 _ := by simp [incl,ret]
@[reassoc (attr := simp)]
lemma sec_proj : P.sec M ≫ P.proj M = 𝟙 _ := by simp [sec]


lemma total : P.ret M ≫ P.incl M + P.proj M ≫ P.sec M = 𝟙 _ := by
  unfold ret incl proj
  simpa using congrArg (P.β.inv ≫ · ≫ P.β.hom) M.total

abbrev splitting : Splitting (P.incl M) (P.proj M) :=
  ⟨P.ret M, P.sec M, P.incl_proj M, P.incl_ret M, P.sec_proj M, P.total M⟩

@[reassoc]
lemma k_sec : k L ≫ P.sec M = k L ≫ M.sec ≫ P.β.hom := by
  rw [← eta_sec,k_eta_assoc]

@[reassoc]
lemma t_sec : t L ≫ P.sec M = t L ≫ M.sec ≫ P.δ.hom := by
  rw [← cancel_epi (P.eta M).hom, ← t_eta_assoc, eta_sec]
  simp only [eta]
  rw [castTail_t_sec_assoc M (P.bd _)]
  simp

lemma sec_formula :
    P.sec M = t L ≫ M.sec ≫ P.δ.hom + k L ≫ M.sec ≫ P.β.hom := by
  rw [← t_sec,← k_sec,← Preadditive.add_comp,tk,Category.id_comp]

lemma sec_drop : (P.sec M).Drop L.H := by
  rw [sec_formula]
  exact (((L.Y.mask_drop _).comp (M.sec_drop.comp P.dh)).mono (by simp)).add
    (((L.Y.mask_drop _).comp (M.sec_drop.comp P.bh)).mono (by simp))

def inner := P.β.inv ≫ M.proj ≫ k L

@[reassoc]
lemma proj_k : P.proj M ≫ k L = P.inner M := by simp [proj,inner]

lemma proj_formula :
    P.proj M =
      ((𝟙 B - P.ret M ≫ P.incl M - P.inner M ≫ P.sec M) ≫ P.δ.inv ≫ M.proj) + P.inner M := by
  have e : 𝟙 B - P.ret M ≫ P.incl M - P.inner M ≫ P.sec M =
      P.proj M ≫ t L ≫ P.sec M := by
    rw [← P.total M, add_sub_cancel_left, ← proj_k, sub_eq_iff_eq_add,
      Category.assoc, ← Preadditive.comp_add, ← Preadditive.add_comp, tk, Category.id_comp]
  rw [e,t_sec,← proj_k]
  simp only [Category.assoc,Iso.hom_inv_id_assoc,M.sec_proj,Category.comp_id]
  rw [← Preadditive.comp_add,tk,Category.comp_id]

end Pass
end

variable [RankCat C] {T : TameSys C} [T.Law]
variable {I : Type} {u : I → ℝ} {A B D : I → DSeq C} {r : Regime}

/-- RWt at zero delay, basic label, for literal arrows. -/
abbrev ZeroLag (T : TameSys C) (r : Regime) (u : I → ℝ) (f : ∀ i, A i ⟶ B i) : Prop :=
  RWt T r u (fun _ => Label.basic) (fun i => (f i).mat)

namespace ZeroLag
variable {f f' : ∀ i, A i ⟶ B i} {g : ∀ i, B i ⟶ D i}

lemma id (h : RTame T u A) : ZeroLag T r u (fun i => 𝟙 (A i)) := RWt.id h

lemma add (hf : ZeroLag T r u f) (hf' : ZeroLag T r u f') :
    ZeroLag T r u (fun i => f i + f' i) := RWt.add hf hf'

lemma sub (hf : ZeroLag T r u f) (hf' : ZeroLag T r u f') :
    ZeroLag T r u (fun i => f i - f' i) := RWt.sub hf hf'

lemma up (hf : ZeroLag T .L u f) : ZeroLag T r u f := hf.relax r.L_le

lemma upgrade_H (hf : ZeroLag T .G u f) (p : ∀ i y, (B i).d y ≤ 0) :
    ZeroLag T .H u f := RWt.upgrade_H hf p


lemma comp [T.RankComplete] (hf : ZeroLag T r u f) (hg : ZeroLag T r u g) :
    ZeroLag T r u (fun i => f i ≫ g i) := by
  have e : Label.basic * Label.basic = Label.basic := by ext <;> simp
  simpa only [e,ZeroLag,DSeq.mat_comp] using RWt.comp hf hg (.const ..) (.const ..)

omit [T.Law] in
lemma congr (hf : ZeroLag T r u f) (h : ∀ i, f i = f' i) : ZeroLag T r u f' :=
  (funext h) ▸ hf

lemma of_drop (hf : DSeq.Tame T u f) {p} (m : Poly u p) (d : ∀ i, (f i).Drop (p i)) :
    ZeroLag T .L u f := hf.rwt_drop m d

lemma mask (h : RTame T u A) (p : ∀ i, (A i).ι → Prop) :
    ZeroLag T r u (fun i => (A i).mask (p i)) :=
  (of_drop (.mask h p) (.const _ 0) (fun _ => DSeq.mask_drop ..)).up

end ZeroLag

namespace Pass

structure Cost (T : TameSys C) (u : I → ℝ) (P : ∀ i, Pass (A i) (B i)) : Prop where
  bh : ZeroLag T .L u (fun i => (P i).β.hom)
  bi : ZeroLag T .G u (fun i => (P i).β.inv)
  dh : ZeroLag T .L u (fun i => (P i).δ.hom)
  di : ZeroLag T .L u (fun i => (P i).δ.inv)


variable {X : I → Wide V C} {c : ∀ i, (X i).Coords} {s : I → Finset V} {a : I → Pole V}
variable {L : ∀ i, Layout (X i) (s i) (a i)}
variable {P : ∀ i, Pass ((X i).LA (s i)) (B i)}

structure Docked (T : TameSys C) (u : I → ℝ)
    (M : ∀ i, Content (c i) (L i)) (P : ∀ i, Pass ((X i).LA (s i)) (B i)) : Prop
    extends Cost T u P where
  i : ZeroLag T .L u (fun k => (M k).incl)
  r : ZeroLag T .L u (fun k => (M k).ret)
  p : ZeroLag T .L u (fun k => (M k).proj)
  s : ZeroLag T .L u (fun k => (M k).sec)

lemma Cost.docked (h : Cost T u P) {M : ∀ i, Model (c i) (s i) (a i)}
    {ht : V → ℝ} (m : Model.Tame T ht u M) (w : Poly u fun i => (M i).H) :
    Docked T u (fun i => (M i).toContent) P where
  toCost := h
  i := .of_drop m.incl w (fun _ => Content.incl_drop ..)
  r := .of_drop m.ret w (fun _ => Content.ret_drop ..)
  p := .of_drop m.proj w (fun _ => Content.proj_drop ..)
  s := .of_drop m.sec w (fun _ => Content.sec_drop ..)


namespace Docked
variable {M : ∀ i, Content (c i) (L i)}
variable (h : Docked T u M P)
include h

lemma tail : ZeroLag T r u (fun i => t (L i)) := .mask h.s.source _
lemma head : ZeroLag T r u (fun i => k (L i)) := .mask h.s.source _

variable [T.RankComplete]

lemma eta : ZeroLag T .L u (fun i => ((P i).eta (M i)).hom) :=
  (h.tail.comp (h.s.comp ((h.bh.comp h.di).comp h.p))).add h.head

lemma eta_inv : ZeroLag T .G u (fun i => ((P i).eta (M i)).inv) :=
  (h.tail.comp (h.s.up.comp ((h.dh.up.comp h.bi).comp h.p.up))).add h.head

lemma incl : ZeroLag T .L u (fun i => (P i).incl (M i)) := h.i.comp h.bh

lemma ret : ZeroLag T .H u (fun i => (P i).ret (M i)) :=
  (h.bi.comp h.r.up).upgrade_H (fun i => (L i).Γ_nonpos)

lemma sec : ZeroLag T .L u (fun i => (P i).sec (M i)) :=
  ((h.tail.comp (h.s.comp h.dh)).add (h.head.comp (h.s.comp h.bh))).congr
    (fun _ => (sec_formula ..).symm)


lemma inner : ZeroLag T .H u (fun i => (P i).inner (M i)) := by
  let p := fun i => (L i).Y.lt (L i).H
  have inc := ZeroLag.of_drop (.incl h.s.source p) (.const _ 0) (fun _ => DSeq.incl_drop ..)
  have pro := ZeroLag.of_drop (.proj h.s.source p) (.const _ 0) (fun _ => DSeq.proj_drop ..)
  refine (((h.bi.comp (h.p.up.comp pro.up)).upgrade_H ?_).comp inc.up).congr ?_
  · intro i
    rintro ⟨(_|x),hy⟩
    · exact le_rfl
    · exact (hy.not_ge x.2).elim
  · intro i
    simp only [Category.assoc]
    rfl

lemma proj : ZeroLag T .H u (fun i => (P i).proj (M i)) :=
  ((((ZeroLag.id h.ret.source).sub (h.ret.comp h.incl.up)).sub
    (h.inner.comp h.sec.up)).comp (h.di.up.comp h.p.up)).add h.inner |>.congr
      (fun _ => (proj_formula ..).symm)

end Docked
end Pass
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Docks
