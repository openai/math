module
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Portfolio
public import OAI.NumberTheory.BSD.RADCOM.C10.Letter.Arrow
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.TenSheet
import OAI.NumberTheory.BSD.RADCOM.C10.Bank.Wires
import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Lift
import OAI.NumberTheory.BSD.RADCOM.C10.PP.Ops
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Of
import OAI.NumberTheory.BSD.RADCOM.Cat.Weave.Group
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic

/-!
# Amplifying letters

Any fat arrow (tensor amplification) between slots induces a fat arrow
between letters, functorial up to isomorphism of amplifiers. This
amplification respects peel: after splitting a letter into halves, it
identifies with the tensor of the amplifications of the halves via
the corresponding splitting of the amplifier.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Fat
open Arr Ob Finset
attribute [local wt] src tgt f_iso Ob.letter_def

variable {S : Sheet} [S.Tensor] {X Y Z : S.Ob}

local notation "t[" X ":" I "]" => univ.ten fun _ : I => X
local notation "z[" X "," Y ":" I "]" => unzipTen univ (fun _ : I => X) (fun _ => Y)

section
variable (I : Type*) [Fintype I]

def words (u : Fat X Y) : Fat t[X:I] t[Y:I] where
  W := t[u.W:I]
  f := t[u.f:I] ⊚ z[X,u.W:I].inv
  f_on := by wt
  f_iso := by wt

@[local wt] theorem words_W (u : Fat X Y) : (u.words I).W = t[u.W:I] := rfl

theorem words_zip (u : Fat X Y) :
    (u.words I).f ⊚ z[X,u.W:I] = t[u.f:I] := by
  unfold words
  dsimp only
  rwₒ [comp_assoc,(iso_unzipTen ..).inv_comp,comp_id]

private theorem zip_nat {X X' Y Y' : S.Ob} {f g : S.Arr}
    (hf : f :ₒ X ⟶ X') (hg : g :ₒ Y ⟶ Y') :
    t[f:I] * t[g:I] ⊚ z[X,Y:I] =
      z[X',Y':I] ⊚ t[f*g:I] :=
  (unzipTen_nat_on (fun _ _ => hf) (fun _ _ => hg)).symm

private theorem zip_epi (X Y : S.Ob) : z[X,Y:I].Epi := by wt

omit [S.Tensor] in
private theorem id_on (X : S.Ob) : X.id :ₒ X ⟶ X := by wt

theorem Sim.words {u v : Fat X Y} (h : u.Sim v) :
    (u.words I).Sim (v.words I) := by
  obtain ⟨i,hi,ii,e⟩ := h
  refine ⟨t[i:I], by wt, by wt, ?_⟩
  apply (zip_epi I X u.W).cancel (by wt) (by wt)
  rwₒ [comp_assoc,id_ten,zip_nat I (id_on X) hi,
    ← comp_assoc,words_zip,words_zip,ten_comp_ten,e]

theorem words_refl (X : S.Ob) : (refl X).words I = refl t[X:I] := by
  apply Fat.ext
  · simp [words_W,refl_W]
  · apply (zip_epi I X (refl X).W).cancel (by wt) ?_
    · rw [words_zip,refl_f,refl_f,refl_W,unzipTen_one_right]
      rwₒ [id_comp,id_ten]
    · rw [refl_f,refl_W]
      wt

theorem words_trans (u : Fat X Y) (v : Fat Y Z) :
    ((u.trans v).words I).Sim ((u.words I).trans (v.words I)) := by
  refine ⟨z[u.W,v.W:I], by rw [trans_W,words_W,trans_W]; wt, by wt, ?_⟩
  rw [trans_f]
  apply (zip_epi I X (u.trans v).W).cancel ?_ (by wt)
  · rwₒ [words_zip,trans_f,trans_W,comp_assoc,← unzipTen_assoc,
      words_W,comp_assoc,← comp_assoc _ (z[X,u.W:I]*_), ← comp_mul_id,words_zip,
      id_ten, zip_nat I u.f_on (id_on v.W), ← comp_assoc, words_zip,ten_comp_ten]
  · rw [trans_W]
    wt

theorem words_split (u : Fat X Y) {J K : Type*} [Fintype J] [Fintype K]
    (e : I ⊕ J ≃ K) :
    splitTen (fun _ => Y) e ⊚ (u.words K).f =
      (u.words I).f * (u.words J).f ⊚ interchange t[X:I] t[X:J] t[u.W:I] t[u.W:J] ⊚
        splitTen (fun _ => X) e * splitTen (fun _ => u.W) e := by
  apply (zip_epi K X u.W).cancel (by wt) (by wt)
  rwₒ [comp_assoc,words_zip,splitTen_nat_on e (fun _ => u.f_on),
    comp_assoc,comp_assoc,← unzipTen_splitTen,
    ← comp_assoc (interchange ..),interchange_interchange,id_comp,
    ← comp_assoc,← comp_mul_comp, words_zip,words_zip]

end

def slide (X U W : S.Ob) : S.Arr := X.id * U.swap W

@[wt] theorem src_slide (X U W : S.Ob) :
    (slide X U W).src = X * U * W := by unfold slide; wt
@[wt] theorem tgt_slide (X U W : S.Ob) :
    (slide X U W).tgt = X * W * U := by unfold slide; wt
@[wt] theorem iso_slide (X U W : S.Ob) :
    (slide X U W).Iso := by unfold slide; wt

theorem slide_nat {X' U U' W W' : S.Ob} {f g h : S.Arr}
    (hf : f :ₒ X ⟶ X') (hg : g :ₒ U ⟶ U') (hh : h :ₒ W ⟶ W') :
    slide X' U' W' ⊚ f * g * h =
      f * h * g ⊚ slide X U W := by
  unfold slide
  rwₒ [mul_assoc,mul_assoc,← comp_mul_comp,← comp_mul_comp,id_comp,comp_id,
    swap_nat_on hg hh]

theorem slide_last (X U W V : S.Ob) :
    slide X U (W * V) = slide (X * W) U V ⊚ slide X U W * V.id := by
  unfold slide
  rwₒ [swap_mul_right,id_mul_comp,← mul_assoc,← mul_assoc,← id_mul]

def whisk (u : Fat X Y) (U : S.Ob) : Fat (X * U) (Y * U) where
  W := u.W
  f := u.f * U.id ⊚ slide X U u.W
  f_on := by wt
  f_iso := by wt

@[local wt] theorem whisk_W (u : Fat X Y) (U : S.Ob) : (u.whisk U).W = u.W := rfl

theorem whisk_f (u : Fat X Y) (U : S.Ob) :
    (u.whisk U).f = u.f * U.id ⊚ slide X U u.W := rfl

theorem whisk_refl (X U : S.Ob) : (refl X).whisk U = refl (X * U) := by
  apply Fat.ext
  · rfl
  · rwₒ [whisk_f,refl_W,refl_f,refl_f,slide,swap_one_right,← id_mul,comp_id]

theorem whisk_trans (u : Fat X Y) (v : Fat Y Z) (U : S.Ob) :
    (u.trans v).whisk U = (u.whisk U).trans (v.whisk U) := by
  apply Fat.ext
  · rfl
  · rwₒ [trans_f,whisk_W,whisk_f,whisk_f,whisk_f,trans_W,trans_f,slide_last,
      comp_mul_id,comp_assoc,comp_assoc]
    rwₒ [comp_mul_id,← comp_assoc (slide Y ..),
      slide_nat u.f_on (id_on U) (id_on v.W),comp_assoc]

theorem Sim.whisk {u v : Fat X Y} (h : u.Sim v) (U : S.Ob) :
    (u.whisk U).Sim (v.whisk U) := by
  obtain ⟨i,hi,ii,e⟩ := h
  refine ⟨i,by wt,ii,?_⟩
  rwₒ [whisk_f,whisk_f,id_mul,comp_assoc,slide_nat (id_on X) (id_on U) hi,
    ← comp_assoc,← comp_mul_id,e]

theorem whisk_nat (u : Fat X Y) {U V : S.Ob} {f : S.Arr} (hf : f :ₒ U ⟶ V) :
    (u.whisk V).f ⊚ X.id * f * u.W.id = Y.id * f ⊚ (u.whisk U).f := by
  rwₒ [whisk_f,whisk_f,comp_assoc,slide_nat (id_on X) hf (id_on u.W),
    ← comp_assoc, ← id_mul, ← comp_mul_comp,comp_id,id_comp,
    ← comp_assoc, ← comp_mul_comp,id_comp,comp_id]

private theorem interchange_slide (A B U V R T : S.Ob) :
    interchange (A*R) (B*T) U V ⊚ interchange A B R T * (U*V).id ⊚
      slide (A*B) (U*V) (R*T) =
    slide A U R * slide B V T ⊚ interchange (A*U) (B*V) R T ⊚
      interchange A B U V * (R*T).id := by
  unfold slide
  rwₒ [← comp_assoc,interchange_three_rows,comp_assoc,← id_mul_comp,
    interchange_swap_rows,id_mul_comp,id_mul,← comp_assoc,
    interchange_nat_on (id_on A) (id_on B) (swap_on U R) (swap_on V T),
    comp_assoc,← id_mul,← interchange_three_rows]

section
variable (I : Type*) [Fintype I]

def letter (u : Fat X Y) (U : S.Ob) : Fat (X.letter I U) (Y.letter I U) :=
  (u.words I).whisk U

@[local wt] theorem letter_W (u : Fat X Y) (U : S.Ob) : (u.letter I U).W = t[u.W:I] := rfl

theorem letter_f (u : Fat X Y) (U : S.Ob) :
    (u.letter I U).f = (u.words I).f * U.id ⊚ slide t[X:I] U t[u.W:I] := rfl

theorem letter_refl (X U : S.Ob) : (refl X).letter I U = refl (X.letter I U) := by
  unfold letter; rw [words_refl,whisk_refl]; rfl

theorem letter_trans (u : Fat X Y) (v : Fat Y Z) (U : S.Ob) :
    ((u.trans v).letter I U).Sim ((u.letter I U).trans (v.letter I U)) := by
  unfold letter
  have h := (words_trans I u v).whisk U
  rw [whisk_trans] at h
  exact h

theorem Sim.letter {u v : Fat X Y} (h : u.Sim v) (U : S.Ob) :
    (u.letter I U).Sim (v.letter I U) :=
  (h.words I).whisk U

theorem letter_withCoeff (u : Fat X Y) {U V : S.Ob} {f : S.Arr} (hf : f :ₒ U ⟶ V) :
    (u.letter I V).f ⊚ X.withCoeff I f * t[u.W:I].id =
      Y.withCoeff I f ⊚ (u.letter I U).f :=
  whisk_nat (u.words I) hf

end

attribute [local wt] words_W letter_W

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

theorem letter_peel (u : Fat X Y) (e : I ⊕ J ≃ K) (U V : S.Ob) :
    Y.peel e U V ⊚ (u.letter K (U*V)).f =
      (u.letter I U).f * (u.letter J V).f ⊚
        interchange (X.letter I U) (X.letter J V) t[u.W:I] t[u.W:J] ⊚
          X.peel e U V * splitTen (fun _ => u.W) e := by
  have hi : (u.words I).f :ₒ t[X:I] * t[u.W:I] ⟶ t[Y:I] := by wt
  have hj : (u.words J).f :ₒ t[X:J] * t[u.W:J] ⟶ t[Y:J] := by wt
  have hx : splitTen (fun _ => X) e :ₒ t[X:K] ⟶ t[X:I] * t[X:J] := by wt
  have hw : splitTen (fun _ => u.W) e :ₒ t[u.W:K] ⟶ t[u.W:I] * t[u.W:J] := by wt
  rwₒ [peel_eq,letter_f,comp_assoc,← comp_assoc _ ((u.words K).f * _),
    ← comp_mul_id, words_split, comp_mul_id, comp_mul_id, comp_assoc, comp_assoc,
    ← slide_nat hx (id_on (U*V)) hw,
    ← comp_assoc, id_mul U V, interchange_nat_on hi hj (id_on U) (id_on V)]
  rwₒ [← id_mul U V, comp_assoc, ← comp_assoc (_ * (U*V).id) (slide ..),
    ← comp_assoc (interchange ..), interchange_slide, comp_assoc,
    ← comp_assoc, ← comp_mul_comp, ← letter_f, ← letter_f,
    comp_assoc, ← comp_mul_comp, id_comp, ← peel_eq]
  rfl

/-- Cylinder amplification. -/
def fromPeel (X : S.Ob) (e : I ⊕ J ≃ K) (U V : S.Ob) :
    Fat (X.letter I U) (X.letter K (U*V)) where
  W := X.letter J V
  f := (X.peel e U V).inv
  f_on := by wt
  f_iso := by wt

/-- Amplification commutes with cylinders up to isomorphism of amplifiers. -/
theorem fromPeel_letter_sim (u : Fat X Y) (e : I ⊕ J ≃ K) (U V : S.Ob) :
    ((fromPeel X e U V).trans (u.letter K (U*V))).Sim
      ((u.letter I U).trans (fromPeel Y e U V)) := by
  refine ⟨t[u.W:I].id * (u.letter J V).f ⊚
    (X.letter J V).swap t[u.W:I] * t[u.W:J].id ⊚
    (X.letter J V).id * splitTen (fun _ => u.W) e, ?_, by wt, ?_⟩
  · simp only [trans_W,fromPeel]
    wt
  rw [trans_f,trans_f,letter_W]
  dsimp only [fromPeel]
  apply (iso_peel Y e U V).mono.cancel (by wt) (by wt)
  symm
  rwₒ [← comp_assoc,letter_peel,comp_assoc,comp_assoc,← comp_mul_comp,
      (iso_peel ..).comp_inv,comp_id, tgt_peel]
  symm
  rwₒ [comp_assoc,← comp_assoc (Y.peel ..), (iso_peel ..).comp_inv,id_comp,
    id_mul_comp,id_mul_comp,← comp_assoc,← mul_assoc,← comp_mul_comp,
    ← id_mul,comp_id,id_comp,interchange,← mul_assoc,← mul_assoc,← id_mul]

end OAI.NumberTheory.BSD.RADCOM.Sheet.Fat
end

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet Arr Ob Finset

namespace Bank

attribute [local wt] Fat.src Fat.tgt Fat.f_iso Fat.letter_W Ob.letter_def

variable {s : Kit} {Ω : Samples} {g g' : Prog s Ω}
  {C D E : Type} [Fintype C] [Fintype D] [Fintype E] {Y Z : s.N.Ob}

def amp (g g' : Prog s Ω) (u : Fat g.Cf g'.Cf) (C : Type) [Fintype C] (Y : s.N.Ob) :
    (g.scale C Y).Amp (g'.scale C Y) where
  toFat := u.letter C Y
  r_eq := by
    have h := u.f_iso.rk_eq
    rw [u.src, u.tgt, s.rk_mul] at h
    change g'.wt C = g.wt C * _
    rw [g'.wt_eq,g.wt_eq, ← h, mul_pow, Fat.letter_W,
      map_ten' rk s.rk_one s.rk_mul,ten_eq_prod,prod_const,card_univ,Nat.card_eq_fintype_card]

section
variable (u : Fat g.Cf g'.Cf) (e : g.geo.Ext g'.geo)

def step : Prog.Step g g' := ⟨e,amp g g' u⟩

theorem step_lift (T : g.Tpl C Y) :
    (step u e).lift T = (T.lift (e.pe.repeat C)).fat (u.letter C Y) := rfl

theorem image {f : s.N.Arr} (hf : f :ₒ Y ⟶ Z) (T : g.Tpl C Y) :
    (step u e).lift (g.image Z f T) = g'.image Z f ((step u e).lift T) := by
  simp only [Prog.image, step_lift, Term.fat,Fat.letter_W,Term.lift_map]
  rwₒ [Term.amp_map,Term.map_map,Term.map_map,u.letter_withCoeff C hf]

theorem preimage {f : s.N.Arr} (hf : f :ₒ Y ⟶ Z) (T : g.Tpl C Z) :
    (step u e).lift (g.preimage Y f T) = g'.preimage Y f ((step u e).lift T) := by
  simp only [Prog.preimage, step_lift, Term.fat,Fat.letter_W,Term.lift_comap]
  symm
  rwₒ [← Term.map_comap_of_epi (Term.comap ..) (u.letter C Y).f_on,Term.comap_comap,
    ← u.letter_withCoeff C hf,
    ← Term.comap_comap _ _ (u.letter C Z).f_on,Fat.letter_W,Fat.letter_W,
    Term.comap_map_of_mono,Term.amp_comap]

theorem exterior_eq (g : Prog s Ω) (C : Type) [Fintype C]
    {U} (h : U ≤ Y.full) :
    g.exterior C Y U = g.image Y (Y.incl U) (⊤ : g.Tpl C (Y.sub U)) := by
  rwₒ [Prog.exterior, Prog.image, ← Term.extCut_full,Term.map_extCut,
    withCoeff,map_full,im_mul,im_incl h,im_id]

theorem peel_eq (d : C ⊕ D ≃ E) (T : g.Tpl C Y) (Z : s.N.Ob) :
    g.peel d Z T =
      (T.lift (g.geo.P.repeatEmb (Function.Embedding.inl.trans d.toEmbedding))).fat
        (Fat.fromPeel g.Cf d Y Z) := rfl

theorem peel (d : C ⊕ D ≃ E) (Z : s.N.Ob) (T : g.Tpl C Y) :
    (step u e).lift (g.peel d Z T) = g'.peel d Z ((step u e).lift T) := by
  rw [peel_eq,peel_eq,step_lift,step_lift,Term.lift_fat,Term.lift_fat,
    Term.lift_lift,Term.lift_lift, ← Term.fat_trans, ← Term.fat_trans,
    Term.fat_eq _ (u.fromPeel_letter_sim d Y Z)]
  rfl

theorem castCoeff (h : Y = Z) (T : g.Tpl C Y) :
    (step u e).lift (g.castCoeff h T) = g'.castCoeff h ((step u e).lift T) := by
  subst Z; rfl

theorem amp_eq (T : g.Tpl C Y) (Z : s.N.Ob) :
    g.amp Z T = g.peel (Prog.withEmpty (Equiv.refl C)) Z T := by
  have inv_id (X : s.N.Ob) : X.id.inv = X.id := by
    have h := (iso_id X).comp_inv
    rwₒ [id_comp] at h
    exact h
  rw [Prog.peel,peel_empty_right _ _ (Equiv.refl C) (fun _ => rfl), rename_refl,
    inv_id,letter_empty (I := Empty)]
  change g.amp Z T = (Term.amp T Z).map _ (g.Cf.letter C (Y*Z)).id
  rw [Prog.amp,← Term.map_id ((Term.amp T Z).cast (g.Cf.letter_mul C Y Z).symm),Term.map_cast]

theorem natural : (step u e).Natural where
  exterior C _ Y U h := by
    rwₒ [exterior_eq _ _ h,exterior_eq _ _ h,image,step_lift,Term.lift_top,Term.fat_top]
  image h := image u e h
  preimage h := preimage u e h
  amp Z T := by rw [amp_eq,amp_eq,peel]
  rename d T := by rw [Prog.rename_eq_peel,Prog.rename_eq_peel,castCoeff,peel]
  peel d := peel u e d

end

section
variable {S : Sheet} [S.Tensor] {ι : Type*} [DecidableEq ι]
  {P : S.Weave ι} (gP : P.Good) {p q r : Finset ι}

def grow (h : p ≤ q) : Fat (P.obj p) (P.obj q) where
  W := P.obj (q \ p)
  f := P.mul p (q \ p)
  f_on := by simpa only [Finset.union_sdiff_of_subset h] using gP.mul_on p (q \ p)
  f_iso := gP.mul_iso disjoint_sdiff_self_right

theorem grow_refl (p) : (grow gP (le_refl p)).Sim (.refl _) := by
  symm
  refine ⟨P.unit,?_,gP.unit_iso,?_⟩
  · simp only [grow,Fat.refl_W,Finset.sdiff_self]
    exact gP.unit_on
  · simp only [grow,Finset.sdiff_self]
    exact gP.mul_unit p

theorem grow_trans (h : p ≤ q) (k : q ≤ r) :
    ((grow gP h).trans (grow gP k)).Sim (grow gP (h.trans k)) := by
  have d : Disjoint q (r \ q) := disjoint_sdiff_self_right
  have d' : Disjoint (q \ p) (r \ q) := d.mono_left sdiff_subset
  have union : q \ p ∪ r \ q = r \ p := by
    ext x
    simp only [mem_union,mem_sdiff]
    have h₁ : x ∈ p → x ∈ q := fun a => h a
    have h₂ : x ∈ q → x ∈ r := fun a => k a
    tauto
  refine ⟨P.mul (q \ p) (r \ q),?_,gP.mul_iso d',?_⟩
  · have t := gP.mul_on (q \ p) (r \ q)
    rw [union] at t
    exact t
  · have a := gP.assoc disjoint_sdiff_self_right (d.mono_left h) d'
    rw [union,Finset.union_sdiff_of_subset h] at a
    exact a.symm

end

/-- If one amplifier divides another, the amplification factors too. -/
theorem factor {M N P : Scale s} (u : M.Amp N) (v : M.Amp P) (k : Fat u.W v.W) :
    ∃ t : N.Amp P, (u.trans t).toFat.Sim v.toFat := by
  let f : Fat N.Y P.Y :=
    ⟨k.W, v.f ⊚ M.Y.id * k.f ⊚ u.f.inv * k.W.id, by wt, by wt⟩
  have h := k.f_iso.rk_eq
  rw [k.src,k.tgt,s.rk_mul] at h
  refine ⟨⟨f,?_⟩, k.f, k.f_on, k.f_iso, ?_⟩
  · rw [v.r_eq,u.r_eq,mul_assoc,← h]
  · rw [Scale.Amp.trans_toFat,Fat.trans_f]
    dsimp only [f]
    rwₒ [comp_assoc,comp_assoc,← comp_mul_id,u.f_iso.inv_comp,← id_mul,comp_id]

/-- One copy divides any nonempty word. -/
theorem divides (W : s.N.Ob) (C : Type) [Fintype C] [Nonempty C] :
    Nonempty (Fat W (univ.ten fun _ : C => W)) := by
  classical
  obtain ⟨c⟩ : Nonempty C := inferInstance
  have h : {c} ≤ (univ : Finset C) := subset_univ _
  let w := grow (Weave.of_good (fun _ => W)) h
  have a := Nonempty.intro w
  simpa using a

structure Tag (s : Kit) where
  obj : s.N.Ob
  pos : 0 < obj.rk
  stamp : ℕ

abbrev Idx (s : Kit) := Geo.Tower.Idx × Finset (Tag s)
abbrev bank (s : Kit) := Weave.of (@Tag.obj s)

open scoped Classical

def prog (t : Geo.Tower Ω) (i : Idx s) : Prog s Ω where
  geo := t.site i.1
  Cf := (bank s).obj i.2
  pos := by
    rw [bank,Weave.of_obj,map_ten' rk s.rk_one s.rk_mul,ten_eq_prod]
    exact Finset.prod_pos fun x _ => x.pos

def bankStep {p q : Finset (Tag s)} (h : p ≤ q) :
    Fat ((bank s).obj p) ((bank s).obj q) :=
  grow (Weave.of_good _) h

def portfolio (s : Kit) (t : Geo.Tower Ω) : Portfolio s Ω (Idx s) where
  prog := prog t
  step h := step (bankStep h.2) (t.ext h.1)

theorem fresh (p : Finset (Tag s)) (W : s.N.Ob) (pos : 0 < W.rk) :
    ∃ q, ∃ h : p ≤ q, (bankStep h).W = W := by
  let a : Tag s := ⟨W,pos,p.sup Tag.stamp + 1⟩
  have ha : a ∉ p := by
    intro h
    have m : p.sup Tag.stamp + 1 ≤ p.sup Tag.stamp := Finset.le_sup (f := Tag.stamp) h
    omega
  refine ⟨insert a p, Finset.subset_insert a p, ?_⟩
  have e : insert a p \ p = {a} := by
    ext x; simp
    exact ⟨fun h => h.1.resolve_right h.2, by rintro rfl; exact ⟨.inl rfl,ha⟩⟩
  simp only [bankStep,grow,e,Weave.of_obj, Finset.ten_singleton]
  rfl

theorem law (s : Kit) (t : Geo.Tower Ω) : (portfolio s t).Law where
  natural {i j} h := natural (g := prog t i) (g' := prog t j) (bankStep h.2) (t.ext h.1)
  refl {C _} _ _ a Y i := by
    constructor
    · exact congrArg (fun x => x.word a) (t.ext_refl i.1)
    · have h := (grow_refl (Weave.of_good Tag.obj) i.2).letter C Y
      rw [Fat.letter_refl] at h
      exact h
  trans {C _} _ _ a Y _ _ _ h k := by
    constructor
    · exact congrArg (fun x => x.word a) (t.ext_trans h.1 k.1)
    · exact (Fat.letter_trans C (bankStep h.2) (bankStep k.2) Y).symm.trans
        ((grow_trans (Weave.of_good Tag.obj) h.2 k.2).letter C Y)
  absorb {C _} _ _ _ a Y i R e := by
    obtain ⟨k,h,f,hf⟩ := t.absorb (i := i.1) (a := a) e.geo
    obtain ⟨q,u,d⟩ := fresh i.2 e.amp.W e.amp.pos
    let j : Idx s := (k,q)
    have hij : i ≤ j := ⟨h,u⟩
    let v := (((portfolio s t).step hij).ext a Y).amp
    have n : Nonempty (Fat e.amp.W v.W) := by
      change Nonempty (Fat e.amp.W (univ.ten fun _ : C => (bankStep u).W))
      rw [d]
      exact divides _ _
    obtain ⟨m⟩ := n
    obtain ⟨b,hb⟩ := factor e.amp v m
    exact ⟨j,hij,⟨f,b⟩,hf,hb⟩

theorem prog_ext {g g' : Prog s Ω} (h : g.geo = g'.geo) (k : g.Cf = g'.Cf) : g = g' := by
  have w : g.wt = g'.wt := by
    funext C
    rw [g.wt_eq,g'.wt_eq,k]
  cases g; cases g'; cases h; cases k; cases w; rfl

end Bank

open Bank in
/-- Geometry towers plus a universal amplifier bank. -/
public theorem hasPortfolios [Geo.HasTowers] : HasPortfolios where
  exists_portfolios s := by
    classical
    refine ⟨Idx s,inferInstance,inferInstance,inferInstance,?_⟩
    intro Ω g
    obtain ⟨t,h⟩ := Geo.HasTowers.exists_tower g.geo
    let a : Tag s := ⟨g.Cf,g.pos,0⟩
    refine ⟨portfolio s t,law s t,(⊥,{a}),prog_ext h ?_⟩
    change (bank s).obj {a} = g.Cf
    rw [bank,Weave.of_obj,Finset.ten_singleton]

end OAI.NumberTheory.BSD.RADCOM.C10
