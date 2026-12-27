module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Impl.Guard
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.CRT


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Impl
open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject
open Category Preadditive

variable {ι T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* C] [Abelian C] {S : Scene ι T}

open QSlot
variable {H X Y Z : T ⥤ C} {p q r : Cut T} {ps : List (Cut T)}

lemma le_sum (h : p ∈ ps) : p ≤ ps.sum := by
  induction ps with
  | nil => cases h
  | cons q ps ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl|h
    · exact self_le_add_right _ _
    exact (ih h).trans le_add_self

omit [Abelian C] in
lemma reg_sum (h : ∀ p ∈ ps, Reg X p) : Reg X ps.sum := by
  induction ps with
  | nil => exact reg_zero X
  | cons p ps ih =>
    rw [List.sum_cons]
    exact (h _ (.head ..)).add (ih (fun _ h' => h _ (.tail _ h')))

lemma regular_sum (h : Regular X ps) : Reg X ps.sum :=
  reg_sum fun _ => h.reg

lemma head_tail (h : Regular X (p :: ps)) : Regular (QSlot X [p]) ps :=
  h.qslot List.perm_append_comm.subperm

lemma shrink_shrink (X : T ⥤ C) (h : q ≤ p) (k : r ≤ q) :
    shrink X h ≫ shrink X k = shrink X (k.trans h) :=
  res_comp X _ _ _ _ _

lemma joint (h : Regular X ps) {f g : H ⟶ QSlot X [ps.sum]}
    (eq : ∀ p (hp : p ∈ ps), f ≫ shrink X (le_sum hp) = g ≫ shrink X (le_sum hp)) :
    f = g := by
  induction ps with
  | nil =>
    have k := killed X (ps := [[].sum]) (.head ..)
    ext t
    rw [← comp_id (f.app t), ← comp_id (g.app t),
      ← (QSlot _ _).map_id t, k.eq_zero _ (by simp), comp_zero, comp_zero]
  | cons p ps ih =>
    apply (isPullback_shrink X (regular_sum (head_tail h))).hom_ext (eq _ (.head ..))
    refine ih h.tail ?_
    intro q hq
    rw [assoc, assoc, shrink_shrink]
    exact eq q (.tail _ hq)

abbrev fst (X : T ⥤ C) (p q : Cut T) : QSlot X [p] ⟶ QSlot X [q,p] :=
  res X _ _ (killed_of_subset _ (by simp))
abbrev snd (X : T ⥤ C) (p q : Cut T) : QSlot X [q] ⟶ QSlot X [q,p] :=
  res X _ _ (killed_of_subset _ (by simp))

lemma fst_shrink (X : T ⥤ C) (p : Cut T) (h : r ≤ q) :
    fst X p q ≫ shrink (QSlot X [p]) h = fst X p r := by
  unfold fst
  rw [res_cons_pi, res_cons_pi]
  exact π_res _ _ _ _

lemma snd_shrink (X : T ⥤ C) (p : Cut T) (h : r ≤ q) :
    snd X p q ≫ shrink (QSlot X [p]) h = shrink X h ≫ snd X p r := by
  unfold snd shrink
  erw [← cancel_epi (π X [q]), π_res_assoc, π_res_assoc, π_res,
    ← π_res X [p] _ (killed_of_subset _ (by simp)), assoc]
  exact (whisker_eq _ (fst_shrink X p h)).trans (π_res _ _ _ _)

lemma glue {ls : List ι} {c : ι → Cut T} (h : Regular X (ls.map c))
    (f : ∀ i, i ∈ ls → (H ⟶ QSlot X [c i]))
    (eq : ∀ i hi j hj, f i hi ≫ fst X _ (c j) = f j hj ≫ snd X (c i) _) :
    ∃ g : H ⟶ QSlot X [(ls.map c).sum],
      ∀ i hi, g ≫ shrink X (le_sum (List.mem_map_of_mem hi)) = f i hi := by
  induction ls with
  | nil => exact ⟨0, by simp⟩
  | cons i ls ih =>
    have h' := head_tail h
    obtain ⟨g, fac⟩ := ih h.tail (fun j hj => f j (.tail _ hj)) (fun _ _ _ _ => eq ..)
    have e : f i (.head ..) ≫ fst X _ (ls.map c).sum = g ≫ snd X (c i) _ := by
      apply joint h'
      intro q hq
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
      erw [assoc, assoc, fst_shrink, snd_shrink, ← assoc, fac _ hj]
      exact eq ..
    obtain ⟨a,a₁,a₂⟩ := (isPullback_shrink X (regular_sum h')).exists_lift _ _ e
    refine ⟨a, fun j hj => ?_⟩
    rcases List.mem_cons.mp hj with rfl | h
    · exact a₁
    · rw [← fac _ h, ← a₂, assoc, shrink_shrink]

      rfl

section
omit [Abelian C]
attribute [local instance_reducible] tw Sat.translate

@[reassoc]
lemma in_nat (f : X ⟶ Y) (p : Cut T) :
    inMul X p ≫ f = twMap f _ ≫ inMul Y p := by
  ext
  exact f.naturality _

@[reassoc]
lemma out_nat (f : X ⟶ Y) (p : Cut T) :
    outMul X p ≫ twMap f _ = f ≫ outMul Y p := by
  ext
  exact f.naturality _

lemma twMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : T) :
    twMap (f ≫ g) x = twMap f x ≫ twMap g x := rfl

def turn (X : T ⥤ C) {a b : T} (h : a + b = 0) :
    tw (tw X b) a ≅ X :=
  NatIso.ofComponents (fun t => X.mapIso (eqToIso <| show t+a+b=t from by rw [add_assoc, h, add_zero])) <| by
    intros; change X.map _ ≫ X.map _ = X.map _ ≫ X.map _
    rw [← X.map_comp, ← X.map_comp]; rfl

@[reassoc]
lemma turn_in (X : T ⥤ C) (p : Cut T) :
    (turn X (add_neg_cancel (p : T))).inv ≫ twMap (inMul X p) _ = outMul X p := by
  ext
  exact (X.map_comp _ _).symm

@[reassoc]
lemma in_turn (X : T ⥤ C) (p : Cut T) :
    inMul X p ≫ (turn X (add_neg_cancel (p : T))).inv = outMul (tw X (-(p : T))) p := by
  ext
  exact (X.map_comp _ _).symm

@[reassoc]
lemma out_turn (X : T ⥤ C) (p : Cut T) :
    twMap (outMul X p) _ ≫ (turn X (neg_add_cancel (p : T))).hom = inMul X p := by
  ext
  exact (X.map_comp _ _).symm

@[reassoc]
lemma turn_out (X : T ⥤ C) (p : Cut T) :
    (turn X (neg_add_cancel (p : T))).hom ≫ outMul X p = inMul (tw X p) p := by
  ext
  exact (X.map_comp _ _).symm

end
lemma cancel_in (h : Reg Y p) {f g : X ⟶ Y}
    (e : inMul X p ≫ f = inMul X p ≫ g) : f = g := by
  have : Mono (outMul Y p) :=
    (NatTrans.mono_iff_mono_app _).mpr fun _ => h.mono_map _ le_rfl
  rw [← cancel_mono (outMul Y p), ← out_nat, ← out_nat, ← turn_in,
    assoc, ← twMap_comp, e, twMap_comp, assoc]

lemma ses_in (h : Reg X p) :
    IsSES (inMul X p) (π X [p]) :=
  .of_app fun t => h.ses_app' (neg_add_cancel_right t (p : T)).le
    (neg_add_cancel_right _ _).ge

lemma ses_tw {f : X ⟶ Y} {g : Y ⟶ Z} (s : IsSES f g) (x : T) :
    IsSES (twMap f x) (twMap g x) :=
  .of_app fun t => s.app (t + x)

lemma twMap_zero (x : T) : twMap (0 : X ⟶ Y) x = 0 := rfl

lemma divide (h : Regular Y ps) (f : X ⟶ Y) (hf : ∀ p ∈ ps, map [p] f = 0) :
    ∃ g, g ≫ inMul Y ps.sum = f := by
  have z : f ≫ π Y [ps.sum] = 0 := by
    refine joint h (fun p hp => ?_)
    unfold shrink
    rw [assoc, π_res, ← π_map, hf p hp, comp_zero, zero_comp]
  exact ⟨_, (ses_in (regular_sum h)).lift_f _ z⟩

lemma divide' (h : Regular Y ps) (f : tw X (-(ps.sum : T)) ⟶ Y)
    (hf : ∀ p ∈ ps, map [p] f = 0) :
    ∃ g, inMul X ps.sum ≫ g = f := by
  obtain ⟨g,rfl⟩ := divide h f hf
  refine ⟨(turn X (add_neg_cancel _)).inv ≫ twMap g ps.sum ≫ (turn Y (add_neg_cancel _)).hom, ?_⟩
  rw [in_turn_assoc, out_nat_assoc, ← in_turn, assoc, Iso.inv_hom_id, comp_id]

lemma map_add' (ps : List (Cut T)) (f g : X ⟶ Y) :
    map ps (f + g) = map ps f + map ps g := by
  simp [← cancel_epi (π X ps)]

lemma map_sub' (ps : List (Cut T)) (f g : X ⟶ Y) :
    map ps (f - g) = map ps f - map ps g := by
  rw [← cancel_epi (π X ps)]; simp

lemma map_in (X : T ⥤ C) (h : q ≤ p) :
    map [q] (inMul X p) = 0 := by
  rw [← cancel_epi (π _ [q]), π_map, comp_zero, in_nat]
  have z : inMul (QSlot X [q]) p = 0 := by
    ext
    exact ((killed X (ps := [q]) (.head ..)).mono h).eq_zero _ (neg_add_cancel_right _ _).le
  rw [z, comp_zero]

lemma map_out (X : T ⥤ C) (h : q ≤ p) :
    map [q] (outMul X p) = 0 := by
  rw [← (turn X (neg_add_cancel (p : T))).inv_hom_id_assoc (outMul X p),
    turn_out, QSlot.map_comp, map_in _ h, comp_zero]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Impl
