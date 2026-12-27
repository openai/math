module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.PairDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Impl.CRT

/-!
# Universality of shapes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Impl
open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject
open Category Preadditive

variable {ι T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* C] [Abelian C] {S : Scene ι T}

open QSlot
section
variable {E H X Y Z : T ⥤ C} {d : Cut T} {ps : List (Cut T)}

section Positive

variable {s : E ⟶ H} {t : E ⟶ X}

lemma p_cart (P : PShape d s t) (r : Reg X d) :
    ∃ q, IsPullback s t q (π X [d]) := by
  have := P.ses.epi
  have z : P.gr ≫ t ≫ π X [d] = 0 := by rw [P.comm_assoc, (ses_in r).zero]
  exact ⟨_, isPullback_of_same_kernel P.ses.toExactPair (ses_in r) P.comm (P.ses.g_desc _ z)⟩

lemma p_ext (P : PShape d s t) (r : Reg X d) {f g : Y ⟶ E}
    (u : f ≫ s = g ≫ s) (v : f ≫ t = g ≫ t) : f = g :=
  (p_cart P r).choose_spec.hom_ext u v

lemma p_lift (P : PShape ps.sum s t) (r : Regular X ps) (a : Y ⟶ H) (b : Y ⟶ X)
    (h : ∀ p ∈ ps, ∃ u, map [p] s ≫ u = map [p] t ∧ map [p] a ≫ u = map [p] b) :
    ∃ f, f ≫ s = a ∧ f ≫ t = b := by
  have := P.ses.epi
  obtain ⟨q,c⟩ := p_cart P (regular_sum r)
  apply c.exists_lift
  refine joint r ?_
  intro p hp
  obtain ⟨u,st,ab⟩ := h p hp
  unfold shrink
  rw [assoc, assoc, π_res, ← π_map, ← ab, π_map_assoc]
  congr 1
  rw [← cancel_epi s, c.w_assoc, π_res, ← π_map_assoc, st, π_map]

end Positive

section Negative

variable {s : H ⟶ E} {t : X ⟶ E}

lemma split_mul (P : NShape d s t) :
    ∃ u v, u ≫ s + v ≫ t = inMul E d ∧
      twMap s _ ≫ u = inMul H d ∧ twMap s _ ≫ v = 0 ∧
      twMap t _ ≫ u = 0 ∧ twMap t _ ≫ v = inMul X d := by
  have := P.ses.mono
  let v := twMap P.gr _ ≫ (turn X (neg_add_cancel _)).hom
  have sv : twMap s _ ≫ v = 0 := by
    rw [← assoc, ← twMap_comp, P.ses.zero, twMap_zero, zero_comp]
  have tv : twMap t _ ≫ v = inMul X d := by
    rw [← assoc, ← twMap_comp, P.comm, out_turn]
  have z : (inMul E d - v ≫ t) ≫ P.gr = 0 := by
    rw [sub_comp, in_nat, assoc, P.comm, assoc, turn_out, sub_self]
  refine ⟨P.ses.lift _ z, v, ?_, ?_, sv, ?_, tv⟩
  · rw [P.ses.lift_f, sub_add_cancel]
  · rw [← cancel_mono s, assoc, P.ses.lift_f, comp_sub, ← assoc _ v,
      sv, zero_comp, sub_zero, in_nat]
  · rw [← cancel_mono s, assoc, P.ses.lift_f, comp_sub, ← assoc _ v,
      tv, in_nat, sub_self, zero_comp]

lemma n_ext (P : NShape d s t) (r : Reg Y d) {f g : E ⟶ Y}
    (a : s ≫ f = s ≫ g) (b : t ≫ f = t ≫ g) : f = g := by
  obtain ⟨_,_,h,_⟩ := split_mul P
  apply cancel_in r
  rw [← h]; simp [a,b]

lemma n_desc (P : NShape ps.sum s t) (rx : Regular X ps) (ry : Regular Y ps)
    (a : H ⟶ Y) (b : X ⟶ Y)
    (h : ∀ p ∈ ps, ∃ q, q ≫ map [p] s = map [p] t ∧ q ≫ map [p] a = map [p] b) :
    ∃ f, s ≫ f = a ∧ t ≫ f = b := by
  obtain ⟨u,v,m,su,sv,tu,tv⟩ := split_mul P
  have z : ∀ p ∈ ps, map [p] (u ≫ a + v ≫ b) = 0 := by
    intro p hp
    obtain ⟨q,st,ab⟩ := h p hp
    have := ((reg_tw (rx.reg hp) _).map_ses P.ses).mono
    have nul : map [p] u + map [p] v ≫ q = 0 := by
      rw [← cancel_mono (map [p] s), add_comp, assoc, st,
        ← QSlot.map_comp, ← QSlot.map_comp, ← map_add', m, map_in _ (le_sum hp), zero_comp]
    rw [map_add', QSlot.map_comp, QSlot.map_comp, ← ab, ← assoc, ← add_comp, nul, zero_comp]
  obtain ⟨f,e⟩ := divide' ry _ z
  refine ⟨f, cancel_in (regular_sum ry) ?_, cancel_in (regular_sum ry) ?_⟩
  · rw [in_nat_assoc, e, comp_add, ← assoc _ u, ← assoc _ v, su, sv, zero_comp, add_zero]
  · rw [in_nat_assoc, e, comp_add, ← assoc _ u, ← assoc _ v, tu, tv, zero_comp, zero_add]

end Negative

lemma ses_pre {A B D Z : C} {f : A ⟶ B} {g : B ⟶ D}
    (h : IsSES f g) (e : Z ≅ A) : IsSES (e.hom ≫ f) g :=
  h.of_iso e.symm (.refl _) (.refl _) (by simp) (by simp)
lemma ses_post {A B D Z : C} {f : A ⟶ B} {g : B ⟶ D}
    (h : IsSES f g) (e : D ≅ Z) : IsSES f (g ≫ e.hom) :=
  h.of_iso (.refl _) (.refl _) e (by simp) (by simp)

def p_res {s : E ⟶ H} {t : E ⟶ X} (P : PShape d s t) (r : Regular H ps) :
    PShape d (map ps s) (map ps t) := by
  have q := tw_quot (π_isQuotient X ps) (-(d : T))
  refine ⟨_, ses_pre (r.ses P.ses) (q.iso (π_isQuotient _ _)), ?_⟩
  have := q.epi
  rw [assoc, ← QSlot.map_comp, P.comm, ← cancel_epi (twMap (π X ps) (-(d : T))),
    q.fac_iso_hom_assoc, π_map, in_nat]

def n_res {s : H ⟶ E} {t : X ⟶ E} (P : NShape d s t)
    (r : Regular (tw X d) ps) : NShape d (map ps s) (map ps t) := by
  have q := tw_quot (π_isQuotient X ps) (d : T)
  refine ⟨_, ses_post (r.ses P.ses) ((π_isQuotient _ _).iso q), ?_⟩
  rw [← QSlot.map_comp_assoc, P.comm, ← cancel_epi (π X ps), π_map_assoc,
    IsQuotient.fac_iso_hom, out_nat]

end

variable [LinearOrder ι] {K : Finset ι} {j : ι} {X H : Bundle S C} {F : List (Edge ι)}

lemma armwise {R : Cut T → Prop} (h : ∀ i ∈ K, R (S.cut (i,j))) :
    ∀ p ∈ S.cuts (arms K j), R p := by
  intro p hp
  obtain ⟨⟨i,l⟩,e,rfl⟩ := List.mem_map.mp hp
  obtain ⟨hi,rfl⟩ := mem_arms.mp e
  exact h i hi

section

variable {q : PReq K j H X} (P : PPair q)

def p_slot (out : Outside K F) :
    PShape (S.div K j) (P.short.ar F .nil) (P.top.ar F .nil) := by
  rw [On.ar_eq, On.ar_eq]
  exact p_res P.shape (H.regular out.forest)

lemma pos_universal (out : Outside K F) : P.Universal F := by
  have rx := X.slot_regular (out.arms_append j)
  refine ⟨fun s t => p_ext (p_slot P out) (regular_sum rx) s t, ?_⟩
  intro Y a b h
  obtain ⟨f,fs,ft⟩ := p_lift (p_slot P out) rx (a.ar F .refl) (b.ar F .refl) (armwise <| by
    intro i hi
    rw [← On.ar_cons, ← On.ar_cons, ← On.ar_cons, ← On.ar_cons]
    exact ⟨_, P.leg hi _ .head, h hi _ .tail .head⟩)
  exact ⟨On.of f, On.ext (by simp [fs]), On.ext (by simp [ft])⟩

end

section

variable {q : NReq K j H X} (P : NPair q)

def n_slot (out : Outside K F) :
    NShape (S.div K j) (P.short.ar F .nil) (P.top.ar F .nil) := by
  rw [On.ar_eq, On.ar_eq]
  exact n_res P.shape ((X.twist _).regular out.forest)

lemma neg_universal (out : Outside K F) : P.Universal F := by
  have r := out.arms_append j
  refine ⟨fun {Y _ _} => n_ext (n_slot P out) (regular_sum (Y.slot_regular r)), ?_⟩
  intro Y a b h
  obtain ⟨f,fs,ft⟩ := n_desc (n_slot P out) (X.slot_regular r) (Y.slot_regular r)
    (a.ar F .refl) (b.ar F .refl) (armwise <| by
      intro i hi
      rw [← On.ar_cons, ← On.ar_cons, ← On.ar_cons, ← On.ar_cons]
      exact ⟨_, P.leg hi _ .head, h hi _ .tail .head⟩)
  exact ⟨On.of f, On.ext (by simp [fs]), On.ext (by simp [ft])⟩

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Impl
