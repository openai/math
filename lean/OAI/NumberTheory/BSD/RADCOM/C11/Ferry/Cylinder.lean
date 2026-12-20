module
public import OAI.NumberTheory.BSD.RADCOM.C06.Label.Tensor
public import OAI.NumberTheory.BSD.RADCOM.C06.Split.Triangle
public import OAI.NumberTheory.BSD.RADCOM.Cat.Weave.Interchange

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Label
open Sheet Arr Ob

variable {C : Sheet} [C.Tensor] [C.Length] {X Y Z : C.Ob}

section Def
variable [C.Ranked] {α : Type*} [MeasurableSpace α] [Nonempty α]

/-- Insert spectators immediately before the first and second vertex. -/
def cyl₂ (L : Label (X * Y).End α) (S T : C.Ob) :
    Label (S * X * (T * Y)).End α :=
  (L.tensorLeft (S * T)).push _ (interchange S T X Y)

end Def

section Laws

variable [C.Rectangle] [C.ProductLength]
  {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] [Nonempty α] [Nonempty β]

section
variable [C.Ranked]
variable (L : Label (X * Y).End α) (S T : C.Ob)

theorem proj_cyl₂ (E) :
    (L.cyl₂ S T).proj E =
    interchange S T X Y ⊚ ((S*T).id * L.proj E) ⊚ interchange S X T Y := by
  rw [cyl₂, proj_push_iso _ (interchange_on ..) (iso_interchange ..), proj_tensorLeft,
    inv_interchange]

theorem cut_cyl₂ (E) :
    (L.cyl₂ S T).cut E = (interchange S T X Y).map ((S*T).full * L.cut E) := by
  rw [cyl₂, cut_push_iso _ (interchange_on ..) (iso_interchange ..), cut_tensorLeft]

theorem Commutes.cyl₂ {L : Label (X * Y).End α} {M : Label (X * Y).End β}
    (h : L.Commutes M) :
    (L.cyl₂ S T).Commutes (M.cyl₂ S T) :=
  (h.tensorLeft _).push_iso (interchange_on ..) (iso_interchange ..)

theorem map_cyl₂ {f : α → β} (hf : Measurable f) :
    (L.cyl₂ S T).map f = (L.map f).cyl₂ S T := by
  rw [cyl₂, map_push_iso _ (interchange_on ..) (iso_interchange ..) hf,
    map_tensorLeft _ _ hf]; rfl

omit [C.Length] [C.Ranked] [C.Rectangle] [C.ProductLength] in
private theorem conj_cyl_mul {f g : C.Arr}
    (hf : f :ₒ X ⟶ X) (hg : g :ₒ Y ⟶ Y) :
    interchange S T X Y ⊚ ((S*T).id * (f * g)) ⊚ interchange S X T Y =
      (S.id * f) * (T.id * g) := by
  rw [Tensor.id_mul, ← comp_assoc, interchange_nat_on (show S.id :ₒ S ⟶ S by wt)
      (show T.id :ₒ T ⟶ T by wt) hf hg,
    comp_assoc, interchange_interchange, comp_id (by wt)]

theorem cyl₂_tensorRight (L : Label X.End α) (Y : C.Ob) :
    (L.tensorRight Y).cyl₂ S T = (L.tensorLeft S).tensorRight (T * Y) := by
  refine ext_proj' fun E => ?_
  rw [proj_cyl₂, proj_tensorRight, proj_tensorRight, proj_tensorLeft,
    conj_cyl_mul _ _ (by wt) (by wt), Tensor.id_mul]

theorem cyl₂_tensorLeft (M : Label Y.End α) (X : C.Ob) :
    (M.tensorLeft X).cyl₂ S T = (M.tensorLeft T).tensorLeft (S * X) := by
  refine ext_proj' fun E => ?_
  rw [proj_cyl₂, proj_tensorLeft, proj_tensorLeft, proj_tensorLeft,
    conj_cyl_mul _ _ (by wt) (by wt), Tensor.id_mul]

theorem cyl₂_same :
    (L.cyl₂ S T).Same ((L.insertFactor T).tensorLeft S) := by
  let h := push_iso (L.tensorLeft (S*T)) (interchange_on S T X Y)
    (iso_interchange ..)
  refine h.same_tgt (iso_interchange ..).epi ?_
  rw [interchange, mul_assoc S.id]
  exact ((L.into_insert_left T).tensorLeft (show S.id :ₒ S ⟶ S by wt)).of_same
    (tensorLeft_mul ..).symm (.refl _)

theorem fst_cyl₂ (K : Label (X * Y).End (α × β)) :
    (K.cyl₂ S T).fst = K.fst.cyl₂ S T :=
  K.map_cyl₂ S T measurable_fst

theorem snd_cyl₂ (K : Label (X * Y).End (α × β)) :
    (K.cyl₂ S T).snd = K.snd.cyl₂ S T :=
  K.map_cyl₂ S T measurable_snd

end

variable [C.Complete] [StandardBorelSpace α] [StandardBorelSpace β]

theorem cyl₂_tensor (L : Label X.End α) (M : Label Y.End β) (S T : C.Ob) :
    (L.tensor M).cyl₂ S T = (L.tensorLeft S).tensor (M.tensorLeft T) := by
  apply ext_prod
  · rw [fst_cyl₂, fst_tensor, fst_tensor, cyl₂_tensorRight]
  · rw [snd_cyl₂, snd_tensor, snd_tensor, cyl₂_tensorLeft]

theorem cyl₂_pair {L : Label (X * Y).End α} {M : Label (X * Y).End β}
    (h : L.Commutes M) (S T : C.Ob) :
    (L.pair M).cyl₂ S T = (L.cyl₂ S T).pair (M.cyl₂ S T) := by
  apply ext_prod
  · rw [fst_cyl₂, fst_pair h, fst_pair (h.cyl₂ _ _)]
  · rw [snd_cyl₂, snd_pair h, snd_pair (h.cyl₂ _ _)]

end Laws

section Triangle

variable [C.Ranked] [C.Rectangle] [C.ProductLength] {G : Type*} [MeasurableSpace G]

/-- Insert spectator after adding one on the left. -/
theorem insert_tensorLeft [Nonempty G] {N : Label (X * Z).End G} {S : C.Ob}
    {N₁ : Label (S * X * Z).End G} (hn : N₁.Same (N.tensorLeft S)) (Y : C.Ob) :
    (N₁.insertFactor Y).Same ((N.insertFactor Y).tensorLeft S) := by
  refine ⟨by wt, fun E => ?_⟩
  rw [proj_insertFactor, hn.proj_eq, proj_tensorLeft, proj_tensorLeft, proj_insertFactor]
  rw [id_mul_comp _ (by wt), id_mul_comp _ (by wt)]
  simp only [Tensor.id_mul, mul_assoc]

variable [Group G] [MeasurableMul₂ G]
  {L : Label (X * Y).End G} {M : Label (Y * Z).End G} {N : Label (X * Z).End G}

/-- Add a spectator on the left at vertex 1. -/
theorem Triangle.add₁ (h : Triangle L M N) (S : C.Ob) {X' : C.Ob} (he : X' = S * X)
    {L₁ : Label (X' * Y).End G} {N₁ : Label (X' * Z).End G}
    (hl : L₁.Same (L.tensorLeft S)) (hn : N₁.Same (N.tensorLeft S)) :
    Triangle L₁ M N₁ := by
  subst X'
  refine (h.isProd.tensorLeft S).of_same
    ((hl.tensorRight Z).trans (tensorLeft_tensorRight ..)) ?_ (insert_tensorLeft hn _)
  exact (rehost_same _ (by wt)).trans <|
    ((tensorLeft_mul ..).symm).trans ((rehost_same _ (by wt)).symm.tensorLeft _)

/-- Pad all vertices. -/
theorem Triangle.cyl₂ (h : Triangle L M N) (S T U : C.Ob) :
    Triangle (L.cyl₂ S T) (M.cyl₂ T U) (N.cyl₂ S U) := by
  have h₃ := h.add₃ U rfl (rehost_same _ (mul_assoc ..)) (rehost_same _ (mul_assoc ..))
  have h₂ := h₃.add₂ T rfl (rehost_same _ (mul_assoc ..))
    ((M.cyl₂_same T U).trans <| (rehost_same _ (mul_assoc ..)).symm.tensorLeft _)
  exact h₂.add₁ S rfl
    ((L.cyl₂_same ..).trans <| (rehost_same _ (mul_assoc ..)).symm.tensorLeft _)
    ((N.cyl₂_same ..).trans <| (rehost_same _ (mul_assoc ..)).symm.tensorLeft _)

/-- Padded edge of a cocycle is a cocycle. -/
theorem IsCocycle.cyl₂ {R : Label (X * X).End G} (h : R.IsCocycle) (S : C.Ob) :
    (R.cyl₂ S S).IsCocycle :=
  Triangle.cyl₂ h _ _ _

end Triangle
end OAI.NumberTheory.BSD.RADCOM.Label
