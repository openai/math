module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.Reader.Reach
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.Span

/-!
# Bar diagrams via readers
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar
open CategoryTheory

open ProdCat Ar

universe u v u' v'
variable {C : Type u} {C' : Type u'} [Category.{v} C] [Category.{v'} C']
variable [ProdCat C] [ProdCat C']
variable {B X B' X' B'' X'' J : C} {n m : Ar}
open Dia

namespace Reader

variable (S : Reader B X)

/-- Root of a reader: singleton diagram of a model of the base. -/
abbrev root := point.map S.read

def rootIso : S.root.Iso (of B) := ofIso (asIso (S.p Ar.empty))

/-- The bar diagram. -/
@[instance_reducible] def W (d : ℕ) := (spans d).D.map S.read

/-- The bar diagram with a fresh variable as endpoint. -/
@[instance_reducible] def Z (d : ℕ) := (spans d).Z.map S.read

lemma W_zero : S.W 0 = S.root := rfl

/-- Gives unit classes from the base. -/
@[instance_reducible] def u (d : ℕ) : S.W d ⟶ᵈ S.root := (spans d).u.map _

/-- Pullback increases bar length allowed. -/
@[instance_reducible] def i (d : ℕ) : S.W (d+1) ⟶ᵈ S.W d := (spans d).step.i.map _

/-- Projection of cochains to Z shifted. -/
@[instance_reducible] def j (d : ℕ) : (S.Z d).Hom (S.W (d+1)) 1 := (spans d).step.j.map _

/-- Auxiliary primitive operator, not commuting with differential. -/
@[instance_reducible] def k (d : ℕ) : DMat (S.W (d+1)).X (S.Z d).X := (spans d).step.k.map S.read

@[instance_reducible] def f (d : ℕ) : S.W d ⟶ᵈ S.Z d := (spans d).f.map _

@[instance_reducible] def g (d : ℕ) : S.root ⟶ᵈ S.Z d := (spans d).g.map _

@[instance_reducible] def leav (d : ℕ) : S.Z d ⟶ᵈ S.root := (spans d).leav.map _

@[instance_reducible] def e (d : ℕ) : S.root ⟶ᵈ S.reset.W d := (spans d).e.map S.read

lemma reset_mat (h : S.a = S.z) {I K : Type} {X₀ : I → Ar} {Y₀ : K → Ar} (t : DMat X₀ Y₀) :
    t.map S.reset.read = t.map S.read := by
  have he {n m : Ar} (x : n ⟶ m) : S.reset.read.map x = S.read.map x := by
    have hc := (S.undo h).nat.naturality x
    erw [S.undo_id h, S.undo_id h, Category.comp_id, Category.id_comp] at hc
    exact hc
  funext i
  rw [DMat.map_apply]
  erw [DMat.map_apply]
  simp only [he]

lemma δ_reset (h : S.a = S.z) (d : ℕ) :
    (S.reset.W d).δ = (S.W d).δ := by
  exact S.reset_mat h (spans d).D.δ

/-- Evaluation at the constant path (when endpoints agree). -/
@[instance_reducible] def ev (h : S.a = S.z) (d : ℕ) : S.root ⟶ᵈ S.W d :=
  .quick (S.e d).mat (S.e d).deg (by erw [← S.δ_reset h d]; exact (S.e d).closed)

section
variable (d : ℕ)

lemma u_zero : S.u 0 = S.root.id := Hom.map_id _ _

lemma u_step : S.u (d+1) = S.i d ≫ᵈ S.u d :=
  (congrArg (fun x => Hom.map x S.read) (spans d).step.step_u).trans (Hom.map_post ..)

lemma e_u : S.e d ≫ᵈ S.reset.u d = S.root.id :=
  (Hom.map_post (spans d).e ((spans d).u.map Ar.reset) S.read).symm.trans
    ((congrArg (fun x => Hom.map x S.read) (spans d).split).trans (Hom.map_id ..))

lemma ev_u (h : S.a = S.z) : S.ev h d ≫ᵈ S.u d = S.root.id := by
  apply Hom.ext
  change (S.e d).mat ≫ₘ (spans d).u.mat.map S.read = _
  erw [← S.reset_mat h]
  exact congrArg Hom.mat (S.e_u d)

lemma e_i : S.e (d+1) ≫ᵈ S.reset.i d = S.e d :=
  (Hom.map_post (spans d).step.tip.e ((spans d).step.i.map Ar.reset) S.read).symm.trans
    (congrArg (fun x => Hom.map x S.read) (spans d).step.step_e)

lemma ev_i (h : S.a = S.z) : S.ev h (d+1) ≫ᵈ S.i d = S.ev h d := by
  apply Hom.ext
  change (S.e (d+1)).mat ≫ₘ (spans d).step.i.mat.map S.read = _
  erw [← S.reset_mat h]
  exact congrArg Hom.mat (S.e_i d)

lemma ev_reset : S.reset.ev rfl d = S.e d :=
  Hom.ext (congrArg (fun x => (Hom.map x S.read).mat) (spans d).reset_e)

lemma g_def : S.g d = S.e d ≫ᵈ S.reset.f d :=
  Hom.map_post (spans d).e ((spans d).f.map Ar.reset) S.read

lemma g_leav : S.g d ≫ᵈ S.leav d = S.root.id :=
  (Hom.map_post (spans d).g (spans d).leav S.read).symm.trans
    ((congrArg (fun x => Hom.map x S.read) (spans d).g_leav).trans (Hom.map_id ..))

lemma ji : S.j d ≫ᵈ S.i d = 0 :=
  (Hom.map_post (spans d).step.j (spans d).step.i S.read).symm.trans
    (congrArg (fun x => Hom.map x S.read) (spans d).step.ji)

lemma jk :
    (S.j d).mat ≫ₘ S.k d = ((S.Z d).id - S.leav d ≫ᵈ S.g d).mat := by
  have h := congrArg (fun x => DMat.map x S.read) (spans d).step.jk
  simp only [Span.red, DMat.map_seq, Hom.mat_sub, Hom.mat_post, Hom.mat_id, DMat.map_sub,
    DMat.map_id] at h
  exact h

lemma kdeg : (S.k d).Deg (S.W (d+1)).deg (S.Z d).deg (-1) :=
  (spans d).step.kdeg.map S.read

lemma δk :
    (S.W (d+1)).δ ≫ₘ S.k d =
      (S.i d ≫ᵈ (S.f d - S.u d ≫ᵈ S.g d)).mat - S.k d ≫ₘ (S.Z d).δ := by
  have h := congrArg (fun x => DMat.map x S.read) (spans d).step.δk
  simp only [Span.face_id, DMat.map_seq, Hom.mat_sub, Hom.mat_post, DMat.map_sub] at h
  exact h

end

/-! ### Naturality -/

namespace Link

variable {S} {T : Reader B' X'} {U : Reader B'' X''}

variable (L : S.Link T)

@[instance_reducible] def w (d : ℕ) : S.W d ⟶ᵈ T.W d := (spans d).D.nat L.nat

@[instance_reducible] def zz (d : ℕ) : S.Z d ⟶ᵈ T.Z d := (spans d).Z.nat L.nat

@[instance_reducible] def rt : S.root ⟶ᵈ T.root := point.nat L.nat

lemma rt_rootIso :
    L.rt ≫ᵈ T.rootIso.hom = S.rootIso.hom ≫ᵈ ofHom L.b :=
  congrArg ofHom (L.nat_p Ar.empty)

lemma w_zero : L.w 0 = L.rt := rfl

lemma reset_rt : L.reset.rt = L.rt := rfl

variable (d : ℕ)

lemma u_rt : S.u d ≫ᵈ L.rt = L.w d ≫ᵈ T.u d :=
  naturality₀ ..

lemma e_w : S.e d ≫ᵈ L.reset.w d = L.rt ≫ᵈ T.e d :=
  naturality₀ (spans d).e L.nat

lemma ev_w (hs : S.a = S.z) (ht : T.a = T.z) :
    S.ev hs d ≫ᵈ L.w d = L.rt ≫ᵈ T.ev ht d := by
  have h := congrArg Hom.mat (L.e_w d)
  exact Hom.ext h

lemma i_w : S.i d ≫ᵈ L.w d = L.w (d+1) ≫ᵈ T.i d :=
  naturality₀ ..

lemma j_w : S.j d ≫ᵈ L.w (d+1) = (T.j d).pre (L.zz d) :=
  naturality ..


lemma w_ident : S.ident.w d = (S.W d).id :=
  congrArg ((spans d).D.nat ·) nat_ident

lemma w_comp (K : T.Link U) :
    (L.comp K).w d = L.w d ≫ᵈ K.w d :=
  congrArg ((spans d).D.nat ·) (L.nat_comp K)

lemma zz_ident : S.ident.zz d = (S.Z d).id :=
  congrArg ((spans d).Z.nat ·) nat_ident

lemma zz_comp (K : T.Link U) :
    (L.comp K).zz d = L.zz d ≫ᵈ K.zz d :=
  congrArg ((spans d).Z.nat ·) (L.nat_comp K)

lemma rt_ident : S.ident.rt = S.root.id :=
  congrArg (point.nat ·) nat_ident

lemma rt_comp (K : T.Link U) :
    (L.comp K).rt = L.rt ≫ᵈ K.rt :=
  congrArg (point.nat ·) (L.nat_comp K)

@[instance_reducible] def wIso (hb : IsIso L.b) (hx : IsIso L.x) :
    (S.W d).Iso (T.W d) :=
  .quick (L.w d) ((L.inv hb hx).w d)
    (by rw [← w_comp, comp_inv, w_ident])
    (by rw [← w_comp, inv_comp, w_ident])

variable (F : C ⥤ C') (hF : Preserves F)

lemma map_nat (D : Dia Ar) :
    (D.nat L.nat).map F = D.nat (L.map F hF).nat := by
  let α : (S.map F hF).read ⟶ (T.map F hF).read := Functor.whiskerRight L.nat F
  have h : α = (L.map F hF).nat := by
    ext n; exact (L.nat_map_app F hF n).symm
  exact congrArg (D.nat ·) h

lemma map_w : (L.w d).map F = (L.map F hF).w d := L.map_nat F hF _
lemma map_zz : (L.zz d).map F = (L.map F hF).zz d := L.map_nat F hF _
lemma map_rt : L.rt.map F = (L.map F hF).rt := L.map_nat F hF _

end Link

section

variable {F G : C ⥤ C'} (hF : Preserves F) (hG : Preserves G) (τ : F ⟶ G)

lemma through_nat (D : Dia Ar) :
    D.nat (S.through hF hG τ).nat = (D.map S.read).nat τ := by
  let α : (S.map F hF).read ⟶ (S.map G hG).read := Functor.whiskerLeft S.read τ
  have h : (S.through hF hG τ).nat = α := by
    ext n; exact S.through_app ..
  exact congrArg (D.nat ·) h

lemma through_w (d : ℕ) :
    (S.through hF hG τ).w d = (S.W d).nat τ := S.through_nat hF hG τ _

end

/-! ### Total readers -/

namespace Reach

variable {S} {S' : Reader B' X} {T : Reader X X}
variable (h : S.Reach T) (h' : S'.Reach T) (d : ℕ)

/-- The map erasing dependence on the old endpoint. -/
@[instance_reducible] def er : S.Z d ⟶ᵈ T.W d := (spans d).D.nat h.erase

@[instance_reducible] def erIso (ht : Limits.IsTerminal B) :
    (S.Z d).Iso (T.W d) :=
  letI := h.isIso_erase ht
  (spans d).D.natIso (asIso h.erase)

lemma link_er (L : S.Link S') (hx : L.x = 𝟙 _) : L.zz d ≫ᵈ h'.er d = h.er d := by
  let α : seq fresh S.read ⟶ seq fresh S'.read := Functor.whiskerLeft fresh L.nat
  have a : α ≫ h'.erase = h.erase := by
    ext n; exact h.link_at h' L hx n
  exact congrArg ((spans d).D.nat ·) a

lemma map_er (F : C ⥤ C') (hF : Preserves F) :
    (h.er d).map F = (h.map F hF).er d := by
  let α : seq fresh (S.map F hF).read ⟶ (T.map F hF).read := Functor.whiskerRight h.erase F
  have a : α = (h.map F hF).erase := by
    ext n; exact h.map_at ..
  exact congrArg ((spans d).D.nat ·) a

lemma f_er : S.f d ≫ᵈ h.er d = h.res.w d := by
  let α : S.read ⟶ seq fresh S.read := Functor.whiskerRight η S.read
  have a : α ≫ h.erase = h.res.nat := by
    ext n; exact h.η_at n
  exact congrArg ((spans d).D.nat ·) a

lemma f_er_self (h : T.Reach T) : T.f d ≫ᵈ h.er d = (T.W d).id := by
  rw [f_er, h.res_self, Link.w_ident]

lemma reset_er : h.reset.er d = h.er d := rfl

lemma g_er : S.g d ≫ᵈ h.er d = S.reset.ev rfl d ≫ᵈ h.reset.res.w d := by
  erw [g_def, ← h.reset_er, Hom.post_assoc, h.reset.f_er, ev_reset]

/-- After erasing, the marked point arrow factors through the
constant-path evaluation of any reader based at the starting point. -/
lemma g_er_factors (b : B ⟶ B') (hz : S'.a = S'.z) :
    ∃ l : S.root ⟶ᵈ S'.root, S.g d ≫ᵈ h.er d = l ≫ᵈ S'.ev hz d ≫ᵈ h'.res.w d := by
  have ha : S.a ≫ 𝟙 _ = b ≫ S'.a := by rw [h'.const b S.z, Category.comp_id, h.a]
  let L : S.reset.Link S' := ⟨b, 𝟙 _, ha, by rw [← hz]; exact ha⟩
  refine ⟨L.rt, ?_⟩
  erw [g_er, ← h.reset.link_res h' L rfl, Link.w_comp, ← Hom.post_assoc,
    L.ev_w d rfl hz, Hom.post_assoc]

end Reach

end Reader
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar
