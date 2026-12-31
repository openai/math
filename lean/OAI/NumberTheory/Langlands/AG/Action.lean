module

public import OAI.NumberTheory.Langlands.AG.Coloring.Relay
public import OAI.NumberTheory.Langlands.AG.GD.Action

/-! # Groupoid actions on observations -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG
open Space CategoryTheory

variable {k : Type} [CommRing k] {A B C : CommAlgCat.{0} k}
  {X Z : Space k} {f : Z ⟶ X} {α : Type}

variable {G : GD X} (P : G.Action f)

def GD.Action.relay (a : G.arr A) : Coloring.Relay f f (G.src.app a) (G.tgt.app a) where
  fw φ z h := P.act (G.arr.map φ a) z (by rwa [G.src.naturality])
  compat φ z h := by simp
  naturality φ ψ z h := by
    rw [← P.act_map]
    exact P.act_congr (G.arr.map_comp ..).symm rfl
  inj φ _ _ _ _ e := by
    exact P.inv_act.symm.trans ((P.act_congr (a:=G.inv.app (G.arr.map φ a)) rfl e
      (h:=by simp) (h':=by simp)).trans P.inv_act)
  surj φ w h := by
    have e : G.src.app (G.inv.app (G.arr.map φ a)) = f.app w := by simp [h]
    refine ⟨P.act _ _ e, by simp, ?_⟩
    rw [← P.act_comp _ _ _ (by simp) e]
    simp only [G.inv_comp,P.act_id]

namespace Coloring

def act (a : G.arr A) (c : Coloring f α A) (h : G.src.app a = c.base) :
    Coloring f α A :=
  (P.relay a).send c h.symm

lemma color_act (a : G.arr A) (c : Coloring f α A) (h) (φ : A ⟶ B) z hz h' :
    (act P a c h).color φ (P.act (G.arr.map φ a) z hz) h' =
      c.color φ z (by rw [← h, ← G.src.naturality]; exact hz) :=
  (P.relay a).color_send φ c h.symm z (by rwa [← G.src.naturality]) h'

lemma act_eq (a : G.arr A) (c d : Coloring f α A) h (hd : d.base = G.tgt.app a)
    (col : ∀ (B) (φ : A ⟶ B) z hz h₁ h₂,
      c.color φ z h₁ = d.color φ (P.act (G.arr.map φ a) z hz) h₂) :
    act P a c h = d :=
  (P.relay a).eq c d h.symm hd (fun _ _ _ _ _ _ => col ..)

lemma act_map (φ : A ⟶ B) (a : G.arr A) (c : Coloring f α A) h :
    act P (G.arr.map φ a) (c.map φ) (by rw [G.src.naturality,h]; rfl) =
    (act P a c h).map φ := by
  refine act_eq P _ _ _ _ (G.tgt.naturality ..).symm ?_
  intro C ψ z hz h₁ h₂
  have h' : G.src.app (G.arr.map (φ ≫ ψ) a) = f.app z := by rwa [G.arr.map_comp]
  refine (color_act P a c h (φ ≫ ψ) z h' ?_).symm.trans ?_
  · change X.map _ (G.tgt.app a) = _
    rw [P.app_act,G.tgt.naturality]
  · dsimp only [map]
    exact Coloring.congr rfl rfl (P.act_congr (G.arr.map_comp ..) rfl)

lemma act_id (x : X A) (c : Coloring f α A) h :
    act P (G.id.app x) c h = c := by
  refine act_eq P _ _ _ _ (by rw [← h]; simp) ?_
  intro B φ z hz h₁ h₂
  refine Coloring.congr rfl rfl ?_
  have hz' := (show G.src.app (G.id.app (X.map φ x)) = f.app z by rwa [G.id.naturality])
  exact (P.act_id _ _ hz').symm.trans (P.act_congr (G.id.naturality ..) rfl)

lemma color_act' (a : G.arr A) (c : Coloring f α A) (h) (φ : A ⟶ B)
    z hz w (e : P.act (G.arr.map φ a) z hz = w) h' :
    (act P a c h).color φ w h' = c.color φ z (by rw [← h, ← G.src.naturality]; exact hz) := by
  cases e
  rw [color_act]

lemma act_comp (a b : G.arr A) (c : Coloring f α A) h (h' : G.src.app a = c.base) :
    act P (G.comp a b h) c (by rw [G.src_comp,h']) =
      act P b (act P a c h') h.symm := by
  refine act_eq P _ _ _ _ (G.tgt_comp ..).symm ?_
  intro B φ z hz h₁ h₂
  have ha : G.src.app (G.arr.map φ a) = f.app z := by rw [G.src.naturality, h', h₁]
  have hb : G.src.app (G.arr.map φ b) = f.app (P.act _ _ ha) := by simp [h]
  erw [color_act' P b _ _ φ _ hb, color_act]
  rw [← P.act_comp _ _ _ (by simp [h]) ha]
  exact P.act_congr (G.map_comp ..).symm rfl

end Coloring

lemma Coloring.act_congr {a : G.arr A} {c d : Coloring f α A} {h h'}
    (e : c = d) : act P a c h = act P a d h' := by cases e; rfl

namespace colors

set_option backward.isDefEq.respectTransparency.types false in
def action (α : Type) : G.Action (proj f α) where
  act a x h := write (colorable x) (Coloring.act P a (read x) h)
  app_act a x h := by
    change (read _).base = _
    rw [read_write]; rfl
  act_map φ a x h := read_injective (by
    rw [read_write,read_map _ (write _ _),read_write, ← Coloring.act_map]
    exact Coloring.act_congr P (read_map ..))
  act_id _ _ _ := read_injective (by rw [read_write,Coloring.act_id])
  act_comp a b x h h' := read_injective (by
    rw [read_write,read_write,Coloring.act_comp _ _ _ _ _ h']
    exact Coloring.act_congr P (read_write ..).symm)

lemma read_act (a : G.arr A) (x : colors f α A) h :
    read ((action P α).act a x h) = Coloring.act P a (read x) h := read_write ..

end colors

namespace palette

set_option backward.isDefEq.respectTransparency.types false in
def action (α : Type) : G.Action (proj f α) where
  act a x h := ⟨(colors.action P _).act a x.1 h, by
    rw [colors.read_act]
    exact (P.relay a).single h.symm x.2⟩
  app_act a x h := (colors.action P _).app_act a x.val h
  act_map φ a x h := Subtype.ext ((colors.action P _).act_map φ a x.val h)
  act_id x y h := Subtype.ext ((colors.action P _).act_id x y.val h)
  act_comp a b x h h' := Subtype.ext ((colors.action P _).act_comp a b x.val h h')

lemma read_act (a : G.arr A) (x : palette f α A) h :
    read ((action P α).act a x h) = Coloring.act P a (read x) h :=
  colors.read_act P a x.val h

end palette

def envelope.action : G.Action (proj f) := palette.action P Unit

end OAI.NumberTheory.Langlands.AG
