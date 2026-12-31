module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Green
public import OAI.NumberTheory.Langlands.LatticeModifications.Roll.Window

/-! Upgrading glimmers to sensor leaves. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open _root_.CategoryTheory DG
open LatticeModifications Filter

open scoped Ac

variable {I T : Type} {l : Filter I} {A : I → Type}
  [∀ i, SmallCategory (A i)] [∀ i, Limits.HasZeroMorphisms (A i)] {G : Graph}

section

variable {w : T → G.Obj} {x y : ∀ i, (Leaf G w).Rep (A i)}

theorem leaf_glimmers
    (good : I → G.Obj → Prop) (often : ∀ v, ∀ᶠ i in l, good i v)
    (f : ∀ i v, good i v → ((x i).obj (.inl v) ≅ (y i).obj (.inl v)))
    (base : ∀ {v w} (e : G.edge v w), ∀ᶠ i in l, ∀ a b,
      (x i).map (.base e) ≫ (f i w b).hom = (f i v a).hom ≫ (y i).map (.base e))
    (bud : ∀ t, ∀ᶠ i in l, ∀ h, Align ((x i).map (.bud t)) ((y i).map (.bud t)) (f i (w t) h)) :
    Glimmers l x y := by
  let valid (i : I) : (Leaf G w).Obj → Prop
    | .inl v => good i v
    | .inr t => ∃ h, Align ((x i).map (.bud t)) ((y i).map (.bud t)) (f i (w t) h)
  let g (i : I) : ∀ v, valid i v → ((x i).obj v ≅ (y i).obj v)
    | .inl v => f i v
    | .inr _ => fun a => a.choose_spec.choose
  refine Glimmers.of_partial valid ?_ g ?_
  · rintro (v|t)
    · exact often v
    · exact ((often (w t)).and (bud t)).mono fun i ⟨h,b⟩ => ⟨h,b h⟩
  · intro _ _ e
    cases e with
    | base e => exact base e
    | bud t => exact .of_forall fun _ _ a => a.choose_spec.choose_spec

end

variable [SmallCategory T] {B C : I → Type}
  [∀ i, SmallCategory (B i)] [∀ i, SmallCategory (C i)]
  {p : G.Obj → T → Prop} {v : G.Obj} {ok : T → Prop}
  {x : ∀ i, G.Rep (C i)} {Z : ∀ i, C i} {u : ∀ i, (x i).obj v ⟶ Z i}
  {H : I → Graph} {d : ∀ i, G.Dap (H i)}
  {F : ∀ i, C i ⥤ T ⥤ A i} {y : ∀ i, (H i).Rep (T ⥤ A i)}
  {W : ∀ i, Roll G T (B i)} {D : ∀ i, B i ⥤ A i}
  {R : ∀ i, Roll (H i) T (B i)}
  {Y : ∀ i, T → B i} {k : ∀ i t, (W i).obj v t ⟶ Y i t}

theorem grow_glimmers
    (tot : Graph.Dap.Total l d)
    (live : ∀ v t, p v t → ∀ᶠ i in l, (W i).live v t)
    (wn : ∀ i, Roll.Window (d i) (W i) (R i))
    (g : ∀ i, (d i).Gloss ((x i).post (F i)) (y i))
    {good : I → Prop} (ha : ∀ᶠ i in l, good i)
    (f : ∀ i, good i → ((R i).post (D i)).Frame (y i))
    (align : ∀ t, p v t → ok t → ∀ᶠ i in l, ∀ a b c,
      Align ((((F i).map (u i)).app t)) ((D i).map (k i t))
        (((wn i).post (D i)).pane (g i) (f i a) v b t c)) :
    Glimmers l
      (fun i => grow p v ok (F i) (x i) (u i))
      (fun i => (sow p v ok (W i) (k i)).post (D i)) := by
  let a i := (wn i).post (D i)
  refine leaf_glimmers _ (fun c => ha.and ((tot.ok c.seed).and (live _ _ c.live)))
    (fun i c l => (a i).pane (g i) (f i l.1) c.seed l.2.1 _ l.2.2) ?_ ?_
  · intro _ _ e
    cases e with
    | map t => exact .of_forall fun i l m =>
        (a i).pane_map (g i) (f i l.1) _ l.2.1 t l.2.2 m.2.2
    | stroke e => exact (tot.has e).mono fun i h l m =>
        (a i).pane_stroke (g i) (f i l.1) e h l.2.1 m.2.1 _ l.2.2 m.2.2
  · intro t
    exact (align _ t.2.1 t.2.2).mono fun i h l => h l.1 l.2.1 l.2.2

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
