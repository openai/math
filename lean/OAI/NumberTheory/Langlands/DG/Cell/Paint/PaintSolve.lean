module

import OAI.NumberTheory.Langlands.DG.Quasi

public import OAI.NumberTheory.Langlands.DG.Cell.Paint
public import OAI.NumberTheory.Langlands.DG.Cell.Single

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Cell

open Shape

variable {K : Shape}

open CategoryTheory Diag

namespace Paint

inductive Pin : ∀ {i j}, K.edge i j → Prop where
  | pt (i) : Pin (K.point i)
  | arrow {i j} {a : K.edge i j} (h : K.Arrow a) : Pin a

abbrev base (K : Shape) : Base K := ⟨Pin,.pt⟩

variable {C : DGCat} {D : DGCat} {g : Diag K C} {f : C.Obj ⥤ D.Obj}
  {o p : K.Co D (target g f) (target g f)}

theorem preserve (ho : Paint g f o) (hp : Holds (base K) ⊤ 1 o p) : Paint g f p where
  deg := hp.deg
  red i := (hp.pt i).trans (ho.red i)
  arrow ha := by rw [hp.fixed (.arrow ha)]; exact ho.arrow ha

theorem cv_arrow (hp : Paint g f p) {i j} {a : K.edge i j} (ha : K.Arrow a) :
    val (curve p) a = 0 := by
  obtain ⟨z,e,_⟩ := hp.arrow ha
  rw [arrow_curve ha hp.deg hp.red, e]
  exact z.2.2

theorem fixed (hp : Paint g f p) : (base K).In (Van (curve p)) := by
  intro _ _ _ e
  cases e with
  | pt => exact reduced_curve hp.deg hp.red _
  | arrow ha => exact hp.cv_arrow ha

def Vanishing (g : Diag K C) (f : C.Obj ⥤ D.Obj) : Prop :=
  ∀ i j n, n < 0 → Subsingleton ((D.hom (target g f i) (target g f j)).H n)

variable [f.Additive]

theorem fills (h : K.Negative) (n : Vanishing g f)
    (hp : Paint g f p) {S} (np : Null S (curve p))
    {i j t} {a : K.edge i j} (H : Ready S t a) :
    ∃ u, Deg (1+t) u ∧ (D.hom _ _).d u = val (curve p) a := by
  by_cases nz : a = 0
  · exact ⟨0,.zero ..,by rw [nz,map_zero,map_zero]⟩
  have := h H.deg H.eps nz
  by_cases b : t = -1
  · subst t
    exact ⟨0,.zero ..,by rw [hp.cv_arrow (h.arrow H.deg),map_zero]⟩
  have d := (deg_curve hp.deg).val H.deg
  have z := H.curve_cycle hp.deg hp.red np
  by_cases c : t = -2
  · subst t
    exact (read_zero_iff D d z).mp (hp.read_curve h H.deg)
  · rw [show 1+t = 2+t-1 by omega]
    exact (Ch.subsingleton_iff _ _).mp (n i j (2+t) (by omega)) _ d z

theorem seed : ∃ o, Paint g f o := by
  let v (i j) : K.edge i j →ₗ[ℚ] D.Z (target g f i) (target g f j) :=
    writeZ D ∘ₗ (f.mapAddHom (X := g.ob i) (Y := g.ob j)).toRatLinearMap ∘ₗ
      readH C ∘ₗ val g.tau
  let l (i j) := (D.Z _ _).subtype ∘ₗ v i j ∘ₗ (K.edge i j).project (-1)
  have el i j a : l i j a = (v i j ((K.edge i j).project (-1) a)).1 := rfl
  have dl i j : OfDeg 1 (l i j) := by
    intro t a d
    rw [el]

    by_cases t' : -1=t
    · subst t
      exact (v i j _).2.1
    rw [Gr.project_zero d t',map_zero]
    exact Deg.zero ..
  refine ⟨mkCo (fun {i j} => l i j) 1 dl, deg_co.mpr (fun {i j} => dl i j), ?_,?_⟩
  · intro i
    rw [val_mkCo,el,Gr.project_zero (K.deg_point i) (by decide),map_zero]
    rfl
  · intro i j a h
    rw [val_mkCo,el,Gr.project_eq h.deg]
    refine ⟨_,rfl,?_⟩
    exact (write_h D (f.map (readH C (val g.tau a)))).trans
      (congrArg f.map (read_z C (g.armZ h)))

theorem solve (h : K.Negative) (n : Vanishing g f) :
    ∃ p, Paint g f p ∧ Equation p := by
  obtain ⟨o,ho⟩ := seed (g := g) (f := f)
  obtain ⟨p,hp,e⟩ := single curve ho.deg (fun a => a.curved)
    (fun hp => (ho.preserve hp).fixed)
    (fun hp => (ho.preserve hp).fills h n)
    (by intro _ _ hp du _ nu _ _ _ _ H; exact H.curve_sub hp.deg (ho.preserve hp).red du nu)
  exact ⟨p,ho.preserve hp,e⟩

theorem diagram (h : K.Negative) (n : Vanishing g f) :
    ∃ b : MCData K D (target g f),
      ∀ {i j} {a : K.edge i j} (ha : K.Arrow a), b.out.arm ha = f.map (g.arm ha) := by
  obtain ⟨p,hp,e⟩ := solve h n
  have t : ∃ b : MCData K D (target g f), b.tau = p := by
    refine ⟨⟨p,hp.deg,e,hp.red,?_⟩,rfl⟩
    intro i j a h
    obtain ⟨z,eq,hz⟩ := hp.arrow (K.arrow h)
    have := g.arm_isIso h
    exact ⟨z,eq.symm,by rw [hz]; infer_instance⟩
  obtain ⟨b,rfl⟩ := t
  refine ⟨b,?_⟩
  intro i j a h
  obtain ⟨z,eq,hz⟩ := hp.arrow h
  exact (congrArg D.π (show b.out.armZ h = z from Subtype.ext eq)).trans hz

end Paint

end Cell
end OAI.NumberTheory.Langlands.DG
