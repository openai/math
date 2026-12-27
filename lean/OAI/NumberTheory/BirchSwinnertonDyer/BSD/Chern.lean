module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Cher
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Aug
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.MCup

/-!
First Chern operator. Compatibility with augmentation and coaction.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

open BSD.Plate

universe u v u' v'
variable {C : Type u} [Category.{v} C] {J : Type u'} [Category.{v'} J]
variable {X Y Z : C ⥤ QP ℚ}


namespace BSD.Plate.Dia

variable {S : QP ℚ} {D : Dia C}

namespace Land.OverM

open M

variable {A B F : Obj} {a : A.Land S} {b : B.Land S} {d : F.Land S}
    {u x : M A B} {y : M B F}

theorem zero : a.OverM b 0 := by simp [OverM]

theorem add (p : a.OverM b u) (q : a.OverM b x) : a.OverM b (u+x) := by
  simp [OverM,p.graph,q.graph]

theorem smul (p : a.OverM b u) (r : ℚ) : a.OverM b (r • u) := by simp [OverM,p.graph]

theorem of_epi (p : a.OverM b u) (hu : u.Epi) (q : a.OverM d (u ≫ᵐ y)) :
    b.OverM d y :=
  hu (by rw [← assoc,q.graph,after₂ p.graph,wl_comp])

end Land.OverM

theorem over_step (u : X ⟶ Y) (t : Y ⟶ (Functor.const C).obj S) :
    (D.land (u ≫ t)).OverM (D.land t) (D.mStep u) :=
  (D.land_nat u (fun _ => rfl)).m

theorem over_epi {u : X ⟶ Y} {t : Y ⟶ (Functor.const C).obj S}
    {x y} (p : (D.mStep u).Sync x y) (h : (D.mStep u).Epi)
    (q : (D.land (u ≫ t)).OverM (D.land (u ≫ t)) x) :
    (D.land t).OverM (D.land t) y :=
  (over_step u t).of_epi h (by rw [p.eq]; exact q.comp (over_step u t))


namespace Coda

variable {d} (a : D.Coda d)

open BSD.P6.PathMark.VRep (finish)

/-- Collapse along an augmentation. -/
abbrev outro (X : C ⥤ QP ℚ) : M (D.map X) M.point :=
  (a.send (finish X)).m

theorem pure_outro (X : C ⥤ QP ℚ) : (a.outro X).Pure d 0 :=
  (a.send _).pure_m

theorem step_outro (u : X ⟶ Y) :
    D.mStep u ≫ᵐ a.outro Y = a.outro X := by
  rw [outro,outro,mStep,← Hom.m_pre,← send_comp]; rfl

theorem fetch_outro {E : Dia C} (f : E ⟶ᵈ D) (X : C ⥤ QP ℚ) :
    (a.fetch f).outro X = (f.map X).m ≫ᵐ a.outro X := by
  rw [outro,fetch_send,Hom.m_pre]

theorem tag_outro (K : C ⥤ J) (F : J ⥤ QP ℚ) :
    (a.tag K).outro F = a.outro (K ⋙ F) := rfl

variable (t : X ⟶ (Functor.const C).obj S)

theorem over_send : (D.land t).Over (Land.self S) (a.send t) := by
  intro i
  rw [send_mat]
  apply Word.All.zsmul
  exact .single (Category.comp_id _)

theorem send_top : (a.send t).m ≫ᵐ M.top S = a.outro X := by
  rw [M.top,← M.m_ofHom,← Hom.m_post,send_post]; rfl

theorem act_outro {x} (hx : M.Par x 0) :
    (D.land t).act x ≫ᵐ a.outro X = (a.send t).m ≫ᵐ x := by
  rw [← a.send_top t,← M.assoc,← (a.over_send t).act_par hx,
    M.assoc,M.act_self,M.mult_comp_top]


end Coda
end BSD.Plate.Dia

namespace BSD.P6.PathMark

open Character Dia

namespace VRep.Rank

variable {G : VRep X} (g : G.Rank 1)

theorem c_nat {D E : Dia C} {k} (f : D.Hom E k) :
    (f.map X).m.Sync (g.c D) (g.c E) :=
  chern.tag_nat g f

theorem c_pre (K : J ⥤ C) (D : Dia J) :
    (g.pre K).c D = g.c (D.map K) := rfl

theorem c_step {H : VRep Y} (h : H.Rank 1) (u : X ⟶ Y)
    (e : G ≅ H.pull u) (D : Dia C) :
    (D.mStep u).Sync (g.c D) (h.c D) :=
  chern.tag_step g h u e D

theorem c_pull (u : Y ⟶ X) (D : Dia C) :
    (D.mStep u).Sync ((g.pull u).c D) (g.c D) :=
  chern.tag_pull g u D

theorem c_iso {H : VRep X} (h : H.Rank 1) (e : G ≅ H) (D : Dia C) :
    g.c D = h.c D :=
  chern.tag_iso g h e D


variable (D : Dia C)

theorem c_over {S : QP ℚ} (t : X ⟶ (Functor.const C).obj S) :
    (D.land t).OverM (D.land t) (g.c D) := by
  obtain ⟨_,u,n,v,p,⟨e⟩⟩ := g.generate D
  apply over_epi (g.c_pull u D) p
  rw [(g.pull u).c_generated D v e]
  exact Land.overM_act ..

variable {n : ℕ} (t : X ⟶ psBase C (Fin n)) (e : G ≅ (psHyper C (Fin n)).pull t)
include e

theorem c_pow_generated (k : ℕ) :
    (g.c D) ^ k = (D.land t).act (Space.slice n k) := by
  induction k with
  | zero => rw [pow_zero,Space.slice_zero,Land.act_top,M.one_def]
  | succ k ih => rw [pow_succ',ih,Space.slice_succ,Land.act_cup,g.c_generated D t e]; rfl

theorem c_pow_zero {k : ℕ} (hk : n ≤ k) :
    (g.c D) ^ k = 0 := by
  rw [g.c_pow_generated D t e,Space.slice_eq_zero hk]
  exact map_zero _

theorem c_pow_outro (k : ℕ) {d} (a : D.Coda d) :
    ((g.c D) ^ k) ≫ᵐ a.outro X = (a.send t).m ≫ᵐ Space.slice n k := by
  rw [g.c_pow_generated D t e]
  apply a.act_outro
  apply (Space.pure_slice n k).kDeg.par_k.rez
  omega


omit e

theorem c_commute {H : VRep X} (h : H.Rank 1) :
    Commute (g.c D) (h.c D) := by
  obtain ⟨_,u,m,v,p,⟨e⟩⟩ := h.generate D
  apply ((g.c_pull u D).mul (h.c_pull u D)).left p
    ((h.c_pull u D).mul (g.c_pull u D))
  rw [(h.pull u).c_generated D v e]
  exact ((g.pull u).c_over D v).act_free ((Space.pure_hyper m).kDeg.par_k.free' _)

end VRep.Rank

namespace VB.Rank

variable {S T : QP ℚ} {L : VB S} (l : L.Rank 1)

/-- First Chern operator on a singleton. -/
abbrev c : M (of S) (of S) := chern.single l

abbrev first : M (of S) M.point := l.c ≫ᵐ M.top S

theorem c_step {H : VB T} (h : H.Rank 1) (u : S ⟶ T) (e : L ≅ H.pull u) :
    (M.of u).Sync l.c h.c :=
  chern.single_of l h u e

theorem first_pull {H : VB T} (h : H.Rank 1) (u : S ⟶ T) (e : L ≅ H.pull u) :
    l.first = M.of u ≫ᵐ h.first := by
  rw [first,first,(l.c_step h u e).after,M.of_top]


theorem fixed {r} (h : L.Rank r) (C : Type u) [Category.{v} C] :
    (VRep.fixed C L).Rank r :=
  fun _ => h

theorem pure_c : l.c.Pure 2 1 :=
  (l.fixed (Discrete Unit)).pure_c click

theorem pure_first : l.first.Pure 2 1 :=
  l.pure_c.comp (M.pure_top S)

theorem mult_first : l.first.mult = l.c :=
  M.mult_of_over ((l.fixed (Discrete Unit)).c_over click (𝟙 _))

theorem first_ps (n : ℕ) : (VB.ps_rank (Fin n)).first = Space.hyper n := by
  have h : (VB.ps_rank (Fin n)).c = (Space.hyper n).mult :=
    (VRep.ps_rank (Discrete Unit) (Fin n)).c_generated click (𝟙 _) (eqToIso (VRep.pull_id _).symm)
  rw [first,h,M.mult_comp_top]

theorem first_generated {n} (t : S ⟶ Space n) (e : L ≅ (VB.psHyper (Fin n)).pull t) :
    l.first = M.of t ≫ᵐ Space.hyper n := by
  rw [← first_ps]
  exact l.first_pull _ t e

theorem c_generated {n} (t : S ⟶ Space n) (e : L ≅ (VB.psHyper (Fin n)).pull t) :
    l.c = (M.of t ≫ᵐ Space.hyper n).mult := by
  rw [← l.first_generated t e,mult_first]

end VB.Rank

theorem VRep.Rank.c_of {G : VRep X} (g : G.Rank 1) (i : C) :
    g.c (of i) = (g i).c := rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark
