module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Iso
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Family

/-!
Naturality of operators on diagrams.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Plate

namespace M

variable {A B C A' B' C' A'' B'' : Obj}

/-- Two arrows intertwine the given operators. -/
def Moves (u : M A A') (v : M B B') (f : M A B) (g : M A' B') : Prop :=
  u ≫ᵐ g = f ≫ᵐ v

abbrev Sync (u : M A A') (x : M A A) (y : M A' A') := Moves u u x y

namespace Moves

variable {u : M A A'} {v : M B B'} {w : M C C'}
    {f f₂ : M A B} {g g₂ : M A' B'} {h : M A'' B''}
    {u' : M A' A''} {v' : M B' B''}

theorem eq (p : Moves u v f g) : u ≫ᵐ g = f ≫ᵐ v := p

theorem after (p : Moves u v f g) (k : M B' C) :
    u ≫ᵐ g ≫ᵐ k = f ≫ᵐ v ≫ᵐ k := by
  rw [← assoc,p.eq,assoc]

theorem chain (p : Moves u v f g) (q : Moves u' v' g h) :
    Moves (u ≫ᵐ u') (v ≫ᵐ v') f h := by
  rw [Moves,assoc,q.eq,p.after]

theorem flip (p : Moves u v f g) : Moves f g u v := p.eq.symm

theorem comp {a : M B C} {b : M B' C'} (p : Moves u v f g) (q : Moves v w a b) :
    Moves u w (f ≫ᵐ a) (g ≫ᵐ b) := (p.flip.chain q.flip).flip

theorem id (u : M A A') : Sync u (M.id _) (M.id _) := by simp [Sync,Moves]
theorem zero : Moves u v 0 0 := by simp [Moves]

theorem add (p : Moves u v f g) (q : Moves u v f₂ g₂) :
    Moves u v (f+f₂) (g+g₂) := by simp [Moves,p.eq,q.eq]

theorem sub (p : Moves u v f g) (q : Moves u v f₂ g₂) :
    Moves u v (f-f₂) (g-g₂) := by simp [Moves,p.eq,q.eq]

theorem neg (p : Moves u v f g) : Moves u v (-f) (-g) := by simp [Moves,p.eq]

theorem smul (p : Moves u v f g) (r : ℚ) : Moves u v (r • f) (r • g) := by simp [Moves,p.eq]

theorem sum {I : Type*} {f : I → M A B} {g : I → M A' B'} {s : Finset I}
    (p : ∀ i ∈ s, Moves u v (f i) (g i)) :
    Moves u v (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  rw [Moves,comp_sum,sum_comp]
  exact Finset.sum_congr rfl fun i hi => p i hi

variable {x x' : M A A} {y y' : M A' A'}

theorem one (u : M A A') : Sync u 1 1 := id u

theorem mul (p : Sync u x y) (q : Sync u x' y') : Sync u (x*x') (y*y') :=
  p.comp q

theorem pow (p : Sync u x y) (n : ℕ) : Sync u (x^n) (y^n) := by
  induction n with
  | zero => simpa using one u
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact ih.mul p

theorem left_cancel (p : Moves u v f g) (hu : u.Epi) (q : Moves u v f g₂) :
    g = g₂ :=
  hu (p.eq.trans q.eq.symm)

theorem right_cancel (p : Moves u v f g) (hv : v.Mono) (q : Moves u v f₂ g) :
    f = f₂ :=
  hv (p.eq.symm.trans q.eq)

theorem left_zero (p : Moves u v f g) (hu : u.Epi) (z : f = 0) : g = 0 :=
  p.left_cancel hu (by rw [z]; exact zero)

theorem right_zero (p : Moves u v f g) (hv : v.Mono) (z : g = 0) : f = 0 :=
  p.right_cancel hv (by rw [z]; exact zero)

theorem left (p : Moves u v f g) (hu : u.Epi)
    (q : Moves u v f₂ g₂) (e : f = f₂) :
    g = g₂ := p.left_cancel hu (e ▸ q)

end Moves
end M

namespace Dia

universe u v u' v'

variable {C : Type u} [Category.{v} C] {J : Type u'} [Category.{v'} J]
variable {X Y Z : C ⥤ QP ℚ}

variable (D : Dia C)

/-- Step along a natural transformation, in M. -/
abbrev mStep (u : X ⟶ Y) := (D.nat u).m

theorem pure_step (u : X ⟶ Y) : (D.mStep u).Pure 0 0 :=
  (D.nat u).pure_m

theorem step_id (X : C ⥤ QP ℚ) : D.mStep (𝟙 X) = M.id _ := by
  rw [mStep,nat_id,Hom.m_id]

theorem step_comp (u : X ⟶ Y) (v : Y ⟶ Z) :
    D.mStep (u ≫ v) = D.mStep u ≫ᵐ D.mStep v := by
  rw [mStep,nat_comp,Hom.m_post]

theorem step_moves {W : C ⥤ QP ℚ} {u : X ⟶ Y} {v : Z ⟶ W}
    {f : X ⟶ Z} {g : Y ⟶ W} (e : u ≫ g = f ≫ v) :
    (D.mStep u).Moves (D.mStep v) (D.mStep f) (D.mStep g) := by
  rw [M.Moves,← step_comp,← step_comp,e]

theorem step_iso (u : X ⟶ Y) [IsIso u] : (D.mStep u).IsIso :=
  ⟨D.mStep (inv u),by rw [← step_comp,IsIso.hom_inv_id,step_id],
    by rw [← step_comp,IsIso.inv_hom_id,step_id]⟩

theorem step_nat {D E : Dia C} {k} (f : D.Hom E k) (u : X ⟶ Y) :
    (f.map X).m.Moves (f.map Y).m (D.mStep u) (E.mStep u) := by
  rw [M.Moves,mStep,mStep,← Hom.m_post,← Hom.m_pre,naturality]

theorem step_of (i : C) (u : X ⟶ Y) :
    (of i).mStep u = M.of (u.app i) := rfl

theorem step_right {K L : J ⥤ C} (u : K ⟶ L) (X : C ⥤ QP ℚ) (D : Dia J) :
    D.mStep (Functor.whiskerRight u X) = ((D.nat u).map X).m := rfl

theorem step_left (K : J ⥤ C) (u : X ⟶ Y) (D : Dia J) :
    D.mStep (Functor.whiskerLeft K u) = (D.map K).mStep u := rfl

end Dia
end BSD.Plate

namespace BSD.P6.PathMark.Character

open BSD.Plate

universe u v u' v'
variable {C : Type u} [Category.{v} C] {J : Type u'} [Category.{v'} J]
variable {X Y Z : C ⥤ QP ℚ}

/-- System of diagram operators. -/
structure Staff (X : C ⥤ QP ℚ) where
  op (D : Dia C) : M (D.map X) (D.map X)
  natural {D E : Dia C} {k} (f : D.Hom E k) :
    (f.map X).m.Sync (op D) (op E)

namespace Staff

@[instance_reducible]
def pre (s : Staff X) (K : J ⥤ C) : Staff (K ⋙ X) where
  op D := s.op (D.map K)
  natural f := s.natural (f.map K)

variable {r : ℕ} (s : Staff (VR.U r)) {G : VRep X} {H : VRep Y}

/-- Evaluate a system on bundles. -/
abbrev tag (g : G.Rank r) (D : Dia C) : M (D.map X) (D.map X) :=
  (s.pre (G.lift g)).op D

theorem tag_nat (g : G.Rank r) {D E : Dia C} {k} (f : D.Hom E k) :
    (f.map X).m.Sync (s.tag g D) (s.tag g E) :=
  (s.pre (G.lift g)).natural f

theorem tag_pre (g : G.Rank r) (K : J ⥤ C) (D : Dia J) :
    s.tag (g.pre K) D = s.tag g (D.map K) := rfl

theorem tag_step (g : G.Rank r) (h : H.Rank r)
    (u : X ⟶ Y) (e : G ≅ H.pull u) (D : Dia C) :
    (D.mStep u).Sync (s.tag g D) (s.tag h D) :=
  s.natural (D.nat (VRep.liftMap g h u e))

theorem tag_pull (g : G.Rank r) (u : Y ⟶ X) (D : Dia C) :
    (D.mStep u).Sync (s.tag (g.pull u) D) (s.tag g D) :=
  s.tag_step _ _ u (.refl _) D

theorem tag_iso {G' : VRep X} (g : G.Rank r) (g' : G'.Rank r) (e : G ≅ G') (D : Dia C) :
    s.tag g D = s.tag g' D := by
  simpa [Dia.step_id] using (s.tag_step g g' (𝟙 _) e D).eq.symm

variable {S T : QP ℚ} {V : VB S} {W : VB T}

/-- On a singleton. -/
abbrev single (h : V.Rank r) : M (Dia.of S) (Dia.of S) :=
  s.op (Dia.of ⟨S,V,h⟩)

theorem tag_of (g : G.Rank r) (i : C) :
    s.tag g (Dia.of i) = s.single (g i) := rfl

theorem single_of (g : V.Rank r) (h : W.Rank r)
    (u : S ⟶ T) (e : V ≅ W.pull u) :
    (M.of u).Sync (s.single g) (s.single h) :=
  s.natural (Dia.ofHom (VR.ofMap (X:=⟨S,V,g⟩) (Y:=⟨T,W,h⟩) u e.hom))

theorem single_iso {W : VB S} (g : V.Rank r) (h : W.Rank r) (e : V ≅ W) :
    s.single g = s.single h := by
  simpa using (s.single_of g h (𝟙 _) e).eq.symm

end Staff

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Character
