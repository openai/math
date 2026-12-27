module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Reel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Vox
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Dominate

/-!
# Tableaux — cofinal stages
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
open _root_.CategoryTheory CategoryTheory Limits SharedCat P3.Stars

universe v


open Filter

structure Tableau (p : Cfg) [Flooring p] (i : Finset ℝ) where
  u : Scene
  s : Scene
  x : ℝ
  y : ℝ
  D : Plate
  us : Trim s u
  face : s.face = i
  xy : x ≤ y
  mx : Clear p.level u x
  ty : Clear p.level s y
  here : D.face = i
  above : D.Above p.level
  hi : (D.slab s.root).hi = x
  lo : (D.slab s.root).lo ≤ x
  dr : p.Drape s D

namespace Tableau

variable {p : Cfg} [fl : Flooring p] {i : Finset ℝ}
variable (d : Tableau p i)

abbrev mid : Slab := ⟨d.x,d.y⟩

lemma face_u : d.u.face = i := d.us.face.symm.trans d.face

/-- A wide probe demand `(t,a)` that this tableau can meet.
A first generous box `A` for the probe has its low part already
in the tableau's plate; everything after admits generous boxes
entirely in mid+tail range in the old root. -/
def Ample (t : Scene) (a : ℝ) : Prop :=
  d.u ≤ t ∧ ∃ c ≥ a, ∃ A, Gen t A ∧ A.slab t.root = ⟨a,c⟩ ∧
    d.D ≤ A.left d.u.root d.x ∧ Clear (fun _ ↦ d.x) t c

def Covers (e : Tableau p i) : Prop :=
  d.D ≤ e.D ∧ d.Ample e.u e.x ∧ d.Ample e.s e.y

instance : Preorder (Tableau p i) where
  le := Relation.ReflTransGen Covers
  le_refl _ := .refl
  le_trans _ _ _ := Relation.ReflTransGen.trans

lemma monotone_s : Monotone (@s p _ i) := by
  intro d e h
  induction h with
  | refl => exact le_rfl
  | @tail a b _ l IH => exact IH.trans (a.us.le.trans l.2.2.1)

/-- Addressing simultaneous finite demands (plate and wide probe)
on a nonempty face. Order of choices:
`u` sufficiently dominating, cutoff `x`,
plate `D` sufficiently generous, final star `s` for drapery,
final cutoff `y`. -/
lemma meet (ne : i.Nonempty) {H K : Type} [Finite H] [Finite K]
    (t : H → Scene) (a : H → ℝ) (B : K → Plate)
    (tf : ∀ h, i ⊆ (t h).face) (ac : ∀ h, Clear p.level (t h) (a h))
    (bf : ∀ k, i ⊆ (B k).face) (ba : ∀ k, (B k).Above p.level) :
    ∃ d : Tableau p i, (∀ h, d.Ample (t h) (a h)) ∧ ∀ k, d.D ≤ B k := by
  obtain ⟨u,uf,ut⟩ : ∃ u : Scene, u.face = i ∧ ∀ h, u ≤ t h := by
    obtain ⟨R,hR⟩ := (eventually_all.mpr fun h ↦ (base_valid (t h)).eventually_bounded).exists
    obtain ⟨j,hj⟩ := ne
    obtain ⟨w,k⟩ := OnRoot.exists_dominant (b:=base) (Set.subset_univ _) hj R R
    exact ⟨_,w.2.1,fun h ↦ k _ (tf h) (hR h)⟩
  obtain ⟨x,mx,bx⟩ := ((eventually_clear p.level u).and
    (eventually_all.mpr fun k ↦ eventually_ge_atTop ((B k).slab u.root).hi)).exists
  choose c ca cx using fun h ↦
    ((eventually_ge_atTop (a h)).and (eventually_clear (fun _ ↦ x) (t h))).exists
  choose A gen eqn aa using fun h ↦ Clear.plate (I:=⟨a h,c h⟩) (ac h)
  choose top atp btp using fun j ↦
    ((eventually_all.mpr fun h ↦ eventually_ge_atTop ((A h).slab j).hi).and
      (eventually_all.mpr fun k ↦ eventually_ge_atTop ((B k).slab j).hi)).exists
  let D : Plate := ⟨i,ne,fun j ↦ ⟨p.level j, if j = u.root then x else top j⟩⟩
  obtain ⟨s,us,dr⟩ := p.drape D u uf
  obtain ⟨y,xy,ty⟩ := ((eventually_ge_atTop x).and (eventually_clear p.level s)).exists
  have lo : (D.slab s.root).lo ≤ x := by rw [us.root]; exact mx.le
  let d : Tableau p i := ⟨u,s,x,y,D,us,us.face.trans uf,xy,mx,ty,rfl,
    fun _ _ ↦ le_rfl,by simp [D,us.root],lo,dr⟩
  refine ⟨d,fun h ↦ ⟨ut h,c h,ca h,A h,gen h,eqn h,?_,cx h⟩,fun k ↦ ?_⟩
  · have sub := (tf h).trans (gen h).face.le
    change D ≤ (A h).left u.root x
    refine ⟨sub,fun j hj ↦ ?_⟩
    have bd := aa h j (sub hj)
    rcases eq_or_ne j u.root with rfl | e
    · rw [Plate.left,Plate.replace_slab_same]
      exact ⟨bd,by simp [D]⟩
    rw [Plate.left,Plate.replace_slab_ne _ e]
    exact ⟨bd,by simpa [D,e] using atp j h⟩
  · change D ≤ B k
    refine ⟨bf k,fun j hj ↦ ⟨ba k j (bf k hj),?_⟩⟩
    rcases eq_or_ne j u.root with rfl | e
    · simpa [D] using bx k
    simpa [D,e] using btp j k

lemma hit_plate (ne : i.Nonempty) (B : Plate) (hi : i ⊆ B.face) (a : B.Above p.level) :
    ∃ d : Tableau p i, d.D ≤ B := by
  obtain ⟨d,-,e⟩ := meet ne Empty.elim Empty.elim (fun _ : Unit ↦ B)
    (fun h ↦ h.elim) (fun h ↦ h.elim) (fun _ ↦ hi) (fun _ ↦ a)
  exact ⟨d,e ()⟩

lemma hit_probe (ne : i.Nonempty) (t : Scene) (hi : i ⊆ t.face) (a) (c : Clear p.level t a) :
    ∃ d : Tableau p i, d.Ample t a := by
  obtain ⟨d,e,-⟩ := meet ne (fun _ : Unit ↦ t) (fun _ ↦ a) Empty.elim
    (fun _ ↦ hi) (fun _ ↦ c) (fun h ↦ h.elim) (fun h ↦ h.elim)
  exact ⟨d,e ()⟩

lemma lower {H : Type} [Finite H] (ne : i.Nonempty) (e : H → Tableau p i) :
    ∃ d, ∀ h, d ≤ e h := by
  obtain ⟨d,a,b⟩ := meet ne
    (Sum.elim (fun h ↦ (e h).u) fun h ↦ (e h).s)
    (Sum.elim (fun h ↦ (e h).x) fun h ↦ (e h).y)
    (fun h ↦ (e h).D)
    (Sum.rec (fun h ↦ (e h).face_u.ge) fun h ↦ (e h).face.ge)
    (Sum.rec (fun h ↦ (e h).mx) fun h ↦ (e h).ty)
    (fun h ↦ (e h).here.ge)
    (fun h ↦ (e h).above)
  exact ⟨d,fun h ↦ Relation.ReflTransGen.single
    (show Covers d (e h) from ⟨b h,a (.inl h),a (.inr h)⟩)⟩

instance : IsCodirectedOrder (Tableau p i) := by
  constructor
  intro d e
  obtain ⟨f,m⟩ := lower (show i.Nonempty from d.face ▸ d.s.nonempty)
    (fun b ↦ if b = true then e else d)
  exact ⟨f,m false,m true⟩

end Tableau


namespace Truss

variable {p : Cfg} [fl : Flooring p] {C : Type*} [Category.{v} C] [Abelian C]
    [HasLimitsOfSize.{0,0} C] [AB5StarOfSize.{0,0} C]
    {X : p.Plays ⥤ C}

lemma project_reel (F : FaceLimit X) (r : Regular X base) (i : Finset ℝ) :
    IsReel (fun d : Tableau p i ↦ project F d.s d.face.ge) where
  epi d := project_epi F r d.s d.face.symm
  factors {d _} h := project_refine F r d.face.ge (Tableau.monotone_s h)
  joint h := by
    refine F.hom_ext fun t e ↦ ?_
    obtain ⟨a,c⟩ := (eventually_clear p.level t).exists
    obtain ⟨d,b⟩ := Tableau.hit_probe (show i.Nonempty from e ▸ t.val.nonempty) t e.ge a c
    obtain ⟨k,v⟩ := project_refine F r d.face.ge (d.us.le.trans b.1)
    let j : p.Crew t := ⟨t,t.property,Trim.refl _⟩
    let pi : wide X t ⟶ X.obj t := limit.π _ j
    have eqn : project F t e.ge ≫ pi = F.proj t e.ge :=
      project_π F t e.ge j
    rw [← eqn,← v]
    rw [Category.assoc (project ..), ← Category.assoc, h d, Category.assoc]

end Truss
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
