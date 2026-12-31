module

public import OAI.NumberTheory.Langlands.AF.SubquotDense
public import OAI.NumberTheory.Langlands.AFBasic
public import OAI.NumberTheory.Langlands.ATBasic

/-! # Extension theorem on two variables -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.AJ

open scoped Ac

/-- Dense detection and extension in a fixed target. -/
structure Detect {I C : Ac} [Abel C] (A : AF I C) (E : Ac) [Abel E] : Prop where
  ext {F G : AF C E} (h : F.Exact) (k : G.Exact) {s t : AT F G} :
    (∀ i, s.app (A i) = t.app (A i)) → s = t
  lift {F G : AF C E} (h : F.Exact) (k : G.Exact)
      (s : AI (A.seq F) (A.seq G)) :
    (∀ {i} (p : Sb (A i)), (s.app i).hom.push (F.sub p) = G.sub p) →
    ∃ t : AI F G, ∀ i, t.app (A i) = s.app i

/-- Biadditive functor, separately. -/
structure Mat (C D E : Ac) where
  row : C → AF D E
  map {c c'} : Mor c c' → AT (row c) (row c')
  map_aid (c d) : (map (aid c)).app d = aid _
  map_seq {c c' c''} (f : Mor c c') (g : Mor c' c'') (d) :
    (map (f ≫ₐ g)).app d = (map f).app d ≫ₐ (map g).app d
  map_add {c c'} (f g : Mor c c') (d) :
    (map (f + g)).app d = (map f).app d + (map g).app d

namespace Mat

variable {I J C D E : Ac}

variable (F G : Mat C D E)

@[implicit_reducible]
def col (d : D) : AF C E where
  obj c := F.row c d
  map f := (F.map f).app d
  map_aid _ := F.map_aid ..
  map_seq _ _ := F.map_seq ..
  map_add _ _ := F.map_add ..

def drop {d d'} (g : Mor d d') : AT (F.col d) (F.col d') where
  app c := (F.row c).map g
  natural f := ((F.map f).natural g).symm

/-- Natural in each variable. -/
structure Move where
  app : ∀ c d, Mor (F.row c d) (G.row c d)
  row (c) {d d'} (g : Mor d d') : (F.row c).map g ≫ₐ app c _ = app c _ ≫ₐ (G.row c).map g
  col (d) {c c'} (f : Mor c c') : (F.col d).map f ≫ₐ app _ d = app _ d ≫ₐ (G.col d).map f

structure Comparison where
  app : ∀ c d, IsoA (F.row c d) (G.row c d)
  row (c) {d d'} (g : Mor d d') :
    (F.row c).map g ≫ₐ (app c _).hom = (app c _).hom ≫ₐ (G.row c).map g
  col (d) {c c'} (f : Mor c c') :
    (F.col d).map f ≫ₐ (app _ d).hom = (app _ d).hom ≫ₐ (G.col d).map f

variable {F G} {H : Mat C D E}

def Comparison.hom (u : Comparison F G) : Move F G :=
  ⟨fun c d => (u.app c d).hom,u.row,u.col⟩

def Move.across (u : Move F G) (d) : AT (F.col d) (G.col d) :=
  ⟨fun c => u.app c d,u.col d⟩

def Move.down (u : Move F G) (c) : AT (F.row c) (G.row c) :=
  ⟨u.app c,u.row c⟩

def Move.seq (u : Move F G) (v : Move G H) : Move F H where
  app c d := u.app c d ≫ₐ v.app c d
  row c _ _ g := ((u.down c).seq (v.down c)).natural g
  col d _ _ f := ((u.across d).seq (v.across d)).natural f

variable [Abel C] [Abel D] [Abel E]

structure Exact (F : Mat C D E) : Prop where
  row c : (F.row c).Exact
  col d : (F.col d).Exact

variable {A : AF I C} {B : AF J D}

theorem detect (a : Detect A E) (b : Detect B E) (f : F.Exact) (g : G.Exact)
    (u v : Move F G) (h : ∀ i j, u.app (A i) (B j) = v.app (A i) (B j)) (c d) :
    u.app c d = v.app c d := by
  suffices u.across d = v.across d from congrArg (fun t => t.app c) this
  apply a.ext (f.col d) (g.col d)
  intro i
  suffices u.down (A i) = v.down (A i) from congrArg (fun t => t.app d) this
  exact b.ext (f.row _) (g.row _) (h i)

private theorem push (b : Detect B E) (f : F.Exact) (g : G.Exact)
    {c} (u : AT (F.row c) (G.row c)) (p : Sb c)
    (h : ∀ j, (u.app (B j)).push ((F.col (B j)).sub p) ≤ (G.col (B j)).sub p) (d) :
    (u.app d).push ((F.col d).sub p) ≤ (G.col d).sub p := by
  let t := ((F.map p.incl).seq u).seq (G.map p.proj)
  have r (d) : (u.app d).push ((F.col d).sub p) ≤ (G.col d).sub p ↔ t.app d = 0 := by
    rw [(g.col d).sub_eq_ker_proj, AF.sub, ← Mor.range_seq, Mor.range_le_ker_iff]
    rfl
  have e : t = 0 := b.ext (f.row _) (g.row _) (fun j => (r _).mp (h j))
  rw [r,e,AT.zero_app]

private theorem both (b : Detect B E) (f : F.Exact) (g : G.Exact)
    {c} (u : AI (F.row c) (G.row c)) (p : Sb c)
    (h : ∀ j, (u.app (B j)).hom.push ((F.col (B j)).sub p) = (G.col (B j)).sub p) (d) :
    (u.app d).hom.push ((F.col d).sub p) = (G.col d).sub p := by
  apply le_antisymm
  · exact push b f g u.hom p (fun j => (h j).le) d
  · rw [← (u.app d).inv_monic.push_le_push, ← Mor.seq_push, IsoA.hom_inv,Mor.aid_push]
    apply push b g f u.inv
    intro j
    rw [AI.inv_app, ← h, ← Mor.seq_push, IsoA.hom_inv,Mor.aid_push]

/-- Extension of a natural isomorphism respecting subobjects
in each variable, to all objects jointly. -/
theorem extend (a : Detect A E) (b : Detect B E) (f : F.Exact) (g : G.Exact)
    (s : ∀ i j, IsoA (F.row (A i) (B j)) (G.row (A i) (B j)))
    (sr : ∀ i {j j'} (k : Mor j j'),
      (F.row (A i)).map (B.map k) ≫ₐ (s i _).hom =
        (s i _).hom ≫ₐ (G.row (A i)).map (B.map k))
    (sc : ∀ {i i'} (h : Mor i i') j,
      (F.col (B j)).map (A.map h) ≫ₐ (s _ j).hom =
        (s _ j).hom ≫ₐ (G.col (B j)).map (A.map h))
    (pr : ∀ i {j} (p : Sb (B j)),
      (s i j).hom.push ((F.row (A i)).sub p) = (G.row (A i)).sub p)
    (pc : ∀ {i} (p : Sb (A i)) j,
      (s i j).hom.push ((F.col (B j)).sub p) = (G.col (B j)).sub p) :
    ∃ t : Comparison F G, ∀ i j, t.app (A i) (B j) = s i j := by
  choose u eu using fun i =>
    b.lift (f.row _) (g.row _) ⟨s i, sr i⟩ (pr i)
  change ∀ i j, (u i).app (B j) = s i j at eu
  have m {i i'} (h : Mor i i') :
      (F.map (A.map h)).seq (u i').hom = (u i).hom.seq (G.map (A.map h)) := by
    apply b.ext (f.row _) (g.row _)
    intro j
    simp only [AT.seq_app,AI.hom_app,eu]
    exact sc h j
  choose v ev using fun d =>
    a.lift (f.col d) (g.col d)
      ⟨(fun i => (u i).app d), fun h => congrArg (fun t => t.app d) (m h)⟩
      (fun p => both b f g _ p (fun j => by rw [eu]; exact pc p j) d)
  change ∀ d i, (v d).app (A i) = (u i).app d at ev
  have n {d d'} (k : Mor d d') :
      (F.drop k).seq (v d').hom = (v d).hom.seq (G.drop k) := by
    apply a.ext (f.col _) (g.col _)
    intro i
    simp only [AT.seq_app,AI.hom_app,ev]
    exact (u i).natural k
  exact ⟨⟨(fun c d => (v d).app c),
    (fun c _ _ k => congrArg (fun t => t.app c) (n k)),
    fun d => (v d).natural⟩,fun i j => (ev _ i).trans (eu i j)⟩

end Mat
end OAI.NumberTheory.Langlands.FundamentalCurve.AJ
