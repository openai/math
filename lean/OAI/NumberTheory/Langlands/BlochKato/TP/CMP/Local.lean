module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Sys.Extension

/-!
# Extension by subdivision

Synthetic II Lemma 12.3 (first part). On our frame of areas,
restriction from sheaves to short fans is a full embedding. The image
is cut out precisely by subdivision alone.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

open Function

variable {R : Type} [Ring R] {h : ℝ}

namespace ShortFan

abbrev area (D : ShortFan h) := D.1.area

lemma mono : Monotone (area (h := h)) := fun _ _ p ↦ Fan.area_mono p

lemma cover (hp : 0 < h) (A : Area) :
    A ≤ ⨆ D : { D : ShortFan h // D.area ≤ A }, D.val.area := by
  intro X x
  exact Area.tiny _ hp fun Y p ys ↦ Fan.area_le.mp
    (le_iSup (fun D : { D : ShortFan h // D.area ≤ A } ↦ D.val.area)
      ⟨⟨Y,ys⟩,Fan.area_le.mpr (A.downward p.le x)⟩)

lemma induction {ι : Type} (U : ι → Area) {P : ShortFan h → Prop}
    (part : ∀ (D : ShortFan h) i, D.area ≤ U i → P D)
    (cut : ∀ (A : ShortFan h) (c : A.val.Cut),
      A.area ≤ ⨆ i, U i → P ⟨c.l,c.short_l A.property⟩ →
      P ⟨c.r,c.short_r A.property⟩ → P A)
    (A : ShortFan h) (u : A.area ≤ ⨆ i, U i) :
    P A := by
  obtain ⟨ε,ep,f⟩ := (Area.mem_iSup U).mp (Fan.area_le.mp u)
  refine Fan.cut_induction ep A.val (fun D ↦ ∀ hd, P ⟨D,hd⟩) ?_ ?_ A.property
  · intro D p s hd
    obtain ⟨i,du⟩ := f D p.le s
    exact part _ i (Fan.area_le.mpr du)
  · intro D c p left right _ hd
    exact cut ⟨D,hd⟩ c ((Fan.area_mono p.le).trans u) (left _) (right _)

end ShortFan

namespace Sys

public lemma local_germ (X : Sys R Area) (xs : X.Sheaf) (hp : 0 < h) : (X.germ h).Local where
  horizon := hp
  cut _ _ c := xs.pulls _ _ _ _ c.sup.ge c.inf.le

public lemma unit_bijective (X : Sys R Area) (xs : X.Sheaf) (hp : 0 < h) (A) :
    Bijective ((X.unit h).app A) := by
  constructor
  · intro x y eq
    exact xs.unique (fun D ↦ D.property) (ShortFan.cover hp A) x y
      (fun D ↦ congrArg ((X.germ h).evalShort D.val D.property) eq)
  · intro x
    let y (D : { D : ShortFan h // D.area ≤ A }) : X.val D.val.area :=
      (X.germ h).evalShort D.val D.property x
    have m : X.Matches y := by
      rintro ⟨D,d⟩ ⟨E,e⟩
      apply xs.unique (fun D ↦ D.property) (ShortFan.cover hp _)
      rintro ⟨F,f⟩
      rw [X.res_res, X.res_res]
      have fd : F ≤ D := Fan.area_le_area.mp (f.trans inf_le_left)
      have fe : F ≤ E := Fan.area_le_area.mp (f.trans inf_le_right)
      exact ((X.germ h).res_evalShort fd d x).trans ((X.germ h).res_evalShort fe e x).symm
    obtain ⟨w,e⟩ := xs.glue (fun D ↦ D.property) (ShortFan.cover hp A) y m
    exact ⟨w, ext_evalShort _ _ _ (fun D d ↦ e ⟨D,d⟩)⟩

namespace Local
variable {G : Germ R h} {ι : Type} (U : ι → Area)

/-- Separation from restriction to directly covered short tests. -/
lemma sep (l : G.Local) (A : ShortFan h) (u : A.area ≤ ⨆ i, U i)
    (x y : G.val A)
    (hxy : ∀ E (p : E ≤ A) i, E.area ≤ U i → G.res p x = G.res p y) :
    x = y := by
  revert x y
  refine ShortFan.induction U (P := fun A ↦ ∀ x y : G.val A,
    (∀ E (p : E ≤ A) i, E.area ≤ U i → G.res p x = G.res p y) → x = y)
    (fun D i d x y e ↦ by simpa using e D le_rfl i d)
    ?_ A u
  intro A f _ left right x y eq
  let B : ShortFan h := ⟨f.l,f.short_l A.property⟩
  let C : ShortFan h := ⟨f.r,f.short_r A.property⟩
  have b : B ≤ A := f.l_le
  have c : C ≤ A := f.r_le
  refine (l.cut _ A.property f (G.res b y) (G.res c y) (by simp)).unique ⟨left _ _ ?_, right _ _ ?_⟩
    ⟨rfl,rfl⟩
  all_goals intro E p i e; rw [res_res,res_res]; exact eq E _ i e

variable (y : ∀ i, G.extend.val (U i))

def Good (A : ShortFan h) (x : G.val A) : Prop :=
  ∀ E (p : E ≤ A) i (e : E.area ≤ U i),
    G.res p x = G.evalShort E e (y i)

variable {U y}

lemma restrict {A B : ShortFan h} {x : G.val A} (g : Good U y A x) (p : B ≤ A) :
    Good U y B (G.res p x) := by
  intro E q i e
  rw [res_res, g E _ i e]

lemma unique (l : G.Local) {A : ShortFan h} (u : A.area ≤ ⨆ i, U i) {v w}
    (gv : Good U y A v) (gw : Good U y A w) : v = w :=
  l.sep U A u v w (fun E p i e ↦ (gv E p i e).trans (gw E p i e).symm)

lemma exists_good (l : G.Local) (m : G.extend.Matches y) (A : ShortFan h) (u : A.area ≤ ⨆ i, U i) :
    ∃ x, Good U y A x := by
  refine ShortFan.induction U (P := fun D ↦ ∃ x, Good U y D x) ?_ ?_ A u
  · intro D i d
    refine ⟨G.evalShort D d (y i), ?_⟩
    intro E p j e
    rw [res_evalShort]
    exact congrArg (G.evalShort E (le_inf ((ShortFan.mono p).trans d) e)) (m i j)
  · rintro A f hA ⟨v,gv⟩ ⟨w,gw⟩
    let B : ShortFan h := ⟨f.l,f.short_l A.property⟩
    let C : ShortFan h := ⟨f.r,f.short_r A.property⟩
    have b : B ≤ A := f.l_le
    have c : C ≤ A := f.r_le
    let D : ShortFan h := ⟨f.m,f.short_m A.property⟩
    have db : D ≤ B := f.le_l
    have dc : D ≤ C := f.le_r
    have d : D ≤ A := le_trans db b
    obtain ⟨x,⟨vx,wx⟩,-⟩ := l.cut _ A.property f v w (l.unique ((ShortFan.mono d).trans hA)
      (restrict gv db) (restrict gw dc))
    refine ⟨x, ?_⟩
    intro E p i e
    let T : Bool → Area | false => B.area | true => C.area
    apply l.sep T E ((ShortFan.mono p).trans (f.sup.ge.trans
      (sup_le (le_iSup T false) (le_iSup T true))))
    intro F q j hF
    rw [res_res, res_evalShort]
    cases j
    · have fb : F ≤ B := Fan.area_le_area.mp hF
      rw [← G.res_res fb b, vx, gv F fb i ((ShortFan.mono q).trans e)]
    · have fc : F ≤ C := Fan.area_le_area.mp hF
      rw [← G.res_res fc c, wx, gw F fc i ((ShortFan.mono q).trans e)]

end Local

public lemma extend_sheaf (G : Germ R h) (l : G.Local) : G.extend.Sheaf where
  unique {ι U A} b u x y eq := by
    apply G.ext_evalShort
    intro D d
    apply l.sep U D (d.trans u)
    intro E p i e
    rw [res_evalShort, res_evalShort]
    exact congrArg (G.evalShort E e) (eq i)
  glue {ι U A} b u y m := by
    choose x g using fun (D : ShortFan h) (d : D.area ≤ A) ↦
      l.exists_good m D (d.trans u)
    refine ⟨⟨fun D d ↦ x D d.down, ?_⟩, ?_⟩
    · intro D E p d e
      exact l.unique (d.trans u) (Local.restrict (g E e) p) (g D d)
    · intro i
      apply G.ext_evalShort
      intro D d
      exact (G.res_self _).symm.trans (g D (d.trans (b i)) D le_rfl i d)

end Sys

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
