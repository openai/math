module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Paint.Mono
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Paint.Edge

/-!
# Source in single-object groups

To specify a map on vertical homology, `table_glue` lets us give compatible
maps on the one-object categories of automorphisms.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

noncomputable section

namespace BSD.P6.PathMark.Paint

variable {C D E : Type 1} [Category.{0} C] [Category.{0} D] [Category.{0} E]

/-- Single-object category of automorphisms. -/
structure Table (X : C) : Type 1 where
  seat ::

variable {X : C}

instance : Unique (Table X) := ⟨⟨.seat⟩, by rintro ⟨⟩; rfl⟩

instance : Category (Table X) where
  Hom _ _ := X ≅ X
  id _ := Iso.refl X
  comp f g := f.trans g
  id_comp := fun _ => Iso.ext (Category.id_comp _)
  comp_id := fun _ => Iso.ext (Category.comp_id _)
  assoc := fun _ _ _ => Iso.ext (Category.assoc ..)

abbrev mat {i j : Table X} (f : i ⟶ j) : X ≅ X := f

instance {i j : Table X} (f : i ⟶ j) : IsIso f :=
  ⟨(mat f).symm, Iso.ext (mat f).hom_inv_id, Iso.ext (mat f).inv_hom_id⟩

def dine (X : C) : Table X ⥤ C where
  obj _ := X
  map f := (mat f).hom
  map_id _ := rfl
  map_comp _ _ := rfl

theorem dine_emb : Emb (dine X) :=
  ⟨fun _ _ _ => Subsingleton.elim _ _, fun h => Iso.ext h⟩


theorem dine_lift {I : Type*} [Category* I] [∀ {i j : I} (f : i ⟶ j), IsIso f]
    (F : I ⥤ C) (h : ∀ i, F.obj i = X) :
    ∃ G : I ⥤ Table X, G ⋙ dine X = F := by
  let R := renameObj F (fun _ => X) (fun i => eqToIso (h i))
  let G : I ⥤ Table X := {
    obj := fun _ => .seat
    map := fun f => R.mapIso (asIso f)
    map_id := fun i => Iso.ext (R.map_id i)
    map_comp := fun f g => Iso.ext (R.map_comp f g)
  }
  exact ⟨G, rename_eq F _ h⟩

/-! ### Projection to a component -/

def bulb (t : Tile C) := bud (t.p.obj 0)

open Classical in
def projectTo (s : Stem C) : Row C →ₗ[ℚ] Row C :=
  Free.lift fun t => if bulb t = s then dot t else 0

open Classical in
theorem projectTo_dab {n} (s : Stem C) (p : Wire n ⥤ C) :
    projectTo s (dab p) = if bud (p.obj 0) = s then dab p else 0 := Free.lift_dot ..

theorem bulb_stable {n} (p : Wire n ⥤ C) (i j) : bud (p.obj i) = bud (p.obj j) :=
  bud_iso (asIso (p.map (hop i j)))

theorem projectTo_bd (s : Stem C) (x) :
    projectTo s (bd x) = bd (projectTo s x) := by
  classical
  induction x using Row.ind with
  | tile n p =>
    cases n with
    | zero => rw [projectTo_dab]; split <;> simp
    | succ n =>
      have h (i : Fin (n+1)) (b : Bit) :
          bud (p.obj ((pin i b).obj 0)) = bud (p.obj 0) := bulb_stable ..
      rw [projectTo_dab]; split <;> rename_i e <;>
        simp [bd_dab, door, projectTo_dab, h, e]
  | _ => simp_all

theorem sum_projectTo (x : Row C) : ∃ g : Finset (Stem C), ∑ s ∈ g, projectTo s x = x := by
  classical
  let g := x.support.image bulb
  refine ⟨g, Free.supportInd x ?_ ?_ ?_ ?_⟩
  · simp
  · intro y z h k; simp [Finset.sum_add_distrib, h,k]
  · intro c y h; simp [← Finset.smul_sum, h]
  · intro t ht
    have : bulb t ∈ g := Finset.mem_image_of_mem _ ht
    simp [projectTo, this]

variable {d : ℤ}


namespace Stem

def skeleton : C ⥤ C :=
  renameObj (𝟭 C) (fun X => (bud X).pick) repIso

theorem carry_tile (s : Stem C) (t : Tile C) :
    ∃ x : Row (Table s.pick), At t.n x ∧
      push (dine _) x = push skeleton (projectTo s (dot t)) := by
  classical
  obtain ⟨n,p⟩ := t
  rw [show dot _ = dab p from rfl, projectTo_dab]
  split
  · rename_i e
    obtain ⟨q,hq⟩ := dine_lift (X := s.pick) (p ⋙ skeleton)
      (fun i => congrArg pick ((bulb_stable _ i 0).trans e))
    exact ⟨dab q, at_dab q, by simp [hq]⟩
  · exact ⟨0, (grade _ _).zero_mem, by simp⟩

/-- Project to a component and carry to its representative table. -/
def carry (s : Stem C) : Row C →ₗ[ℚ] Row (Table s.pick) :=
  Free.lift fun t => (s.carry_tile t).choose

theorem push_carry (s : Stem C) (x) :
    push (dine _) (s.carry x) = push skeleton (projectTo s x) := by
  induction x using Row.ind with
  | tile n p =>
    rw [show dab p = dot _ from rfl, carry, Free.lift_dot]
    exact (s.carry_tile _).choose_spec.2
  | _ => simp_all

theorem carry_bd (s : Stem C) (x) : s.carry (bd x) = bd (s.carry x) := by
  apply dine_emb.push
  rw [push_bd, push_carry, push_carry, projectTo_bd, push_bd]

theorem carry_at (s : Stem C) {x} (hx : At d x) : At d (s.carry x) := by
  refine hx.ind ?_ (by rw [map_zero]; exact (grade ..).zero_mem) ?_ ?_
  · rintro n p rfl
    rw [show dab p = dot _ from rfl, carry, Free.lift_dot]
    exact (s.carry_tile _).choose_spec.1
  · intro x y h k; rw [map_add]; exact (grade ..).add_mem h k
  · intro c x h; rw [map_smul]; exact (grade ..).smul_mem c h

theorem carry_cy (s : Stem C) {x} (hx : x ∈ Cy C d) : s.carry x ∈ Cy _ d := by
  rw [mem_cy] at *
  exact ⟨s.carry_at hx.1, by rw [← carry_bd,hx.2,map_zero]⟩

def seat (s : Stem C) : V C d →ₗ[ℚ] V (Table s.pick) d :=
  (wash C d).map (wash _ d) s.carry (fun _ => s.carry_cy) (by
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨_, s.carry_at hy, (s.carry_bd y).symm⟩)

theorem seat_mark (s : Stem C) (x : Cy C d) :
    s.seat (mark x) = mark ⟨_, s.carry_cy x.property⟩ := rfl

end Stem

/-- Vertical homology generated by the single-object groups.
Variant with explicit decomposition. -/
theorem table_sum (z : V C d) :
    ∃ (g : Finset (Stem C)) (f : ∀ s : Stem C, V (Table s.pick) d),
      ∑ s ∈ g, run (dine _) (f s) = z := by
  classical
  obtain ⟨x,rfl⟩ := rep z
  obtain ⟨g,hg⟩ := sum_projectTo x.val
  refine ⟨g, fun s => s.seat (mark x), ?_⟩
  have e : 𝟭 C ≅ Stem.skeleton := renameIso ..
  conv_rhs => rw [← run_id (mark x), run_iso e]
  simp only [Stem.seat_mark, run_mark, ← map_sum]
  congr 1; apply Subtype.ext
  simp [Stem.push_carry, ← map_sum, hg]

/-- Vertical homology generated by the single-object groups. -/
@[elab_as_elim] theorem table_ind {motive : V C d → Prop} (z)
    (seat : ∀ (X : C) (x : V (Table X) d), motive (run (dine X) x))
    (zero : motive 0) (add : ∀ x y, motive x → motive y → motive (x+y)) : motive z := by
  obtain ⟨g,f,rfl⟩ := table_sum z
  exact Finset.sum_induction _ _ (fun _ _ => add _ _) zero (fun _ _ => seat _ _)

/-! ### Gluing functionals on tables -/

def Table.conj {Y : C} (e : X ≅ Y) : Table X ⥤ Table Y where
  obj _ := .seat
  map f := e.symm.trans ((mat f).trans e)
  map_id _ := Iso.ext (show e.inv ≫ 𝟙 X ≫ e.hom = 𝟙 Y by simp)
  map_comp f g := Iso.ext (show
    e.inv ≫ ((mat f).hom ≫ (mat g).hom) ≫ e.hom =
      (e.inv ≫ (mat f).hom ≫ e.hom) ≫ e.inv ≫ (mat g).hom ≫ e.hom by simp)

def dine_conjIso {Y : C} (e : X ≅ Y) : dine X ≅ Table.conj e ⋙ dine Y :=
  renameIso ..

open Classical in
theorem project_dine (s : Stem C) (x : Row (Table X)) :
    projectTo s (push (dine X) x) = if bud X = s then push (dine X) x else 0 := by
  induction x using Row.ind with
  | tile => rw [push_dab,projectTo_dab]; rfl
  | _ => simp_all <;> split <;> simp

theorem Stem.seat_dine_ne {s : Stem C} (h : bud X ≠ s) (x : V (Table X) d) :
    s.seat (run (dine X) x) = 0 := by
  classical
  obtain ⟨x,rfl⟩ := rep x
  rw [run_mark, seat_mark, ← map_zero mark]
  congr 1; apply Subtype.ext; apply dine_emb.push
  simp [push_carry, project_dine, h]

theorem Stem.seat_dine (x : V (Table X) d) :
    (bud X).seat (run (dine X) x) = run (Table.conj (repIso X)) x := by
  classical
  obtain ⟨x,rfl⟩ := rep x
  rw [run_mark, seat_mark, run_mark]
  congr 1; apply Subtype.ext; apply dine_emb.push
  simp [push_carry, project_dine, push_push]; rfl

variable {A : Type*} [AddCommGroup A] [Module ℚ A]

theorem table_glue (f : ∀ X : C, V (Table X) d →ₗ[ℚ] A)
    (h : ∀ {X Y} (e : X ≅ Y) x, f Y (run (Table.conj e) x) = f X x) :
    ∃ g : V C d →ₗ[ℚ] A, ∀ X x, g (run (dine X) x) = f X x := by
  let a (s : Stem C) := (f s.pick).comp s.seat
  have h0 (X : C) (x) {s : Stem C} (e : s ≠ bud X) :
      a s (run (dine X) x) = 0 := by simp [a, Stem.seat_dine_ne e.symm]
  have hf (x) : Function.HasFiniteSupport (fun s => a s x) := by
    induction x using table_ind with
    | seat X x =>
      refine (Set.finite_singleton (bud X)).subset ?_
      intro s hmem
      exact of_not_not fun e => hmem (h0 X x e)
    | zero => simp [Function.HasFiniteSupport]
    | add x y hx hy =>
      simp only [map_add]
      exact (Set.Finite.union hx hy).subset (Function.support_add _ _)
  let g : V C d →ₗ[ℚ] A := {
    toFun := fun x => ∑ᶠ s, a s x
    map_add' := by
      intros; simp only [map_add]; exact finsum_add_distrib (hf _) (hf _)
    map_smul' := by intro c x; simp; exact (smul_finsum' c (hf x)).symm
  }
  refine ⟨g, fun X x => (finsum_eq_single (fun s => a s (run (dine X) x))
    (bud X) (fun _ => h0 X x)).trans ?_⟩
  simp [a, Stem.seat_dine, h]

end BSD.P6.PathMark.Paint
end
end OAI.NumberTheory.BirchSwinnertonDyer
