module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Trail
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Die
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Forms.Sub

/-!
# Ungraded row

On finite affine diagrams, testing acyclicity of relative Ω rows is equivalent
to testing it on each homogeneous degree separately.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open Function

namespace Cx.Edge

variable {A B : Edge}

/-- Split-off summand. -/
structure Slice (A B : Edge) where
  i : B.Map A
  p : A.Map B
  left (n) : LeftInverse (p.l.f n) (i.l.f n)
  right (n) : LeftInverse (p.r.f n) (i.r.f n)

lemma Slice.clear (s : Slice A B) (h : A.f.ClearRow) : B.f.ClearRow := by
  constructor
  · intro n x
    obtain ⟨y,hy⟩ := h.surj _ (s.i.r.f n x)
    exact ⟨s.p.l.f n y,by rw [s.p.comm,hy,s.right n]⟩
  · intro x hx dx
    have y := h.zero (s.i.l.f 0 x) (by rw [s.i.comm,hx,map_zero]) (s.i.l.cocycle dx)
    exact (s.left _).injective (by rw [y,map_zero])
  · intro n x hx dx
    obtain ⟨y,hy,dy⟩ := h.succ n (s.i.l.f _ x) (by rw [s.i.comm,hx,map_zero]) (s.i.l.cocycle dx)
    exact ⟨s.p.l.f _ y,by rw [s.p.comm,hy,map_zero],by rw [s.p.l.comm,dy,s.left _]⟩

lemma Slice.of_sum {B : ℕ → Edge} (s : ∀ i, Slice A (B i))
    (l : ∀ n x, ∃ t : Finset ℕ, ∑ i ∈ t, (s i).i.l.f n ((s i).p.l.f n x) = x)
    (r : ∀ n x, ∃ t : Finset ℕ, ∑ i ∈ t, (s i).i.r.f n ((s i).p.r.f n x) = x)
    (h : ∀ i, (B i).f.ClearRow) : A.f.ClearRow := by
  constructor
  · intro n x
    choose y hy using fun i => (h i).surj n ((s i).p.r.f n x)
    obtain ⟨t,e⟩ := r n x
    exact ⟨∑ i ∈ t, (s i).i.l.f n (y i),by simp only [map_sum,Map.comm,hy,e]⟩
  · intro x hx dx
    obtain ⟨t,e⟩ := l 0 x
    rw [← e]
    apply Finset.sum_eq_zero
    intro i _
    rw [(h i).zero _ (by rw [Map.comm,hx,map_zero]) ((s i).p.l.cocycle dx),map_zero]
  · intro n x hx dx
    choose y hy dy using fun i => (h i).succ n ((s i).p.l.f _ x)
      (by rw [Map.comm,hx,map_zero]) ((s i).p.l.cocycle dx)
    obtain ⟨t,e⟩ := l _ x
    exact ⟨∑ i ∈ t, (s i).i.l.f n (y i),
      by simp [Map.comm,hy],by simp only [map_sum,Hom.comm,dy,e]⟩

end Cx.Edge

namespace DR.Skin

open CategoryTheory Cx

variable {ι : Type 1} {K : Type} [CommRing K] {X Y E B : Over (spec K)}
    {π : B ⟶ Y} {p : E ⟶ X} {P : Skin ι B} {Q : Skin ι E}

structure Dress (P : Skin ι B) (π : B ⟶ Y) where
  atW {n} (w : Fin n → ι) : Die (P.cloth π w)

namespace Dress
variable (d : Dress P π)

def allΩ : CoAb where
  X n := .of (∀ w : Fin n → ι, (d.atW w).Ω)
  map α := .pi fun w => ((d.atW _).bar (d.atW _) (P.face π α w)).toAddMonoidHom.comp
    (Pi.evalAddMonoidHom _ (w ∘ α))
  map_id n x := funext fun w => by
    change (d.atW w).bar _ (P.face π (.id n) w) _ = x w
    erw [face_id,Die.bar_id]
    rfl
  map_comp β α x := funext fun w => by
    change (d.atW _).bar _ (P.face π (β.comp α) w) _ =
      (d.atW _).bar _ (P.face π β w)
        ((d.atW _).bar _ (P.face π α _) (x ((w ∘ β) ∘ α)))
    rw [Die.bar_bar, face_face]
    rfl

abbrev row := d.allΩ.trail

def part (i : ℕ) : d.row.Hom d.row :=
  d.allΩ.trailMap d.allΩ (fun _ => AddMonoidHom.piMap (fun _ => Forms.proj _ i))
    (fun α x => funext fun w =>
      Forms.map_proj ((d.atW _).allows (d.atW w) (P.face π α w)) i (x _))

lemma sum [Finite ι] (n) (x : d.row.X n) :
    ∃ t : Finset ℕ, ∑ i ∈ t, (d.part i).f n x = x := by
  classical
  let := Fintype.ofFinite ι
  choose s hs using fun w => Forms.finite_proj (x w)
  refine ⟨Finset.univ.biUnion s, funext fun w => ?_⟩
  erw [Finset.sum_apply]
  exact hs w _ (Finset.subset_biUnion_of_mem s (Finset.mem_univ w))

def dec (I : Band) (i) : ((P.loom π (forms I K)).row i).trail.Hom d.row :=
  CoAb.trailMap _ _ (fun _ => AddMonoidHom.piMap (fun w => (d.atW w).see))
    (fun α x => funext fun w => ((d.atW _).see_shift (d.atW w) (P.face π α w) (x _)).symm)

variable {I : Band} {i : ℕ} (h : I.lo ≤ i ∧ I.sees i)

lemma dec_inj (n) : Injective ((d.dec I i).f n) :=
  fun _ _ e => funext fun w => (d.atW w).see_inj (congrFun e w)

lemma part_dec (n x) :
    (d.part i).f n ((d.dec I i).f n x) = (d.dec I i).f n x :=
  funext fun w => (d.atW w).grade (x w)

include h

lemma put_exists (n x) : ∃ y, (d.dec I i).f n y = (d.part i).f n x := by
  choose y hy using fun w => (d.atW w).realize h.1 h.2 (Forms.proj_mem (x w))
  exact ⟨y,funext hy⟩

def put (h : I.lo ≤ i ∧ I.sees i) :
    d.row.Hom ((P.loom π (forms I K)).row i).trail where
  f n := AddMonoidHom.mk' (fun x => (d.put_exists h n x).choose) (by
    intro x y
    apply d.dec_inj n
    rw [(d.put_exists h n (x+y)).choose_spec,map_add,map_add,(d.put_exists h _ _).choose_spec,
      (d.put_exists h _ _).choose_spec])
  comm n x := by
    apply d.dec_inj _
    simp only [AddMonoidHom.mk'_apply]
    rw [← Hom.comm,(d.put_exists h _ _).choose_spec,(d.put_exists h _ _).choose_spec,Hom.comm]

lemma dec_put (n x) : (d.dec I i).f n ((d.put h).f n x) = (d.part i).f n x :=
  (d.put_exists h n x).choose_spec

lemma put_dec (n) : LeftInverse ((d.put h).f n) ((d.dec I i).f n) :=
  fun _ => d.dec_inj n (by rw [dec_put,part_dec])

omit h in
lemma sum_put [Finite ι] (n) (x : d.row.X n)
    (J : ℕ → Band) (g : ∀ j, (J j).lo ≤ j ∧ (J j).sees j) :
    ∃ t : Finset ℕ, ∑ j ∈ t, (d.dec (J j) j).f n ((d.put (g j)).f n x) = x := by
  simp only [dec_put]
  exact d.sum n x

end Dress

lemma row_empty (P : Skin ι B) (π : B ⟶ Y) {I : Band} {i : ℕ}
    (h : ¬ (I.lo ≤ i ∧ I.sees i)) (n)
    (x : ((P.loom π (forms I K)).row i).X n) : x = 0 :=
  funext fun _ => of_not_not fun k => h (active_on _ k)

namespace Arrow

variable (a : Q.Arrow p P π) (d : P.Dress π) (e : Q.Dress p)

def ink : d.row.Hom e.row :=
  CoAb.trailMap _ _ (fun _ => AddMonoidHom.piMap
    (fun w => ((d.atW w).bar (e.atW w) (a.obj w)).toAddMonoidHom))
    (fun α x => funext fun w => by
      change (e.atW _).bar _ (Q.face p α w) ((d.atW _).bar _ (a.obj _) (x _)) =
        (d.atW w).bar _ (a.obj w) ((d.atW _).bar _ (P.face π α w) (x _))
      rw [Die.bar_bar, Die.bar_bar, obj_face])

lemma ink_dec (I i n x) :
    (a.ink d e).f n ((d.dec I i).f n x) =
      (e.dec I i).f n (((a.weave (forms I K)).trail i).f n x) :=
  funext fun w => ((d.atW w).see_shift (e.atW w) (a.obj w) (x w)).symm

lemma ink_part (i n x) :
    (a.ink d e).f n ((d.part i).f n x) =
      (e.part i).f n ((a.ink d e).f n x) :=
  funext fun w => Forms.map_proj ((d.atW w).allows (e.atW w) (a.obj w)) i (x w)

def slice {I : Band} {i} (h : I.lo ≤ i ∧ I.sees i) :
    Edge.Slice ⟨_,_,a.ink d e⟩
      ⟨_,_,(a.weave (forms I K)).trail i⟩ where
  i := ⟨_,_,a.ink_dec d e I i⟩
  p := ⟨d.put h,e.put h,fun n x => e.dec_inj (I:=I) (i:=i) n (by
    change (e.dec I i).f n (((a.weave (forms I K)).trail i).f n _) =
      (e.dec I i).f n ((e.put h).f n ((a.ink d e).f n x))
    rw [← a.ink_dec d, Dress.dec_put, Dress.dec_put, ink_part])⟩
  left := d.put_dec h
  right := e.put_dec h

variable {a d e}

lemma ink_clear (h : (a.ink d e).ClearRow) (I i) :
    ((a.weave (forms I K)).trail i).ClearRow := by
  by_cases m : I.lo ≤ i ∧ I.sees i
  · exact (a.slice d e m).clear h
  exact ⟨fun _ _ => ⟨0,(map_zero _).trans (Q.row_empty p m ..).symm⟩,
    fun _ _ _ => P.row_empty π m ..,
    fun _ _ _ _ => ⟨0,map_zero _,(map_zero _).trans (P.row_empty π m ..).symm⟩⟩

lemma ink_of_spot [Finite ι]
    (h : ∀ i, ((a.weave (forms (spot i) K)).trail i).ClearRow) :
    (a.ink d e).ClearRow :=
  let m (i) : (spot i).lo ≤ i ∧ (spot i).sees i := ⟨le_rfl,Nat.lt_succ_self _⟩
  Edge.Slice.of_sum (fun i => a.slice d e (m i))
    (fun n x => d.sum_put n x spot m) (fun n x => e.sum_put n x spot m) h

end Arrow
end DR.Skin
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
