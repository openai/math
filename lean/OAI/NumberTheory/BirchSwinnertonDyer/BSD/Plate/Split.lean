module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Del

/-! Splitting of the exterior differential on complex manifolds, hence
anticommutation and the bicomplex identities. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Function Module
open scoped Topology ContDiff

namespace BSD.Plate

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {C : Scene X} {D : Scene Y}
    {x : X} {a b : C.Form} {f : X → Y} {c : D.Form}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {p q : ℤ}

namespace Stage
open Scene


@[elab_as_elim] lemma good_room_induction {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {z : F} {α : F → Blade F}
    {P : (F → Blade F) → Prop}
    (tensor : ∀ u : F → ℂ, (Room F).SmoothAt (Room ℂ) u z →
      ∀ b, P (fun y => u y • b))
    (add : ∀ α β, (Room F).Good α z → (Room F).Good β z → P α → P β → P (α+β))
    (h : (Room F).Good α z) : P α := by
  let b := finBasis ℂ (Blade F)
  let c i y := b.coord i (α y)
  have hc i : (Room F).SmoothAt (Room ℂ) (c i) z :=
    h.smooth.linear ((b.coord i).restrictScalars ℝ)
  have e : α = ∑ i, c i • (fun _ : F => b i) := by
    funext y; rw [Finset.sum_apply]; exact (b.sum_repr _).symm
  have z0 : P 0 := by simpa using! tensor _ ((Room F).smoothAt_const (Room ℂ) (c := 0)) 0
  rw [e]
  exact (Finset.sum_induction _ (fun a => (Room F).Good a z ∧ P a)
    (fun a b h k => ⟨h.1.add k.1,add _ _ h.1 k.1 h.2 k.2⟩)
    ⟨(Room F).good_zero,z0⟩
    (fun i _ => ⟨(good_const _).smul_fn (hc i), tensor _ (hc i) _⟩)).2

lemma SmoothAt.del_fn {u} (h : C.SmoothAt (Room ℂ) u x) :
    C.del (C.fn u) x = Blade.of ((C.J x).blue (C.dv u x)) := by
  rw [C.del_fn',right_apply,h.df_apply,Turn.right_zero,Blade.map_of]

lemma SmoothAt.delbar_fn {u} (h : C.SmoothAt (Room ℂ) u x) :
    C.delbar (C.fn u) x = Blade.of ((C.J x).red (C.dv u x)) :=
  SmoothAt.del_fn (C := C.opp) h

end Stage
namespace Scene

lemma del_const (b : Blade E) : (Salon E).del (fun _ => b) = 0 := by
  refine (Salon E).left_ext fun i => ?_
  rw [left_del_eq,map_zero]
  change (Salon E).left i ((Room E).d (fun _ => (Turn.std E).left (i-1) b)) = _
  rw [Stage.d_const,map_zero]

lemma delbar_const (b : Blade E) : (Salon E).delbar (fun _ => b) = 0 := by
  refine (Salon E).right_ext fun i => ?_
  rw [right_delbar_eq,map_zero]
  change (Salon E).right i ((Room E).d (fun _ => (Turn.std E).right (i-1) b)) = _
  rw [Stage.d_const,map_zero]

end Scene
namespace Stage
open Scene

section Salon
variable {z : E} {u : E → ℂ}

lemma SmoothAt.d_tensor (h : (Room E).SmoothAt (Room ℂ) u z) (b : Blade E) :
    (Room E).d (fun y => u y • b) z = Blade.of ((Room E).dv u z) * b := by
  change (Room E).d (u • (fun _ => b)) z = _
  rw [(good_const b).d_smul_fn h,h.df_apply,d_const]
  simp

lemma SmoothAt.del_tensor (h : (Room E).SmoothAt (Room ℂ) u z) (b : Blade E) :
    (Salon E).del (fun y => u y • b) z =
      Blade.of ((Turn.std E).blue ((Room E).dv u z)) * b := by
  change (Salon E).del (u • (fun _ => b)) z = _
  rw [Good.del_smul_fn (C := Salon E) (good_const b) h,
    SmoothAt.del_fn (C := Salon E) h,del_const,Pi.zero_apply,smul_zero,add_zero]
  rfl

lemma SmoothAt.delbar_tensor (h : (Room E).SmoothAt (Room ℂ) u z) (b : Blade E) :
    (Salon E).delbar (fun y => u y • b) z =
      Blade.of ((Turn.std E).red ((Room E).dv u z)) * b := by
  change (Salon E).delbar (u • (fun _ => b)) z = _
  rw [Good.delbar_smul_fn (C := Salon E) (good_const b) h,
    SmoothAt.delbar_fn (C := Salon E) h,delbar_const,Pi.zero_apply,smul_zero,add_zero]
  rfl

lemma Good.d_split_salon {α : E → Blade E} (h : (Room E).Good α z) :
    (Room E).d α z = (Salon E).del α z + (Salon E).delbar α z := by
  refine good_room_induction ?_ ?_ h
  · intro u hu b
    rw [hu.d_tensor,hu.del_tensor,hu.delbar_tensor, ← add_mul]
    erw [← map_add (Blade.of (E := E)), Turn.blue_add_red]
    rfl
  · intros; simp only [map_add,Pi.add_apply, *]; abel

end Salon

private lemma d_split_of_pull {g} (hc : D.Good c (f x)) (h : C.LocalIso D f g x)
    (e : C.d (C.pull D f c) x = C.del (C.pull D f c) x + C.delbar (C.pull D f c) x) :
    D.d c (f x) = D.del c (f x) + D.delbar c (f x) := by
  rw [hc.d_pull h.hol.smooth,hc.del_pull h.hol,hc.delbar_pull h.hol,
    ← Pi.add_apply, ← map_add,h.toLocalIso.pull_eq_iff] at e
  exact e

lemma Good.d_split (ha : C.Good a x) :
    C.d a x = C.del a x + C.delbar a x := by
  obtain ⟨s,r,h,-⟩ := C.exists_chart x
  have hr : C.Good a (r (s x)) := by rwa [h.eq]
  have e := d_split_of_pull hr h.symm ((hr.pull h.symm.hol.smooth).d_split_salon)
  rwa [h.eq] at e

lemma Good.agree_d_split (ha : C.Good a x) :
    C.Agree x (C.d a) (C.del a + C.delbar a) :=
  ha.eventually.mono fun _ h => h.d_split

/-- The three left-homogeneous components of `d² = 0`. -/
private lemma Good.square_sum (ha : C.Good a x) :
    (C.del (C.del a) + (C.del (C.delbar a) + C.delbar (C.del a)) + C.delbar (C.delbar a)) x = 0 := by
  rw [← ha.d_d]
  rw [C.d_congr ha.agree_d_split,map_add,Pi.add_apply, Pi.add_apply,Pi.add_apply,Pi.add_apply,
    ha.del.d_split,ha.delbar.d_split]
  abel

lemma Good.del_del (ha : C.Good a x) : C.del (C.del a) x = 0 := by
  refine left_induction (P := fun a => C.del (C.del a) x = 0) ?_ ?_ ha
  · intro i a h g
    have e : C.left (i+1+1)
        (C.del (C.del a) + (C.del (C.delbar a) + C.delbar (C.del a)) + C.delbar (C.delbar a)) x
        = 0 := by rw [left_apply,g.square_sum,map_zero]
    rw [map_add,map_add,map_add,h.del.del.eq,h.delbar.del.zero_of_ne (by omega),
      h.del.delbar.zero_of_ne (by omega),h.delbar.delbar.zero_of_ne (by omega),
      add_zero,add_zero,add_zero] at e
    exact e
  · intros; simp [*]

lemma Good.delbar_delbar (ha : C.Good a x) : C.delbar (C.delbar a) x = 0 :=
  Good.del_del (C := C.opp) ha

lemma Good.del_delbar_add (ha : C.Good a x) :
    C.del (C.delbar a) x + C.delbar (C.del a) x = 0 := by
  simpa [ha.del_del,ha.delbar_delbar] using ha.square_sum

lemma Good.del_delbar (ha : C.Good a x) : C.del (C.delbar a) x = - C.delbar (C.del a) x :=
  eq_neg_of_add_eq_zero_left ha.del_delbar_add

lemma Good.delbar_del (ha : C.Good a x) : C.delbar (C.del a) x = - C.del (C.delbar a) x :=
  eq_neg_of_add_eq_zero_right ha.del_delbar_add

lemma Good.agree_del_del (ha : C.Good a x) : C.Agree x (C.del (C.del a)) 0 :=
  ha.eventually.mono fun _ h => h.del_del

lemma Good.agree_del_delbar (ha : C.Good a x) :
    C.Agree x (C.del (C.delbar a)) (- C.delbar (C.del a)) :=
  ha.eventually.mono fun _ h => h.del_delbar

lemma Good.d_del (ha : C.Good a x) : C.d (C.del a) x = C.delbar (C.del a) x := by
  rw [ha.del.d_split,ha.del_del]; simp

lemma Good.del_d (ha : C.Good a x) : C.del (C.d a) x = C.del (C.delbar a) x := by
  rw [C.del_congr ha.agree_d_split]
  simp [ha.del_del]

lemma Good.left_d (ha : C.Good a x) (p) :
    C.left p (C.d a) x = C.del (C.left (p-1) a) x + C.delbar (C.left p a) x := by
  rw [del_left,sub_add_cancel,delbar_left,left_apply,ha.d_split,map_add]; rfl
lemma Good.agree_delbar_delbar (ha : C.Good a x) : C.Agree x (C.delbar (C.delbar a)) 0 :=
  ha.eventually.mono fun _ h => h.delbar_delbar

lemma Good.agree_delbar_del (ha : C.Good a x) :
    C.Agree x (C.delbar (C.del a)) (- C.del (C.delbar a)) :=
  ha.eventually.mono fun _ h => h.delbar_del

lemma Good.d_delbar (ha : C.Good a x) : C.d (C.delbar a) x = C.del (C.delbar a) x := by
  rw [ha.delbar.d_split,ha.delbar_delbar]; simp

lemma Good.delbar_d (ha : C.Good a x) : C.delbar (C.d a) x = C.delbar (C.del a) x := by
  rw [C.delbar_congr ha.agree_d_split]
  simp [ha.delbar_delbar]

lemma Good.right_d (ha : C.Good a x) (p) :
    C.right p (C.d a) x = C.delbar (C.right (p-1) a) x + C.del (C.right p a) x := by
  rw [delbar_right,sub_add_cancel,del_right,right_apply,ha.d_split,map_add]; exact add_comm ..

lemma Good.left_zero_d (ha : C.Good a x) :
    C.left 0 (C.d a) x = C.delbar (C.left 0 a) x := by
  rw [ha.left_d,C.leftTint.nonneg (show (0:ℤ)-1 < 0 by decide) a,map_zero,Pi.zero_apply,zero_add]
lemma Good.right_zero_d (ha : C.Good a x) :
    C.right 0 (C.d a) x = C.del (C.right 0 a) x := by
  rw [ha.right_d,C.rightTint.nonneg (show (0:ℤ)-1 < 0 by decide) a,map_zero,Pi.zero_apply,zero_add]
lemma Good.d_high (ha : C.Good a x) (h : ∀ᶠ y in 𝓝 x, (C.J y).High p (a y)) :
    (C.J x).High p (C.d a x) := by
  rw [ha.d_split]
  exact ((C.del_high_local h).mono (by omega)).add (C.delbar_high_local h)

lemma Good.left_d_high (ha : C.Good a x) (h : ∀ᶠ y in 𝓝 x, (C.J y).High p (a y)) :
    C.left p (C.d a) x = C.delbar (C.left p a) x := by
  rw [delbar_left,left_apply,ha.d_split,map_add,C.del_high_local h p (by omega),zero_add]
  rfl

end Stage

namespace Scene

variable (C)
lemma del_of_left_local (h : ∀ᶠ y in 𝓝 x, (C.J y).Left p (a y)) :
    C.del a x = C.left (p+1) (C.d a) x := by
  have e : C.Agree x (C.left p a) a := h
  rw [← C.del_congr e,C.del_of_left (C.left_left p a)]
  exact (e.d.left _).eq

lemma delbar_of_left_local (h : ∀ᶠ y in 𝓝 x, (C.J y).Left p (a y)) :
    C.delbar a x = C.left p (C.d a) x := by
  have e : C.Agree x (C.left p a) a := h
  rw [← C.delbar_congr e,C.delbar_of_left (C.left_left p a)]
  exact (e.d.left _).eq

lemma delbar_of_right_local (h : ∀ᶠ y in 𝓝 x, (C.J y).Right p (a y)) :
    C.delbar a x = C.right (p+1) (C.d a) x := by
  have e : C.Agree x (C.right p a) a := h
  rw [← C.delbar_congr e,C.delbar_of_right (C.right_right p a)]
  exact (e.d.right _).eq

lemma del_of_right_local (h : ∀ᶠ y in 𝓝 x, (C.J y).Right p (a y)) :
    C.del a x = C.right p (C.d a) x := by
  have e : C.Agree x (C.right p a) a := h
  rw [← C.del_congr e,C.del_of_right (C.right_right p a)]
  exact (e.d.right _).eq

variable {C}

lemma d_split (ha : ∀ x, C.Good a x) : C.d a = C.del a + C.delbar a :=
  funext fun x => (ha x).d_split

lemma del_del (ha : ∀ x, C.Good a x) : C.del (C.del a) = 0 :=
  funext fun x => (ha x).del_del

lemma del_delbar (ha : ∀ x, C.Good a x) : C.del (C.delbar a) = - C.delbar (C.del a) :=
  funext fun x => (ha x).del_delbar

lemma d_del (ha : ∀ x, C.Good a x) : C.d (C.del a) = C.delbar (C.del a) :=
  funext fun x => (ha x).d_del

lemma del_d (ha : ∀ x, C.Good a x) : C.del (C.d a) = C.del (C.delbar a) :=
  funext fun x => (ha x).del_d

lemma left_d (ha : ∀ x, C.Good a x) (p) :
    C.left p (C.d a) = C.del (C.left (p-1) a) + C.delbar (C.left p a) :=
  funext fun x => (ha x).left_d _
lemma delbar_delbar (ha : ∀ x, C.Good a x) : C.delbar (C.delbar a) = 0 :=
  funext fun x => (ha x).delbar_delbar

lemma delbar_del (ha : ∀ x, C.Good a x) : C.delbar (C.del a) = - C.del (C.delbar a) :=
  funext fun x => (ha x).delbar_del

lemma d_delbar (ha : ∀ x, C.Good a x) : C.d (C.delbar a) = C.del (C.delbar a) :=
  funext fun x => (ha x).d_delbar

lemma delbar_d (ha : ∀ x, C.Good a x) : C.delbar (C.d a) = C.delbar (C.del a) :=
  funext fun x => (ha x).delbar_d

lemma right_d (ha : ∀ x, C.Good a x) (p) :
    C.right p (C.d a) = C.delbar (C.right (p-1) a) + C.del (C.right p a) :=
  funext fun x => (ha x).right_d _
lemma High.d (h : C.High p a) (ha : ∀ x, C.Good a x) : C.High p (C.d a) :=
  C.high_iff_forall.mpr fun x => (ha x).d_high (Eventually.of_forall h.apply)

lemma High.left_d (h : C.High p a) (ha : ∀ x, C.Good a x) :
    C.left p (C.d a) = C.delbar (C.left p a) :=
  funext fun x => (ha x).left_d_high (Eventually.of_forall h.apply)

lemma del_eq_weight (ha : ∀ x, C.Good a x) :
    C.del a = C.leftTint.weight (C.d a) - C.d (C.leftTint.weight a) := by
  have hb : ∀ x, C.Good (C.leftTint.weight a) x := fun x => (ha x).left_mix _
  refine C.left_ext fun i => ?_
  rw [map_sub,C.leftTint.part_weight,left_d ha,left_d hb,C.leftTint.part_weight,
    C.leftTint.part_weight,map_smul,map_smul,left_del,smul_add,Int.cast_sub,Int.cast_one,
    sub_smul,one_smul]
  abel

end Scene

end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
