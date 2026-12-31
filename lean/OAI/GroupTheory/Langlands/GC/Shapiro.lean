module

public import OAI.GroupTheory.Langlands.GC.Incl.Coind
public import OAI.GroupTheory.Langlands.GC.Prism
public import OAI.GroupTheory.Langlands.GC.GMod.Pair.Cup
public import OAI.GroupTheory.Langlands.GC.GMod.Hom.Inverse
public import OAI.GroupTheory.Langlands.GC.Stable
public import OAI.GroupTheory.Langlands.GC.Coprime

/-!
# Shapiro's lemma
-/

public section

noncomputable section

namespace OAI.GroupTheory.Langlands.GC

theorem Cx.Hom.bijective {C D : Cx} (f : Cx.Hom C D)
    (b : ∀ i, Function.Bijective (f.f i)) (i) :
    Function.Bijective (f.h i) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x
    obtain ⟨x,hx,rfl⟩ := C.exists_cls x
    rw [f.h_cls hx, D.cls_eq_zero (f.cycle hx), C.cls_eq_zero hx]
    cases i with
    | zero =>
      rw [mem_boundaries_zero,mem_boundaries_zero]
      exact fun h ↦ (b _).injective (h.trans (map_zero _).symm)
    | succ i =>
      rintro ⟨y,hy⟩
      obtain ⟨y,rfl⟩ := (b i).surjective y
      rw [f.comm] at hy
      exact ⟨_, (b _).injective hy⟩
  · intro y
    obtain ⟨y,hy,rfl⟩ := D.exists_cls y
    obtain ⟨x,rfl⟩ := (b i).surjective y
    exact ⟨_, f.h_cls ((b _).injective (by rw [← f.comm,hy,map_zero]))⟩

variable {G J : Type} [Group G] [TopologicalSpace G] [Group J] [TopologicalSpace J]

theorem GMod.Pair.post_cup {A B D E : GMod G} (e : GMod.Pair A B D)
    (f : GMod.Hom D E) {i j k} (h : i+j=k) (x y) :
    (e.post f).cup h x y = f.H k (e.cup h x y) := by
  rw [e.map_cup (e.post f) (.id _) (.id _) f (fun _ _ ↦ rfl),
    GMod.Hom.id_H,GMod.Hom.id_H]

namespace Incl

variable [IsTopologicalGroup G] (j : Incl J G) (A : GMod J) {i : ℕ}

open GMod

private abbrev act := fun a g ↦ j.r a * g

private def ev : Cx.Hom (j.co A).cx (A.homog j.act) :=
  GMod.change _ (j.eval A).f continuous_id (j.eval A).cont
    (fun a ↦ ⟨j.r a, fun _ ↦ rfl,(j.eval A).comm a⟩)

private theorem ev_val (x t) :
    ((j.ev A).f i x).1 t = j.val A 1 (x.1 t) := by
  change j.val A 1 (x.1 (Row.map (fun x ↦ x) t)) = _
  rw [Row.map_id]

private theorem ev_shift (x t g) :
    ((j.ev A).f i x).1 (Row.map (g * ·) t) = j.val A g (x.1 t) := by
  rw [ev_val,c_act,val_act,one_mul]

private theorem ev_bijective (i) :
    Function.Bijective ((j.ev A).f i) := by
  constructor
  · intro x y h
    apply Subtype.ext
    funext t k
    rw [← j.val_rep A k (x.1 t), ← j.val_rep A k (y.1 t),
      ← ev_shift, ← ev_shift,h]
  · intro y
    let v (t) (g) := y.1 (Row.map (g * ·) t)
    let x t k := v t (j.rep k)
    have xv (t g) : j.val A g (x t) = v t g :=
      j.val_mk A (v t) (fun a h ↦ by
        unfold v
        rw [← y.2.2 a,Row.map_map]
        exact congrArg y.1 (Row.map_congr (mul_assoc _ _) _)) g
    refine ⟨⟨x,continuous_pi (fun _ ↦ y.2.1.comp
      (Row.continuous_map (continuous_const.mul continuous_id))),?_⟩, ?_⟩
    · intro g t
      funext k
      rw [co_act,xv]
      unfold x v
      rw [Row.map_map]
      exact congrArg y.1 (Row.map_congr (fun _ ↦ (mul_assoc _ _ _).symm) _)
    · apply Subtype.ext
      funext t
      rw [ev_val]
      change j.val A 1 (x t) = _
      rw [xv]
      unfold v
      rw [Row.map_congr one_mul,Row.map_id]

/-- Shapiro map: restriction and evaluation. -/
@[expose] def sh (i) : (j.co A).H i →+ A.H i :=
  ((j.eval A).H i).comp ((j.co A).resH j.r i)

theorem sh_apply (i x) : j.sh A i x = (j.eval A).H i ((j.co A).resH j.r i x) := rfl

theorem shapiro (i) : Function.Bijective (j.sh A i) := by
  let u : Vert (fun a b : J ↦ a*b) j.act :=
    ⟨j.r,j.r.continuous,map_mul _⟩
  let v : Vert j.act (fun a b : J ↦ a*b) :=
    ⟨j.proj,j.continuous_proj,j.proj_left⟩
  suffices h : (u.pull A).h i ∘ (j.ev A).h i = j.sh A i by
    rw [← h]
    exact (u.bijective A v i).comp ((j.ev A).bijective (j.ev_bijective A) i)
  funext x
  rw [Function.comp_apply,sh_apply]
  unfold Hom.H resH
  rw [← Cx.Hom.comp_h (j.eval A).map]
  exact Cx.Hom.h_comp _ _ _ (fun y ↦ Subtype.ext (funext fun t ↦ j.ev_val A y _)) _

theorem card_co (i) : Nat.card ((j.co A).H i) = Nat.card (A.H i) :=
  Nat.card_eq_of_bijective _ (j.shapiro A i)

variable {A} {B C : GMod J}

theorem sh_map (f : Hom A B) (x) :
    j.sh B i ((j.map f).H i x) = f.H i (j.sh A i x) := by
  rw [sh_apply,resH_map,sh_apply,← Hom.comp_H,← Hom.comp_H]
  exact congrArg (fun m ↦ Hom.H m i _) (Hom.ext _ _ (j.eval_map f))

theorem sh_cup (e : Pair A B C) {k n} (h : i+k=n) (x y) :
    j.sh C n ((j.pair e).cup h x y) =
      e.cup h (j.sh A i x) (j.sh B k y) := by
  rw [sh_apply,Pair.resH_cup]
  exact Pair.map_cup _ e _ _ _ (j.eval_pair e) _ _ _

variable (D : GMod G)

theorem sh_diag (x) :
    j.sh (D.res j.r) i ((j.diag D).H i x) = D.resH j.r i x := by
  rw [sh_apply,resH_map,← Hom.comp_H]
  have t : (j.eval _).comp ((j.diag D).res j.r) = Hom.id _ :=
    Hom.ext _ _ fun x ↦ (j.val_diag D 1 x).trans (D.act_one x)
  rw [t,Hom.id_H]

theorem trace_diag_H (x) :
    (j.trace D).H i ((j.diag D).H i x) = Nat.card j.Cos • x := by
  have t : (j.trace D).comp (j.diag D) = D.times (Nat.card j.Cos) :=
    Hom.ext _ _ (j.trace_diag D)
  rw [← Hom.comp_H,t,times_H]

/-- Vanishing obstruction to splitting the diagonal. -/
@[expose] def Retract :=
  ∃ r : Hom (j.co (D.res j.r)) D, Function.LeftInverse r.f (j.diag D).f

variable {j D}

theorem Retract.injective (h : j.Retract D) (i) : Function.Injective (D.resH j.r i) :=
  let ⟨r,hr⟩ := h
  fun _ _ e ↦ ((j.diag D).retract_H r hr i).injective
    ((j.shapiro _ i).injective (by rw [sh_diag,sh_diag]; exact e))

theorem retract_coprime {p : ℕ} (k : Kills p D) (h : (Nat.card j.Cos).Coprime p) :
    j.Retract D :=
  let ⟨a,ha⟩ := exists_inv_smul D h
  ⟨(D.ztimes a).comp (j.trace D), fun x ↦ by
    rw [Hom.comp_f, trace_diag, ztimes_apply, smul_comm,ha _ (k x)]⟩

end Incl

end OAI.GroupTheory.Langlands.GC
