module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Easel

/-!
# Easel cohomology techniques

* Inverse limit detection, assuming face lifts.
* Varying colors: if fixed-color simplices have vanishing
  cohomology of omission pieces, restriction to one fixed
  simplex detects cohomology.
* Edge evaluation formula.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct

namespace Easel

open Function Finset DC
open scoped Classical

variable {R : Type} [Ring R] {J : Finset ℕ}
  {I V s t : Finset ℕ} {i j : ℕ} {d : ℤ}

/-! ## Towers -/

section Tower

/-- Inverse limit, facewise. -/
structure Limit (A : Easel R J) (B : ℕ → Easel R J)
    (step : ∀ n, (B (n+1)).Pipe (B n)) where
  eval (n) : A.Pipe (B n)
  comm (n s h x) : (step n).app s h ((eval (n+1)).app s h x) = (eval n).app s h x
  sep {s h} (x) : (∀ n, (eval n).app s h x = 0) → x = 0
  cover {s h} (y : ∀ n, (B n).obj s h)
    (hy : ∀ n, (step n).app s h (y (n+1)) = y n) :
    ∃ x, ∀ n, (eval n).app s h x = y n

/-- Lift a cycle along an epic, cohomologically surjective map. -/
private theorem lift_cycle {X Y : DC R} {f : X ⟶d Y}
    (hf : Surjective f.f) (hh : Surjective (f.H d))
    {y} (py : Y.p d y = y) (dy : Y.d y = 0) :
    ∃ x, X.d x = 0 ∧ f.f x = y := by
  obtain ⟨a,ha⟩ := hh (Y.cls d y)
  obtain ⟨x,px,dx,rfl⟩ := X.exists_cls a
  rw [f.H_cls _ dx] at ha
  have p : Y.p d (y - f.f x) = y - f.f x := by rw [map_sub,py,f.homog px]
  have c : Y.d (y - f.f x) = 0 := by rw [map_sub,dy,f.cycle dx,sub_self]
  obtain ⟨z,hz⟩ := (Y.cls_eq_zero p c).mp (by rw [Y.cls_sub d dy (f.cycle dx),ha,sub_self])
  obtain ⟨w,rfl⟩ := hf z
  exact ⟨X.d w + x, by rw [map_add,X.dd,dx,add_zero],
    by rw [map_add,← f.d_f,hz,sub_add_cancel]⟩

private theorem lift_primitive {X Y : DC R} {f : X ⟶d Y}
    (hf : Surjective f.f) (hh : Surjective (f.H (d-1))) (hi : Injective (f.H d))
    {x} (px : X.p d x = x) (dx : X.d x = 0)
    {y} (py : Y.p (d-1) y = y) (dy : Y.d y = f.f x) :
    ∃ z, (X.p (d-1) z = z ∧ X.d z = x) ∧ f.f z = y := by
  obtain ⟨u,pu,du⟩ := X.exists_primitive (d-1) (by omega) px dx
    (hi (by rw [map_zero,f.H_cls d dx,← dy,Y.cls_d]))
  have p : Y.p (d-1) (y - f.f u) = y - f.f u := by rw [map_sub,py,f.homog pu]
  obtain ⟨v,dv,e⟩ := lift_cycle hf hh p (by rw [map_sub,dy,f.d_f,du,sub_self])
  exact ⟨X.p (d-1) v + u, ⟨by rw [map_add,X.pp_self,pu],
    by rw [map_add,X.p_cycle _ dv,du,zero_add]⟩, by rw [map_add,← f.p_f,e,p,sub_add_cancel]⟩

private theorem dc_limit {X : DC R} {Y : ℕ → DC R}
    (p : ∀ n, X ⟶d Y n) (f : ∀ n, Y (n+1) ⟶d Y n)
    (hf : ∀ n, Surjective (f n).f)
    (hh : ∀ n, Surjective ((f n).H (d-1))) (hi : ∀ n, Injective ((f n).H d))
    (co : ∀ n x, (f n).f ((p (n+1)).f x) = (p n).f x)
    (sep : ∀ x, (∀ n, (p n).f x = 0) → x = 0)
    (cover : ∀ y : (∀ n, Y n), (∀ n, (f n).f (y (n+1)) = y n) →
      ∃ x, ∀ n, (p n).f x = y n) :
    Injective ((p 0).H d) := by
  refine (injective_iff_map_eq_zero _).mpr (fun a ha => ?_)
  obtain ⟨x,px,dx,rfl⟩ := X.exists_cls a
  rw [(p 0).H_cls d dx] at ha
  obtain ⟨y₀,py₀,dy₀⟩ := (Y 0).exists_primitive (d-1) (by omega)
    ((p 0).homog px) ((p 0).cycle dx) ha
  let P n := {y : Y n // (Y n).p (d-1) y = y ∧ (Y n).d y = (p n).f x}
  have step (n) (y : P n) : ∃ z : P (n+1), (f n).f z.val = y.val := by
    obtain ⟨z,hz,e⟩ := lift_primitive (hf n) (hh n) (hi n)
      ((p _).homog px) ((p _).cycle dx) y.2.1 (by rw [co,y.2.2])
    exact ⟨⟨z,hz⟩,e⟩
  choose succ eq using step
  let y : ∀ n, P n := Nat.rec ⟨y₀,py₀,dy₀⟩ succ
  obtain ⟨z,hz⟩ := cover (fun n => (y n).val) (fun n => eq n (y n))
  exact (X.cls_eq_zero px dx).mpr ⟨z,sub_eq_zero.mp (sep _ (fun n => by
    rw [map_sub,← (p n).d_f,hz,(y n).2.2,sub_self]))⟩

theorem Limit.detect {A : Easel R J} {B : ℕ → Easel R J}
    {step : ∀ n, (B (n+1)).Pipe (B n)} (L : Limit A B step)
    (epic : ∀ n s h, Surjective ((step n).app s h))
    (surj : ∀ n, Surjective (((step n).cx I V).H (d-1)))
    (inj : ∀ n, Injective (((step n).cx I V).H d)) :
    Injective (((L.eval 0).cx I V).H d) := by
  apply dc_limit (fun n => (L.eval n).cx I V) _ (fun n => (step n).cx_surj
    (fun s k => epic n s k.toFace)) surj inj
  · exact fun n x => (B n).ext (fun s k => by rw [Pipe.cx_get,Pipe.cx_get,Pipe.cx_get,L.comm])
  · intro x hx
    refine A.ext (fun s k => ?_)
    rw [map_zero]
    exact L.sep _ (fun n => by rw [← Pipe.cx_get,hx,map_zero])
  · intro y hy
    choose x e using fun s (k : Range J I V s) =>
      L.cover (fun n => (B n).get k (y n)) (fun n => by rw [← Pipe.cx_get,hy])
    exact ⟨A.cochain x,fun n => (B n).ext (fun s k => by rw [Pipe.cx_get,at_cochain,e])⟩

end Tower

/-! ## Varying colors -/

section

variable {C : Type}

/-- Evaluation axioms for the colored simplex. At a given
face s, the total module is meant to be the product over
assignments on s. No compatibility of descriptions of the
factors is assumed. -/
structure Panorama (A : Easel R J) (B : (ℕ → C) → Easel R J) where
  eval (u) : A.Pipe (B u)
  sep {s h} (x) : (∀ u, (eval u).app s h x = 0) → x = 0
  match_zero {s h x} {u v : ℕ → C} (e : ∀ i ∈ s, u i = v i)
    (hy : (eval v).app s h x = 0) : (eval u).app s h x = 0
  cover {s h} (base : ℕ → C) (y : ∀ u, (B u).obj s h) :
    ∃ x, ∀ u, (∀ i ∉ s, u i = base i) → (eval u).app s h x = y u

namespace Panorama

variable {A : Easel R J} {B : (ℕ → C) → Easel R J}
  (P : Panorama A B) (b : ℕ → C)

private def Core (s : Finset ℕ) (u : ℕ → C) : Prop := ∀ i ∉ s, u i = b i

private def diff (J : Finset ℕ) (u : ℕ → C) := {i ∈ J | u i ≠ b i}

private def trim (u : ℕ → C) (s : Finset ℕ) : ℕ → C := fun i => if i ∈ s then u i else b i

private def Vanished (n : ℕ) (x : A.whole) : Prop :=
  ∀ u, Core b J u → #(diff b J u) < n → (P.eval u).whole.f x = 0

variable {n : ℕ} {u : ℕ → C}

private theorem trim_core (hst : s ⊆ t) : Core b t (trim b u s) :=
  fun _ hi => ite_eq_right (fun h => hi (hst h))

private theorem core (cu : Core b J u) (sub : diff b J u ⊆ s) : Core b s u := by
  intro i hi
  by_cases h : i ∈ J
  · exact of_not_not (fun ne => hi (sub (mem_filter.mpr ⟨h,ne⟩)))
  · exact cu i h

private theorem trim_lt (hu : #(diff b J u) ≤ n) (ns : ¬ diff b J u ⊆ s) :
    #(diff b J (trim b u s)) < n := by
  have e : diff b J (trim b u s) = diff b J u ∩ s := by
    ext i; by_cases h : i ∈ s <;> simp [diff,trim,h]
  rw [e]
  exact (card_lt_card ⟨inter_subset_left,(fun h => ns (h.trans inter_subset_right))⟩).trans_le hu

private theorem supported {x} (hx : P.Vanished b n x)
    (hu : #(diff b J u) ≤ n) :
    (B u).Supported (diff b J u) ((P.eval u).whole.f x) := by
  intro s k ns
  have hz := hx (trim b u s) (trim_core b k.sub) (trim_lt b hu ns)
  rw [Pipe.whole,Pipe.cx_get]
  apply P.match_zero (v := trim b u s) (fun _ hi => (ite_eq_left hi).symm)
  rw [← Pipe.cx_get, ← Pipe.whole,hz,map_zero]

private theorem extend (z : ∀ u, (B u).whole)
    (supp : ∀ u, (B u).Supported (diff b J u) (z u))
    (low : ∀ u, #(diff b J u) < n → z u = 0) :
    ∃ y, ∀ u, Core b J u → #(diff b J u) ≤ n → (P.eval u).whole.f y = z u := by
  choose y e using fun s (k : Range J ∅ J s) => P.cover b (fun u => (B u).get k (z u))
  refine ⟨A.cochain y, fun u cu hu => (B u).ext (fun s k => ?_)⟩
  rw [Pipe.whole,Pipe.cx_get,at_cochain]
  by_cases sub : diff b J u ⊆ s
  · exact e s k u (core b cu sub)
  · rw [supp u s k sub]
    apply P.match_zero (v := trim b u s) (fun _ hi => (ite_eq_left hi).symm)
    rw [e s k _ (trim_core b le_rfl), low _ (trim_lt b hu sub),map_zero]

private theorem improve (thin : ∀ u, (B u).Thin d) {x}
    (px : A.whole.p d x = x) (dx : A.whole.d x = 0)
    (base : (B b).whole.cls d ((P.eval b).whole.f x) = 0)
    (hx : P.Vanished b n x) :
    ∃ y, P.Vanished b (n+1) (x - A.whole.d y) := by
  have step (u : ℕ → C) : ∃ z, (B u).Supported (diff b J u) z ∧
      (#(diff b J u) < n → z = 0) ∧
      (Core b J u → #(diff b J u) ≤ n → (B u).whole.d z = (P.eval u).whole.f x) := by
    by_cases h : Core b J u ∧ #(diff b J u) = n
    · have p := (P.eval u).whole.homog px
      have c := (P.eval u).whole.cycle dx
      suffices ∃ z, (B u).Supported (diff b J u) z ∧ (B u).whole.d z = (P.eval u).whole.f x by
        obtain ⟨z,zs,zd⟩ := this
        exact ⟨z,zs,fun hlt => (hlt.ne h.2).elim, fun _ _ => zd⟩
      rcases (diff b J u).eq_empty_or_nonempty with e|hne
      · have e' := core b h.1 (show diff b J u ⊆ ∅ from e.le)
        have ub : u = b := funext fun i => e' i (notMem_empty _)
        subst u
        obtain ⟨z,hz⟩ := ((B b).whole.cls_eq_zero p c).mp base
        rw [e]
        exact ⟨z,fun s _ ns => (ns (empty_subset s)).elim,hz⟩
      · exact (B u).primitive (thin u) hne (filter_subset ..) p c (P.supported b hx h.2.le)
    · refine ⟨0,fun _ _ _ => map_zero _,fun _ => rfl,fun cu hu => ?_⟩
      rw [hx u cu (hu.lt_of_ne (fun e => h ⟨cu,e⟩)),map_zero]
  choose z supp low eq using step
  obtain ⟨y,e⟩ := P.extend b z supp low
  refine ⟨y,fun u cu hu => ?_⟩
  have h := Nat.lt_succ_iff.mp hu
  rw [map_sub,← Hom.d_f,e u cu h,eq u cu h,sub_self]

/-- Evaluation at one coloring detects cohomology. -/
theorem detect (thin : ∀ u, (B u).Thin d) :
    Injective ((P.eval b).whole.H d) := by
  refine (injective_iff_map_eq_zero _).mpr (fun a ha => ?_)
  have step (n : ℕ) : ∃ x, A.whole.p d x = x ∧ A.whole.d x = 0 ∧
      A.whole.cls d x = a ∧ P.Vanished b n x := by
    induction n with
    | zero =>
      obtain ⟨x,p,c,e⟩ := A.whole.exists_cls a
      exact ⟨x,p,c,e,fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ n ih =>
      obtain ⟨x,p,c,e,v⟩ := ih
      obtain ⟨y,hy⟩ := P.improve b thin p c (by rw [← Hom.H_cls _ d c,e,ha]) v
      have cy : A.whole.d (x - A.whole.d y) = 0 := by rw [map_sub,c,A.whole.dd,sub_self]
      refine ⟨_,A.whole.pp_self _ _,A.whole.p_cycle _ cy,?_,?_⟩
      · rw [A.whole.cls_p _ cy,A.whole.cls_sub _ c (A.whole.dd y),e,A.whole.cls_d,sub_zero]
      · intro u cu hu
        rw [← Hom.p_f,hy u cu hu,map_zero]
  obtain ⟨x,-,-,rfl,v⟩ := step (#J+1)
  have hz : x = 0 := by
    refine A.ext (fun s k => ?_)
    rw [map_zero]
    refine P.sep _ (fun u => ?_)
    apply P.match_zero (v := trim b u s) (fun _ hi => (ite_eq_left hi).symm)
    rw [← Pipe.cx_get, ← Pipe.whole, v _ (trim_core b k.sub)
      (Nat.lt_succ_iff.mpr (card_le_card (filter_subset ..))), map_zero]
  rw [hz,A.whole.cls_zero]

end Panorama
end

/-! ## Edge -/

variable (A : Easel R J)

theorem edge_d (hij : i < j)
    (he : Range J ∅ V {i,j}) (hi : Range J ∅ V {i}) (hj : Range J ∅ V {j}) (x) :
    A.get he ((A.cx ∅ V).d x) =
      A.arr (by simp) hj.toFace he.toFace (A.get hj x) -
      A.arr (by simp) hi.toFace he.toFace (A.get hi x) := by
  let f (s) (h : s ⊆ ({i,j} : Finset ℕ)) :=
    if k : Range J ∅ V s then A.arr h k.toFace he.toFace (A.get k x) else 0
  have e (a) (s) (h : s ⊆ ({i,j} : Finset ℕ)) :
      (if k : Range J ∅ V s then a • A.arr h k.toFace he.toFace (A.get k x) else 0)
        = (a : ℤ) • f s h := by
    unfold f; split; rfl; rw [smul_zero]
  have ei : Cell.sign {i,j} i = 1 := by simp [Cell.sign,filter_insert,filter_singleton,hij.not_gt]
  have ej : Cell.sign {i,j} j = -1 := by simp [Cell.sign,filter_insert,filter_singleton,hij]
  rw [at_d, sum_insert (by simpa using hij.ne),sum_singleton,e,e,ei,ej]
  have g {s t} (p : s = t) (a b) : f s a = f t b := by subst t; rfl
  have ri : ({i,j} : Finset ℕ).erase i = {j} := by simp [hij.ne]
  have rj : ({i,j} : Finset ℕ).erase j = {i} := by rw [pair_comm]; simp [hij.ne.symm]
  rw [g ri _ (by simp),g rj _ (by simp)]
  unfold f; rw [dite_eq_left hj,dite_eq_left hi,one_smul,neg_smul,one_smul,sub_eq_add_neg]

private theorem two {a b} (ha : Range J I V a) (hb : Range J I V b)
    (ne : a ≠ b) (x : A.obj a ha.toFace) (y : A.obj b hb.toFace) :
    ∃ z, A.get ha z = x ∧ A.get hb z = y := by
  let u : A.cx I V := Function.update (0 : (A.cell I V).cochains) a (fun _ => x)
  let z : A.cx I V := Function.update u b (fun _ => y)
  refine ⟨z, ?_, ?_⟩
  · change z a ⟨ha⟩ = _; rw [show z a = u a from update_of_ne ne _ _]
    unfold u; rw [update_self]
  · change z b ⟨hb⟩ = _; unfold z; rw [update_self]

/-- Embedding in the edge defect. -/
theorem embed_edge {Y : Type} [AddCommGroup Y] [Module R Y]
    (hij : i < j) (hi : Face J {i}) (hj : Face J {j}) (he : Face J {i,j})
    (f : A.obj _ he →ₗ[R] Y)
    (hf : ∀ x, f x = 0 ↔ ∃ a b, A.arr (by simp) hj he b - A.arr (by simp) hi he a = x) :
    ∃ g : (A.cx ∅ {i,j}).H 2 →ₗ[R] Y, Injective g := by
  let X := A.cx ∅ {i,j}
  have e : Range J ∅ {i,j} {i,j} := ⟨he,empty_subset _,le_rfl⟩
  have l : Range J ∅ {i,j} {i} := ⟨hi,empty_subset _,by simp⟩
  have r : Range J ∅ {i,j} {j} := ⟨hj,empty_subset _,by simp⟩
  let F := f.comp ((A.get e).comp (X.cycles 2).subtype)
  have hF : X.boundaries 2 ≤ F.ker := by
    intro x hx
    obtain ⟨y,hy⟩ := mem_boundaries.mp hx
    apply (hf (A.get e x.val)).mpr
    rw [← hy]
    exact ⟨_,_,(A.edge_d hij e l r y).symm⟩
  refine ⟨X.liftH _ F hF,(injective_iff_map_eq_zero _).mpr (fun c hc => ?_)⟩
  obtain ⟨x,rfl⟩ := X.mkH_surjective 2 c
  rw [liftH_mkH] at hc
  obtain ⟨a,b,hab⟩ := (hf (A.get e x.val)).mp hc
  obtain ⟨y,ha,hb⟩ := A.two l r (by simpa using hij.ne) a b
  apply (X.mkH_eq_zero ..).mpr
  refine ⟨X.p (2-1) y, ?_⟩
  rw [← X.pd]
  refine A.ext_grade (X.pp_self 2 _) (mem_cycles.mp x.prop).1 (fun s k ds => ?_)
  have eq := eq_of_subset_of_card_le k.hi (by simp [hij.ne]; omega)
  subst s
  rw [A.at_p,ite_eq_left ds,A.edge_d hij e l r,ha,hb,hab]
  rfl


/-! ## Summary properties -/

/-- A substitute for a dimension bound. -/
def Filled (W Z : Ob R) : Prop := ∀ f : W →ₗ[R] Z, Injective f → Surjective f

theorem Filled.of_injective {W Y Z : Ob R}
    (h : Filled W Z) (g : Y →ₗ[R] Z) (hg : Injective g) :
    Filled W Y := by
  intro f hf y
  obtain ⟨x,hx⟩ := h (g.comp f) (hg.comp hf) (g y)
  exact ⟨x,hg hx⟩

/-- Needed cohomology properties before deck descent. -/
structure Profile (W : Ob R) (X : DC R) (n : ℕ) : Prop where
  van (d : ℤ) (h : 3 ≤ d) (lt : d+1 < n) : X.Van d
  filled (h : 3 < n) : Filled W (X.H 2)

theorem Profile.of_detect {W : Ob R} {X Y : DC R} {n}
    (f : X ⟶d Y) (hy : Profile W Y n)
    (inj : ∀ d : ℤ, d+1 < n → Injective (f.H d)) :
    Profile W X n where
  van d h lt := by
    have := hy.van d h lt
    exact (inj d lt).subsingleton
  filled h := (hy.filled h).of_injective _ (inj 2 (by omega))

/-- Additionally for fixed-color complexes: omission pieces. -/
structure Calculation (W : Ob R) (A : Easel R J) : Prop where
  whole : Profile W A.whole #J
  thin (d : ℤ) (lt : d+1 < #J) : A.Thin d

variable {A} {W : Ob R} {B : Easel R J}

theorem Panorama.profile {C : Type} [Nonempty C] {B : (ℕ → C) → Easel R J}
    (P : Panorama A B) (h : ∀ u, Calculation W (B u)) : Profile W A.whole #J :=
  let b := Classical.arbitrary (ℕ → C)
  Profile.of_detect (P.eval b).whole (h b).whole
    (fun d lt => P.detect b (fun u => (h u).thin d lt))

theorem Calculation.of_iso (h : Calculation W B)
    (f : A.Pipe B) (hf : ∀ s k, Bijective (f.app s k)) :
    Calculation W A where
  whole := Profile.of_detect f.whole h.whole (fun d _ => (f.quasi (fun _ _ => hf _ _) d).1)
  thin d lt I hn hi := by
    have := h.thin d lt I hn hi
    exact (f.quasi (fun _ _ => hf _ _) d).1.subsingleton

/-- Tower with initial calculation, low-degree transition isos,
thinness at each step. -/
theorem Limit.calculation {B : ℕ → Easel R J}
    {step : ∀ n, (B (n+1)).Pipe (B n)} (L : Limit A B step)
    (base : Profile W (B 0).whole #J)
    (thin : ∀ n (d : ℤ), d+1 < #J → (B n).Thin d)
    (epic : ∀ n s h, Surjective ((step n).app s h))
    (bij : ∀ n (d : ℤ), d+1 < #J → Bijective ((step n).whole.H d)) :
    Calculation W A where
  whole := Profile.of_detect (L.eval 0).whole base (fun d lt =>
    L.detect epic (fun n => (bij n (d-1) (by omega)).2)
      (fun n => (bij n d lt).1))
  thin d lt I hn hi := by
    have := thin 0 d lt I hn hi
    refine (L.detect epic (fun n => ?_) (fun n => ?_)).subsingleton
    · have := thin n (d-1) (by omega) I hn hi
      exact fun _ => ⟨0,Subsingleton.elim ..⟩
    · have := thin (n+1) d lt I hn hi
      exact fun _ _ _ => Subsingleton.elim ..

end Easel
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
