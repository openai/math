module

public import OAI.NumberTheory.Langlands.AG.BComplex.Cone

/-!
# Exact sequences of complexes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.BComplex

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {σ : R →+* S} {τ : S →+* T}
variable {A B C D P P' : BComplex R} {Q Q' : BComplex S} {Z : BComplex T}
variable {n : ℤ}

open Function

structure SES (f : Hom A B) (g : Hom B C) : Prop where
  inj : Injective f.m
  exact : Exact f.m g.m
  surj : Surjective g.m

lemma acyclic_of_exact (e : Exact P.d P.d) : P.Acyclic := by
  intro n a
  obtain ⟨x,h,rfl⟩ := exists_cl a
  exact cl_eq_zero.mpr ((e _).mp h.d)

lemma qi_of_lift {f : Hom A B}
    (h : ∀ x y, A.d x = 0 → f.m x = B.d y → ∃ z, A.d z = x ∧ ∃ v, B.d v = f.m z - y) :
    f.QI := by
  apply qi_iff.mpr
  apply acyclic_of_exact
  rintro ⟨b,a⟩
  constructor
  · intro e
    rw [cone_d] at e
    have x : -A.d a = 0 := congrArg Prod.snd e
    have y : B.d b + f.m a = 0 := congrArg Prod.fst e
    obtain ⟨z,r,v,w⟩ := h a (-b) (neg_eq_zero.mp x) (by rw [map_neg]; exact (neg_eq_of_add_eq_zero_right y).symm)
    refine ⟨(v,-z), ?_⟩
    rw [cone_d,w,map_neg,map_neg,r,neg_neg,sub_neg_eq_add,add_right_comm,add_neg_cancel,
      zero_add]
  · rintro ⟨v,e⟩
    rw [← e,d_d]

variable {f : Hom A B} {g : Hom B C}

def coneQuot (h : ∀ x, g.m (f.m x) = 0) : Hom (cone f) C where
  m := g.m.comp (LinearMap.fst ..)
  p_m i x := g.p_m i x.1
  d_m := by
    rintro ⟨b,a⟩
    change C.d (g.m b) = g.m (B.d b + f.m a)
    simp [h]

def SES.q (t : SES f g) : Hom (cone f) C := coneQuot fun _ => (t.exact _).mpr ⟨_,rfl⟩

lemma SES.qi (t : SES f g) : t.q.QI := by
  apply qi_of_lift
  rintro ⟨b,a⟩ y h e
  have u : B.d b + f.m a = 0 := congrArg Prod.fst h
  obtain ⟨z,rfl⟩ := t.surj y
  change g.m b = C.d (g.m z) at e
  obtain ⟨x,v⟩ := (t.exact (b-B.d z)).mp (by simp [e])
  refine ⟨(z,x),Prod.ext ?_ ?_,0,?_⟩
  · change B.d z + f.m x = b
    simp [v]
  · change -A.d x = a
    apply t.inj
    rw [map_neg,← f.d_m,v,map_sub,d_d,sub_zero]
    exact neg_eq_of_add_eq_zero_right u
  change C.d 0 = g.m z - _
  simp

lemma ses_cone (f : Hom A B) : SES (inCone f) (outCone f) where
  inj _ _ e := congrArg Prod.fst e
  exact := by
    rintro ⟨x,y⟩
    exact ⟨fun h => ⟨x,Prod.ext rfl h.symm⟩,
      fun ⟨_,e⟩ => congrArg Prod.snd e.symm⟩
  surj y := ⟨(0,y),rfl⟩

lemma ses_single {M N P : ModuleCat.{0} R} {f : M →ₗ[R] N} {g : N →ₗ[R] P}
    (i : Injective f) (e : Exact f g) (s : Surjective g) (n : ℤ) :
    SES (singleMap f n) (singleMap g n) := ⟨i,e,s⟩

end OAI.NumberTheory.Langlands.AG.BComplex
end
end

/-!
# Complexes admitting a finite projective model
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.BComplex

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {σ : R →+* S} {τ : S →+* T}
variable {A B C D P P' : BComplex R} {Q Q' : BComplex S} {Z : BComplex T}
variable {n : ℤ}

/-- Resolvable by a strictly perfect complex. -/
def Res (P : BComplex R) : Prop := ∃ A : BComplex R, A.IsPerf ∧ ∃ f : Hom A P, f.QI

lemma IsPerf.res (h : P.IsPerf) : P.Res := ⟨P,h,P.id,(isEqv_id _).qi⟩

lemma Map.QI.res {f : Hom A B} (i : f.QI) : A.Res ↔ B.Res := by
  constructor
  · rintro ⟨P,p,g,e⟩
    have z := i.comp e
    exact ⟨P,p,f.comp g,z⟩
  · rintro ⟨P,p,g,e⟩
    obtain ⟨k,d⟩ := i.lift p.projective g
    exact ⟨P,p,k,i.cancel_left (e.congr d)⟩

lemma Res.shift (a : A.Res) : A.shift.Res := by
  obtain ⟨P,p,g,e⟩ := a
  exact ⟨P.shift,p,_,e.shift⟩

abbrev rshift (P : BComplex R) : BComplex R where
  M := P.M
  p i := P.p (i - 1)
  d := -P.d
  p_p := by simp
  bound := by
    obtain ⟨l,u,h⟩ := P.bound
    exact ⟨l+1,u+1,fun _ i => h _ (by omega)⟩
  sep _ _ h := P.sep _ _ fun i => by simpa using h (i+1)
  p_d := by simp
  d_d := by simp

def shiftCancel (P : BComplex R) : Hom P.rshift.shift P where
  m := LinearMap.id
  p_m i x := by change P.p i x = P.p (i+1-1) x; simp
  d_m x := by change P.d x = - -P.d x; simp

def Map.unshift (f : Map σ P.shift Q.shift) : Map σ P Q where
  m := f.m
  p_m i x := by simpa only [shift_p, sub_add_cancel] using f.p_m (i-1) x
  d_m x := by
    have z : -Q.d (f.m x) = f.m (-P.d x) := f.d_m x
    rw [map_neg,neg_inj] at z
    exact z

lemma Map.QI.unshift {f : Map σ P.shift Q.shift} (h : f.QI) : f.unshift.QI := by
  intro n
  rw [← sub_add_cancel n 1, ← shift_hb_iff]
  exact h _

lemma res_shift : A.shift.Res ↔ A.Res := by
  refine ⟨?_, Res.shift⟩
  rintro ⟨P,p,g,e⟩
  have i : (shiftCancel P).IsEqv := isEqv_of_bijective Function.bijective_id
  exact ⟨P.rshift,p,_,(e.comp i.qi).unshift⟩

lemma res_cone (f : Hom A B) (a : A.Res) (b : B.Res) : (cone f).Res := by
  obtain ⟨X,x,i,u⟩ := a
  obtain ⟨Y,y,j,v⟩ := b
  obtain ⟨g,e⟩ := v.lift x.projective (f.comp i)
  obtain ⟨k,l⟩ := ladder_cone e.symm
  exact ⟨_,perf_cone g x y,k,l.qi_c (les_cone _) (les_cone _) u v⟩

lemma res_src (f : Hom A B) (b : B.Res) (c : (cone f).Res) : A.Res :=
  res_shift.mp ((ses_cone f).qi.res.mp (res_cone _ b c))

lemma res_tgt (f : Hom A B) (a : A.Res) (c : (cone f).Res) : B.Res :=
  res_src _ c ((ses_cone f).qi.res.mpr a.shift)

variable {A' B' C' : BComplex R}
variable {f : Hom A B} {g : Hom B C} {h : Hom C A.shift}
variable {f' : Hom A' B'} {g' : Hom B' C'} {h' : Hom C' A'.shift}

lemma Ladder.resolve {a : Hom A A'} {b : Hom B B'} {c : Hom C C'}
    (l : Ladder f g h f' g' h' a b c) (t : Triangle f' g' h')
    (pa : A.IsPerf) (pb : B.IsPerf) (pc : C.IsPerf)
    (ha : a.QI) (hb : b.QI) (hc : c.QI) : Triangle f g h := by
  obtain ⟨z,k⟩ := ladder_cone l.left
  obtain ⟨x,hx,u,v⟩ := t
  have pp := (perf_cone f pa pb).projective
  obtain ⟨y,r⟩ := hc.lift pp (x.comp z)
  have hz := k.qi_c (les_cone _) (les_cone _) ha hb
  have hy : y.QI := hc.cancel_left ((hx.qi.comp hz).congr r)
  refine ⟨y,hy.eqv pp pc.projective,hc.cancel pb.projective ?_,ha.shift.cancel pp ?_⟩
  · exact (r.symm.pre (inCone f)).trans
      ((k.mid.post x).trans ((u.pre b).trans l.mid.symm))
  · exact (l.last.pre y).trans ((r.symm.post h').trans ((v.pre z).trans k.last.symm))

lemma Acyclic.res (h : A.Acyclic) : A.Res := by
  let P := single (ModuleCat.of R Unit) 0
  have p : P.IsPerf := FiniteProjective.of_instances R Unit
  exact ⟨P,p,0,fun n => h_bij_zero _ (vanishes (fun _ => @Subsingleton.elim Unit _ _ _)) (h n)⟩

lemma single_shift_res (M : ModuleCat.{0} R) (n : ℤ) :
    (single M n).Res ↔ (single M 0).Res := by
  have step (i : ℤ) : (single M (i+1)).Res ↔ (single M i).Res := by
    let f : Hom (single M (i+1)).shift (single M i) :=
      ⟨LinearMap.id, by simp [shift,single], by simp [shift,single]⟩
    have e : f.IsEqv := isEqv_of_bijective Function.bijective_id
    exact res_shift.symm.trans e.qi.res
  induction n using Int.induction_on with
  | zero => exact .rfl
  | succ i h => exact (step i).trans h
  | pred i h =>
    rw [← step,sub_add_cancel]
    exact h

end OAI.NumberTheory.Langlands.AG.BComplex
end
end

/-!
# Good truncation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.BComplex

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {σ : R →+* S} {τ : S →+* T}
variable {A B C D P P' : BComplex R} {Q Q' : BComplex S} {Z : BComplex T}
variable {n : ℤ}

/-- Elements in good truncation in degrees ≤ n -/
def below (P : BComplex R) (n : ℤ) : Submodule R P.M where
  carrier := {x | (∀ i, n < i → P.p i x = 0) ∧ P.d (P.p n x) = 0}
  zero_mem' := by simp
  add_mem' a b := ⟨fun i h => by simp [a.1 i h,b.1 i h], by simp [a.2,b.2]⟩
  smul_mem' _ _ a := ⟨fun i h => by simp [a.1 i h], by simp [a.2]⟩

variable {x : P.M}

lemma below_of_low (h : ∀ i, n ≤ i → P.p i x = 0) : x ∈ P.below n :=
  ⟨fun i g => h i g.le, by simp [h]⟩

lemma Deg.below {i} (g : P.Deg i x) (l : i < n) : x ∈ P.below n :=
  below_of_low fun j h => by rw [g.p j, ite_eq_right (by omega)]

lemma Cy.below {i} (h : P.Cy i x) (l : i ≤ n) : x ∈ P.below n :=
  ⟨fun j k => by rw [h.deg.p j,ite_eq_right (by omega)], by rw [h.deg.p]; split <;> simp [h.d]⟩

lemma p_below (h : x ∈ P.below n) (i) : P.p i x ∈ P.below n := by
  rcases lt_trichotomy i n with l|rfl|l
  · exact (deg_p ..).below l
  · exact Cy.below ⟨deg_p ..,h.2⟩ le_rfl
  · rw [h.1 i l]; exact zero_mem _

lemma d_below (h : x ∈ P.below n) : P.d x ∈ P.below n := by
  refine ⟨fun i k => ?_,by simp⟩
  rw [p_d]
  rcases (show n ≤ i-1 by omega).eq_or_lt with rfl|l
  · exact h.2
  · simp [h.1 _ l]

lemma map_below (h : x ∈ P.below n) (f : Map σ P Q) : f.m x ∈ Q.below n :=
  ⟨fun i k => by simp [h.1 i k], by simp [h.2]⟩

/-- Good truncation -/
@[instance_reducible] def trunc (P : BComplex R) (n : ℤ) : BComplex R where
  M := ModuleCat.of R (P.below n)
  p i := (P.p i).restrict fun _ h => p_below h i
  d := P.d.restrict fun _ => d_below
  p_p i j x := by
    apply Subtype.ext
    change P.p i (P.p j x) = _
    rw [p_p]; split <;> rfl
  bound := by
    obtain ⟨l,u,h⟩ := P.bound
    exact ⟨l,u,fun _ e _ => Subtype.ext (h _ e _)⟩
  sep _ _ h := Subtype.ext (P.sep _ _ fun i => congrArg Subtype.val (h i))
  p_d _ _ := Subtype.ext (P.p_d ..)
  d_d _ := Subtype.ext (P.d_d ..)

def truncIn (P : BComplex R) (n : ℤ) : Hom (P.trunc n) P :=
  ⟨(P.below n).subtype,fun _ _ => rfl,fun _ => rfl⟩

def step (P : BComplex R) (n : ℤ) : Hom (P.trunc (n-1)) (P.trunc n) :=
  ⟨Submodule.inclusion (fun _ h => below_of_low fun i k => h.1 i (by omega)),
    fun _ _ => rfl, fun _ => rfl⟩

def Map.trunc (f : Map σ P Q) (n : ℤ) : Map σ (P.trunc n) (Q.trunc n) :=
  ⟨f.m.restrict (fun _ h => map_below h f),
    fun _ _ => Subtype.ext (f.p_m ..), fun _ => Subtype.ext (f.d_m ..)⟩

abbrev layer (P : BComplex R) (n : ℤ) := cone (P.step n)

def Map.layer (f : Map σ P Q) (n : ℤ) : Map σ (P.layer n) (Q.layer n) :=
  coneMap (a := f.trunc (n-1)) (b := f.trunc n) rfl

lemma homotopy_below {k : P.M →ₛₗ[σ] Q.M}
    (p : ∀ i x, Q.p i (k x) = k (P.p (i+1) x)) (h : x ∈ P.below n) :
    k x ∈ Q.below n :=
  below_of_low fun i g => by rw [p,h.1 _ (by omega),map_zero]

lemma Rel.trunc {f g : Map σ P Q} (e : f ≈ₕ g) (n) :
    f.trunc n ≈ₕ g.trunc n := by
  obtain ⟨k,p,d⟩ := e
  exact ⟨k.restrict (fun _ => homotopy_below p), fun _ _ => Subtype.ext (p ..),
    fun _ => Subtype.ext (d _)⟩

lemma Rel.layer {f g : Map σ P Q} (e : f ≈ₕ g) (n) :
    f.layer n ≈ₕ g.layer n := by
  obtain ⟨k,p,d⟩ := e
  let r (i) : (P.trunc i).M →ₛₗ[σ] (Q.trunc i).M :=
    k.restrict fun _ => homotopy_below p
  refine ⟨prodSL ((r n).comp (LinearMap.fst ..))
    (-((r (n-1)).comp (LinearMap.snd ..))), fun i x => ?_, fun x => ?_⟩
  · refine Prod.ext (Subtype.ext (p i _)) (Subtype.ext ?_)
    change Q.p (i+1) (-k x.2.1) = -k (P.p (i+1+1) x.2.1)
    simp [p]
  · refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change f.m x.1.1 - g.m x.1.1 = Q.d (k x.1.1) + -k x.2.1 + k (P.d x.1.1+x.2.1)
      rw [d,map_add,add_assoc,add_comm (k (P.d _)),neg_add_cancel_left]
    · change f.m x.2.1 - g.m x.2.1 = -Q.d (-k x.2.1) + -k (-P.d x.2.1)
      simp [d]

open Function

lemma trunc_vanish (P : BComplex R) {n i} (h : n < i) : (P.trunc n).Vanish i :=
  vanishes (fun x => Subtype.ext (x.2.1 i h))

lemma cy_mk {i} (h : P.Cy i x) (g : x ∈ P.below n) :
    (P.trunc n).Cy i ⟨x,g⟩ :=
  ⟨Subtype.ext h.deg,Subtype.ext h.d⟩

lemma truncIn_bij (P : BComplex R) {n i} (h : i ≤ n) : Bijective ((P.truncIn n).H i) := by
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun a e => ?_
    obtain ⟨x,hx,rfl⟩ := exists_cl a
    rw [Map.H_cl] at e
    obtain ⟨z,d,j⟩ := cl_eq_zero' e (i-1) (by omega)
    exact cl_eq_zero.mpr ⟨⟨z,d.below (by omega)⟩,Subtype.ext j⟩
  · intro a
    obtain ⟨x,hx,rfl⟩ := exists_cl a
    refine ⟨cl _ (cy_mk hx (hx.below h)),?_⟩
    rfl

lemma truncIn_inj (P : BComplex R) (n i) : Injective ((P.truncIn n).H i) := by
  rcases le_or_gt i n with h|h
  · exact (truncIn_bij P h).1
  exact fun x y _ => (trunc_vanish P h x).trans (trunc_vanish P h y).symm

lemma truncIn_qi (v : ∀ i, n < i → P.Vanish i) : (P.truncIn n).QI := by
  intro i
  rcases le_or_gt i n with h|h
  · exact truncIn_bij P h
  exact h_bij_zero _ (trunc_vanish P h) (v i h)

lemma step_nat (P : BComplex R) (n i x) :
    (P.truncIn n).H i ((P.step n).H i x) = (P.truncIn (n-1)).H i x :=
  (comp_H ..).symm

lemma step_inj (P : BComplex R) (n i) : Injective ((P.step n).H i) := by
  intro x y e
  apply P.truncIn_inj (n-1) i
  rw [← step_nat, ← step_nat,e]

lemma layer_surj (P : BComplex R) (n i) : Surjective ((inCone (P.step n)).H i) := by
  intro x
  apply ((les_cone _).at3 i x).mp
  apply P.step_inj
  rw [map_zero]
  exact ((les_cone _).at1 i _).mpr ⟨_,rfl⟩

lemma layer_vanish (P : BComplex R) {n i} (h : i ≠ n) : (P.layer n).Vanish i := by
  refine ((les_cone _).criterion i).mpr ⟨fun x => ?_, step_inj ..⟩
  rcases lt_or_gt_of_ne h with h|h
  · obtain ⟨y,e⟩ := (truncIn_bij P (show i ≤ n-1 by omega)).2 ((P.truncIn n).H i x)
    exact ⟨y,P.truncIn_inj _ _ ((step_nat ..).trans e)⟩
  exact ⟨0,by rw [map_zero,trunc_vanish P h x]⟩

lemma top_cy (x : (P.trunc n).M) : P.Cy n (P.p n x.1) :=
  ⟨deg_p ..,x.2.2⟩

def topMap (P : BComplex R) (n : ℤ) : (P.trunc n).M →ₗ[R] P.H n :=
  (P.cls n).comp (((P.p n).comp (P.truncIn n).m).codRestrict _ top_cy)

lemma topMap_eq (x : (P.trunc n).M) : P.topMap n x = cl _ (top_cy x) := rfl

def layerQ (P : BComplex R) (n : ℤ) : Hom (P.layer n) (single (P.H n) n) where
  m := (P.topMap n).comp (LinearMap.fst ..)
  p_m i x := by
    change (if i=n then LinearMap.id else (0 : P.H n →ₗ[R] P.H n)) (P.topMap n x.1) =
      P.topMap n ((P.trunc n).p i x.1)
    rw [topMap_eq,topMap_eq]
    split
    · subst i
      exact cl_congr (show _ = P.p n (P.p n _) by simp)
    · rename_i h
      symm
      exact cl_eq_zero.mpr ⟨0,show _ = P.p n (P.p i _) by simp [Ne.symm h]⟩
  d_m x := by
    change 0 = P.topMap n ((P.trunc n).d x.1 + (P.step n).m x.2)
    rw [topMap_eq]
    symm
    refine cl_eq_zero.mpr ⟨P.p (n-1) x.1.1, ?_⟩
    change _ = P.p n (P.d x.1.1 + x.2.1)
    rw [map_add,p_d,x.2.2.1 n (by omega),add_zero]

lemma layerQ_nat (f : Map σ P Q) (n) :
    (Q.layerQ n).comp (f.layer n) = (singleMap (f.H n) n).comp (P.layerQ n) :=
  map_ext fun x => cl_congr (f.p_m n x.1.1)

lemma layerQ_qi (P : BComplex R) (n : ℤ) : (P.layerQ n).QI := by
  intro i
  by_cases e : i = n
  · subst i
    have u : ((P.layerQ n).H n) ∘ ((inCone (P.step n)).H n) =
        (singleH _ n) ∘ ((P.truncIn n).H n) := by
      funext a
      obtain ⟨x,h,rfl⟩ := exists_cl a
      exact congrArg (singleH _ n) (cl_congr (congrArg Subtype.val h.deg))
    have t := u.symm ▸ (singleH _ n).bijective.comp (truncIn_bij P le_rfl)
    exact ((show Bijective ((inCone (P.step n)).H n) from
      ⟨fun _ _ h => t.1 (congrArg ((P.layerQ n).H n) h),layer_surj P n n⟩).of_comp_iff _).mp t
  exact h_bij_zero _ (layer_vanish P e) (single_vanish _ _ _ e)

lemma trunc_acyclic (v : ∀ i ≤ n, P.Vanish i) : (P.trunc n).Acyclic := by
  intro i
  rcases le_or_gt i n with h|h
  · exact fun x => P.truncIn_inj n i (by rw [map_zero]; exact v i h _)
  exact trunc_vanish P h

lemma res_of_h (r : ∀ i, (single (P.H i) i).Res) : P.Res := by
  obtain ⟨l,u,b⟩ := P.bound
  suffices t : ∀ k : ℕ, ∀ n : ℤ, n+1 ≤ l+k → (P.trunc n).Res from
    (truncIn_qi (fun i h => vanishes (b i (.inr h)))).res.mp (t (u+1-l).toNat u (by omega))
  intro k
  induction k with
  | zero =>
    intro n h
    exact (trunc_acyclic (fun i g => vanishes (b i (.inl (by omega))))).res
  | succ k ih =>
    intro n h
    exact res_tgt (P.step n) (ih _ (by omega)) ((layerQ_qi _ _).res.mpr (r n))

end OAI.NumberTheory.Langlands.AG.BComplex
end
end
