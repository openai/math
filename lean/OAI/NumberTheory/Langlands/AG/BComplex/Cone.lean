module

public import OAI.NumberTheory.Langlands.AG.BComplex.Homology
public import OAI.NumberTheory.Langlands.AG.BComplex.BaseChange
public import OAI.NumberTheory.Langlands.FiniteProjective.AlgebraBasic

/-!
# Comparison for projectives
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.BComplex

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {σ : R →+* S} {τ : S →+* T}
variable {A B C D P P' : BComplex R} {Q Q' : BComplex S} {Z : BComplex T}
variable {n : ℤ}

open Function

lemma lift_semilinear {M : ModuleCat.{0} R} {N Z : ModuleCat.{0} S}
    (hp : Module.Projective R M)
    (d : N →ₗ[S] Z) (f : M →ₛₗ[σ] Z) (hf : ∀ m, ∃ y, d y = f m) :
    ∃ g : M →ₛₗ[σ] N, ∀ m, d (g m) = f m := by
  let := Module.compHom N σ
  let := Module.compHom Z σ
  let e : N →ₗ[R] Z := ⟨d.toAddHom, fun a x => d.map_smul (σ a) x⟩
  let t : M →ₗ[R] Z := ⟨f.toAddHom,f.map_smulₛₗ⟩
  obtain ⟨g,h⟩ := Module.projective_lifting_property e.rangeRestrict
    (t.codRestrict (LinearMap.range e) hf) (by rintro ⟨y,x,rfl⟩; exact ⟨x,rfl⟩)
  exact ⟨⟨g.toAddHom,g.map_smul⟩,
    fun x => congrArg Subtype.val (LinearMap.congr_fun h x)⟩

abbrev IsProj (P : BComplex R) := Module.Projective R P.M

lemma Acyclic.exact (h : Q.Acyclic) (x : Q.M) (e : Q.d x = 0) : ∃ y, Q.d y = x := by
  have a (n) : Q.Cy n (Q.p n x) :=
    ⟨deg_p ..,by rw [← add_sub_cancel_right n 1, ← p_d, e, map_zero]⟩
  choose y hy using fun n => cl_eq_zero.mp (h n (cl _ (a n)))
  exact ⟨∑ i ∈ Q.grades, y i, by simp [hy,sum_p]⟩

lemma null (hp : P.IsProj) (hq : Q.Acyclic) (f : Map σ P Q) : f ≈ₕ 0 := by
  obtain ⟨l,u,b⟩ := P.bound
  have step (k : ℕ) : ∃ h : ℤ → P.M →ₛₗ[σ] Q.M, ∀ n, u+1-k ≤ n →
      ∀ x, P.Deg n x → f.m x = Q.d (h n x) + h (n+1) (P.d x) := by
    induction k with
    | zero =>
      refine ⟨0,fun n i x g => ?_⟩
      rw [← g.eq,b n (by omega)]
      simp
    | succ k ih =>
      obtain ⟨h,e⟩ := ih
      let m : ℤ := u+1-k.succ
      obtain ⟨t,j⟩ := lift_semilinear (N := Q.M) (Z := Q.M) hp Q.d
        ((f.m - (h (m+1)).comp P.d).comp (P.p m)) (fun x => hq.exact _ (by
          simp
          rw [e (m+1) (by dsimp [m]; omega) _ (deg_p ..).d]
          simp))
      refine ⟨fun n => if n = m then t else h n, fun n i x g => ?_⟩
      change m ≤ n at i
      dsimp only
      rw [ite_eq_right (show n+1 ≠ m by omega)]
      split
      · subst n
        rw [j]
        simp [g.eq]
      exact e n (by dsimp [m] at *; omega) x g
  obtain ⟨h,e⟩ := step (u+1-l).toNat
  refine ⟨P.join fun n => (Q.p (n-1)).comp (h n), fun i x => ?_, fun x => ?_⟩
  · induction x using P.inductionOn with
    | deg n x g =>
      rw [g.join,g.p]
      rw [LinearMap.comp_apply,p_p]
      split_ifs <;> first | omega | simp [g.join]
    | add => simp [*]
  · simp only [zero_m,LinearMap.zero_apply,sub_zero]
    induction x using P.inductionOn with
    | deg n x g =>
      by_cases i : n < l
      · rw [← g.eq,b n (.inl i)]
        simp
      rw [g.join,g.d.join,LinearMap.comp_apply,LinearMap.comp_apply,
        ← p_d,add_sub_cancel_right,← map_add,← e n (by omega) x g,(g.map f).eq]
    | add x y a b =>
      rw [map_add,a,b,map_add,map_add,map_add,map_add,add_add_add_comm]

lemma lift_inCone {q : Hom Q Q'} (f : Map σ P Q') (e : (inCone q).comp f ≈ₕ 0) :
    ∃ g : Map σ P Q, f ≈ₕ q.comp g := by
  obtain ⟨h,hp,d⟩ := e
  have a x : (f.m x, 0) =
      (Q'.d (h x).1 + q.m (h x).2, -Q.d (h x).2) + h (P.d x) := by
    specialize d x
    rw [zero_m,LinearMap.zero_apply,sub_zero] at d
    exact d
  let g : Map σ P Q := {
    m := (LinearMap.snd S _ _).comp h
    p_m i x := by
      have u : Q.p (i-1+1) (h x).2 = (h (P.p (i-1+1) x)).2 :=
        congrArg Prod.snd (hp (i-1) x)
      rwa [sub_add_cancel] at u
    d_m x := (neg_add_eq_zero.mp (congrArg Prod.snd (a x).symm))
  }
  refine ⟨g,(LinearMap.fst S _ _).comp h,
    fun i x => congrArg Prod.fst (hp i x), fun x => sub_eq_iff_eq_add.mpr ?_⟩
  exact (congrArg Prod.fst (a x)).trans (add_right_comm ..)

lemma Map.QI.lift {q : Hom Q Q'} (h : q.QI) (hp : P.IsProj) (f : Map σ P Q') :
    ∃ g : Map σ P Q, f ≈ₕ q.comp g :=
  lift_inCone f (null hp (qi_iff.mp h) _)

def prodSL {M N Z : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup Z]
    [Module R M] [Module S N] [Module S Z] (f : M →ₛₗ[σ] N) (g : M →ₛₗ[σ] Z) :
    M →ₛₗ[σ] N × Z where
  toFun x := (f x, g x)
  map_add' _ _ := Prod.ext (f.map_add ..) (g.map_add ..)
  map_smul' _ _ := Prod.ext (f.map_smulₛₗ ..) (g.map_smulₛₗ ..)

lemma Map.QI.cancel {q : Hom Q Q'} (j : q.QI) (hp : P.IsProj)
    {f g : Map σ P Q} (e : q.comp f ≈ₕ q.comp g) : f ≈ₕ g := by
  obtain ⟨h,p,d⟩ := e
  let i : Map σ P.shift (cone q) := {
    m := prodSL (-h) (f.m - g.m)
    p_m n x := by
      change (cone q).p n (-h x, f.m x - g.m x) =
        (-h (P.p (n+1) x), f.m (P.p _ x) - g.m (P.p _ x))
      rw [cone_p,map_neg,p,map_sub,f.p_m,g.p_m]
    d_m x := by
      change (cone q).d (-h x, f.m x - g.m x) =
        (-h (-P.d x), f.m (-P.d x) - g.m (-P.d x))
      simp only [comp_m] at d
      rw [cone_d]
      simp [d]
      rw [sub_eq_add_neg,add_comm]
  }
  obtain ⟨k,r,a⟩ := null (P := P.shift) hp (qi_iff.mp j) i
  refine ⟨-((LinearMap.snd S _ _).comp k), fun n x => ?_,fun x => ?_⟩
  · simp only [LinearMap.neg_apply, map_neg]
    rw [← sub_add_cancel n 1]
    exact congrArg (fun v => -v.2) (r (n-1) x)
  · specialize a x
    rw [zero_m, LinearMap.zero_apply,sub_zero,shift_d,map_neg] at a
    rw [LinearMap.neg_apply,map_neg]
    exact congrArg Prod.snd a

lemma Map.QI.eqv {q : Hom P P'} (j : q.QI) (hp : P.IsProj) (hp' : P'.IsProj) : q.IsEqv := by
  obtain ⟨g,e⟩ := j.lift hp' P'.id
  exact ⟨g,j.cancel hp (e.symm.pre q), e.symm⟩

end OAI.NumberTheory.Langlands.AG.BComplex
end
end

/-!
# Maps between cones and scalar extension of triangles
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.BComplex

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {σ : R →+* S} {τ : S →+* T}
variable {A B C D P P' : BComplex R} {Q Q' : BComplex S} {Z : BComplex T}
variable {n : ℤ}

lemma Rel.shift {f g : Map σ P Q} (e : f ≈ₕ g) : f.shift ≈ₕ g.shift := by
  obtain ⟨h,p,d⟩ := e
  refine ⟨-h,by simp [p],fun x => ?_⟩
  change f.m x - g.m x = _
  simp [d]

lemma Map.IsEqv.shift {f : Hom P P'} (h : f.IsEqv) : f.shift.IsEqv := by
  obtain ⟨g,i,j⟩ := h
  exact ⟨g.shift,i.shift,j.shift⟩

lemma Map.IsCart.shift {f : Map σ P Q} (h : f.IsCart) : f.shift.IsCart := by
  obtain ⟨_,i,k,d,e,t⟩ := h
  exact ⟨_,i.shift,k.shift,d,e.shift,t.shift⟩

lemma perf_cone (f : Hom A B) (a : A.IsPerf) (b : B.IsPerf) : (cone f).IsPerf := b.prod a

variable {A' B' C' : BComplex S}
variable {f : Hom A B} {g : Hom B C} {h : Hom C A.shift}
variable {f' : Hom A' B'} {g' : Hom B' C'} {h' : Hom C' A'.shift}
variable {a : Map σ A A'} {b : Map σ B B'} {c : Map σ C C'}

lemma ladder_cone (e : b.comp f ≈ₕ f'.comp a) :
    ∃ c, Ladder f (inCone f) (outCone f) f' (inCone f') (outCone f') a b c := by
  obtain ⟨k,p,d⟩ := (show _ from e)
  simp only [comp_m] at d
  let c : Map σ (cone f) (cone f') := {
    m := prodSL ((b.m.comp (LinearMap.fst ..)) + k.comp (LinearMap.snd ..))
      (a.m.comp (LinearMap.snd ..))
    p_m i := by
      rintro ⟨x,y⟩
      change (cone f').p i (b.m x + k y,a.m y) =
        (b.m (B.p i x) + k (A.p (i+1) y),a.m (A.p (i+1) y))
      rw [cone_p,map_add,b.p_m,p,a.p_m]
    d_m := by
      rintro ⟨x,y⟩
      change (cone f').d (b.m x+k y,a.m y) =
        (b.m (B.d x + f.m y) + k (-A.d y),a.m (-A.d y))
      rw [cone_d,map_add,b.d_m,a.d_m,map_add,sub_eq_iff_eq_add.mp (d y),map_neg,map_neg]
      congr 1
      rw [add_assoc,add_assoc,add_right_comm _ (k (A.d y)),add_neg_cancel_right]
  }
  refine ⟨c,e,rel_ext (fun x => ?_),Rel.refl _⟩
  change (b.m x+k 0,a.m 0) = (b.m x,0)
  simp

def coneMap (e : b.comp f = f'.comp a) : Map σ (cone f) (cone f') where
  m := prodSL (b.m.comp (LinearMap.fst ..)) (a.m.comp (LinearMap.snd ..))
  p_m i := by
    rintro ⟨x,y⟩
    change (cone f').p i (b.m x,a.m y) = (b.m (B.p _ x),a.m (A.p _ y))
    rw [cone_p,b.p_m,a.p_m]
  d_m := by
    rintro ⟨x,y⟩
    have d : b.m (f.m y) = f'.m (a.m y) := congrArg (fun g => g.m y) e
    change (cone f').d (b.m x,a.m y) = (b.m (B.d x + f.m y),a.m (-A.d y))
    rw [cone_d,b.d_m,a.d_m,map_add,map_neg,d]

lemma ladder_coneMap (e : b.comp f = f'.comp a) :
    Ladder f (inCone f) (outCone f) f' (inCone f') (outCone f') a b (coneMap e) := by
  refine ⟨Rel.of e,rel_ext (fun x => ?_),Rel.refl _⟩
  change (b.m x,a.m 0) = (b.m x,0)
  simp

lemma bc_coneMap (e : b.comp f = f'.comp a) (ha : IsBC a.m) (hb : IsBC b.m) :
    IsBC (coneMap e).m := by
  intro M _ _ g
  let i := hb.lift (g.comp (LinearMap.inl ..))
  let j := ha.lift (g.comp (LinearMap.inr ..))
  refine ⟨i.coprod j, ?_, fun k hk => ?_⟩
  · rintro ⟨x,y⟩
    change i (b.m x)+j (a.m y) = _
    simp [i,j,← map_add]
  · have ki : k.comp (LinearMap.inl ..) = i := by
      refine hb.ext fun x => ?_
      dsimp only [i]
      rw [hb.lift_apply]
      have t : k (b.m x,a.m 0) = g (x,0) := hk (x,0)
      rw [map_zero] at t
      exact t
    have kj : k.comp (LinearMap.inr ..) = j := by
      refine ha.ext fun x => ?_
      dsimp only [j]
      rw [ha.lift_apply]
      have t : k (b.m 0,a.m x) = g (0,x) := hk (0,x)
      rw [map_zero] at t
      exact t
    rw [← ki,← kj]
    apply LinearMap.ext
    rintro ⟨x,y⟩
    change k (x,y) = k (x,0)+k (0,y)
    simp [← map_add]

lemma ladder_cone_cart (e : b.comp f ≈ₕ f'.comp a)
    (ha : a.IsCart) (hb : b.IsCart) (pa : A.IsPerf) (pb : B.IsPerf)
    (qa : A'.IsPerf) (qb : B'.IsPerf) :
    ∃ c, Ladder f (inCone f) (outCone f) f' (inCone f') (outCone f') a b c ∧ c.IsCart := by
  obtain ⟨_,i,x,hi,hx,r⟩ := ha
  obtain ⟨_,j,y,hj,hy,s⟩ := hb
  obtain ⟨m,d⟩ := bc_lift hi (RingHom.id _) (j.comp f)
  have u : y.comp m ≈ₕ f'.comp x := bc_ext hi
    (((Rel.of d).post y).trans ((s.pre f).trans (e.trans (r.symm.post f'))))
  obtain ⟨z,k⟩ := ladder_cone u
  have hz := (k.qi_c (les_cone _) (les_cone _) hx.qi hy.qi).eqv
    (perf_cone _ (pa.baseChange hi) (pb.baseChange hj)).projective
    (perf_cone _ qa qb).projective
  have l := ladder_coneMap d.symm
  refine ⟨z.comp (coneMap d.symm), ⟨e,?_,?_⟩,
    hz.cart.comp (isCart_of_isBC (bc_coneMap _ hi hj))⟩
  · exact (l.mid.post z).trans ((k.mid.pre j).trans (s.post (inCone f')))
  · exact (r.symm.shift.pre (outCone f)).trans
      ((l.last.post x.shift).trans (k.last.pre (coneMap _)))

lemma Ladder.transfer (l : Ladder f g h f' g' h' a b c) (t : Triangle f g h)
    (ha : a.IsCart) (hb : b.IsCart) (hc : c.IsCart)
    (pa : A.IsPerf) (pb : B.IsPerf) (qa : A'.IsPerf) (qb : B'.IsPerf) :
    Triangle f' g' h' := by
  obtain ⟨x,hx,u,v⟩ := t
  obtain ⟨z,k,hz⟩ := ladder_cone_cart l.left ha hb pa pb qa qb
  obtain ⟨y,r⟩ := hz.liftR (c.comp x)
  have hy := (hz.of_comp ((hc.comp hx.cart).congr r.symm)).eqv
  refine ⟨y,hy,hb.ext ?_,hz.ext ?_⟩
  · exact (k.mid.symm.post y).trans ((r.pre (inCone f)).trans ((u.post c).trans l.mid))
  · exact (r.post h').trans ((l.last.symm.pre x).trans ((v.post a.shift).trans k.last))

end OAI.NumberTheory.Langlands.AG.BComplex
end
end
