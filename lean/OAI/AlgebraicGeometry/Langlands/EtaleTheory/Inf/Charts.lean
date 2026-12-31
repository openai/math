module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Complex

/-!
## Prism homotopy

The standard combinatorial identity showing two vertexwise maps act
identically on cohomology.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Ladder

variable {A B : Ladder}

/-- A homotopy between maps on semicosimplicial objects. -/
structure Prism (f g : A.cx.Hom B.cx) where
  app {m n} (t : V m → V n × Bool) : A.X m →+ B.X n
  pre {l m n} (t : V m → V n × Bool) (α : Δ (l+1) (m+1)) (x) :
    app t (A.map α x) = app (t ∘ α) x
  post {l m n} (t : V l → V m × Bool) (α : Δ (m+1) (n+1)) (x) :
    B.map α (app t x) = app (fun i ↦ (α (t i).1, (t i).2)) x
  left (n) (x) : app (fun i ↦ (i,false)) (A.down n x) = B.down n (f.f n x)
  right (n) (x) : app (fun i ↦ (i,true)) (A.down n x) = B.down n (g.f n x)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Ladder

end
end

public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Ladder.Prism
open Finset

private lemma rectangle {M : Type} [AddCommGroup M]
    (a b : ℕ → ℕ → M) (t : ℕ → M) {n : ℕ}
    (h₁ : ∀ i ≤ n, b i i = t i)
    (h₂ : ∀ i ≤ n, b i (i+1) = -t (i+1))
    (h₃ : ∀ i < n, ∀ j ≤ i, b (i+1) j = -a i j)
    (h₄ : ∀ j ≤ n, ∀ i < j, b i (j+1) = -a i j) :
    (∑ i ∈ range n, ∑ j ∈ range (n+1), a i j) +
      (∑ i ∈ range (n+1), ∑ j ∈ range (n+2), b i j) =
    t 0 - t (n+1) := by
  induction n with
  | zero => simp [sum_range_succ,h₁,h₂,sub_eq_add_neg]
  | succ n ih =>
    specialize ih (fun i hi ↦ h₁ i (by omega)) (fun i hi ↦ h₂ i (by omega))
      (fun i hi ↦ h₃ i (by omega)) (fun j hj ↦ h₄ j (by omega))
    conv =>
      lhs; lhs
      arg 2; ext
      rw [sum_range_succ]
    rw [sum_add_distrib,sum_range_succ]
    conv =>
      lhs; rhs
      rw [sum_range_succ]
      lhs; arg 2; ext
      rw [sum_range_succ]
    rw [sum_add_distrib,sum_range_succ (b _), sum_range_succ (b (n+1)), h₂ _ le_rfl, h₁ _ le_rfl]
    rw [sum_congr rfl (fun j hj ↦ h₃ n (by omega) j (Nat.lt_succ_iff.mp (mem_range.mp hj))),
      sum_congr rfl (fun i hi ↦ h₄ _ le_rfl i (mem_range.mp hi)), sum_neg_distrib,sum_neg_distrib]
    grind

private def fold {n : ℕ} (i : ℕ) (k : V (n+1)) : V n × Bool :=
  (⟨if k.val ≤ i then min k.val n else k.val-1, by split <;> omega⟩, decide (i < k.val))

private def seam {n : ℕ} (i : ℕ) (k : V n) : V n × Bool :=
  (k, decide (i ≤ k.val))

set_option backward.isDefEq.respectTransparency.types false in
private lemma diag (n i : ℕ) :
    fold i ∘ (Δ.δ (n+1) i) = seam i := by
  ext <;> simp [fold,seam,Δ.δ_val] <;> grind

private lemma next (n i : ℕ) :
    fold i ∘ (Δ.δ (n+1) (i+1)) = seam (i+1) := by
  ext <;> simp [fold,seam,Δ.δ_val] <;> grind

set_option backward.isDefEq.respectTransparency.types false in
private lemma low {n i j : ℕ} (hi : i ≤ n) (hj : j ≤ i) :
    fold (i+1) ∘ (Δ.δ (n+2) j) = fun k ↦ (Δ.δ _ j (fold i k).1,(fold i k).2) := by
  ext <;> simp [fold,Δ.δ_val] <;> grind

private lemma high {n i j : ℕ} (hj : j ≤ n+1) (hi : i < j) :
    fold i ∘ (Δ.δ (n+2) (j+1)) = fun k ↦ (Δ.δ _ j (fold i k).1,(fold i k).2) := by
  ext <;> simp [fold,Δ.δ_val] <;> grind


variable {A B : Ladder} {f g : A.cx.Hom B.cx}
    (P : Prism f g)

include P

private lemma boundary (n : ℕ) (x) (hx : A.cx.d (n+1) x = 0) :
    ∃ w, B.cx.d n w = g.f (n+1) x - f.f (n+1) x := by
  let z := A.down (n+1) x
  have hz := A.d (n+1) x
  rw [hx,map_zero] at hz
  let a (i j) := (sgn i * sgn j) • B.map (.δ _ j) (P.app (fold i) z)
  let b (i j) := (sgn i * sgn j) • P.app (fold i) (A.map (.δ _ j) z)
  let t (i) := P.app (seam i) z
  refine ⟨(B.down _).symm (∑ i ∈ range (n+1), sgn i • P.app (fold i) z),
    (B.down _).injective ?_⟩
  rw [B.d, AddEquiv.apply_symm_apply, map_sub, ← P.left, ← P.right]
  calc
    _ = ∑ i ∈ range (n+1), ∑ j ∈ range (n+2), a i j := by
      simp only [map_sum,map_zsmul,smul_sum,smul_smul,a]
      rw [sum_comm]
      simp [mul_comm]
    _ = t 0 - t (n+2) := by
      have h : ∀ i, ∑ j ∈ range (n+3), b i j = 0 := by
        intro i
        have e := congrArg (fun y ↦ sgn i • P.app (fold i) y) hz.symm
        simpa only [map_sum,map_zsmul,smul_sum,map_zero,smul_zero,b,smul_smul,z] using e
      rw [← rectangle a b t (n:=n+1)]
      · simp [h]
      · intro i _; simp [b,P.pre,diag,t]
      · intro i _; simp [b,P.pre,next,t]
      · intro i hi j hj; simp [a,b,P.pre,P.post,low (by omega : i ≤ n) hj]
      · intro j hj i hi; simp [a,b,P.pre,P.post,high hj hi]
    _ = _ := by
      have hl : seam (n+2) = fun i : V (n+1) ↦ (i,false) := by
        funext i; simp [seam,show ¬ n+2 ≤ i.val by omega]
      have hr : seam 0 = fun i : V (n+1) ↦ (i,true) := by funext i; simp [seam]
      rw [← hl,← hr]

lemma cohom (n : ℕ) : f.H n = g.H n := by
  ext c
  induction c using Cx.induction with
  | cls x hx =>
    rw [Cx.Hom.H_cls,Cx.Hom.H_cls]
    cases n with
    | zero =>
      apply B.cx.cls_congr
      apply (B.down _).injective
      rw [← P.left,← P.right]
      have h := A.d 0 x
      rw [hx] at h
      simp [sum_range_succ,sgn] at h
      rw [← sub_eq_add_neg] at h
      have e := congrArg (P.app (fold 0)) (sub_eq_zero.mp h.symm)
      rw [P.pre,P.pre,diag,next] at e
      have hr : seam 0 = fun i : V 0 ↦ (i,true) := by funext i; simp [seam]
      have hl : seam 1 = fun i : V 0 ↦ (i,false) := by funext i; simp [seam]
      rw [← hr,← hl]
      exact e.symm
    | succ n =>
      symm
      rw [← sub_eq_zero, ← B.cx.cls_sub]
      obtain ⟨w,hw⟩ := P.boundary n x hx
      exact (B.cx.cls_congr hw.symm).trans (B.cx.cls_d w)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Ladder.Prism

end
end

/-!
## Independence of presentation

A free `Diagram` presents its residue ring using the variables on each vertex.
Any map of such presentations is a quasi-isomorphism (on associated graded);
proved via the prism homotopy.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf

variable {R A : Type} [CommRing R] [CommRing A] {d : ℕ}

structure Charts (s : R) (b : R →+* A) (D : Diagram d A) where
  c (n : ℕ) : R →+* (D.X n).T
  cs (n : ℕ) : c n s = 0
  face_c {m n} (α : Δ (m+1) (n+1)) (r) : D.face α (c m r) = c n r
  pc (n : ℕ) : (D.X n).p.comp (c n) = b
  I : Type
  w : I → A
  v (n : ℕ) : V n → I → (D.X n).T
  face_v {m n} (α : Δ (m+1) (n+1)) (i a) : D.face α (v m i a) = v n (α i) a
  pv (n i a) : (D.X n).p (v n i a) = w a
  lift {m} (Y : Tube d A) (y : R →+* Y.T) (v' : V m → I → Y.T) (ys : y s = 0)
    (h : Y.p.comp y = b) (hv : ∀ i a, Y.p (v' i a) = w a) :
    ∃ g : (D.X m).T →+* Y.T, Y.p.comp g = (D.X m).p ∧
      (∀ r, g (c m r) = y r) ∧ (∀ i a, g (v m i a) = v' i a)
  unique {m} (Y : Tube d A) (g g' : (D.X m).T →+* Y.T)
    (h : Y.p.comp g = (D.X m).p) (h' : Y.p.comp g' = (D.X m).p)
    (hc : ∀ r, g (c m r) = g' (c m r)) (hv : ∀ i a, g (v m i a) = g' (v m i a)) :
    g = g'

def charts (s : R) (d : ℕ) (x : R →+* A) :
    Charts s ((Red.mk s x).comp x) (dg s d x) where
  c _ := Env.c s _ x _
  cs _ := Env.c_s ..
  face_c α := Env.face_c s _ x α
  pc _ := RingHom.ext (Env.red_c s d x _)
  I := A
  w := Red.mk s x
  v _ := Env.v s _ x _
  face_v α := Env.face_v s _ x α
  pv _ := Env.red_v s d x _
  lift {m} Y y v' ys h hv := by
    refine ⟨Env.lift s (d+1) x (V m) y v' Y.p (Red.mk s x) ys (DFunLike.congr_fun h) hv Y.nil,
      ?_, Env.lift_c s _ x _ _ _ _ _ _ _ _ _, Env.lift_v s _ x _ _ _ _ _ _ _ _ _⟩
    change _ = Env.red s d x (V m)
    apply Env.ext
    · intro; rw [RingHom.comp_apply,Env.lift_c,Env.red_c]
      exact DFunLike.congr_fun h _
    · intro _ _; rw [RingHom.comp_apply,Env.lift_v,Env.red_v]; exact hv ..
  unique _ _ _ _ _ := Env.ext

namespace Charts

variable {s : R} {b : R →+* A} {D E : Diagram d A}
  (P : Charts s b D) (Q : Charts s b E)

private def vertex {m} (i : V m) : Δ 1 (m+1) :=
  ⟨fun _ ↦ i, fun _ _ h ↦ by omega⟩

lemma exists_map :
    ∃ f : D.Hom E (RingHom.id _), ∀ n r, f.g n (P.c n r) = Q.c n r := by
  choose w hw using fun a ↦ (E.X 0).surj (P.w a)
  choose g hg gc gv using fun n ↦ P.lift (E.X n) (Q.c n)
    (fun i a ↦ E.face (vertex i) (w a)) (Q.cs n) (Q.pc n)
    (fun i a ↦ by rw [← RingHom.comp_apply,E.over,hw])
  refine ⟨⟨g,hg,?_⟩,gc⟩
  intro m n α
  apply P.unique
  · rw [← RingHom.comp_assoc,E.over,hg]
  · rw [← RingHom.comp_assoc,hg,D.over]
  · intro; rw [RingHom.comp_apply,RingHom.comp_apply,gc,P.face_c,gc,Q.face_c]
  · intro i a; rw [RingHom.comp_apply,RingHom.comp_apply,gv,P.face_v,gv,
      ← RingHom.comp_apply,← E.comp]
    rfl

lemma endo (f : D.Hom D (RingHom.id _)) (fc : ∀ n r, f.g n (P.c n r) = P.c n r)
    (k : ℕ) : D.cx.id.H k = f.chain.H k := by
  have hv (n i a) : (D.X n).p (f.g n (P.v n i a)) = P.w a := by
    rw [← RingHom.comp_apply,f.over,RingHom.comp_apply,P.pv]
    rfl
  choose g hg gc gv using fun {m n} (t : V m → V n × Bool) ↦
    P.lift (D.X n) (P.c n)
      (fun i a ↦ if (t i).2 then f.g n (P.v n (t i).1 a) else P.v n (t i).1 a)
      (P.cs n) (P.pc n)
      (fun i a ↦ by split; exact hv ..; exact P.pv ..)
  apply Ladder.Prism.cohom (A:=D.ladder) (B:=D.ladder)
  refine {
    app := fun {m n} t ↦ (D.X m).map (D.X n) (RingHom.id _) (g t) (hg t)
    pre := ?_
    post := ?_
    left := ?_
    right := ?_
  }
  · intro l m n t α x
    apply (D.X n).inj
    rw [Tube.inc_map,D.inc_map,Tube.inc_map,← RingHom.comp_apply]
    refine DFunLike.congr_fun (P.unique _ _ _ ?_ (hg _) ?_ ?_) _
    · rw [← RingHom.comp_assoc,hg,D.over]
    · intro; rw [RingHom.comp_apply,P.face_c,gc,gc]
    · intro i a; rw [RingHom.comp_apply,P.face_v,gv,gv]; rfl
  · intro l m n t α x
    apply (D.X n).inj
    rw [D.inc_map,Tube.inc_map,Tube.inc_map,← RingHom.comp_apply]
    refine DFunLike.congr_fun (P.unique _ _ _ ?_ (hg _) ?_ ?_) _
    · rw [← RingHom.comp_assoc,D.over,hg]
    · intro; rw [RingHom.comp_apply,gc,gc,P.face_c]
    · intro i a; rw [RingHom.comp_apply,gv,gv]
      dsimp
      split
      · rw [← RingHom.comp_apply,f.natural,RingHom.comp_apply,P.face_v]
      · rw [P.face_v]
  · intro n x
    apply (D.X n).inj
    have : g (fun i : V n ↦ (i,false)) = RingHom.id _ :=
      P.unique _ _ _ (hg _) rfl (gc _) (gv _)
    rw [Tube.inc_map,this]; rfl
  · intro n x
    apply (D.X n).inj
    have : g (fun i : V n ↦ (i,true)) = f.g n :=
      P.unique _ _ _ (hg _) (f.over n) (fun r ↦ by rw [gc,fc]) (gv _)
    rw [Tube.inc_map,this]; rfl

private lemma retract (f : D.Hom E (RingHom.id _)) (g : E.Hom D (RingHom.id _))
    (hf : ∀ n r, f.g n (P.c n r) = Q.c n r) (hg : ∀ n r, g.g n (Q.c n r) = P.c n r) (k) :
    Function.LeftInverse (g.chain.H k) (f.chain.H k) := by
  let h : D.Hom D (RingHom.id _) := {
    g n := (g.g n).comp (f.g n)
    over n := by rw [← RingHom.comp_assoc,g.over,RingHom.id_comp,f.over]
    natural α := by rw [← RingHom.comp_assoc,g.natural,RingHom.comp_assoc,
      f.natural,RingHom.comp_assoc]
  }
  have e := P.endo h (fun n r ↦ show g.g n (f.g n _) = _ by rw [hf,hg]) k
  have hc : h.chain = g.chain.comp f.chain := by ext; rfl
  rw [hc,Cx.Hom.comp_H,Cx.Hom.id_H] at e
  exact DFunLike.congr_fun e.symm

lemma qi (f : D.Hom E (RingHom.id _)) (hf : ∀ n r, f.g n (P.c n r) = Q.c n r) :
    f.chain.QI := by
  obtain ⟨g,hg⟩ := Q.exists_map P
  intro k
  exact ⟨(P.retract Q f g hf hg k).injective,(Q.retract P g f hg hf k).surjective⟩

end Charts
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf
