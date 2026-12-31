module

public import OAI.NumberTheory.Langlands.DG.Bar.BarSpec
import OAI.NumberTheory.Langlands.DG.Map



noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Bar.Words

open Shape

variable {C : DGCat.{0}} (B : Words C) {K : Shape} (f : Diag K C) {i j k : K.Obj}

abbrev liftRaw : K.RawHom B.raw.K where
  obj := f.ob
  map := ⟨B.R f _ _, B.deg_R f, B.d_R f⟩
  map_point := B.R_point f
  map_eps := B.eps_R f
  map_delta := B.delta_R f

abbrev lift : K.Hom B.raw.K :=
  .ofMarked (B.liftRaw f) fun a h => by
    obtain ⟨x,e,s⟩ := f.mark a h
    exact ⟨(B.liftRaw f).arrow (K.arrow h),x,e.trans (B.eta_R f a).symm,s⟩

theorem lift_pull : ((B.lift f).pull C).obj B.raw.e = f := by
  refine Diag.ext rfl ?_
  intro i j a
  rw [Hom.pull_on]
  exact heq_of_eq (B.eta_R f a)

theorem unique (X : K.EdgeMaps (fun i j => B.edge (f.ob i) (f.ob j)))
    (V : ∀ i j, K.duo i j →ₗ[ℚ] B.duo (f.ob i) (f.ob j))
    (pt : ∀ i, X i i (K.point i) = B.nil (f.ob i))
    (ep : ∀ i j a, B.eps (X i j a) = K.eps a)
    (et : ∀ i j a, B.eta (X i j a) = f.on a)
    (de : ∀ i j a, B.delta (X i j a) = V i j (K.delta a))
    (jn : ∀ i j k a b, V i k (K.join a b) = B.join (X j k a) (X i j b)) :
    X = B.R f := by
  have co (i j u) : B.restore (V i j u) = (B.recMap f).act X i j u := by
    induction u using K.duo_ind with
    | zero => rw [map_zero,map_zero,map_zero]
    | add _ _ h k => rw [map_add,map_add,map_add,h,k]
    | join => rw [jn,restore_join,et,Recursion.act_join]; rfl
  refine Recursion.Solution.solve (R := B.recMap f) fun i j a => ?_
  change X i j a = (B.recMap f).next X i j a
  refine K.edge_induction (fun i j a => X i j a = (B.recMap f).next X i j a) ?_ ?_ ?_ a
  · intro _ _ _ _ h k; rw [map_add,map_add,h,k]
  · intro i q
    rw [map_smul,map_smul,pt,Recursion.next_point]
    change _ = q • B.N f i i _
    rw [N_point]

  · intro i j _ a _ e
    rw [Recursion.next_eq,← co,← de,B.restore_delta _ ((ep _ _ _).trans e)]
    change _ = B.N f i j a + _
    rw [B.N_zero f e,zero_add]

theorem pull_lift (r : K.Hom B.raw.K) : B.lift ((r.pull C).obj B.raw.e) = r := by
  have h := B.unique ((r.pull C).obj B.raw.e)
    (fun _ _ => r.map.val) (fun _ _ => r.duoMap) r.map_point
    (fun _ _ => r.map_eps) (fun _ _ a => (r.pull_on B.raw.e a).symm)
    (fun _ _ => r.map_delta) (fun _ _ _ => r.duoMap_join)
  refine Hom.ext (fun _ => rfl) ?_
  intro i j a
  exact heq_of_eq (congrArg (fun X => X i j a) h.symm)

theorem d_single {x y} (f : C.hom x y) :
    B.d (B.cons f (B.nil x)) = -B.cons ((C.hom x y).d f) (B.nil x) := by
  induction f using Gr.induction with
  | pure _ _ h => simp [B.d_cons h]
  | add _ _ h k =>
    rw [map_add,LinearMap.add_apply,map_add,h,k,map_add,map_add,LinearMap.add_apply,neg_add]

theorem d_cons_cons {w x y z i} {f : C.hom y z} (hf : Deg i f)
    (g : C.hom x y) (a : B.edge w x) :
    B.d (B.cons f (B.cons g a)) =
      -B.cons ((C.hom _ _).d f) (B.cons g a) -
        sign i • B.cons f (B.d (B.cons g a)) +
        sign i • B.cons (C.comp f g) a := by
  rw [B.d_cons hf,mul_cons,add_sub_right_comm]

theorem eta_cons_zero {x y z} (f : C.hom y z) (a : B.edge x y) (e : B.eps a = 0) :
    B.eta (B.cons f a) = 0 := by
  rw [eta_cons,B.unit_zero e,map_zero]

theorem laws : B.raw.Laws where
  cons_deg := B.cons_deg
  eps_cons := B.eps_cons
  delta_cons := B.delta_cons
  d_single := B.d_single
  d_cons := B.d_cons_cons
  eta_single := B.eta_single
  eta_cons := B.eta_cons_zero
  marked_of _ h t := ⟨h,B.raw.e.armZ h,rfl,t⟩
  ind := B.raw_ind
  repr K := ⟨Function.LeftInverse.injective (B.pull_lift (K:=K)),fun f => ⟨_,B.lift_pull f⟩⟩

end Bar.Words

public theorem Bar.spec_words (C : DGCat.{0}) : Bar.Spec C :=
  let B := (Length.exists_words C).some
  ⟨B.raw,B.laws⟩

end OAI.NumberTheory.Langlands.DG
