module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Gamma

/-!
# Carriage of the graph
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Function

variable {R : Type} [Ring R]

namespace Studio.Fabric.Ratio

open DC Scale

variable {I : Batch}
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {F G : Fabric R (HD I K)}
variable {s t : Set (HD I K)} {d e a r : HD I K} {i j : ℤ}

theorem stirs {b} (u : F.Ratio s a b) {f : I.Mix}
    (p : F.Spin) (ha : Laid f a) : u.op.Stirs p p f := by
  apply Op.Stirs.of_spread
  intro hs d e de hd he x
  apply u.monic.inj_add e
  have ee : e ≤ e+a := le_add_of_nonneg_right u.monic.nonneg
  have dk : d+b ≤ e+a := sub_le_iff_le_add.mp (by rwa [add_sub_assoc])
  rw [← p.act_up ee hs he (he.add ha), u.relay.post_apply _ _ dk, u.relay.post_apply _ _ dk]
  exact p.act_up _ hs hd (he.add ha) _

end Studio.Fabric.Ratio

namespace CX

open Function DC Scale Studio Studio.Fabric

variable {E : Point} {ι J : Type} [Fintype ι]
variable {I : Batch}
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {U P X : Hull E I K}
variable {s t : Set (HD I K)} {d e : HD I K} {i j : ℤ}


variable {a b r : HD I K}

namespace Hull

private theorem along_hop (f : U.F.Op P.F ∅ 0) (g : Matrix J ι (P.F.Op P.F {a} r))
    (m : P.F.Monic s a) (n : P.F.Monic t a)
    (ss : Spread I.τ s) (ld : Laid I.τ d) (st : Spread I.τ t) (le : Laid I.τ e)
    (u : U.F.Hop s t d e) (p : P.F.Hop s t d e)
    (i) (z) :
    P.take g t e i (((f.every _ _).H (i-1)) ∘
      ((((u.ins m.nonneg).shift r a).run.map.H (i-1)) ∘ z)) =
      p.run.map.H i ∘ P.take g s d i (((f.every _ _).H (i-1)) ∘ z) := by
  funext k
  simp only [take, LinearMap.comp_apply, Function.comp_def]
  let p' := (p.ins m.nonneg).shift r a
  let u' := (u.ins m.nonneg).shift r a
  simp_rw [square_H (f.every_to p'.le u'.run p'.run)]
  rw [Op.mpop_hop g m n p p]
  exact square_H (P.spin.act_to p.run ss ld st le) _ _

private theorem along_delta (f : U.F.Op P.F ∅ 0) (g : Matrix J ι (P.F.Op P.F {a} r))
    (m : P.F.Monic s a) (n : P.F.Monic t a)
    (ss : Spread I.τ s) (ld : Laid I.τ d) (st : Spread I.τ t) (le : Laid I.τ e)
    (u : U.F.Monic (insert a s) b) (p : P.F.Monic (insert a s) b)
    (w : P.F.Pierce s t b) (de : d+b = e)
    (ij : i+1 = j)
    (z : ι → U.co (insert a t) (e-r+a) (i-1)) :
    P.take g s d j (((f.every _ _).H (j-1)) ∘
      ((- U.F.delta (insert a s) (insert a t) (d-r+a) (e-r+a) (i-1) (j-1)) ∘ z)) =
      P.F.delta s t d e i j ∘ P.take g t e i (((f.every _ _).H (i-1)) ∘ z) := by
  have ins : insert b (insert a s) = insert a t := by rw [Set.insert_comm, w.ins]
  have u' : U.F.Pierce (insert a s) (insert a t) b := ⟨u,ins⟩
  have p' : P.F.Pierce (insert a s) (insert a t) b := ⟨p,ins⟩
  have eq : d-r+a+b = e-r+a := by rw [add_right_comm, sub_add_eq_add_sub,de]
  funext k
  simp only [take, LinearMap.comp_apply, Function.comp_apply,
    Function.comp_def, LinearMap.neg_apply, map_neg]
  simp_rw [f.every_delta (u'.row eq) (p'.row eq) (show (i-1)+1=j-1 by omega)]
  rw [Op.mpop_neg_delta g de m n w p p ij]
  exact P.spin.act_delta ss st ld le _ _

private theorem along_ratio {c} (f : U.F.Op P.F ∅ 0)
    (g : Matrix J ι (P.F.Op P.F {a} r))
    (m : P.F.Monic s a)
    (ld : Laid I.τ d) (le : Laid I.τ e) (lb : Laid I.τ b)
    (u : U.F.Ratio (insert a s) b c) (p : P.F.Ratio s b c)
    (pc : P.F.Monic (insert a s) b) (de : d+(c-b) ≤ e)
    (i) (z) :
    P.take g s e i (((f.every _ _).H (i-1)) ∘
      (((u.op.map (Op.stepbill de a r)).H (i-1)) ∘ z)) =
      (p.op.map de).H i ∘ P.take g s d i (((f.every _ _).H (i-1)) ∘ z) := by
  let q := p.sub (Set.subset_insert ..) pc
  have inter y :
      (f.every _ _).H (i-1) ((u.op.map (Op.stepbill de a r)).H (i-1) y) =
        (q.op.map (Op.stepbill de a r)).H (i-1) ((f.every _ _).H (i-1) y) :=
    square_H (u.inter q (f.cut (Set.empty_subset _)) _ _ _ _) _ _
  funext k
  simp only [take, LinearMap.comp_apply, Function.comp_def]
  simp_rw [inter]
  rw [Op.mpop_ratio g m q p pc de]
  exact (p.stirs _ lb).H _ ld le _ _

end Hull

namespace Rack

variable {m : Dock U P X} (k : Rack ι J m) {A : HS I K}

structure Track (k : Rack ι J m) (s : Set (HD I K)) (d : HD I K) : Prop where
  spread : Spread I.all s
  laid : Laid I.all d
  pm : ∀ A, k.allowed A → P.F.Monic s (k.cut A)
  xm : ∀ A, k.allowed A → X.F.Monic s (k.cut A)

theorem carries_hop (h : k.Track s d) (l : k.Track t e)
    (u : U.F.Hop s t d e) (p : P.F.Hop s t d e) (x : X.F.Hop s t d e) (i) :
    k.Carries (p.run.map.H i) (x.run.map.H i) (fun A ha =>
      (((u.ins (h.pm A ha).nonneg).shift _ _).run.map.H (i-1))) := by
  intro A ha z
  exact Prod.ext
    (Hull.along_hop m.p (k.gmP A) (h.pm A ha) (l.pm A ha)
      (h.spread.of_all _) (h.laid.of_all _) (l.spread.of_all _) (l.laid.of_all _) u p i z)
    (Hull.along_hop m.x (k.gmX A) (h.xm A ha) (l.xm A ha)
      (h.spread.of_all _) (h.laid.of_all _) (l.spread.of_all _) (l.laid.of_all _) u x i z)

theorem carries_delta (h : k.Track s d) (l : k.Track t e)
    (p : P.F.Pierce s t b) (x : X.F.Pierce s t b)
    (u : ∀ A, k.allowed A → U.F.Monic (insert (k.cut A) s) b)
    (pb : ∀ A, k.allowed A → P.F.Monic (insert (k.cut A) s) b)
    (xb : ∀ A, k.allowed A → X.F.Monic (insert (k.cut A) s) b)
    (de : d+b=e) (ij : i+1=j) :
    k.Carries (P.F.delta s t d e i j) (X.F.delta s t d e i j)
      (fun _ _ => - U.F.delta ..) := by
  intro A ha z
  exact Prod.ext
    (Hull.along_delta m.p (k.gmP A) (h.pm A ha) (l.pm A ha)
      (h.spread.of_all _) (h.laid.of_all _) (l.spread.of_all _) (l.laid.of_all _)
      (u A ha) (pb A ha) p de ij z)
    (Hull.along_delta m.x (k.gmX A) (h.xm A ha) (l.xm A ha)
      (h.spread.of_all _) (h.laid.of_all _) (l.spread.of_all _) (l.laid.of_all _)
      (u A ha) (xb A ha) x de ij z)

theorem carries_ratio (h : k.Track s d) (le : Laid I.all e) (lb : Laid I.all b) {c}
    (p : P.F.Ratio s b c) (x : X.F.Ratio s b c)
    (u : ∀ A, k.allowed A → U.F.Ratio (insert (k.cut A) s) b c)
    (pb : ∀ A, k.allowed A → P.F.Monic (insert (k.cut A) s) b)
    (xb : ∀ A, k.allowed A → X.F.Monic (insert (k.cut A) s) b)
    (de : d+(c-b) ≤ e) (i) :
    k.Carries ((p.op.map de).H i) ((x.op.map de).H i)
      (fun A ha => ((u A ha).op.map (Op.stepbill de _ _)).H (i-1)) := by
  intro A ha z
  exact Prod.ext
    (Hull.along_ratio m.p _ (h.pm A ha) (h.laid.of_all _) (le.of_all _) (lb.of_all _)
      (u A ha) p (pb A ha) de i z)
    (Hull.along_ratio m.x _ (h.xm A ha) (h.laid.of_all _) (le.of_all _) (lb.of_all _)
      (u A ha) x (xb A ha) de i z)

end Rack
end CX
end OAI.NumberTheory.Langlands.BlochKato.TP
