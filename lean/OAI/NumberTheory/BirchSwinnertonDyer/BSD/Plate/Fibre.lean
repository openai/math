module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Pour
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Orientation.Trace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Zero
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Feeds.Adjunction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Runoff
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Orientation.Positive
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Orientation.Duality
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Homotopy

/-!
# Integration on fibres

The local product rule for trace gives a projection formula for push.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open Sing _root_.Topology Topology Filter
open Stage.Orientation

variable {R : Type} [CommRing R]
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {p : Y → X}

namespace Stage.Orientation
variable {A : Stage X} {C : Stage Y}

/-- Criterion for the trace on the fibre above `x`. `V` models a
neighborhood of `x`; it parametrizes with positive orientation,
as does `V × F` on the total space, fibrewise bijectively. -/
@[expose] public def FibreTrace (o : A.Orientation) (q : C.Orientation)
    (p : Y → X) (d : ℕ) (b : Betti Y R) (x : X) (r : R) : Prop :=
  ∃ (V F : Type) (_ : TopologicalSpace V) (_ : TopologicalSpace F)
    (_ : CompactSpace F) (S : Stage V) (T : Stage F)
    (s : S.Orientation) (t : T.Orientation)
    (i : V → X) (j : V × F → Y) (v : V)
    (hj : (s.prod t).Preserves q j),
    s.Preserves o i ∧ i v = x ∧
    (∀ w, T.dim w = d) ∧
    (∀ u, Set.BijOn (fun w => j (u,w)) Set.univ (p ⁻¹' {i u})) ∧
    t.classic R (bPull (f := fun w => j (v,w))
      (hj.smooth.continuous.comp (continuous_const.prodMk continuous_id)) R b) = r

public theorem fibreTrace_mk {o : A.Orientation} {q : C.Orientation}
    {p : Y → X} {d : ℕ} {b : Betti Y R} {x : X} {r : R}
    {V F : Type} [TopologicalSpace V] [TopologicalSpace F] [CompactSpace F]
    {S : Stage V} {T : Stage F} {s : S.Orientation} {t : T.Orientation}
    {i : V → X} {j : V × F → Y} {v : V}
    (hi : s.Preserves o i) (hj : (s.prod t).Preserves q j)
    (hx : i v = x)
    (dim : ∀ w, T.dim w = d)
    (bij : ∀ u, Set.BijOn (fun w => j (u,w)) Set.univ (p ⁻¹' {i u}))
    (eqn : t.classic R (bPull (f := fun w => j (v,w))
      (hj.smooth.continuous.comp (continuous_const.prodMk continuous_id)) R b) = r) :
    o.FibreTrace q p d b x r :=
  ⟨V,F,inferInstance,inferInstance,inferInstance,S,T,s,t,i,j,v,hj,hi,hx,dim,bij,eqn⟩

private lemma pd_product [ContractibleSpace X] [CompactSpace Y]
    (o : A.Orientation) (q : C.Orientation)
    {n d : ℕ} (dx : ∀ x, A.dim x = n) (dy : ∀ y, C.dim y = d)
    (b : Betti (X × Y) R) (c : Betti X R)
    (x : X)
    (eqn : q.classic R (bPull (f := Prod.mk x)
      (continuous_const.prodMk continuous_id) R b) = bAtPt x c)
    (z : CompactBetti X R) :
    (o.prod q).pd R ((kProper isProperMap_fst_of_compactSpace R).H z) b =
      o.pd R z c := by
  obtain ⟨a,rfl⟩ := (show Function.Surjective
    (bPull (f := Prod.snd (α := X) (β := Y)) continuous_snd R)
    from (pull_qi_snd X Y R).2) b
  rw [bPull_bPull] at eqn
  change q.classic R (bPull continuous_id R a) = _ at eqn
  rw [bPull_id,DG.id_apply] at eqn
  obtain rfl : c = bCnst X R (q.classic R a) := by
    apply (bAtPt_bijective X R x).injective
    rw [bAtPt_bCnst,eqn]
  rw [pd_eq, kRight_fst_snd_H, pd_eq, kRight_bCnst, trace_smul, classic_eq,
    smul_eq_mul, mul_comm]
  exact trace_outer o q dx dy (.smul : R →+ R →+ R) z _

private lemma pd_fibre (o : A.Orientation) (q : C.Orientation)
    {n d : ℕ} (dx : ∀ x, A.dim x = n) (dy : ∀ y, C.dim y = n+d)
    (hp : IsProperMap p)
    {b : Betti Y R} (db : (Betti Y R).Deg d b)
    {c : Betti X R} (dc : (Betti X R).Deg 0 c)
    (tr : ∀ x, ∃ x' ∈ connectedComponent x, o.FibreTrace q p d b x' (bAtPt x' c))
    (z : CompactBetti X R) :
    q.pd R ((kProper hp R).H z) b = o.pd R z c := by
  induction z using o.compact_induction dx with
  | low k hk z dz =>
    exact (q.pdWith_zero dy (.smul : R →+ R →+ R)
      ((kProper hp R).H.deg₀ dz) db (by omega)).trans
      (o.pdWith_zero dx _ dz dc (by omega)).symm
  | add _ _ ih₁ ih₂ => simp [ih₁,ih₂]
  | pt x r =>
    obtain ⟨_,hx,_,_,_,_,_,_,_,_,t,i,j,v,hj,hi,rfl,df,bij,eqn⟩ := tr x
    obtain ⟨_,_,_,_,s,i',j',u,we,be,hi',hj',oi,oj,sq,sat⟩ := fibre_patch hi hj bij v
    have := A.metrizableSpace
    have := C.metrizableSpace
    rw [(o.pointC_locally_constant R).apply_eq_of_isPreconnected
          isPreconnected_connectedComponent mem_connectedComponent hx,
        ← we, ← bCompactPush_pointC s o oi u (hi' u)]
    rw [kProper_push oj oi hp isProperMap_fst_of_compactSpace sq sat,
      pd_push (s.prod t) q dy oj hj', pd_push s o dx oi hi']
    refine pd_product s t (hi'.pure_dim dx) df _ _ u ?_ _
    rw [bAtPt_bPull,we,bPull_bPull,← eqn]
    congr 2
    exact bPull_congr _ _ _ be

end Stage.Orientation
namespace Scene.Feeds

variable {E : Type} [TopologicalSpace E]
variable {A : Scene X} {B : Scene E} {t d : ℕ} {e : E} {f : X → E}

/-- Fibre formula. Given the vertical class `b` of degree equal to the
relative dimension and the class `c` of its fibre traces, push after
pull and cupping `b` equals push after cupping `c`. For the fibre check,
it suffices to exhibit a local product chart once per component of
the base. -/
public theorem pour_bPull_cup (h : A.Feeds B t e f)
    {C : Scene Y} {f' : Y → E} (h' : C.Feeds B (t+d) e f')
    (hp : IsProperMap p) (w : ∀ y, f (p y) = f' y)
    {b : Betti Y R} (db : (Betti Y R).Deg (2*d) b)
    {c : Betti X R} (dc : (Betti X R).Deg 0 c)
    (tr : ∀ x, ∃ x' ∈ connectedComponent x,
      A.orientation.FibreTrace C.orientation p (2*d) b x' (bAtPt x' c))
    (a : Betti X R) :
    h'.pour R (bCup Y R (bPull hp.continuous R a) b) =
      h.pour R (bCup X R a c) := by
  obtain rfl : f ∘ p = f' := funext w
  have := B.openLC
  refine B.orientation.pdOver_one_ext (R := R) h.dim_tgt
    (h'.deg_pour _) (h.deg_pour _) ?_
  intro y _
  rw [h'.pdOver_pour, h.pdOver_pour,
    ← kPull_sip h.continuous h.tends hp.continuous (proper_tends hp)]
  have dy (v) : C.dim v = 2*(t+1)+2*d := by rw [h'.dim_src]; omega
  let z := sip h.continuous h.tends R ((kι _ R).H y)
  have pf := pd_fibre A.orientation C.orientation h.dim_src dy hp
    (by simpa using db) dc tr ((kRight _ R).H z a)
  rw [pd_eq, kProper, kRight, kPull_kRightWith_H, pd_eq] at pf
  rw [← pd, pd_eq, ← kRight_assoc, ← pd, pd_eq, ← kRight_assoc]
  exact pf

public theorem pre_fst (h : A.Feeds B t e f)
    {C : Scene Y} [CompactSpace Y] (dy : ∀ y, C.cdim y = d) :
    (A.prod C).Feeds B (t+d) e (f ∘ Prod.fst) := by
  refine h.pre _ _ (fun v => ?_) isProperMap_fst_of_compactSpace
  rw [cdim_prod,h.source,dy]
  omega

/-- Product with compact factor. -/
public theorem pour_fst_snd (h : A.Feeds B t e f)
    {C : Scene Y} [CompactSpace Y] (dy : ∀ y, C.cdim y = d)
    (a : Betti X R) {b : Betti Y R} (db : (Betti Y R).Deg (2*d) b) :
    (h.pre_fst dy).pour R
      (bCup _ R (bPull continuous_fst R a) (bPull continuous_snd R b)) =
        C.orientation.classic R b • h.pour R a := by
  rw [← h.pour_smul, ← bCup_bCnst_right]
  refine h.pour_bPull_cup _ isProperMap_fst_of_compactSpace (fun _ => rfl)
    ((bPull _ R).deg₀ db) (deg_bCnst ..) ?_ a
  rw [orientation_prod]
  intro x
  refine ⟨x,mem_connectedComponent,X,Y,inferInstance,inferInstance,inferInstance,
    _,_,_,_,id,id,x,preserves_id _,
    preserves_id _,rfl, dim_of_cdim_const dy, ?_, ?_⟩
  · refine fun u => ⟨fun _ _ => rfl,fun _ _ _ _ e => congrArg Prod.snd e,?_⟩
    rintro ⟨v,w⟩ (rfl : v = u)
    exact ⟨w,trivial,rfl⟩
  · rw [bAtPt_bCnst,bPull_bPull]
    change C.orientation.classic R (bPull continuous_id R b) = _
    rw [bPull_id, DG.id_apply]

end Scene.Feeds
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
