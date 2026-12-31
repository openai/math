module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Entree
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Targets
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Canvas
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Scene
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.MV

/-! # Mayer–Vietoris and disjoint covering via discontinuous sections -/

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Dots

open NumberTheory.Langlands

open _root_.CategoryTheory AG Space Function

def here {U : Spc} (p : zariski.Pt U) : U.Pt :=
  ptMap p.x ((ptSpec _).symm (IsLocalRing.closedPoint (show GeoFld from p.probe)))

lemma hit {U V : Spc} (p : zariski.Pt U) {i : V ⟶ U} (h : OpenImm i) :
    p.Hit i ↔ here p ∈ Set.range (ptMap i) := by
  rw [Site.Pt.hit_iff]
  constructor
  · rintro ⟨q,e⟩
    rw [here,← e,ptMap_comp]
    exact ⟨_,rfl⟩
  · intro a
    apply h.exists_lift
    rintro _ ⟨x,rfl⟩
    refine Eq.mp (congrArg (· ∈ Set.range (ptMap i)) (congrArg (ptMap p.x) ?_)) a
    exact (ptSpec _).injective (@Subsingleton.elim
      (PrimeSpectrum (show GeoFld from p.probe)) _ _ _)

variable {K : Type} [Field K] (I : Band) {X A B C : Over (spec K)} (n : ℕ)

def display (X : Over (spec K)) :=
  (((forms I K).pull X.hom).discontinuous_derived zariski n).some

def dots (X : Over (spec K)) :
    (chain I X).cx.X n →+ ∀ p : zariski.Pt X.left, (display I n X).pt p :=
  (display I n X).coord (zariski.id _)

lemma bij (X : Over (spec K)) : Bijective (dots I n X) :=
  (display I n X).bij _

def send (i : A ⟶ X) : (chain I X).cx.X n →+ (chain I A).cx.X n :=
  (pullChain I i).f.f n

lemma send_comp (i : A ⟶ X) (j : B ⟶ A) (x) :
    send I n j (send I n i x) = send I n (j ≫ i) x :=
  pull_f_comp ..

lemma send_arrow {U V : Spc} (u : U ⟶ spec K) (f : V ⟶ U) :
    send I n (arrow u f) =
      ((((forms I K).pull u).derived zariski).term n).ρ f :=
  congrArg (fun g => Cx.Hom.f g n) (Raw.pull_linear I f (u:=u) rfl)

lemma surj {i : A ⟶ X} (h : OpenImm i.left) : Surjective (send I n i) := by
  induction i using arrow_induction with
  | step f =>
    change OpenImm f at h
    erw [send_arrow I n X.hom f]
    have : Mono f := h.mono
    exact (display I n X).surjective (zarChart h)

abbrev span (i : A ⟶ X) := Set.range (ptMap i.left)

lemma zero {i : A ⟶ X} (h : OpenImm i.left) (x) :
    send I n i x = 0 ↔ ∀ p, here p ∈ span i → dots I n X x p = 0 := by
  induction i using arrow_induction with
  | step f =>
    change OpenImm f at h
    erw [send_arrow I n X.hom f]
    exact ((display I n X).ρ_zero (zarChart h) x).trans
      (forall_congr' fun p => imp_congr (hit p h) Iff.rfl)

lemma eq {i : A ⟶ X} (h : OpenImm i.left) (x y) :
    send I n i x = send I n i y ↔
      ∀ p, here p ∈ span i → dots I n X x p = dots I n X y p := by
  rw [← sub_eq_zero,← map_sub,zero _ _ h,map_sub]
  simp only [Pi.sub_apply,sub_eq_zero]

lemma split {a : A ⟶ X} {b : B ⟶ X} {c : C ⟶ A} {d : C ⟶ B}
    (h : MVI.Binary a b c d) :
    SplitSq (send I n a) (send I n b) (send I n c) (send I n d) := by
  have hc := h.snd.base h.inter.flip
  have w : c ≫ a = d ≫ b := Over.OverMorphism.ext h.inter.w
  refine ⟨fun _ => by rw [send_comp,send_comp,w], ?_, ?_, surj I n hc⟩
  · intro _ _ ea eb
    rw [eq _ _ h.fst] at ea
    rw [eq _ _ h.snd] at eb
    exact (bij I n X).1 (funext fun p => (h.cover _).elim (ea p) (eb p))
  · classical
    intro x y e
    obtain ⟨x,rfl⟩ := surj I n h.fst x
    obtain ⟨y,rfl⟩ := surj I n h.snd y
    rw [send_comp,send_comp,← w,eq _ _ (i:=c ≫ a) (hc.comp h.fst)] at e
    obtain ⟨z,g⟩ := (bij I n X).2 fun p =>
      if here p ∈ span a then dots I n X x p else dots I n X y p
    refine ⟨z,(eq I n h.fst ..).mpr (fun _ m => (congrFun g _).trans (ite_eq_left m)),
      (eq I n h.snd ..).mpr fun p mp => (congrFun g p).trans ?_⟩
    split
    · rename_i l
      apply e p
      obtain ⟨q,hq⟩ := l
      rw [← hq] at mp ⊢
      obtain ⟨r,rfl⟩ := (show q ∈ Set.range (ptMap c.left) by rw [h.inter.range_ptMap]; exact mp)
      exact ⟨r,ptMap_comp ..⟩
    · rfl

public lemma binary {a : A ⟶ X} {b : B ⟶ X} {c : C ⟶ A} {d : C ⟶ B}
    (h : MVI.Binary a b c d) :
    Cx.Split (pullChain I a).f (pullChain I b).f (pullChain I c).f (pullChain I d).f :=
  fun i => split I i h

lemma pieces {ι : Type} {Y : ι → Over (spec K)} {f : ∀ i, Y i ⟶ X}
    (h : HTheory.Pieces f) :
    Bijective (fun x => fun i => send I n (f i) x) := by
  choose j hj using fun p => h.cover (here p)
  constructor
  · intro x y e
    exact (bij I n X).1 (funext fun p =>
      (eq I n (h.openImm (j p)) x y).mp (congrFun e (j p)) p (hj p))
  · intro y
    choose x hx using fun i => surj I n (h.openImm i) (y i)
    obtain ⟨z,g⟩ := (bij I n X).2 fun p => dots I n X (x (j p)) p
    refine ⟨z,funext fun i => Eq.trans ((eq I n (h.openImm i) z (x i)).mpr ?_) (hx i)⟩
    intro p m
    have u : i = j p := by
      by_contra k
      exact Set.disjoint_left.mp (h.disjoint k) m (hj p)
    rw [g,u]

def shift {ι : Type} (M : ι → Type 1) :
    (∀ i, M i) ≃ ∀ i : ULift.{1} ι, M i.down :=
  ⟨fun x i => x i.down, fun x i => x ⟨i⟩,fun _ => rfl,fun _ => rfl⟩

lemma cohom {ι : Type} {A : Cx} {B : ι → Cx} (f : ∀ i, A.Hom (B i))
    (h : ∀ n, Bijective (fun x => fun i => (f i).f n x)) (n) :
    Bijective (fun x => fun i => (f i).H n x) := by
  let g := Cx.Pi.lift fun i : ULift.{1} ι => f i.down
  have q : g.QI := g.qi_of_bijective fun n =>
    (shift _).bijective.comp (h n)
  have e : (fun x => fun i => (f i).H n x) =
      (shift _).symm ∘ Cx.Pi.H n ∘ g.H n := by
    funext x i
    change _ = (Cx.Pi.eval ⟨i⟩).H n (g.H n x)
    rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H]
    rfl
  rw [e]
  exact (shift _).symm.bijective.comp ((Cx.Pi.H_bijective n).comp (q n))

public lemma parts : Parts :=
  fun {_ _ _ _ _ _ f} h I n => cohom (fun i => (pullChain I (f i)).f) (fun _ => pieces _ _ h) n

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Dots
