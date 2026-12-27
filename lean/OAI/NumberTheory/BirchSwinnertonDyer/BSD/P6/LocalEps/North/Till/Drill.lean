module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.EB.Seed

/-!
# Principal-direction propagation of a cochain model

Think of contramodules for multiplication by z:
`x i - z • x (i+1) = y i` has a unique solution for every y.
On a compact module, existence is automatic and if uniqueness holds
the operator is a homeomorphism, so also works on continuous cochains.
Apply the elementary mod-z test, both for high acyclicity
and for the low-degree cochain resolution.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North
open Common Common.Hodge Module
open Function (Injective Surjective Bijective)

variable {p : Nat.Primes}

namespace Till

variable {R : Type} [CommRing R] (z : R)
variable (M : Type) [AddCommGroup M] [Module R M]

def Quiet : Prop := ∀ x : ℕ → M, (∀ i, x i = z • x (i+1)) → ∀ i, x i = 0

def Deep : Prop := ∀ y : ℕ → M, ∃ x : ℕ → M, ∀ i, x i = y i + z • x (i+1)

variable {z M} {N : Type} [AddCommGroup N] [Module R N]

lemma Quiet.induct (q : Quiet z M) (P : M → Prop)
    (s : ∀ x, P x → ∃ y, x = z • y ∧ P y) (x) (h : P x) : x = 0 := by
  let next (x : Subtype P) : Subtype P := ⟨_, (s x x.2).choose_spec.2⟩
  let u (i : ℕ) := Nat.rec (motive := fun _ => Subtype P) ⟨x,h⟩ (fun _ => next) i
  exact q (fun i => u i) (fun i => (s _ (u i).2).choose_spec.1) 0

lemma Deep.induct (d : Deep z M) (q : Quiet z N) (f : M →ₗ[R] N)
    (s : ∀ x : N, ∃ a y, x = f a + z • y) : Surjective f := by
  choose a y h using s
  intro x
  let u (i : ℕ) := Nat.rec (motive := fun _ => N) x (fun _ => y) i
  obtain ⟨v,t⟩ := d (fun i => a (u i))
  refine ⟨v 0, sub_eq_zero.mp (q (fun i => f (v i) - u i) (fun i => ?_) 0)⟩
  rw [smul_sub]
  conv_lhs => rhs; rw [h (u i)]
  rw [t i,map_add,map_smul,add_sub_add_left_eq_sub]


lemma Quiet.prod (q : Quiet z M) (r : Quiet z N) : Quiet z (M × N) :=
  fun x h i => Prod.ext
    (q (fun j => (x j).1) (fun j => congrArg Prod.fst (h j)) i)
    (r (fun j => (x j).2) (fun j => congrArg Prod.snd (h j)) i)

lemma Quiet.pi (q : Quiet z M) (ι : Type) : Quiet z (ι → M) :=
  fun x h i => funext fun j => q (fun k => x k j) (fun k => congrFun (h k) j) i

lemma Quiet.sub (q : Quiet z M) (U : Submodule R M) : Quiet z U :=
  fun x h i => Subtype.ext (q (fun k => x k) (fun k => congrArg Subtype.val (h k)) i)

lemma Deep.prod (d : Deep z M) (e : Deep z N) : Deep z (M × N) := by
  intro y
  obtain ⟨x,h⟩ := d (fun i => (y i).1)
  obtain ⟨w,g⟩ := e (fun i => (y i).2)
  exact ⟨fun i => (x i, w i), fun i => Prod.ext (h i) (g i)⟩

section
variable [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousConstSMul R M]

lemma Quiet.continuous (q : Quiet z M) (X : Type) [TopologicalSpace X] : Quiet z C(X,M) :=
  fun x h i => ContinuousMap.ext fun t =>
    q (fun k => x k t) (fun k => congrArg (· t) (h k)) i

variable [CompactSpace M] [T2Space M]

lemma deep (z : R) : Deep z M := by
  intro y
  let T (n : ℕ) := ⋂ i, ⋂ (_ : i < n), {x : ℕ → M | x i = y i + z • x (i+1)}
  have mem {n x} : x ∈ T n ↔ ∀ i < n, x i = y i + z • x (i+1) := by simp [T]
  have c n : IsClosed (T n) := isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply _) (continuous_const.add ((continuous_apply _).const_smul z))
  have ne n : (T n).Nonempty := by
    suffices ∀ a, ∃ x ∈ T n, x n = a from (this 0).imp fun _ => And.left
    induction n with
    | zero => exact fun a => ⟨fun _ => a, mem.mpr fun i hi => by omega, rfl⟩
    | succ n ih =>
      intro a
      obtain ⟨x,h,g⟩ := ih (y n + z • a)
      refine ⟨fun i => if i ≤ n then x i else a, mem.mpr ?_, by simp⟩
      intro i hi
      rw [_root_.ite_eq_left (by omega)]
      split
      · exact mem.mp h i (by omega)
      · obtain rfl : i = n := by omega
        exact g
  obtain ⟨x,h⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T
    (fun _ _ e => mem.mpr fun i hi => mem.mp e i (by omega))
    ne (c 0).isCompact c
  exact ⟨x, fun i => mem.mp (Set.mem_iInter.mp h (i+1)) i (by omega)⟩

lemma Quiet.deepC (q : Quiet z M) (X : Type) [TopologicalSpace X] : Deep z C(X,M) := by
  intro y
  choose x h using fun t : X => deep z (fun k => y k t)
  let f (u : ℕ → M) i := u i - z • u (i+1)
  have hi : Injective f := by
    intro u v e
    refine funext fun i => sub_eq_zero.mp (q (fun k => u k - v k) (fun k => ?_) i)
    rw [smul_sub]
    exact sub_eq_sub_iff_sub_eq_sub.mp (congrFun e k)
  have c : Continuous f := continuous_pi fun i =>
    (continuous_apply i).sub ((continuous_apply _).const_smul z)
  have cx := (c.isClosedEmbedding hi).isEmbedding.isInducing.continuous_iff (f := x)
  rw [show f ∘ x = fun t k => y k t from
    funext fun t => funext fun i => sub_eq_iff_eq_add.mpr (h t i)] at cx
  have cx := cx.mpr (continuous_pi fun i => (y i).continuous)
  exact ⟨fun i => ⟨fun t => x t i, (continuous_apply i).comp cx⟩,
    fun i => ContinuousMap.ext fun t => h t i⟩

omit [IsTopologicalAddGroup M] [ContinuousConstSMul R M] in
lemma quiet (z : R) [TopologicalSpace R] [ContinuousSMul R M]
    (h : Filter.Tendsto (z^·) Filter.atTop (nhds (0 : R))) :
    Quiet z M := by
  intro x eq i
  have step (n : ℕ) : x i = z ^ n • x (i+n) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,mul_smul]; exact ih.trans (congrArg (z ^ n • ·) (eq (i+n)))

  let T := {a : R × M | x i = a.1 • a.2}
  have c : IsClosed (Prod.fst '' T) :=
    isClosedMap_fst_of_compactSpace _ (isClosed_eq continuous_const (continuous_fst.smul continuous_snd))
  obtain ⟨⟨a,b⟩,e,r⟩ := c.mem_of_tendsto h
    (.of_forall fun n => ⟨(z^n, x (i+n)),step n,rfl⟩)
  change x i = a • b at e
  simpa [show a = 0 from r] using e

end

/-! ## Models in coordinates -/

open EB

abbrev Staff (R : Type) := Fin 2 → R

variable [TopologicalSpace R] [IsTopologicalRing R]

@[ext] structure Seat (p : Nat.Primes) (R : Type) [CommRing R] [TopologicalSpace R] where
  act : Representation R (Gp p) (Staff R)
  cont : Continuous fun x : Gp p × Staff R => act x.1 x.2

abbrev Seat.V (A : Seat p R) := CRep.of A.act A.cont
abbrev Seat.C (A : Seat p R) := A.V.liveTrio

def Above (A : Seat p R) : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ x, A.V.d (n+1) x = 0 → ∃ y, A.V.d n y = x

structure Roll (p : Nat.Primes) where
  I : Type
  J : Type
  [fi : Fintype I]
  [fj : Fintype J]
  pt : I → (Fin 1 → Gp p) × Fin 2
  size : Fintype.card I = 4 + Fintype.card J

attribute [instance] Roll.fi Roll.fj

def Roll.eval (L : Roll p) (A : Seat p R) : A.C.X1 →ₗ[R] (L.I → R) where
  toFun x i := x (L.pt i).1 (L.pt i).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def Works (L : Roll p) (A : Seat p R) (y : L.J → A.C.X2) : Prop :=
  Bijective (system (L.eval A) (columns y))

structure Mark (L : Roll p) (A : Seat p R) where
  y : L.J → A.C.X2
  good : Works L A y

variable {S : Type} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S]
  {A : Seat p R} {B : Seat p S}
  {σ : R →+* S} {L : Roll p}

structure Stem (A : Seat p R) (B : Seat p S) (σ : R →+* S) : Prop where
  cont : Continuous σ
  comm (g : Gp p) (x : Staff R) :
    (fun i => σ (A.act g x i)) = B.act g (fun i => σ (x i))

def Stem.map (f : Stem A B σ) : CRep.SHom σ A.V B.V where
  hom := coeff σ
  comm := f.comm
  cont := continuous_pi (fun i => f.cont.comp (continuous_apply i))

def Mark.Same (a : Mark L A) (b : Mark L B) (σ : R →+* S) : Prop :=
  ∀ j x i, σ ((a.y j).1 x i) = (b.y j).1 x i

lemma column_map (f : Stem A B σ)
    {y : L.J → A.C.X2} {v : L.J → B.C.X2}
    (h : ∀ j x i, σ ((y j).1 x i) = (v j).1 x i)
    (t : L.J → R) :
    f.map.live.f2 (columns y t) = columns v (coeff σ t) := by
  rw [columns_apply,columns_apply,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smulₛₗ,coeff_app]
  congr 1
  exact Subtype.ext (ContinuousMap.ext fun x => funext (h j x))


/-! ## Principal direction -/

structure Cut (σ : R →+* S) (z : R) : Prop where
  van : Filter.Tendsto (z^·) Filter.atTop (nhds (0 : R))
  inj : Injective (fun x => z*x)
  ker (x) : σ x = 0 ↔ z ∣ x
  lift : ∃ l : S → R, Continuous l ∧ ∀ x, σ (l x) = x

namespace Cut

variable [CompactSpace R] [T2Space R] (k : Cut σ z) (f : Stem A B σ)
include k

omit [CompactSpace R] [T2Space R] [IsTopologicalRing R] [IsTopologicalRing S] in
private lemma div {I : Type} (x : I → R) (h : coeff σ x = 0) : ∃ y, x = z • y := by
  choose y hy using fun i => (k.ker _).mp (congrFun h i)
  exact ⟨y,funext hy⟩

omit [CompactSpace R] [T2Space R] [IsTopologicalRing R] [IsTopologicalRing S] in
private lemma onto {I : Type} : Surjective (coeff σ : (I → R) →ₛₗ[σ] (I → S)) := by
  obtain ⟨l,_,w⟩ := k.lift
  exact fun x => ⟨fun i => l (x i),funext (fun i => w _)⟩

omit [CompactSpace R] [T2Space R] in
private lemma ontoC (n) : Surjective (f.map.cw n) := by
  obtain ⟨l,c,w⟩ := k.lift
  intro x
  exact ⟨⟨fun g i => l (x g i),
     continuous_pi (fun i => (c.comp (continuous_apply i : Continuous (fun x : Staff S => x i))).comp x.continuous)⟩,
    ContinuousMap.ext fun _ => funext fun _ => w _⟩

private lemma divC {n} (x : A.V.Cochain n) (h : f.map.cw n x = 0) : ∃ y, x = z • y := by
  choose y hy using fun g => k.div (x g) (congrArg (· g) h)
  have c : Continuous (fun a => z*a) := continuous_const.mul continuous_id'
  have cy : Continuous y := by
    refine continuous_pi fun i => (c.isClosedEmbedding k.inj).isEmbedding.isInducing.continuous_iff.mpr ?_
    change Continuous fun g => (z • y g) i
    simp_rw [← hy]
    exact (continuous_apply i : Continuous (fun x : Staff R => x i)).comp x.continuous
  exact ⟨⟨y,cy⟩,ContinuousMap.ext hy⟩

omit [CompactSpace R] [T2Space R] [IsTopologicalRing S] in
private lemma nz {n} (x : A.V.Cochain n) (h : z • x = 0) : x = 0 :=
  ContinuousMap.ext fun g => funext fun i => k.inj ((congrArg (· g i) h).trans (mul_zero z).symm)

private lemma divZ {n} (x : LinearMap.ker (A.V.d n)) (h : f.map.cw n x.1 = 0) :
    ∃ y, x = z • y := by
  obtain ⟨y,hy⟩ := k.divC f x.1 h
  exact ⟨⟨y,k.nz _ (by rw [← map_smul, ← hy]; exact x.2)⟩,Subtype.ext hy⟩


include f

lemma above (h : Above B) : Above A := by
  intro n hn x hx
  have q : Quiet z R := quiet z k.van
  let d := (A.V.d n).codRestrict (LinearMap.ker (A.V.d (n+1))) (fun x => A.V.d_sq x)
  have one (x) : ∃ a y, x = d a + z • y := by
    obtain ⟨b,e⟩ := h n hn (f.map.cw (n+1) x.val) (by
      rw [CRep.SHom.d_cw, (x.2 : A.V.d (n+1) x.val = 0), map_zero])
    obtain ⟨a,rfl⟩ := k.ontoC f n b
    obtain ⟨y,r⟩ := k.divZ f (x - d a) (by
      change f.map.cw (n+1) (x.val - A.V.d n a) = 0
      rw [map_sub, ← CRep.SHom.d_cw,e,sub_self])
    exact ⟨a,y,sub_eq_iff_eq_add'.mp r⟩
  obtain ⟨y,e⟩ := Deep.induct ((q.pi _).deepC _) (((q.pi _).continuous _).sub _) d one ⟨x,hx⟩
  exact ⟨y,congrArg Subtype.val e⟩


lemma liftZ (h : Above B) : Surjective f.map.live.f2 := by
  intro x
  obtain ⟨a,r⟩ := k.ontoC f 2 x.1
  obtain ⟨w,e⟩ := k.divZ f ⟨A.V.d 2 a,A.V.d_sq a⟩ (by
    change f.map.cw (2+1) (A.V.d 2 a) = 0
    rw [← CRep.SHom.d_cw,r]
    exact x.2)
  obtain ⟨b,s⟩ := k.above f h 2 le_rfl _ w.2
  have clear : A.V.d 2 (a - z • b) = 0 := by
    rw [map_sub,map_smul,s,sub_eq_zero]
    exact congrArg Subtype.val e
  refine ⟨⟨_,clear⟩,Subtype.ext ?_⟩
  change f.map.cw 2 (a - z • b) = x.val
  rw [map_sub,r,map_smulₛₗ,(k.ker z).mpr dvd_rfl,zero_smul,sub_zero]

lemma works {y : L.J → A.C.X2} {b : L.J → B.C.X2}
    (h : ∀ j x i, σ ((y j).1 x i) = (b j).1 x i)
    (t : Works L B b) : Works L A y := by
  let P := system (L.eval A) (columns y)
  let Q := system (L.eval B) (columns b)
  let F := Prod.map f.map.live.f1 (coeff (S := L.J) σ)
  let G := Prod.map f.map.live.f2 (coeff (S := L.I) σ)
  have sq x : G (P x) = Q (F x) :=
    Prod.ext (by
      change f.map.live.f2 (_ - _) = _
      rw [map_sub,column_map f h,← f.map.live.comm1]
      rfl) rfl
  have q : Quiet z R := quiet z k.van
  change Bijective P

  change Bijective Q at t
  constructor
  · rw [injective_iff_map_eq_zero]
    refine Quiet.induct (((q.pi _).continuous _).prod (q.pi _)) (fun x => P x = 0) ?_
    intro x hx
    have e : F x = 0 := t.injective (by
      rw [← sq,hx,map_zero]
      exact Prod.ext (map_zero _) (map_zero _))
    obtain ⟨a,r⟩ := k.divC f x.1 (congrArg Prod.fst e)
    obtain ⟨d,s⟩ := k.div x.2 (congrArg Prod.snd e)
    have h : x = z • (a,d) := Prod.ext r s
    refine ⟨_,h,?_⟩
    rw [h,map_smul] at hx
    exact Prod.ext
      (Subtype.ext (k.nz _ (congrArg (fun w => w.1.val) hx)))
      (funext fun i => k.inj ((congrArg (fun w => w.2 i) hx).trans (mul_zero z).symm))
  · refine Deep.induct (((q.pi _).deepC _).prod (deep z))
      ((((q.pi _).continuous _).sub _).prod (q.pi _)) _ ?_
    intro x
    obtain ⟨u,e⟩ := t.surjective (G x)
    have fh : Surjective F := (k.ontoC f _).prodMap k.onto
    obtain ⟨a,rfl⟩ := fh u
    rw [← sq] at e
    obtain ⟨v,r⟩ := k.divZ f (x.1 - (P a).1) (by
      rw [Submodule.coe_sub,map_sub]
      exact sub_eq_zero.mpr (congrArg (fun w => w.1.val) e.symm))
    obtain ⟨w,s⟩ := k.div (x.2 - (P a).2)
      ((map_sub _ _ _).trans (sub_eq_zero.mpr (congrArg Prod.snd e.symm)))
    exact ⟨a,(v,w),sub_eq_iff_eq_add'.mp (Prod.ext r s)⟩

lemma liftMark (h : Above B) (b : Mark L B) : ∃ a : Mark L A, a.Same b σ := by
  choose y e using fun j => k.liftZ f h (b.y j)
  have t j x i : σ ((y j).1 x i) = (b.y j).1 x i :=
    congrArg (fun w => w.1 x i) (e j)
  exact ⟨⟨y,k.works f t b.good⟩,t⟩

end Cut

end Till
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North
