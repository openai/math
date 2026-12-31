module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Cech

/-! # Čech cocycles (in degree one) -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory Function

variable {S : Site} {X Y U V : Spc} {P : Family X}

namespace Family

/-- Choice of a member and a lift to that member. -/
structure Slice (P : Family X) (u : U ⟶ X) where
  i : P.I
  map : U ⟶ P.U i
  over : map ≫ P.u i = u

def slice (P : Family X) (i) : P.Slice (P.u i) :=
  ⟨i, 𝟙 _, rfl⟩

variable {u : U ⟶ X}

def Slice.pull (s : P.Slice u) (f : V ⟶ U) : P.Slice (f ≫ u) :=
  ⟨s.i, f ≫ s.map, by rw [Category.assoc, s.over]⟩

def Hom.slice {Q : Family Y} {v : X ⟶ Y} (g : P.Hom Q v) (s : P.Slice u) : Q.Slice (u ≫ v) :=
  ⟨_, s.map ≫ g.app _, by rw [Category.assoc, g.over, ← Category.assoc, s.over]⟩

variable {n : ℕ}

def meetSlice (P : Family X) (w : P.Word n) (j : Fin n) : P.Slice (P.base w) :=
  ⟨w j, P.π w j, P.over w j⟩

def slicesWord (s : Fin n → P.Slice u) : P.Word n :=
  fun j => (s j).i

def slicesLift (s : Fin n → P.Slice u) : U ⟶ P.meet (slicesWord s) :=
  P.lift _ u (fun j => (s j).map) (fun j => (s j).over)

end Family

namespace Psh

variable {A B : Psh X}

/-- Čech zero-cochain. -/
@[ext]
structure LocalData (A : Psh X) (P : Family X) where
  val {U : Spc} {u : U ⟶ X} : P.Slice u → A.val u
  natural {U V : Spc} {u : U ⟶ X} (s : P.Slice u) (f : V ⟶ U) : A.r u f (val s) = val (s.pull f)

/-- Čech one-cocycle. -/
@[ext]
structure Cocycle (A : Psh X) (P : Family X) where
  val {U : Spc} {u : U ⟶ X} : P.Slice u → P.Slice u → A.val u
  natural {U V : Spc} {u : U ⟶ X} (s t : P.Slice u) (f : V ⟶ U) :
    A.r u f (val s t) = val (s.pull f) (t.pull f)
  cocycle {U : Spc} {u : U ⟶ X} (s t v : P.Slice u) : val s t + val t v = val s v

variable {u : U ⟶ X}

namespace Cocycle

instance : Zero (A.Cocycle P) := ⟨⟨fun _ _ => 0, by simp, by simp⟩⟩

instance : Add (A.Cocycle P) :=
  ⟨fun z w => ⟨fun s t => z.val s t + w.val s t, by simp [natural],
    fun _ _ _ => by rw [add_add_add_comm, cocycle, cocycle]⟩⟩

instance : Neg (A.Cocycle P) :=
  ⟨fun z => ⟨fun s t => -z.val s t, by simp [natural],
    fun _ _ _ => by rw [← neg_add, cocycle]⟩⟩

instance : Sub (A.Cocycle P) :=
  ⟨fun z w => ⟨fun s t => z.val s t - w.val s t, by simp [natural],
    fun _ _ _ => by rw [sub_add_sub_comm, cocycle, cocycle]⟩⟩

instance : SMul ℕ (A.Cocycle P) :=
  ⟨fun n z => ⟨fun s t => n • z.val s t, by simp [natural, map_nsmul],
    fun _ _ _ => by rw [← smul_add, cocycle]⟩⟩

instance : SMul ℤ (A.Cocycle P) :=
  ⟨fun n z => ⟨fun s t => n • z.val s t, by simp [natural, map_zsmul],
    fun _ _ _ => by rw [← smul_add, cocycle]⟩⟩

instance : AddCommGroup (A.Cocycle P) :=
  Injective.addCommGroup (@val _ A P) (fun _ _ => Cocycle.ext)
    rfl (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)

@[simp] lemma zero_val (s t : P.Slice u) : (0 : A.Cocycle P).val s t = 0 := rfl
@[simp] lemma add_val (z w : A.Cocycle P) (s t : P.Slice u) :
    (z+w).val s t = z.val s t + w.val s t := rfl
@[simp] lemma neg_val (z : A.Cocycle P) (s t : P.Slice u) :
    (-z).val s t = -z.val s t := rfl
@[simp] lemma sub_val (z w : A.Cocycle P) (s t : P.Slice u) :
    (z-w).val s t = z.val s t - w.val s t := rfl

@[simps]
def map (z : A.Cocycle P) (f : A.Hom B) : B.Cocycle P where
  val s t := f.app _ (z.val s t)
  natural s t g := by rw [f.natural, natural]
  cocycle _ _ _ := by rw [← map_add, cocycle]

@[simps]
def pull (z : A.Cocycle P) {Q : Family Y} {v : Y ⟶ X}
    (g : Q.Hom P v) : (A.pull v).Cocycle Q where
  val s t := z.val (g.slice s) (g.slice t)
  natural _ _ _ := z.natural ..
  cocycle _ _ _ := z.cocycle ..

def cochain (z : A.Cocycle P) : (A.cech P).X 2 :=
  fun w => z.val (P.meetSlice w 0) (P.meetSlice w 1)

lemma of_cochain (z : A.Cocycle P) (s t : P.Slice u) :
    A.r _ (Family.slicesLift ![s,t])
      (z.cochain (Family.slicesWord ![s,t])) = z.val s t :=
  z.natural (P.meetSlice _ 0) (P.meetSlice _ 1) (Family.slicesLift ![s,t])

lemma cochain_injective : Injective (cochain (P := P) (A := A)) := by
  intro z z' e
  ext U u s t
  rw [← of_cochain, ← z'.of_cochain, e]

lemma map_cochain (z : A.Cocycle P) {n} (α : Δ 2 n) (w : P.Word n) :
    (A.cech P).map α z.cochain w =
    z.val (P.meetSlice w (α 0)) (P.meetSlice w (α 1)) :=
  z.natural (P.meetSlice _ 0) (P.meetSlice _ 1) (P.face w α)

lemma alt_cochain (z : A.Cocycle P) : (A.cech P).alt 2 z.cochain = 0 := by
  rw [CoAb.alt_apply]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    sgn_succ, sgn_zero, neg_neg, neg_smul, one_smul]
  funext w
  change (A.cech P).map _ z.cochain w + -(A.cech P).map _ z.cochain w +
      (A.cech P).map _ z.cochain w = 0
  rw [map_cochain, map_cochain, map_cochain, ← add_rotate]
  exact add_neg_eq_zero.mpr (z.cocycle (P.meetSlice w 0) (P.meetSlice w 1) (P.meetSlice w 2))

lemma map_injective (h : P.Cover S) (f : A.Hom B)
    (hi : ∀ ⦃U⦄ (u : U ⟶ X), S.Chart u → Injective (f.app u)) :
    Injective (fun z : A.Cocycle P => z.map f) :=
  fun _ _ e => cochain_injective <| funext fun w => hi _ (h.base w)
    (congrArg (fun z => z.cochain w) e)

open NumberTheory.Langlands.AG.Space

lemma lift (h : P.Cover S) (f : A.Hom B)
    (hi : ∀ ⦃U⦄ (u : U ⟶ X), S.Chart u → Injective (f.app u))
    (z : B.Cocycle P)
    (hs : ∀ ⦃U⦄ (u : U ⟶ X), S.Chart u → ∀ s t : P.Slice u,
      ∃ y, f.app u y = z.val s t) :
    ∃ w : A.Cocycle P, w.map f = z := by
  let l (i j) : P.Slice (pb.fst (P.u i) (P.u j) ≫ P.u i) := ⟨i, pb.fst .., rfl⟩
  let r (i j) : P.Slice (pb.fst (P.u i) (P.u j) ≫ P.u i) :=
    ⟨j, pb.snd .., (pb.condition ..).symm⟩
  choose x hx using fun i j => hs _ (S.comp (S.fst _ (h.chart j)) (h.chart i)) (l i j) (r i j)
  let a {U} {u : U ⟶ X} (s t : P.Slice u) :=
    A.res (pb.lift s.map t.map (s.over.trans t.over.symm)) (by exact s.over) (x s.i t.i)
  have ha {U} {u : U ⟶ X} (s t : P.Slice u) : f.app u (a s t) = z.val s t := by
    unfold a
    erw [← f.res, hx]
    obtain ⟨i,g,rfl⟩ := s
    exact z.natural (l i t.i) (r i t.i) _
  have hn {U V} {u : U ⟶ X} (s t : P.Slice u) (g : V ⟶ U) :
      A.r u g (a s t) = a (s.pull g) (t.pull g) :=
    A.res_res _ g _ rfl _
  refine ⟨⟨a, hn, ?_⟩, ?_⟩
  · intro U u s t v
    let w := Family.slicesWord ![s,t,v]
    let d := P.meetSlice w
    have e : a (d 0) (d 1) + a (d 1) (d 2) = a (d 0) (d 2) :=
      hi _ (h.base w) (by rw [map_add, ha, ha, ha, cocycle])
    have e' := congrArg (A.r _ (Family.slicesLift ![s,t,v])) e
    rw [map_add, hn, hn, hn] at e'
    exact e'
  · ext
    exact ha _ _

end Cocycle

namespace LocalData

instance : Neg (A.LocalData P) :=
  ⟨fun b => ⟨fun s => -b.val s, by simp [natural]⟩⟩

@[simp] lemma neg_val (b : A.LocalData P) (s : P.Slice u) :
    (-b).val s = -b.val s := rfl

@[simps]
def of (a : ∀ i, A.val (P.u i)) : A.LocalData P where
  val s := A.res s.map s.over (a s.i)
  natural s g := A.res_res _ g s.over rfl _

lemma of_slice (a : ∀ i, A.val (P.u i)) (i) : (of a).val (P.slice i) = a i :=
  A.res_id _

lemma from_slice (b : A.LocalData P) (s : P.Slice u) :
    A.res s.map s.over (b.val (P.slice s.i)) = b.val s := by
  obtain ⟨i,g,rfl⟩ := s
  exact b.natural (P.slice i) g

lemma slice_ext {a b : A.LocalData P}
    (e : ∀ i, a.val (P.slice i) = b.val (P.slice i)) : a = b := by
  ext U u s
  rw [← a.from_slice, ← b.from_slice, e]

@[simps]
def global (x : A.Ob) : A.LocalData P where
  val _ := A.ρ _ x
  natural _ _ := A.r_ρ ..

@[simps]
def map (b : A.LocalData P) (f : A.Hom B) : B.LocalData P where
  val s := f.app _ (b.val s)
  natural _ _ := by rw [f.natural, natural]

@[simps]
def diff (b : A.LocalData P) : A.Cocycle P where
  val s t := b.val t - b.val s
  natural _ _ _ := by rw [map_sub, natural, natural]
  cocycle _ _ _ := by rw [add_comm, sub_add_sub_cancel]

lemma diff_map (b : A.LocalData P) (f : A.Hom B) :
    (b.map f).diff = b.diff.map f := by ext; simp

lemma diff_neg (b : A.LocalData P) : (-b).diff = -b.diff := by ext; simp [sub_eq_add_neg, add_comm]

def cochain (b : A.LocalData P) : (A.cech P).X 1 :=
  fun w => b.val (P.meetSlice w 0)

lemma of_cochain (b : A.LocalData P) (s : P.Slice u) :
    A.r _ (Family.slicesLift ![s])
      (b.cochain (Family.slicesWord ![s])) = b.val s :=
  b.natural (P.meetSlice _ 0) (Family.slicesLift ![s])

lemma cochain_injective : Injective (cochain (P := P) (A := A)) := by
  intro b b' e
  ext U u s
  rw [← b.of_cochain, ← b'.of_cochain, e]

lemma cochain_surjective : Surjective (cochain (P := P) (A := A)) := by
  intro x
  let w (i) : P.Word 1 := fun _ => i
  choose a ha using fun i => (A.res_bijective (P.π (w i) 0) (P.over _ _)).2 (x (w i))
  refine ⟨of a, funext fun v => ?_⟩
  rw [show v = w (v 0) from funext fun _ => congrArg v (Subsingleton.elim ..)]
  exact ha (v 0)

lemma map_cochain (b : A.LocalData P) {n} (α : Δ 1 n) (w : P.Word n) :
    (A.cech P).map α b.cochain w = b.val (P.meetSlice w (α 0)) :=
  b.natural (P.meetSlice _ 0) (P.face w α)

lemma alt_cochain (b : A.LocalData P) :
    (A.cech P).alt 1 b.cochain = b.diff.cochain := by
  rw [CoAb.alt_apply]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    sgn_succ, sgn_zero, neg_smul, one_smul, ← sub_eq_add_neg]
  funext w
  change (A.cech P).map _ b.cochain w - (A.cech P).map _ b.cochain w = _
  rw [map_cochain, map_cochain]
  rfl

end LocalData

def Cocycle.Coboundary (z : A.Cocycle P) : Prop :=
  ∃ a : A.LocalData P, a.diff = z

end Psh
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
