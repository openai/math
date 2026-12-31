module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann.Words
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann.Place

/-! # Decks of subrings and their augmented Čech complexes -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann

variable (L M : Type) [Field L] [Field M]

structure Deck where
  I : Type
  [finite : Finite I]
  patch : I → Subring L

attribute [instance] Deck.finite

variable {L M} {n m : ℕ}
instance : CoeFun (Deck L) (fun A => A.I → Subring L) := ⟨Deck.patch⟩

namespace Deck

variable (A : Deck L) (R : Subring L)

/-- Ring on the multiple overlap. -/
@[instance_reducible]
def join : {n : ℕ} → W A.I n → Subring L
  | 0,_ => R
  | _+1,w => R ⊔ ⨆ i, A (w i)

lemma join_def (w : W A.I n) : A.join R w = R ⊔ ⨆ i, A (w i) := by
  cases n
  · simp [join]
  · rfl

@[instance_reducible]
def good (n : ℕ) : AddSubgroup (W A.I n → L) where
  carrier := { x | ∀ w, x w ∈ A.join R w }
  zero_mem' _ := zero_mem _
  add_mem' hx hy w := add_mem (hx w) (hy w)
  neg_mem' hx w := neg_mem (hx w)

variable {A R}

lemma base {w : W A.I n} : R ≤ A.join R w := by rw [join_def]; exact le_sup_left

lemma patch_le (w : W A.I n) (i) : A (w i) ≤ A.join R w := by
  rw [join_def]
  exact (le_iSup (fun i => A (w i)) i).trans le_sup_right

lemma join_le {T} {w : W A.I n} (h : R ≤ T) (k : ∀ i, A (w i) ≤ T) :
    A.join R w ≤ T := by rw [join_def]; exact sup_le h (iSup_le k)

lemma take_le (w : W A.I n) (a : Δ m n) : A.join R (w.take a) ≤ A.join R w :=
  join_le base (fun i => patch_le w (a i))

lemma cons_le {T} {a : A.I} {w : W A.I n} (h : A.join R w ≤ T) (k : A a ≤ T) :
    A.join R (w.cons a) ≤ T := by
  refine join_le (base.trans h) (fun i => ?_)
  cases i using Fin.cases
  · exact k
  · rw [W.cons_succ]
    exact (patch_le _ _).trans h

lemma good_diff {x} (hx : x ∈ A.good R n) : diff x ∈ A.good R (n+1) := by
  intro w
  rw [diff_at]
  exact sum_mem fun _ _ => zsmul_mem (take_le w _ (hx _)) _

@[instance_reducible]
def cech (A : Deck L) (R : Subring L) : Cx where
  X n := .of (A.good R n)
  d n := (diff.comp (A.good R n).subtype).codRestrict _ (fun x => good_diff x.property)
  d_d _ _ := Subtype.ext (diff_diff _)

lemma closed (x : (A.cech R).X n) : (A.cech R).d n x = 0 ↔ diff x.val = 0 :=
  ⟨congrArg Subtype.val, fun h => Subtype.ext h⟩

variable {B : Deck M} {p : Place L M} {S : Subring M}

/-- Context for a Čech pullback along `p`. -/
structure Reads (A : Deck L) (B : Deck M) (p : Place L M) (R S) (f : B.I → A.I) : Prop where
  ground : R ≤ p.pre S
  patch : ∀ i, A (f i) ≤ p.pre (B i)

variable {f : B.I → A.I} (r : Reads A B p R S f)
include r

lemma Reads.ring (w : W B.I n) : A.join R (w.map f) ≤ p.pre (B.join S w) :=
  join_le (r.ground.trans (p.ahead base)) (fun i => (r.patch _).trans (p.ahead (patch_le w i)))

omit r in
lemma diff_place {I : Type} (p : Place L M) {x : W I n → L} (h : ∀ w, x w ∈ p.dom) :
    diff (fun w => p (x w)) = fun w => p (diff x w) := by
  funext w
  let y (u) : p.dom := ⟨x u,h u⟩
  have e : diff x w = p.dom.subtype (diff y w) := by
    rw [diff_at, diff_at, map_sum]
    simp [y]
  rw [e, diff_at]
  change _ = p.on le_rfl (diff y w)
  rw [diff_at, map_sum]
  simp only [map_zsmul]
  rfl

def Reads.pull : (A.cech R).Hom (B.cech S) where
  f _ := .mk' (fun x => ⟨fun w => p (x.val (w.map f)), fun w => (r.ring w (x.property _)).2⟩)
    (fun x y => Subtype.ext (funext fun w =>
      p.add (r.ring w (x.property _)).1 (r.ring w (y.property _)).1))
  comm n x := by
    apply Subtype.ext
    change diff (fun w => p (x.val (w.map f))) = fun w => p (diff x.val (w.map f))
    rw [diff_place p (fun w => (r.ring w (x.property _)).1)]
    exact funext fun _ => congrArg p (diff_map ..)

omit r
variable {X : Deck L} {g : X.I → A.I}

def Sub (A X : Deck L) (g : X.I → A.I) := ∀ i, A (g i) ≤ X i

lemma Sub.reads (h : Sub A X g) (R) : Reads A X (.id L) R R g :=
  ⟨by simp, fun i => by rw [Place.id_pre]; exact h i⟩

abbrev Sub.res (h : Sub A X g) (R) := (h.reads R).pull

lemma Sub.ring (h : Sub A X g) (w : W X.I n) :
    A.join R (w.map g) ≤ X.join R w := by simpa using (h.reads R).ring w

/-- Acyclicity. -/
def Disk (A : Deck L) (R : Subring L) : Prop := ∀ n, Subsingleton ((A.cech R).H n)

lemma exact_disk (a : A.I)
    (h : ∀ n, ∀ x ∈ A.good R (n+1), diff x = 0 → ∃ y ∈ A.good R n, diff y = x) :
    A.Disk R := by
  intro n
  suffices ∀ c : (A.cech R).H n, c = 0 from ⟨fun x y => (this x).trans (this y).symm⟩
  intro c
  induction c using Cx.induction with
  | cls x hx =>
    cases n with
    | zero =>
      obtain rfl : x = 0 := Subtype.ext (diff_inj ((closed x).mp hx) a)
      exact Cx.cls_zero _
    | succ n =>
      obtain ⟨y,m,e⟩ := h n x.val x.property ((closed x).mp hx)
      exact (Cx.cls_congr _ (Subtype.ext e.symm)).trans (Cx.cls_d (A.cech R) ⟨y,m⟩)

lemma disk_split (a : A.I) (ha : A a ≤ R) : A.Disk R :=
  exact_disk a fun _ _ hx dx =>
    ⟨_,fun w => cons_le le_rfl (ha.trans base) (hx (w.cons a)),diff_cons dx a⟩

end Deck
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann

