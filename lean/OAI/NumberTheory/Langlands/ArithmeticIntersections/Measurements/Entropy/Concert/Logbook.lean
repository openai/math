module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Concert.Uptake
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.Array
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Samples.Pack

/-!
# Incidental records in N

`Logged` means the record already present at all positive scales.
Combine with Y record extension, generating a Δ bound.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Concert

set_option autoImplicit false

open PF Arith Thin _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
open scoped PrimeCentral Ac
open Real (log)


lemma absorb_prod {J M : Type*} [CommMonoid M] (a : M) {s : Finset J} {f : J → M}
    (h : ∀ j ∈ s, a * f j = a) : a * ∏ j ∈ s, f j = a := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert _ _ hnot ih =>
    simp only [Finset.forall_mem_insert] at h
    rw [Finset.prod_insert hnot, ← mul_assoc, h.1, ih h.2]


variable {N L : Type} [Finite L] {B : Samples N}
variable {X Y : Type} [Finite X] [Finite Y]

def Logged (a : ℝ → B.Pack L) (u : Book N) (x : L → X) :=
  ∀ t, 0 < t → a t * B.record (u.dilate t) x = a t

variable {a : ℝ → B.Pack L} {u : Book N} {x : L → X}

namespace Logged

lemma left (h : Logged a u x) (b : ℝ → B.Pack L) :
    Logged (fun t => b t * a t) u x := by
  intro t ht; rw [mul_assoc, h t ht]

lemma right (h : Logged a u x) (b : ℝ → B.Pack L) :
    Logged (fun t => a t * b t) u x := by
  intro t ht; rw [mul_right_comm, h t ht]

lemma prod {J : Type*} {f : J → ℝ → B.Pack L} {s : Finset J} {j}
    (h : Logged (f j) u x) (hj : j ∈ s) :
    Logged (fun t => ∏ i ∈ s, f i t) u x := by
  classical
  intro t ht
  dsimp only
  rw [← s.prod_erase_mul _ hj, mul_assoc, h t ht]


lemma get (h : Logged a u x) {y : L → Y}
    (g : ∀ l m, x l = x m → y l = y m) : Logged a u y := by
  intro t ht
  have Yle : B.record (u.dilate t) y ≤ B.record (u.dilate t) x :=
    fun p i => (B.loc p i).D.record_le _ g
  funext p i
  exact le_antisymm
    ((mul_le_mul_right (Yle p i) (a t p i)).trans_eq (congrFun (congrFun (h t ht) p) i))
    (le_mul_of_one_le_right' (((B.loc p i).D.record (u.dilate t) y).one_le))

lemma tuple {J : Type} [Finite J] {M : J → Type} [∀ j, Finite (M j)]
    (z : ∀ j, L → M j)
    (h : ∀ j, Logged a u (z j)) : Logged a u (fun l j => z j l) := by
  let := Fintype.ofFinite J
  intro t ht; funext p i
  change a t p i * ((B.loc p i).D.record _ _).val = _
  rw [Scene.record_pi, State.val_iSup_prod]
  exact absorb_prod _ fun j _ => congrFun (congrFun (h j t ht) p) i

lemma absorb {s : Finset (Book N)} (h : ∀ u ∈ s, Logged a u x)
    {t} (ht : 0 < t) : a t * pile B s x t = a t := by
  classical
  funext p i
  change a t p i * ((B.loc p i).D.records _ _).val = _
  refine Finset.sup_induction (p := fun b => a t p i * State.val b = a t p i) (by simp)
    (fun r hr s hs => by rw [State.val_sup, ← mul_assoc, hr, hs]) ?_
  intro v hv
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
  exact congrFun (congrFun (h u hu t ht) p) i


lemma piled (B : Samples N) (x : L → X) {s : Finset (Book N)} (hu : u ∈ s) :
    Logged (pile B s x) u x := by
  classical
  intro t ht; funext p i
  let D := (B.loc p i).D
  have le : D.record (u.dilate t) x ≤ D.records (s.image (Book.dilate t)) x :=
    Finset.le_sup (f := fun v => D.record v x) (Finset.mem_image_of_mem _ hu)
  exact (State.val_sup _ _).symm.trans (congrArg _ (sup_eq_left.mpr le))

lemma record (B : Samples N) (x : L → X) (u : Book N) :
    Logged (fun t => B.record (u.dilate t) x) u x := by
  simpa [Logged,pile_singleton] using
    piled B x (Finset.mem_singleton_self u)


lemma vert (h : Logged a u x) (r : ℝ) :
    Logged (fun t => B.vert (t*r) (a t)) (higher r u) x := by
  intro t ht
  have eq : Book.dilate t (higher r u) = higher (t*r) (Book.dilate t u) := by
    simp [higher,Book.dilate,mul_add]
  rw [eq,Samples.record, ← B.vert_score, ← B.vert_mul]
  exact congrArg _ (h t ht)

lemma pull (h : Logged a u x) (f : Y → L) :
    Logged (fun t => B.pull f (a t)) u (x ∘ f) := by
  intro t ht
  simpa [Samples.record,Function.comp_def] using congrArg (B.pull f) (h t ht)


lemma cluster [VerticalSystem] [Nontrivial N]
    (B : Samples N) (r : Wide.Cluster N L) (j) :
    Logged (r.grow B) (higher r.c (r.apt.site (r.m.w j))) r.symbol := by
  change Logged _ _ (id ∘ r.symbol)
  unfold Wide.Cluster.grow Wide.Cluster.readAt
  apply pull
  apply vert
  apply right
  intro t ht
  rw [Book.dilate_site ht.le]
  funext p i
  unfold Wide.listen
  refine (State.val_sup _ ((B.loc p i).D.record _ id)).symm.trans ?_
  congr 1
  apply sup_eq_left.mpr
  exact le_sup_of_le_left (le_iSup
    (fun s => (B.loc p i).D.record (r.apt.site (t • r.m.w s)) id) j)


lemma batch [VerticalSystem] [Nontrivial N] (b : Wide.Batch N L) (bg : ℝ → B.Pack L)
    (g : b.G) (j) :
    Logged (b.grow B bg) (higher (b.r g).c ((b.r g).apt.site ((b.r g).m.w j)))
      (b.r g).symbol :=
  ((cluster B (b.r g) j).prod (f := fun i => (b.r i).grow B) (Finset.mem_univ g)).left _

lemma background [VerticalSystem] [Nontrivial N] (h : Logged a u x)
    (b : Wide.Batch N L) :
    Logged (b.grow B a) u x := h.right _


lemma site (B : Samples N) (x : L → X) (ap : Apt N) (v : Plane) :
    Logged (fun t => B.record (ap.site (t • v)) x) (ap.site v) x := by
  intro t ht
  simpa [Book.dilate_site ht.le] using record B x (ap.site v) t ht

lemma wall (B : Samples N) (ap : Apt N) {r : Request} (s : Signal r L)
    {v} (h : v ∈ s.w) :
    Logged (s.wall B ap) (ap.site v) s.π :=
  (site B _ _ _).prod (f := fun u t => B.record (ap.site (t • u)) s.π) h

lemma signal (B : Samples N) (ap : Apt N) {r : Request} (s : Signal r L) :
    Logged (s.record B ap) (ap.site r.v) s.π :=
  site B _ _ _

lemma walls (B : Samples N) (ap : Apt N) {I : Type} [Finite I] {r : I → Request}
    (s : ∀ i, Signal (r i) L) (i) {v} (h : v ∈ (s i).w) :
    Logged (walls B ap s) (ap.site v) (s i).π := by
  let := Fintype.ofFinite I
  unfold Thin.walls
  simp only [finprod_eq_prod_of_fintype]
  exact (wall B ap _ h).prod (f := fun j => (s j).wall B ap) (Finset.mem_univ i)

end Logged


variable {ap : Apt N} {I : Type} [Finite I] {r : I → Request}
  {s : ∀ i, Signal (r i) L}

def Inscribed (a : ℝ → B.Pack L) (ap : Apt N) (s : ∀ i, Signal (r i) L) :=
  ∀ i v, v ∈ (s i).w → Logged a (ap.site v) (s i).π

lemma Inscribed.absorb (h : Inscribed a ap s) {t} (ht : 0 < t) :
    a t * walls B ap s t = a t := by
  let := Fintype.ofFinite I
  rw [walls, finprod_eq_prod_of_fintype]
  exact absorb_prod _ fun i _ => absorb_prod _ fun v hv => by
    simpa [Book.dilate_site ht.le] using h i v hv t ht

lemma Inscribed.read [VerticalSystem] [Nontrivial N] (h : Inscribed a ap s)
    {t} (ht : 0 < t) :
    Thin.read B ap s a t = a t * ∏ᶠ i, (s i).test B ap t := by
  let := Fintype.ofFinite I
  rw [Thin.read, finprod_eq_prod_of_fintype,Finset.prod_mul_distrib,
    ← mul_assoc, ← finprod_eq_prod_of_fintype, ← walls, h.absorb ht,
    finprod_eq_prod_of_fintype]


structure Advance (a b : ℝ → B.Pack L) (d : ℝ) : Prop where
  up : ∀ t, 0 < t → a t ≤ b t
  credit : Credit a b d

lemma Advance.refl (a : ℝ → B.Pack L) : Advance a a 0 :=
  ⟨fun _ _ => le_rfl,Credit.zero (fun _ _ => le_rfl)⟩

lemma Advance.trans {b c d e}
    (h : Advance a b d) (g : Advance b c e) :
    Advance a c (d + e) :=
  ⟨fun t ht => le_trans (h.up t ht) (g.up t ht),h.credit.trans g.credit⟩

/-- Finished a route, registering the needed new records. -/
theorem Advance.finish {b d} (h : Advance (a * walls B ap s) b d)
    (j : ∀ i, Logged b (ap.site (r i).v) (s i).π) :
    Tolerates B ap s a d := by
  let := Fintype.ofFinite I
  refine (h.credit.mono (fun _ _ => le_rfl) ?_ le_rfl).tolerates
  intro t ht
  let f i := (s i).record B ap t
  rw [Pi.mul_apply,extensions, ← mul_assoc, finprod_eq_prod_of_fintype]
  change ((a * walls B ap s) t) * ∏ i, f i ≤ _
  refine le_trans (b := b t * ∏ i, f i) ?_ (le_of_eq (absorb_prod _ fun i _ => ?_))
  · exact fun p i => mul_le_mul_left (h.up _ ht p i) _
  · simpa [f, Signal.record, Book.dilate_site ht.le] using j i t ht


variable {R : Base} [SlopeTensor R.R] [∀ v : R.ground, v.val.Central]
    {r₀ : Roster R N} {S : Station r₀}

/-- The Y-cost route step. -/
theorem extend_logged [Nonempty X]
    {z : ℝ → S.samples.Pack L} {U V : Finset (Book N)}
    (hU : U.Nonempty) (h : ∀ u ∈ U, Logged z u x) (huv : U ⊆ V) :
    Advance z (z * pile S.samples V x)
      ((r₀.Q.gen.width V - r₀.Q.gen.width U) * log (Nat.card X)) :=
  ⟨fun _ _ _ _ => le_mul_of_one_le_right' (State.one_le _),
   pile_extend S hU huv x (fun _ ht => le_of_eq (Logged.absorb h ht))⟩

end Concert

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
