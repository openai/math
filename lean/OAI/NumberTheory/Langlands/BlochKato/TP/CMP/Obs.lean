module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Curve
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Compact
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.BandRead

/-!
# The module calculus for completed observations
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Obs
open Function

variable {E : Point}
  {A B C : Type}
  [AddCommGroup A] [Module E.R A] [AddCommGroup B] [Module E.R B] [AddCommGroup C] [Module E.R C]

lemma closed_range (x : E.Stone A) (y : E.Stone B) (f : A →ₗ[E.R] B)
    (Q : ℕ → Ob E.R) (eye : ∀ n, B →ₗ[E.R] Q n)
    (stone : ∀ n, E.Stone (Q n))
    (anti : Antitone (fun n => (eye n).ker))
    (detect : ∀ b, (∀ n, eye n b = 0) → b = 0)
    (b : B) (approx : ∀ n, ∃ a, eye n (f a) = eye n b) :
    ∃ a, f a = b := by
  let r := f ∘ₗ LinearMap.fst E.R A B - LinearMap.snd E.R A B
  let U (n : ℕ) := ((eye n).ker.comap r : Set (A × B))
  have d : Antitone U := fun _ _ h => Submodule.comap_mono (anti h)
  have eq : b ∈ Prod.snd '' (⋂ n, U n) := by
    rw [(x.prod y).image_iInter y (fun _ _ => rfl) d.directed_ge (fun n =>
      (x.prod y).comap y (y.ker (stone n) _) _), Set.mem_iInter]
    intro n
    obtain ⟨a,h⟩ := approx n
    exact ⟨(a,b),show eye n (f a - b) = 0 by rw [map_sub,h,sub_self],rfl⟩
  obtain ⟨⟨a,b⟩,mem,rfl⟩ := eq
  exact ⟨a,sub_eq_zero.mp (detect _ (fun n => Set.mem_iInter.mp mem n))⟩

section

variable {D : Curve E.R} {F : D.Fil} {v : VPlace} {t : ℝ}

/-- Successive finite observations. -/
structure Seq (F : D.Fil) (v) (t) where
  Q : ℕ → Ob E.R
  eye (n) : F.tail v t →ₗ[E.R] Q n
  surj (n) : Surjective (eye n)
  stone (n) : E.Stone (Q n)
  zero (n : ℕ) (x) : eye n x = 0 ↔ x.val ∈ F.tail v (t+n)
  complete : F.Complete

namespace Seq

variable (s : Seq F v t)

lemma anti : Antitone (fun n => (s.eye n).ker) := by
  intro _ _ h _ m
  apply (s.zero ..).mpr
  exact F.anti _ (add_le_add le_rfl (Nat.cast_le.mpr h)) ((s.zero ..).mp m)

lemma detect (x) (h : ∀ n, s.eye n x = 0) : x = 0 := by
  refine Subtype.ext (s.complete.sep v x.val fun u => ?_)
  obtain ⟨n,w⟩ := exists_nat_ge (u - t)
  exact F.anti v (sub_le_iff_le_add'.mp w) ((s.zero ..).mp (h n))

lemma route (n m) (h : n ≤ m) :
    ∃ r : s.Q m →ₗ[E.R] s.Q n, ∀ x, r (s.eye m x) = s.eye n x := by
  obtain ⟨r,e⟩ := exists_linear_graph (R:=E.R) (fun a b => ∃ x, s.eye m x = a ∧ s.eye n x = b)
    (fun a => let ⟨x,w⟩ := s.surj m a; ⟨_,x,w,rfl⟩)
    (by rintro _ _ _ _ ⟨x,rfl,rfl⟩ ⟨y,rfl,rfl⟩; exact ⟨_,map_add _ x y,map_add _ _ _⟩)
    (by rintro c _ _ ⟨x,rfl,rfl⟩; exact ⟨_,map_smul _ c x,map_smul _ _ _⟩)
    (by rintro _ ⟨_,w,rfl⟩; exact s.anti h w)
  exact ⟨r,fun x => (e _ _).mp ⟨_,rfl,rfl⟩⟩

include s in
theorem solid : E.Stone (F.tail v t) := by
  choose r e using @route _ _ _ _ _ s
  let j n : (∀ n, s.Q n) →ₗ[E.R] s.Q n := LinearMap.proj n
  let K (n m) (h : n ≤ m) := (j n - r n m h ∘ₗ j m).ker
  have p := Point.Stone.pi s.stone
  refine p.sub (E.equivar_linearMap (LinearMap.pi s.eye)) ?_ ?_
  · rw [injective_iff_map_eq_zero]
    exact fun _ h => s.detect _ (congrFun h)
  have eq : Set.range (LinearMap.pi s.eye) = ⋂ n, ⋂ m, ⋂ h, (K n m h : Set _) := by
    ext a
    simp only [Set.mem_range,Set.mem_iInter]
    change _ ↔ ∀ n m h, a n - r n m h (a m) = 0
    simp only [sub_eq_zero]
    refine ⟨?_,fun u => ?_⟩
    · rintro ⟨_,rfl⟩ n m h; exact (e n m h _).symm
    choose x w using fun n => s.surj n (a n)
    have b {n m} (h : n ≤ m) : s.eye n (x m) = a n := by
      rw [← e n m h, w]
      exact (u n m h).symm
    let k (d : ℝ) := ⌈d-t⌉₊
    obtain ⟨y,f⟩ := s.complete.complete v (fun d => (x (k d)).val) (by
      intro d c h
      apply F.anti _ (sub_le_iff_le_add'.mp (Nat.le_ceil (d-t)))
      exact (s.zero (k d) (x (k c) - x (k d))).mp (by
        rw [map_sub,b (Nat.ceil_mono (sub_le_sub_right h t)),w,sub_self]))
    have l : y ∈ F.tail v t := by
      simpa using Submodule.add_mem _ (f t) (x (k t)).prop
    refine ⟨⟨y,l⟩,funext fun n => ?_⟩
    have q := f (t+n)
    simp [k] at q
    rw [LinearMap.pi_apply, ←w n, ← sub_eq_zero, ← map_sub]
    exact (s.zero ..).mpr q
  rw [eq]
  exact p.iInter fun n => p.iInter fun m => p.iInter fun _ => p.ker (s.stone n) _

end Seq
end

theorem seq_ses {D D' D'' : Curve E.R} {F : D.Fil} {G : D'.Fil} {H : D''.Fil}
    {v : VPlace} {t : ℝ} (a : Seq F v t) (b : Seq G v t) (c : Seq H v t)
    (f : F.tail v t →ₗ[E.R] G.tail v t)
    (g : G.tail v t →ₗ[E.R] H.tail v t)
    (l : ∀ n, a.Q n →ₗ[E.R] b.Q n) (r : ∀ n, b.Q n →ₗ[E.R] c.Q n)
    (s : ∀ n, SES (l n) (r n))
    (u : ∀ n x, b.eye n (f x) = l n (a.eye n x))
    (w : ∀ n x, c.eye n (g x) = r n (b.eye n x)) :
    SES f g where
  inj := by
    rw [injective_iff_map_eq_zero]
    exact fun _ h => a.detect _ fun n => (s n).inj (by rw [← u,h,map_zero,map_zero])
  ex y := by
    constructor
    · intro h
      apply closed_range a.solid b.solid _ _ b.eye b.stone b.anti b.detect y
      intro n
      obtain ⟨x,e⟩ := ((s n).ex _).mp (by rw [← w n y,h,map_zero])
      obtain ⟨z,rfl⟩ := a.surj n x
      exact ⟨z,(u n z).trans e⟩
    · rintro ⟨x,rfl⟩
      exact c.detect _ (fun n => by rw [w,u,(s n).zero])
  surj y := by
    apply closed_range b.solid c.solid _ _ c.eye c.stone c.anti c.detect y
    intro n
    obtain ⟨x,e⟩ := (s n).surj (c.eye n y)
    obtain ⟨z,rfl⟩ := b.surj n x
    exact ⟨z,(w n z).trans e⟩

lemma grid {R : Type} [Ring R] {A B C U V W X Y Z : Type}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]
    {a : A →ₗ[R] B} {b : B →ₗ[R] C} {l : U →ₗ[R] V} {r : V →ₗ[R] W}
    {i : A →ₗ[R] U} {j : B →ₗ[R] V} {k : C →ₗ[R] W}
    {p : U →ₗ[R] X} {q : V →ₗ[R] Y} {s : W →ₗ[R] Z}
    {f : X →ₗ[R] Y} {g : Y →ₗ[R] Z}
    (top : SES a b) (mid : SES l r)
    (left : SES i p) (center : SES j q) (right : SES k s)
    (nw : ∀ x, l (i x) = j (a x))
    (ne : ∀ x, r (j x) = k (b x))
    (sw : ∀ x, f (p x) = q (l x))
    (se : ∀ x, g (q x) = s (r x)) :
    SES f g where
  inj := by
    rw [injective_iff_map_eq_zero]
    intro x h
    obtain ⟨u,rfl⟩ := left.surj x
    rw [sw] at h
    obtain ⟨z,e⟩ := (center.ex _).mp h
    have : b z = 0 := right.inj (by rw [← ne,e,mid.zero,map_zero])
    obtain ⟨t,rfl⟩ := (top.ex _).mp this
    rw [← nw] at e
    rw [← mid.inj e,left.zero]
  ex y := by
    constructor
    · intro h
      obtain ⟨v,rfl⟩ := center.surj y
      rw [se] at h
      obtain ⟨z,e⟩ := (right.ex _).mp h
      obtain ⟨t,rfl⟩ := top.surj z
      obtain ⟨u,d⟩ := (mid.ex (v - j t)).mp (by rw [map_sub,ne,e,sub_self])
      exact ⟨p u,by rw [sw,d,map_sub,center.zero,sub_zero]⟩
    · rintro ⟨x,rfl⟩
      obtain ⟨u,rfl⟩ := left.surj x
      rw [sw,se,mid.zero,map_zero]
  surj z := by
    obtain ⟨w,rfl⟩ := right.surj z
    obtain ⟨v,rfl⟩ := mid.surj w
    exact ⟨_,se v⟩

section
variable {R ι : Type} [Ring R]
  {U V W : ι → Type}
  [∀ i, AddCommGroup (U i)] [∀ i, Module R (U i)]
  [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
  [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)]

def batch (l : ∀ i, U i →ₗ[R] V i) : (∀ i, U i) →ₗ[R] ∀ i, V i :=
  LinearMap.pi fun i => l i ∘ₗ LinearMap.proj i

lemma bulk {l : ∀ i, U i →ₗ[R] V i} {r : ∀ i, V i →ₗ[R] W i}
    (h : ∀ i, SES (l i) (r i)) :
    SES (batch l) (batch r) where
  inj _ _ e := funext fun i => (h i).inj (congrFun e i)
  ex y := by
    constructor
    · intro e
      choose x eq using fun i => ((h i).ex (y i)).mp (congrFun e i)
      exact ⟨x,funext eq⟩
    · rintro ⟨_,rfl⟩; exact funext fun i => (h i).zero _
  surj z := by
    choose y eq using fun i => (h i).surj (z i)
    exact ⟨y,funext eq⟩

end
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Obs
