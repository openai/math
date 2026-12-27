module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Ripple.Courier

/-! # Double triangular inversion for a subobject -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Ripple

open Function Common TruncPath Cord
open scoped TensorProduct


variable {G : Mesh} {B : Board G} {H X Y Z : Cord G} (D : Clarity H)

/-- Retraction onto a subobject of a selected cord. -/
lemma Clarity.retract (h : D.select X) {s} (hs : X.Stable s) :
    ∃ r, X.Hom (X.sub _ hs) r ∧ ∀ v (y : s v), r v y.val = y := by
  let q := drop hs
  obtain ⟨-,g,hg,e⟩ := D.quotient h q.hom q.onto
  let f v := LinearMap.id - g v ∘ₗ q.p v
  have m v x : f v x ∈ s v := by
    change x - g v (q.p v x) ∈ s v
    rw [← q.zero,map_sub,e,sub_self]
  refine ⟨fun v => (f v).codRestrict _ (m v),
    hs.subtype.of_injective (fun _ => Subtype.val_injective)
      ((hom_id _).sub (hg.comp q.hom)), fun v y => Subtype.ext ?_⟩
  change y.val - g v (q.p v y.val) = y.val
  rw [(q.zero _ _).mpr y.property,map_zero,sub_zero]

lemma Clarity.descend (h : D.select Y)
    {j} (hj : X.Hom Y j) {f} (hf : B.Reads X Z f)
    (ker : ∀ v p x, j v x = 0 → f v p x = 0) :
    ∃ g, B.Reads Y Z g ∧ (∀ v p x, g v p (j v x) = f v p x) ∧
      (∀ v p y, g v p y ∈ LinearMap.range (f v p)) := by
  obtain ⟨g,r,e⟩ := Board.descend hj.rangeRestrict (fun _ => LinearMap.surjective_rangeRestrict _)
    hf (fun v p x k => ker v p x (Subtype.ext_iff.mp k))
  obtain ⟨a,ha,s⟩ := D.retract h hj.range
  refine ⟨_, r.pre ha, fun v p x => ?_, fun v p y => ?_⟩
  · erw [LinearMap.comp_apply, show a v (j v x) = _ from s v ((j v).rangeRestrict x),e]
  · obtain ⟨x,t⟩ := (j v).surjective_rangeRestrict (a v y)
    erw [LinearMap.comp_apply, ← t,e]
    exact ⟨_,rfl⟩


namespace Profile

variable {h n : ℕ} {J : Type} (Q : Profile h H J)

def shrink (n v) : Q.W (n+1) v →ₗ[ℚ] Q.W n v :=
  Submodule.inclusion (Q.anti (Nat.le_succ n) v)

lemma hom_shrink (n) : (Q.F (n+1)).Hom (Q.F n) (Q.shrink n) :=
  (Q.stable n).subtype.of_injective (fun _ => Subtype.val_injective)
    (Q.stable (n+1)).subtype

variable (B) (N : ∀ v, Submodule ℚ (Q.L v))

/-- Retraction onto N≥n. -/
def Back (n : ℕ) : Prop :=
  ∃ r, B.Reads (Q.F n) (Q.F n) r ∧ (∀ v p x, (r v p x).val ∈ N v) ∧
    (∀ v p (x : Q.W n v), x.val ∈ N v → r v p x = x)

/-- Section on gr^n N, precomposed with graded retraction. -/
def LiftSub (n : ℕ) : Prop :=
  ∃ s, B.Reads (Q.Gr n) (Q.F n) s ∧ (∀ v p x, (s v p x).val ∈ N v) ∧
    (∀ v p (x : Q.W n v), x.val ∈ N v → Q.gr n v (s v p (Q.gr n v x)) = Q.gr n v x)

variable {B N D}

lemma tail (clr : Clear D B Q n) (next : Q.Back B N (n+1)) :
    ∃ t, B.Reads (Q.F n) (Q.F n) t ∧ (∀ v p x, (t v p x).val ∈ N v) ∧
      (∀ v p x, Q.gr n v (t v p x) = 0) ∧
      (∀ v p (x : Q.W n v), x.val ∈ N v → Q.gr n v x = 0 → t v p x = x) := by
  obtain ⟨r,hr,im,eq⟩ := next
  obtain ⟨s,hs,l⟩ := clr.2
  let f v p := LinearMap.id - s v p ∘ₗ Q.gr n v
  have m v p x : (f v p x).val ∈ Q.W (n+1) v := by
    rw [← Q.gr_zero]
    unfold f
    erw [LinearMap.sub_apply,map_sub,LinearMap.comp_apply,l]
    exact sub_self _
  let g v p := ((Q.W n v).subtype ∘ₗ f v p).codRestrict _ (m v p)
  have hf : B.Reads (Q.F n) (Q.F n) f := (B.hom (hom_id _)).sub (hs.pre (Q.hom_gr n))
  have hg : B.Reads (Q.F n) (Q.F (n+1)) g :=
    (hf.post (Q.stable n).subtype).restrict _ m
  refine ⟨_, (hr.comp hg).post (Q.hom_shrink n),fun v p x => im _ _ _,
    fun v p x => (Q.gr_zero _).mpr (r v p (g v p x)).property, fun v p x hx e => ?_⟩
  have k : (g v p x).val = x.val := congrArg Subtype.val (show x - s v p (Q.gr n v x) = x by
    rw [e,map_zero,sub_zero])
  rw [LinearMap.comp_apply,LinearMap.comp_apply, eq v p _ (k.symm ▸ hx)]
  exact Subtype.ext k

lemma back_step (hN : Q.L.Stable N)
    (clr : Clear D B Q n) (next : Q.Back B N (n+1)) :
    Q.Back B N n ∧ Q.LiftSub B N n := by
  obtain ⟨t,r,m,z,k⟩ := Q.tail clr next
  have i := (hN.comap (Q.stable n).subtype).subtype
  obtain ⟨s,hs,e,im⟩ := D.descend clr.1 ((Q.hom_gr n).comp i)
    (((B.hom (hom_id _)).sub r).pre i)
    (fun v p x a => sub_eq_zero.mpr (k v p x.val x.property a).symm)
  have ms v p x : (s v p x).val ∈ N v := by
    obtain ⟨y,f⟩ := im v p x
    rw [← f]
    exact sub_mem (show y.val.val ∈ N v from y.property) (m v p y.val)
  have eq v p (x : Q.W n v) (hx : x.val ∈ N v) :
      s v p (Q.gr n v x) = x - t v p x := e v p ⟨x,hx⟩
  constructor
  · refine ⟨_, (hs.pre (Q.hom_gr n)).add r,fun v p x => add_mem (ms _ _ _) (m _ _ _),
      fun v p x hx => ?_⟩
    erw [LinearMap.add_apply,LinearMap.comp_apply,eq v p x hx,sub_add_cancel]
  · exact ⟨s,hs,ms,fun v p x hx => by rw [eq v p x hx,map_sub,z,sub_zero]⟩

lemma triangle (hN : Q.L.Stable N) (clr : ∀ i, 0 < i → Clear D B Q i)
    (n) (pos : 0 < n) : Q.Back B N n ∧ Q.LiftSub B N n := by
  generalize hm : h-n = fuel
  induction fuel generalizing n with
  | zero =>
    apply Q.back_step hN (clr n pos)
    refine ⟨_, B.read_zero _ _, fun v _ _ => (N v).zero_mem,
      fun v _ x _ => Subtype.ext ?_⟩
    have a := Q.anti (show h+1 ≤ n+1 by omega) v x.property
    rw [Q.high,Submodule.mem_bot] at a
    exact a.symm
  | succ _ ih =>
    exact Q.back_step hN (clr n pos) (ih (n+1) (by omega) (by omega)).1


lemma extracted [Fintype J] (C : Courier B h H) (D : Clarity H)
    (ok : C.family Q) (hN : Q.L.Stable N)
    (onto : ∀ v x, ∃ y : Q.W 1 v, y.val ∈ N v ∧ Q.gr 1 v y = Q.handle v x) :
    ∃ s, B.Reads H (Q.F 1) s ∧ (∀ v p x, (s v p x).val ∈ N v) ∧
      (∀ v p x, Q.gr 1 v (s v p x) = Q.handle v x) := by
  obtain ⟨s,r,m,e⟩ := (Q.triangle hN (C.clear D ok) 1 (by decide)).2
  refine ⟨_,r.pre Q.hom_handle,fun v p x => m v p _, fun v p x => ?_⟩
  obtain ⟨y,hy,k⟩ := onto v x
  rw [LinearMap.comp_apply, ← k,e v p y hy]

end Profile
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Ripple
