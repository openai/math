module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.First.Bundle
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.FCx.FKunneth

/-! # Extract the power basis -/

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open FCx GAlg

variable {K : Type} [Field K] {d n p : ℕ}

namespace Axis

variable {A B : FCx K} (r : A.Pair (δ K d) B)

def gen (n) : (δ K d).H n := (silent K d).to n (e n)

def sum (x : ∀ s : PSlot d n, A.H s.j) :=
  ∑ s, r.H s.eq (x s) (gen _)

/-- Extract a component from an even-degree axis element times x. -/
def extract (A : FCx K) (s : PSlot d n) ⦃i j⦄ (eq : i+j=n) :
    A.H i →ₗ[K] (δ K d).H j →ₗ[K] A.H s.j :=
  if h : i=s.j then
    let h' : on d j := ⟨s.i.val,s.i.isLt, by have := s.eq; omega⟩
    let c := coeff h' ∘ₗ
      (LinearEquiv.ofBijective _ ((silent K d).iso j)).symm.toLinearMap
    let id : A.H i →ₗ[K] A.H s.j := h ▸ LinearMap.id
    (c.smulRight id).flip
  else 0

lemma extract_diag (s : PSlot d n) (x : A.H s.j) :
    extract A s s.eq x (gen _) = x := by
  rw [extract,dite_eq_left rfl]
  have inv := (LinearEquiv.ofBijective _ ((silent K d).iso (2*s.i.val))).symm_apply_apply (e _)
  let f := LinearEquiv.ofBijective _ ((silent K d).iso (2*s.i.val))
  change coeff (show on d (2*s.i.val) from ⟨_,s.i.isLt,rfl⟩) (f.symm (f (e _))) • x = x
  rw [inv,coeff_e,one_smul]

lemma extract_off {s t : PSlot d n} (h : t ≠ s) (x : A.H t.j) :
    extract A s t.eq x (gen _) = 0 := by
  have : t.j ≠ s.j := fun e => h (Slot.i_injective (Fin.ext (by
    have := t.eq; have := s.eq; omega)))
  rw [extract, dite_eq_right this]; rfl

lemma inj (h : r.desc.Good) : Function.Injective (sum (n:=n) r) := by
  intro x y k
  funext s
  let g : B.H n →ₗ[K] A.H s.j := (r.kunneth h).desc (extract A s)
  have l (z) : g (sum r z) = z s := by
    simp only [sum,map_sum,g,GMod.Kunneth.desc_apply]
    rw [Finset.sum_eq_single_of_mem s (Finset.mem_univ _)
      (fun _ _ ne => extract_off ne _),extract_diag]
  rw [← l x,← l y,k]

lemma gen_span (y : (δ K d).H n) (ne : y ≠ 0)
    (hy : y ∈ ((δ K d).flagH n).F p) :
    on d n ∧ 2*p ≤ n ∧ ∃ c : K, y = c • gen n := by
  obtain ⟨z,rfl⟩ := (flagH_range ..).mp hy
  induction z using Cx.induction with
  | cls x _ =>
    change (silent K d).to n x.val ≠ 0 at ne
    have hx : x.val ≠ 0 := fun h => ne (by rw [h,map_zero])
    refine ⟨active hx,mem.mp x.2 hx,coeff (active hx) x.val,?_⟩
    exact (congrArg ((silent K d).to n) (repr (active hx) x.val).symm).trans (map_smul ..)

lemma onto (h : r.desc.Good) (z : B.H n) (hz : z ∈ (B.flagH n).F p) :
    ∃ x, sum r x = z ∧ ∀ s, x s ∈ (A.flagH s.j).F (p-s.i.val) := by
  have zero : sum (n:=n) r 0 = 0 := by simp [sum]
  let P (z : B.H n) := ∃ x, sum r x = z ∧ ∀ s, x s ∈ (A.flagH s.j).F (p-s.i.val)
  change P z
  refine r.filtered h (n:=n) (p:=p) (x:=z) P
    ⟨0,zero,fun _ => Submodule.zero_mem _⟩ ?_ ?_ hz
  · rintro _ _ ⟨x,rfl,hx⟩ ⟨y,rfl,hy⟩
    exact ⟨x+y,by simp [sum,Finset.sum_add_distrib],fun t => Submodule.add_mem _ (hx t) (hy t)⟩
  · intro i j e a b l x y hx hy
    by_cases w : y = 0
    · exact ⟨0,by rw [w,map_zero,zero],fun _ => Submodule.zero_mem _⟩
    obtain ⟨⟨k,m,rfl⟩,s,c,rfl⟩ := gen_span y w hy
    let t : PSlot d n := ⟨⟨k,m⟩,i,e⟩
    let v : A.H t.j := c • x
    refine ⟨Pi.single t v,?_,?_⟩
    · rw [sum,Finset.sum_eq_single_of_mem t (Finset.mem_univ _) (by
        intro _ _ ne; rw [Pi.single_eq_of_ne ne]; simp),Pi.single_eq_same]
      change r.H e (c • x) _ = _
      rw [map_smul,map_smul]; rfl
    · intro u
      by_cases eq : u = t
      · subst u; rw [Pi.single_eq_same]
        exact Submodule.smul_mem _ _ ((A.flagH i).anti (show p-k ≤ a by omega) hx)
      rw [Pi.single_eq_of_ne eq]
      exact Submodule.zero_mem _

end Axis

namespace DR.First

open CategoryTheory NumberTheory.Langlands.AG Axis

variable {X Y : Over (spec K)} (f : X ⟶ Y) {F : First K} {L : Pic X.left}
    {a : (δ K d).Hom (total X)}

abbrev value (F : First K) (L : Pic X.left) (d) (i : Fin d) :=
  (alg X).pow (F.chern X L) i.val

lemma term (l : F.Labels L a) (s : PSlot d n) (x : (alg Y) s.j) :
    (alg X).cup s.eq (pullAlg f _ x) (value F L d s.i) =
      (evaluate f a).H s.eq x (gen _) := by
  rw [value, ← l.power s.i s.i.isLt]
  induction x using Cx.induction (chain full Y).cx with
  | cls => rfl

lemma match_sum (l : F.Labels L a) (x : ∀ s : PSlot d n, (alg Y) s.j) :
    expand (pullAlg f) _ (value F L d) n x = Axis.sum (evaluate f a) x := by
  rw [expand_apply]
  exact Finset.sum_congr rfl fun s _ => term f l s _

lemma spans (l : F.Labels L a) (h : (evaluate f a).desc.Good)
    (z : (alg X) n) (hz : z ∈ Fil X n p) :
    ∃ x, expand (pullAlg f) _ (value F L d) n x = z ∧
      ∀ s, x s ∈ Fil Y s.j (p-s.i.val) := by
  obtain ⟨x,e,hx⟩ := onto _ h z ((flagH_iff ..).mpr hz)
  exact ⟨x,(match_sum f l x).trans e,fun s => (flagH_iff ..).mp (hx s)⟩

open HTheory

public theorem Proj.bundles [Entree] [QcSepScheme Y.left] [QcSepScheme (proj K d).left]
    [IsScheme X.left]
    (k : F.Proj) (hd : 0 < d) (hpb : IsPB d f L) :
    PowerBasis (pullAlg f) d (F.chern X L) ∧
      ∀ (b : PowerBasis (pullAlg f) d (F.chern X L)) ⦃n p z⦄, z ∈ Fil X n p →
        ∀ s, b.coord z s ∈ Fil Y s.j (p-s.i.val) := by
  obtain ⟨a,l⟩ := F.labels L d
  have h := k.pb f a hd hpb l
  constructor
  · intro n
    change Function.Bijective (expand (pullAlg f) _ (value F L d) n)
    constructor
    · intro x y e
      rw [match_sum f l, match_sum f l] at e
      exact inj _ h e
    · intro z
      have m : z ∈ Fil X n 0 := by rw [Fil_zero]; exact Submodule.mem_top
      obtain ⟨x,e,_⟩ := spans f l h z m
      exact ⟨x,e⟩
  · intro b _ _ z hz s
    obtain ⟨x,rfl,hx⟩ := spans f l h z hz
    exact (b.coord_expand x).symm ▸ hx s

end DR.First
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
