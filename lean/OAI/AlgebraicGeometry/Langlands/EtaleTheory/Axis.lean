module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.FCx.FPage

/-! # A diagonal weight axis -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Axis

open FCx

def on (d n : ℕ) : Prop := ∃ i < d, n = 2*i

variable (K : Type) [Field K] (d : ℕ)

-- Use Type-valued index (point or empty).
def δ : FCx K where
  X := { V := fun n => PLift (on d n) → ULift K }
  d _ := 0
  d_d _ _ := rfl
  flag n := {
    F := fun p => if 2*p ≤ n then ⊤ else ⊥
    zero := by simp
    anti := by intro p q h; dsimp only; split_ifs <;> first | exact bot_le | exact le_top | omega
    bounded := ⟨n+1, ite_eq_right (by omega)⟩
  }
  d_flag _ := fun _ _ _ => Submodule.zero_mem _

lemma silent : (δ K d).Silent := fun _ _ => rfl

variable {K d} {p n : ℕ}

def e (n) : (δ K d).X n := fun _ => ULift.up 1

def coeff (h : on d n) : (δ K d).X n →ₗ[K] K where
  toFun x := (x ⟨h⟩).down
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma coeff_e (h : on d n) : coeff (K:=K) h (e n) = 1 := rfl

lemma repr (h : on d n) (x : (δ K d).X n) : coeff h x • e n = x := by
  funext t
  exact ULift.ext _ _ (mul_one (x t).down)

lemma active {x : (δ K d).X n} (ne : x ≠ 0) : on d n :=
  by_contra fun k => ne (funext fun t => (k t.down).elim)

lemma mem {x : (δ K d).X n} :
    x ∈ ((δ K d).flag n).F p ↔ (x ≠ 0 → 2*p ≤ n) := by
  change x ∈ (if 2*p ≤ n then (⊤ : Submodule K ((δ K d).X n)) else ⊥) ↔ _
  split_ifs with h <;> simp [h]

variable {A : FCx K}

lemma define {Y : Type 1} [AddCommGroup Y] [Module K Y] (F : FinFil K Y)
    (P : Y → Prop) (k : on d n → ∃ y ∈ F.F (n/2), P y) :
    ∃ f : (δ K d).X n →ₗ[K] Y, ((δ K d).flag n).Maps F f ∧
      (on d n → P (f (e n))) := by
  by_cases h : on d n
  · obtain ⟨y,m,v⟩ := k h
    refine ⟨(coeff h).smulRight y, ?_,?_⟩
    · intro p x hx
      by_cases z : x = 0
      · rw [z,map_zero]; exact Submodule.zero_mem _
      exact Submodule.smul_mem _ _ (F.anti (by have := mem.mp hx z; omega) m)
    · intro _
      simpa [coeff_e] using v
  · exact ⟨0,fun _ _ _ => Submodule.zero_mem _,fun t => (h t).elim⟩

lemma test {Y : Type 1} [AddCommGroup Y] [Module K Y]
    (f g : (δ K d).X n →ₗ[K] Y) (h : on d n → f (e n) = g (e n))
    (x) : f x = g x := by
  by_cases z : x = 0
  · simp [z]
  rw [← repr (active z) x, map_smul, map_smul, h (active z)]

def spot (l : 2*p ≤ n) (a : K) : ((δ K d).fil p).H n :=
  ((δ K d).fil p).cls ⟨a • e n, mem.mpr (fun _ => l)⟩ (Subtype.ext rfl)

lemma spot_surj (l : 2*p ≤ n) : Function.Surjective (spot (K:=K) (d:=d) l) := by
  intro x
  induction x using Cx.induction with
  | cls x _ =>
    by_cases z : x.val = 0
    · exact ⟨0,Cx.cls_congr _ (Subtype.ext ((zero_smul ..).trans z.symm))⟩
    exact ⟨_,Cx.cls_congr _ (Subtype.ext (repr (active z) x.val))⟩

lemma quiet (h : ¬(on d n ∧ 2*p ≤ n)) (x : ((δ K d).fil p).H n) : x = 0 := by
  induction x using Cx.induction with
  | cls x _ =>
    have z : x.val = 0 := by_contra fun z => h ⟨active z,mem.mp x.2 z⟩
    exact (Cx.cls_congr _ (Subtype.ext z)).trans (Cx.cls_zero _)

def probe (f : (δ K d).Hom A) (l : 2*p ≤ n) (a : K) : (A.fil p).H n :=
  (f.fil p).H n (spot l a)

lemma probe_cycle (f : (δ K d).Hom A) (l : 2*p ≤ n) :
    ∃ (x : (A.fil p).X n), ∃ hx,
      x.val = f.f n (e n) ∧ (A.fil p).cls x hx = probe f l 1 :=
  ⟨_, (f.fil p).cocycle (Subtype.ext rfl), congrArg (f.f n) (one_smul ..), rfl⟩

lemma exists_hom (c : ∀ i, (A.fil i).H (2*i)) :
    ∃ f : (δ K d).Hom A, ∀ i < d, probe f (le_refl (2*i)) 1 = c i := by
  choose v k r using fun n => define (d:=d) (n:=n) (A.flag n)
    (fun y => A.d n y = 0 ∧ ∀ i (e : 2*i=n), ∃ (x : (A.fil i).X (2*i)), ∃ hx,
      (A.fil i).cls x hx = c i ∧ (e ▸ x.val : A.X n) = y) (by
        rintro ⟨i,_,rfl⟩
        rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
        obtain ⟨x,hx,q⟩ : ∃ x hx, (A.fil i).cls x hx = c i :=
          Cx.induction _ (fun _ _ => ⟨_,_,rfl⟩) (c i)
        refine ⟨x.val,x.2,congrArg Subtype.val hx,?_⟩
        intro j w
        obtain rfl : i = j := by omega
        exact ⟨x,hx,q,rfl⟩)
  let f : (δ K d).Hom A :=
    ⟨v,k,fun n x => (test (A.d n ∘ₗ v n) 0 (fun h => (r n h).1) x).trans (map_zero _).symm⟩
  refine ⟨f,fun i l => ?_⟩
  obtain ⟨x,_,q,s⟩ := (r _ ⟨i,l,rfl⟩).2 i rfl
  obtain ⟨y,_,u,t⟩ := probe_cycle f (le_refl (2*i))
  exact t.symm.trans ((Cx.cls_congr _ (Subtype.ext (u.trans s.symm))).trans q)

lemma homotopy (f g : (δ K d).Hom A)
    (k : ∀ i < d, probe f (le_refl (2*i)) 1 = probe g le_rfl 1) :
    ∃ s, Step.Between s f g := by
  have b (n) (m : on d n) :
      ∃ (x : (A.fil (n/2)).X n), ∃ hx, x.val = f.f n (e n) - g.f n (e n) ∧
        (A.fil (n/2)).cls x hx = 0 := by
    obtain ⟨i,l,rfl⟩ := m
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    obtain ⟨x,hx,u,q⟩ := probe_cycle f (le_refl (2*i))
    obtain ⟨y,hy,v,r⟩ := probe_cycle g (le_refl (2*i))
    exact ⟨x-y,_,congrArg₂ (· - ·) u v, (Cx.cls_sub _ x y hx hy).trans (by
      rw [q,r,k i l,sub_self])⟩
  choose h w t using fun n => define (d:=d) (n:=n+1) (A.flag n)
    (fun y => A.d n y = f.f _ (e _) - g.f _ (e _)) (by
      intro m
      obtain ⟨x,_,u,z⟩ := b _ m
      obtain ⟨y,v⟩ := Cx.exact_of_cls _ z
      exact ⟨y.val,y.2,(congrArg Subtype.val v).trans u⟩)
  let s : (δ K d).Step A := ⟨h,w⟩
  refine ⟨s,fun n x => ?_⟩
  change s.prev n x + s.h n 0 = _
  rw [map_zero,add_zero]
  refine test (s.prev n) (f.f n - g.f n) ?_ x
  intro m
  cases n with
  | zero =>
    obtain ⟨y,_,u,z⟩ := b _ m
    exact (congrArg Subtype.val (Cx.eq_zero_of_cls _ z)).symm.trans u
  | succ n => exact t n m

lemma good (f : (δ K d).Hom A)
    (main : ∀ i < d, ∀ p (l : 2*p ≤ 2*i), Function.Bijective (probe f l))
    (elsewhere : ∀ p n, ¬(on d n ∧ 2*p ≤ n) → ∀ x : (A.fil p).H n, x = 0) :
    f.Good := by
  intro p n
  by_cases h : on d n ∧ 2*p ≤ n
  · obtain ⟨⟨i,l,rfl⟩,w⟩ := h
    constructor
    · intro x y
      obtain ⟨a,rfl⟩ := spot_surj w x
      obtain ⟨b,rfl⟩ := spot_surj w y
      exact fun k => congrArg _ ((main i l p w).1 k)
    · intro y
      obtain ⟨a,rfl⟩ := (main i l p w).2 y
      exact ⟨_,rfl⟩
  · exact ⟨fun x y _ => (quiet h x).trans (quiet h y).symm,
      fun x => ⟨0,(map_zero _).trans (elsewhere p n h x).symm⟩⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Axis
