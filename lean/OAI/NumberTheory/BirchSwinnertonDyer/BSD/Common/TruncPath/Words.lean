module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Image
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Regular

/-!
# Word length and polynomial growth of path images
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath

open Filter Topology

/-- Properties of word length for a finite symmetric generating set. -/
structure Gauge (G : Type*) [Group G] where
  len : G → ℕ
  one : len 1 = 0
  mul (x y) : len (x*y) ≤ len x + len y
  inv (x) : len x⁻¹ = len x
  small : {g | len g ≤ 1}.Finite
  prev {x} : x ≠ 1 → ∃ a y, x = a * y ∧ len a ≤ 1 ∧ len y + 1 = len x

namespace Gauge

variable {G H : Type*} [Group G] [Group H]
open scoped Pointwise


instance [Group.FG G] : Nonempty (Gauge G) := by
  obtain ⟨S,gen,fin⟩ := Group.fg_iff.mp (inferInstance : Group.FG G)
  let T := S ∪ S⁻¹
  have one : 1 ∈ T ^ (0:ℕ) := by simp
  have mul {x y m n} (hx : x ∈ T ^ (m:ℕ)) (hy : y ∈ T ^ (n:ℕ)) :
      x*y ∈ T^(m+n) := by rw [pow_add]; exact Set.mul_mem_mul hx hy
  have inv {x n} (hx : x ∈ T ^ (n:ℕ)) : x⁻¹ ∈ T ^ n := by
    have eq : T⁻¹ = T := by ext; simp [T,or_comm]
    rw [← eq,inv_pow]
    simpa using hx
  have ex (x : G) : ∃ n : ℕ, x ∈ T^n := by
    have hx : x ∈ Subgroup.closure S := gen.symm ▸ Subgroup.mem_top x
    induction hx using Subgroup.closure_induction with
    | mem x hx => exact ⟨1, by rw [pow_one]; exact .inl hx⟩
    | one => exact ⟨0,one⟩
    | mul _ _ _ _ h k => exact ⟨_,mul h.choose_spec k.choose_spec⟩
    | inv _ _ h => exact ⟨_,inv h.choose_spec⟩
  let l (x) := sInf {n : ℕ | x ∈ T^n}
  have ok x : x ∈ T^(l x) := Nat.sInf_mem (s:= {n : ℕ | x ∈ T^n}) (ex x)
  have le {x n} (hx : x ∈ T ^ (n:ℕ)) : l x ≤ n := Nat.sInf_le hx
  have lm x y := le (mul (ok x) (ok y))
  have li x := le (inv (ok x))
  refine ⟨l,Nat.eq_zero_of_le_zero (le one),lm,
    fun x => (li x).antisymm (by simpa using li x⁻¹),?_,?_⟩
  · refine ((fin.union fin.inv).insert 1).subset ?_
    intro x (hx : l x ≤ 1)
    have hx' := ok x
    interval_cases l x
    · simp at hx'; simp [hx']
    · exact .inr (by simpa only [pow_one] using hx')
  · intro x ne
    have hx := ok x
    generalize eq : l x = n at hx
    cases n with
    | zero => simp [ne] at hx
    | succ n =>
      rw [pow_succ'] at hx
      obtain ⟨a,ha,y,hy,rfl⟩ := Set.mem_mul.mp hx
      have h1 : l a ≤ 1 := le (by simpa)
      exact ⟨a,y,rfl,h1,by have := lm a y; have := le hy; omega⟩

variable (L : Gauge G)

lemma len_card [Finite G] (x : G) : L.len x < Nat.card G := by
  have surj (n) (hn : n ≤ L.len x) : ∃ y, L.len y = n := by
    induction hn using Nat.decreasingInduction with
    | self => exact ⟨_,rfl⟩
    | of_succ n _ h =>
      obtain ⟨y,hy⟩ := h
      obtain ⟨_,z,-,-,hz⟩ := L.prev (show y ≠ 1 by rintro rfl; rw [L.one] at hy; omega)
      exact ⟨z,by omega⟩
  choose f hf using fun i : Fin (L.len x + 1) => surj i (by omega)
  simpa [Nat.add_one_le_iff] using Nat.card_le_card_of_injective f
    (fun i j eq => Fin.ext (by rw [← hf,← hf,eq]))

section
variable {φ : G →* H}

/-- Induced quotient gauge. -/
lemma exists_map (h : Function.Surjective φ) :
    ∃ M : Gauge H,
      (∀ x, M.len (φ x) ≤ L.len x) ∧
        ∀ y, ∃ x, φ x = y ∧ L.len x = M.len y := by
  let l (y) := sInf {n | ∃ x, φ x = y ∧ L.len x = n}
  have lift y : ∃ x, φ x = y ∧ L.len x = l y :=
    Nat.sInf_mem (s:={n | ∃ x, φ x = y ∧ L.len x = n})
      ⟨_,(h y).choose,(h y).choose_spec,rfl⟩
  have le x : l (φ x) ≤ L.len x := Nat.sInf_le ⟨x,rfl,rfl⟩
  have mul x y : l (x*y) ≤ l x + l y := by
    obtain ⟨a,rfl,ha⟩ := lift x
    obtain ⟨b,rfl,hb⟩ := lift y
    rw [← ha,← hb,← map_mul]
    exact (le _).trans (L.mul ..)
  have inv x : l x⁻¹ ≤ l x := by
    obtain ⟨a,rfl,ha⟩ := lift x
    rw [← ha,← L.inv,← map_inv]; exact le _
  refine ⟨⟨l,by simpa [L.one] using le 1,mul,
    fun x => (inv x).antisymm (by simpa using inv x⁻¹),?_,?_⟩,le,lift⟩
  · refine (L.small.image φ).subset fun x hx => ?_
    obtain ⟨a,rfl,ha⟩ := lift x
    exact ⟨a,ha.trans_le hx,rfl⟩
  · intro x ne
    obtain ⟨g,rfl,hg⟩ := lift x
    obtain ⟨a,y,rfl,ha,hy⟩ := L.prev (show g ≠ 1 by rintro rfl; exact ne (map_one _))
    refine ⟨_,_,map_mul φ a y,(le _).trans ha,?_⟩
    have m := mul (φ a) (φ y)
    rw [← map_mul] at m
    have := le a; have := le y; omega

def map (h : Function.Surjective φ) : Gauge H := (L.exists_map h).choose

lemma map_le (h : Function.Surjective φ) (x) : (L.map h).len (φ x) ≤ L.len x :=
  (L.exists_map h).choose_spec.1 x

def rep (h : Function.Surjective φ) (y : H) : G :=
  ((L.exists_map h).choose_spec.2 y).choose

@[simp] lemma apply_rep (h : Function.Surjective φ) (y) : φ (L.rep h y) = y :=
  ((L.exists_map h).choose_spec.2 y).choose_spec.1

lemma len_rep (h : Function.Surjective φ) (y) : L.len (L.rep h y) = (L.map h).len y :=
  ((L.exists_map h).choose_spec.2 y).choose_spec.2

end

abbrev size (x : G) : ℝ := L.len x

lemma slow_of_diff {V : Type*} [SeminormedAddCommGroup V] {f : G → V}
    (h : ∀ a : G, L.len a ≤ 1 → Slow L.size (fun x => ‖f (a*x) - f x‖)) :
    Slow L.size (fun x => ‖f x‖) := by
  let : Finite {a // L.len a ≤ 1} := L.small
  obtain ⟨n,hn⟩ := Slow.uniform (fun a : {a // L.len a ≤ 1} => h a a.2)
  have bound x : ‖f x‖ ≤ ‖f 1‖ + L.size x * max 2 (L.size x)^n := by
    induction x using (measure L.len).wf.induction with
    | h x ih =>
      by_cases e : x = 1
      · simp [e,size,L.one]
      obtain ⟨a,y,rfl,ha,hy⟩ := L.prev e
      have he : L.size y + 1 = L.size (a*y) := by exact_mod_cast hy
      calc
        _ ≤ ‖f (a*y)-f y‖ + ‖f y‖ := norm_le_norm_sub_add _ _
        _ ≤ _ := by
          refine (add_le_add (hn ⟨a,ha⟩ y) (ih y (show L.len y < _ by omega))).trans ?_
          rw [← he]
          have h0 : 0 ≤ L.size y := by unfold size; positivity
          calc
            _ = ‖f 1‖ + (L.size y+1) * max 2 (L.size y)^n := by ring
            _ ≤ _ := by gcongr; linarith
  exact ((Slow.const _).add (Slow.self.mul (Slow.height.pow (fun _ => by positivity) n)
    (fun _ => by positivity))).mono bound

end Gauge

variable {X : Type} [TopologicalSpace X] {a b : X} (L : Gauge (Loop a))

lemma Order.slow {V : Type*} [SeminormedAddCommGroup V] {n} {f : Arc a b → V}
    (h : Order n f) (p : Arc a b) : Slow L.size (fun x => ‖f (x • p)‖) := by
  induction n generalizing f with
  | zero =>
    simp_rw [order_zero.mp h]
    exact Slow.const _
  | succ n ih =>
    refine L.slow_of_diff (fun g _ => ?_)
    simp_rw [mul_smul]
    exact ih ((order_succ _).mp h (Loop.arc g))

lemma modest_cls (d : ℕ) (p : Arc a b) :
    Modest L.size (fun x => cls ℂ d (x • p)) :=
  fun l => ((order_cls ℂ d).post l).slow L p

lemma modest_arc (d : ℕ) : Modest L.size (fun x => cls ℂ d (Loop.arc x)) :=
  (modest_cls L d (.refl a)).congr fun x =>
    congrArg (cls ℂ d) (Path.Homotopic.Quotient.trans_refl (Loop.arc x))


lemma slow_arc_int {d : ℕ} (l : Module.Dual ℤ (P ℤ d a a)) :
    Slow L.size (fun x => ‖l (cls ℤ d (Loop.arc x))‖) := by
  simpa only [smul_def, Path.Homotopic.Quotient.trans_refl] using ((order_cls ℤ d).post l).slow L (.refl a)


/-- The modulus distinguishes integral images on a short word ball. -/
def Separates (d m : ℕ) (r : ℝ) : Prop :=
  ∀ x, L.size x ≤ r → ∀ y, L.size y ≤ r →
    img (ZMod m) d (Loop.arc x) = img (ZMod m) d (Loop.arc y) →
    cls ℤ d (Loop.arc x) = cls ℤ d (Loop.arc y)

lemma coord_dvd {d m : ℕ} (l : Module.Dual ℤ (P ℤ d a b)) {p q : Arc a b}
    (h : img (ZMod m) d p = img (ZMod m) d q) :
    (m : ℤ) ∣ l (cls ℤ d p) - l (cls ℤ d q) := by
  rw [Image.ext_iff,img_val,img_val] at h
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,sub_eq_zero]
  simpa using congrArg (lift (ZMod m) d _ (((order_cls ℤ d).post l).post
    (Int.castRingHom (ZMod m)))) h


lemma separates_poly (d : ℕ) [Group.FG (Loop a)] [Module.Free ℤ (P ℤ d a a)] :
    ∃ k : ℕ, ∀ (m : ℕ) (r : ℝ), 2 * max 2 r ^ k < m → Separates L d m r := by
  let B := Module.Free.chooseBasis ℤ (P ℤ d a a)
  obtain ⟨k,hk⟩ := Slow.uniform (fun i => slow_arc_int L (B.coord i))
  refine ⟨k,fun m r h x hx y hy e => B.ext_elem (fun i => ?_)⟩
  apply sub_eq_zero.mp
  refine Int.eq_zero_of_abs_lt_dvd (coord_dvd (B.coord i) e) ?_
  have k' (z) (hz : L.size z ≤ r) :
      ‖B.coord i (cls ℤ d (Loop.arc z))‖ ≤ max 2 r ^ k :=
    (hk i z).trans (by gcongr)
  rw [two_mul] at h
  have b := (norm_sub_le ..).trans_lt ((add_le_add (k' x hx) (k' y hy)).trans_lt h)
  rw [Int.norm_eq_abs] at b
  exact_mod_cast b


lemma Separates.complex {d m : ℕ} {r} (h : Separates L d m r)
    {x y} (hx : L.size x ≤ r) (hy : L.size y ≤ r)
    (e : img (ZMod m) d (Loop.arc x) = img (ZMod m) d (Loop.arc y)) :
    cls ℂ d (Loop.arc x) = cls ℂ d (Loop.arc y) := by
  simpa using congrArg (extend ℂ) (h x hx y hy e)

lemma Separates.representatives {d m : ℕ} {r} (h : Separates L d m r) :
    ∃ f : Image (ZMod m) d a a → Loop a, ∀ x, L.size x ≤ r →
      cls ℂ d (Loop.arc x) = cls ℂ d (Loop.arc (f (img (ZMod m) d (Loop.arc x)))) := by
  have hs : Function.Surjective (Image.loop (a:=a) (d:=d) (R:=ZMod m)) := Image.loop_surj
  refine ⟨L.rep hs, fun x hx => h.complex L hx ?_ (L.apply_rep hs _).symm⟩
  refine le_trans ?_ hx
  unfold Gauge.size
  rw [Gauge.len_rep, Nat.cast_le]
  exact L.map_le hs x

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath
