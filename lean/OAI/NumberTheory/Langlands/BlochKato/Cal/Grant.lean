module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Run

/-!
# Grants for fees

Additive upper bounds on sequences.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal
open Filter Topology

variable {I : Type}

/-- An additive allowance. Read as "having cost x is acceptable".
Favorable costs are small (or even negative). -/
structure Grant (p : Run I) where
  test : (I → ℝ) → Prop
  null : test (fun _ => 0)
  lower {x y} : test x → (∀ᶠ i in p.f, y i ≤ x i) → test y
  plus {x y} : test x → test y → test (fun i => x i + y i)

namespace Grant
variable {p : Run I} {C : Grant p} {x y : I → ℝ}

def Pays (C : Grant p) (x : I → ℝ) := C.test x

lemma Pays.zero : C.Pays (fun _ => 0) := C.null

lemma Pays.pay (h : C.Pays x) : (∀ᶠ i in p.f, y i ≤ x i) → C.Pays y := C.lower h

lemma Pays.add (hx : C.Pays x) (hy : C.Pays y) : C.Pays (fun i => x i + y i) := C.plus hx hy

lemma Pays.congr (hx : C.Pays x) (h : x =ᶠ[p.f] y) : C.Pays y :=
  hx.pay (h.mono fun _ e => e.ge)

lemma Pays.max (hx : C.Pays x) (hy : C.Pays y) : C.Pays (fun i => max (x i) (y i)) := by
  rcases p.U.ultra.eventually_or.mp (.of_forall fun i => le_total (x i) (y i)) with h|h
  · exact hy.pay (h.mono fun _ e => max_le e le_rfl)
  · exact hx.pay (h.mono fun _ e => max_le le_rfl e)

lemma Pays.times (hx : C.Pays x) (b : ℝ) (hb : 0 ≤ b := by positivity) :
    C.Pays (fun i => b * x i) := by
  have g (n : ℕ) : C.Pays (fun i => n * Max.max (x i) 0) := by
    induction n with
    | zero => simp; exact .zero
    | succ n ih =>
      exact (ih.add (hx.max .zero)).pay (.of_forall fun i => by simp [add_mul])
  obtain ⟨n,hn⟩ := exists_nat_gt b
  exact (g n).pay (.of_forall fun i =>
    (mul_le_mul_of_nonneg_left (le_max_left (x i) 0) hb).trans
      (mul_le_mul_of_nonneg_right hn.le (le_max_right _ _)))

lemma Pays.sum {J : Type*} {f : J → I → ℝ} {s : Finset J} (h : ∀ j ∈ s, C.Pays (f j)) :
    C.Pays (fun i => ∑ j ∈ s, f j i) := by
  simpa only [← Finset.sum_apply] using
    Finset.sum_induction f C.Pays (fun _ _ => Pays.add) Pays.zero h

lemma Pays.all {J : Type*} [Fintype J] {f : J → I → ℝ} (h : ∀ j, C.Pays (f j)) :
    C.Pays (fun i => ∑ j, f j i) := Pays.sum fun j _ => h j

instance : LE (Grant p) := ⟨fun C D => ∀ ⦃x⦄, C.Pays x → D.Pays x⟩

lemma Pays.weaken (hx : C.Pays x) {D : Grant p} (hd : C ≤ D) : D.Pays x := hd hx

/-- Create a grant by downward closure. -/
def fromCone (p : Run I) (P : (I → ℝ) → Prop) (zero : P (fun _ => 0))
    (add : ∀ {x y}, P x → P y → P (fun i => x i + y i)) : Grant p where
  test x := ∃ y, P y ∧ ∀ᶠ i in p.f, x i ≤ y i
  null := ⟨_,zero,.of_forall fun _ => le_rfl⟩
  lower := by
    rintro x y ⟨z,hz,h⟩ e
    exact ⟨z,hz,(e.and h).mono fun _ g => g.1.trans g.2⟩
  plus := by
    rintro x y ⟨_,a,b⟩ ⟨_,c,d⟩
    exact ⟨_,add a c,(b.and d).mono fun _ g => add_le_add g.1 g.2⟩

/-- At most negligible. -/
def small (p : Run I) (a) := fromCone p (p.N a) .zero Run.N.add

lemma pays_small {a} (hx : p.N a x) : (small p a).Pays x :=
  ⟨_,hx,.of_forall fun _ => le_rfl⟩

lemma Pays.n {a} (hx : (small p a).Pays x) (h : ∀ᶠ i in p.f, 0 ≤ x i) : p.N a x :=
  let ⟨_,hy,e⟩ := hx
  hy.lower (h.and e)

lemma small_le {a b} (h : a ≤ b) : small p b ≤ small p a :=
  fun _ ⟨y,hy,e⟩ => ⟨y,hy.weaken h,e⟩

def vanishing (p : Run I) := fromCone p (fun x => Tendsto x p.f (𝓝 0)) tendsto_const_nhds
  (by intro x y hx hy; simpa using hx.add hy)

lemma pays_vanishing (hx : Tendsto x p.f (𝓝 0)) : (vanishing p).Pays x :=
  ⟨_,hx,.of_forall fun _ => le_rfl⟩

lemma small_vanishing {a} : small p a ≤ vanishing p :=
  fun _ ⟨y,hy,e⟩ => ⟨y,hy.limit,e⟩

lemma Pays.limit (hx : (vanishing p).Pays x) (h : ∀ᶠ i in p.f, 0 ≤ x i) : Tendsto x p.f (𝓝 0) :=
  let ⟨_,hy,e⟩ := hx
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hy h e

def toLong (p : Run I) : Grant p where
  test x := (vanishing p).Pays (fun i => x i / long (p.k i))
  null := by simp only [zero_div]; exact .zero
  lower h g := h.pay (g.mono fun _ e => div_le_div_of_nonneg_right e (by unfold long; positivity))
  plus h g := by simpa only [add_div] using h.add g

lemma vanishing_long : vanishing p ≤ toLong p := by
  intro x h
  change (vanishing p).Pays _
  refine (h.max .zero).pay ?_
  filter_upwards [p.grows_long.eventually (eventually_ge_atTop 1)] with i hi
  exact div_le_of_le_mul₀ (by linarith) (le_max_right _ _) ((le_max_left _ _).trans
    (le_mul_of_one_le_right (le_max_right _ _) hi))
end Grant

end OAI.NumberTheory.Langlands.BlochKato.Cal
