module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Projects.SpotPoint
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Interpolating on spot points
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

namespace NA

variable {I X : Type*} [SeminormedAddCommGroup X] [IsUltrametricDist X]
  {f : I → X} {s : Finset I} {r : ℝ}

lemma sum (hr : 0 ≤ r) (h : ∀ i ∈ s, ‖f i‖ ≤ r) : ‖∑ i ∈ s, f i‖ ≤ r :=
  Finset.sum_induction _ (fun x => ‖x‖ ≤ r) (fun _ _ => add) (by simpa) h

lemma sum_lt (hr : 0 < r) (h : ∀ i ∈ s, ‖f i‖ < r) : ‖∑ i ∈ s, f i‖ < r :=
  Finset.sum_induction _ (fun x => ‖x‖ < r) (fun _ _ => add_lt) (by simpa) h

end NA

open ProbeField

namespace Projects

variable {q : Nat.Primes} {L : Type} [CommRing L] [Algebra ℂ L]
  {s : L} {p : Projects s} {i j : Spot q}
  {K K' : Subfield (ProbeField q)} {h g : Move q}

open scoped Classical in
/-- Decomposable sum giving the identity relation. -/
structure Frame (p : Projects s) (q : Nat.Primes) where
  J : Type
  [finite : Fintype J]
  b : J → L
  c : J → L
  eqn {i : Spot q} (P Q : p.Point i) :
    ∑ j, P (b j) * Q (c j) = if P = Q then 1 else 0

attribute [instance] Frame.finite

section Existence
variable (p) (i)

private lemma span :
    Submodule.span (ProbeField q) (Set.range fun x : L × L => fun t : p.Point i × p.Point i =>
      t.1 x.1 * t.2 x.2) = ⊤ := by
  let f (t : p.Point i × p.Point i) : L × L →* ProbeField q := {
    toFun x := t.1 x.1 * t.2 x.2
    map_one' := by simp
    map_mul' _ _ := by simp only [Prod.fst_mul,Prod.snd_mul,map_mul]; exact mul_mul_mul_comm ..
  }
  have hf : Function.Injective f := by
    intro t u e
    exact Prod.ext (Point.ext fun a => by simpa [f] using DFunLike.congr_fun e (a,1))
      (Point.ext fun a => by simpa [f] using DFunLike.congr_fun e (1,a))
  exact span_flip_eq_top_iff_linearIndependent.mpr ((linearIndependent_monoidHom _ _).comp f hf)

open scoped Classical in
private lemma at_spot : ∃ (J : Type) (_ : Fintype J) (b c : J → L), ∀ P Q : p.Point i,
    ∑ j, P (b j) * Q (c j) = if P = Q then 1 else 0 := by
  let v (x : L × L) (t : p.Point i × p.Point i) := t.1 x.1 * t.2 x.2
  let delta (t : p.Point i × p.Point i) : ProbeField q := if t.1 = t.2 then 1 else 0
  obtain ⟨J,u,-,hs,hi⟩ := exists_linearIndependent' (ProbeField q) v
  have := hi.finite
  let := Fintype.ofFinite J
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun (ProbeField q)
      (v := v ∘ u) (x := delta)).mp (by rw [hs, p.span i]; trivial)
  have fixed (j) : a j ∈ F q := by
    refine Ambient.fixed (modestF q) (fun h hh => ?_)
    rw [← sub_eq_zero]
    refine Fintype.linearIndependent_iff.mp hi (fun j => h (a j) - a j) ?_ j
    simp only [sub_smul,Finset.sum_sub_distrib,ha,sub_eq_zero]
    funext ⟨P,Q⟩
    obtain ⟨P,rfl⟩ := (p.perm i hh).surjective P
    obtain ⟨Q,rfl⟩ := (p.perm i hh).surjective Q
    have e := congrArg h (congrFun ha (P,Q))
    simpa [v,delta,map_sum,p.perm_car i hh _ _,apply_ite h] using e
  choose r hr using fun j => i.of_F (fixed j)
  refine ⟨J,inferInstance,fun j => p.base (r j) * (u j).1, fun j => (u j).2,
    fun P Q => ?_⟩
  simpa [P.rat,hr,mul_assoc,v,delta] using congrFun ha (P,Q)

instance : Nonempty (p.Frame q) := by
  classical
  obtain ⟨J,_,b,c,e⟩ := p.at_spot (Spot.origin q)
  refine ⟨J,b,c,?_⟩
  intro k P Q
  obtain ⟨P,rfl⟩ := (p.shift k).surjective P
  obtain ⟨Q,rfl⟩ := (p.shift k).surjective Q
  simpa [map_sum,p.shift_car k _ _,apply_ite k.shift] using congrArg k.shift (e P Q)

end Existence

/-! ### Functions over subfields -/

/-- Equivariant function for the pointwise fixer. -/
def Over (K : Subfield (ProbeField q)) (u : p.Point i → ProbeField q) : Prop :=
  ∀ (h : Move q), Fixes K h → ∀ P Q, Carries h P Q → h (u P) = u Q

namespace Over

variable {u v : p.Point i → ProbeField q}

lemma mono (hu : Over K u) (le : K ≤ K') : Over K' u :=
  fun _ hh => hu _ (hh.mono le)

lemma const {x : ProbeField q} (hx : x ∈ K) : Over K (fun _ : p.Point i => x) :=
  fun _ hh _ _ _ => hh _ hx

lemma pt (a : L) : Over K (fun P : p.Point i => P a) :=
  fun _ _ _ _ c => c a

lemma captured (hu : Over K u) (P) : Captured K P (u P) :=
  fun _ hh => hu _ hh P P


lemma mul (hu : Over K u) (hv : Over K v) : Over K (fun P => u P * v P) :=
  fun _ h _ _ c => by rw [map_mul,hu _ h _ _ c,hv _ h _ _ c]

lemma div (hu : Over K u) (hv : Over K v) : Over K (fun P => u P / v P) :=
  fun _ h _ _ c => by rw [map_div₀,hu _ h _ _ c,hv _ h _ _ c]

lemma add (hu : Over K u) (hv : Over K v) : Over K (fun P => u P + v P) :=
  fun _ h _ _ c => by rw [map_add,hu _ h _ _ c,hv _ h _ _ c]

lemma sub (hu : Over K u) (hv : Over K v) : Over K (fun P => u P - v P) :=
  fun _ h _ _ c => by rw [map_sub,hu _ h _ _ c,hv _ h _ _ c]

lemma pow (hu : Over K u) (n : ℕ) : Over K (fun P => u P ^ n) :=
  fun _ h _ _ c => by rw [map_pow,hu _ h _ _ c]

lemma sum {I : Type} [Fintype I] {u : I → p.Point i → ProbeField q}
    (hu : ∀ j, Over K (u j)) : Over K (fun P => ∑ j, u j P) :=
  fun _ h _ _ c => (map_sum _ _ _).trans (Finset.sum_congr rfl fun _ _ => hu _ _ h _ _ c)

lemma choose (A : p.Point i → ProbeField q → Prop)
    (h : ∀ P : p.Point i, ∃ x, Captured K P x ∧
      ∀ g, Fixes K g → ∀ Q, Carries g P Q → A Q (g x)) :
    ∃ u, Over K u ∧ ∀ P, A P (u P) := by
  let e : Setoid (p.Point i) := ⟨Link K,fun _ => Link.refl,Link.symm,Link.trans⟩
  let rep P := (Quotient.mk e P).out
  choose x c hx using h
  choose g hg cg using fun P =>
    (show Link K (rep P) P from Quotient.exact (Quotient.out_eq (Quotient.mk e P)))
  exact ⟨fun P => g P (x (rep P)),fun f hf P Q d => by
    have he : rep P = rep Q := congrArg Quotient.out (Quotient.sound (s := e) ⟨_,hf,d⟩)
    beta_reduce
    rw [he]
    exact (c _).unique (hf.mul (hg P)) (d.mul (he ▸ cg P)) (hg Q) (cg Q),
    fun P => hx _ _ (hg P) _ (cg P)⟩

end Over

namespace Frame

variable (T : p.Frame q)

def expand (x : T.J → ProbeField q) (P : p.Point i) : ProbeField q :=
  ∑ n, x n * P (T.b n)

def coord (u : p.Point i → ProbeField q) (n : T.J) : ProbeField q :=
  ∑ P, u P * P (T.c n)

lemma expand_coord (u : p.Point i → ProbeField q) (P) :
    T.expand (T.coord u) P = u P := by
  classical
  simp only [expand,coord,Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ Q : p.Point i, u Q * (∑ n, P (T.b n) * Q (T.c n)) := by
      apply Finset.sum_congr rfl
      intro Q _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by rw [mul_assoc,mul_comm (Q _)]
    _ = _ := by simp [T.eqn]

lemma expand_sub (x y : T.J → ProbeField q) (P : p.Point i) :
    T.expand (x - y) P = T.expand x P - T.expand y P := by
  simp [expand, sub_mul, Finset.sum_sub_distrib]

lemma expand_add (x y : T.J → ProbeField q) (P : p.Point i) :
    T.expand (x + y) P = T.expand x P + T.expand y P := by
  simp [expand, add_mul, Finset.sum_add_distrib]

lemma coord_sub (u v : p.Point i → ProbeField q) (n) :
    T.coord (u - v) n = T.coord u n - T.coord v n := by
  simp [coord, sub_mul, Finset.sum_sub_distrib]

lemma over {x : T.J → ProbeField q} (hx : ∀ n, x n ∈ K) :
    Over K (T.expand (i := i) x) :=
  Over.sum (fun n => (Over.const (hx n)).mul (Over.pt _))

lemma coord_congr {u : p.Point i → ProbeField q} {v : p.Point j → ProbeField q}
    (e : p.Point i ≃ p.Point j) (he : ∀ P, Carries h P (e P))
    (hu : ∀ P, h (u P) = v (e P)) (n) :
    h (T.coord u n) = T.coord v n := by
  rw [coord,coord,map_sum]
  exact Fintype.sum_equiv e _ _ fun P => by rw [map_mul,hu,he P]

lemma coord_mem {u : p.Point i → ProbeField q}
    (hu : Over K u) (le : F q ≤ K) (m : Modest K) (n) :
    T.coord u n ∈ K :=
  Ambient.fixed m (fun _ h =>
    T.coord_congr _ (p.perm_car i (h.mono le))
      (fun P => hu _ h _ _ (p.perm_car i _ P)) _)

lemma expand_congr {x y : T.J → ProbeField q} (hx : ∀ n, h (x n) = y n)
    {P : p.Point i} {Q : p.Point j} (he : Carries h P Q) :
    h (T.expand x P) = T.expand y Q := by
  simp [expand,map_sum,hx,he _]

lemma expand_F {x : T.J → ProbeField q} (hx : ∀ n, x n ∈ F q) :
    ∃ a : L, ∀ P : p.Point i, T.expand x P = P a := by
  choose r hr using fun n => i.of_F (hx n)
  exact ⟨∑ n, p.base (r n) * T.b n, fun P => by simp [expand,P.rat,hr]⟩

structure Bound (C : ℝ) : Prop where
  one_le : 1 ≤ C
  b_le {i : Spot q} (P : p.Point i) (n) : ‖P (T.b n)‖ ≤ C
  c_le {i : Spot q} (P : p.Point i) (n) : ‖P (T.c n)‖ ≤ C

lemma bound_exists : ∃ C, T.Bound C := by
  let VS := {v : Widget q L | v.Gauss s}
  have : Finite VS := (p.finite_vertices q).to_subtype
  let f (x : VS × T.J) := max (x.1.val (T.b x.2)) (x.1.val (T.c x.2))
  obtain ⟨C,hC⟩ := (Set.finite_range f).bddAbove
  have h {i} (P : p.Point i) (n) :
      max ‖P (T.b n)‖ ‖P (T.c n)‖ ≤ max 1 C :=
    le_max_of_le_right (hC (Set.mem_range_self (f := f) (⟨_,P.gauss_s⟩,n)))
  exact ⟨_,le_max_left _ _,fun P n => (max_le_iff.mp (h P n)).1,
    fun P n => (max_le_iff.mp (h P n)).2⟩

namespace Bound

variable {T} {C r : ℝ}

lemma pos (hc : T.Bound C) : 0 < C := one_pos.trans_le hc.one_le

lemma expand (hc : T.Bound C) (hr : 0 ≤ r) {x : T.J → ProbeField q}
    (hx : ∀ n, ‖x n‖ ≤ r) (P : p.Point i) :
    ‖T.expand x P‖ ≤ r*C := by
  refine NA.sum (mul_nonneg hr hc.pos.le) (fun n _ => ?_)
  rw [norm_mul]
  exact mul_le_mul (hx n) (hc.b_le P n) (norm_nonneg _) hr

lemma expand_lt (hc : T.Bound C) (hr : 0 < r) {x : T.J → ProbeField q}
    (hx : ∀ n, ‖x n‖ < r) (P : p.Point i) :
    ‖T.expand x P‖ < r*C := by
  refine NA.sum_lt (mul_pos hr hc.pos) (fun n _ => ?_)
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left (hc.b_le P n) (norm_nonneg _)).trans_lt
    (mul_lt_mul_of_pos_right (hx n) hc.pos)

lemma coord (hc : T.Bound C) (hr : 0 ≤ r) {u : p.Point i → ProbeField q}
    (hu : ∀ P, ‖u P‖ ≤ r) (n) :
    ‖T.coord u n‖ ≤ r*C := by
  refine NA.sum (mul_nonneg hr hc.pos.le) (fun P _ => ?_)
  rw [norm_mul]
  exact mul_le_mul (hu P) (hc.c_le P n) (norm_nonneg _) hr

lemma approx (hc : T.Bound C) {ε : ℝ} (hε : 0 < ε)
    {u : p.Point i → ProbeField q} {x : T.J → ProbeField q}
    (h : ∀ n, ‖T.coord u n - x n‖ < ε/C) (P) :
    ‖u P - T.expand x P‖ < ε := by
  rw [← T.expand_coord u P,← T.expand_sub]
  exact (hc.expand_lt (div_pos hε hc.pos) h P).trans_eq
    (div_mul_cancel₀ _ hc.pos.ne')

end Bound
end Frame

lemma Over.approx_B {u : p.Point i → ProbeField q} (hu : Over (B q) u)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v, Over (E q) v ∧ ∀ P, ‖u P - v P‖ < ε := by
  obtain ⟨T⟩ := (inferInstance : Nonempty (p.Frame q))
  obtain ⟨C,hc⟩ := T.bound_exists
  choose x hx h using fun n => closure_approx _
    (T.coord_mem hu FB (rigidB q).modest n) (div_pos hε hc.pos)
  exact ⟨_,T.over hx,hc.approx hε h⟩

lemma Over.approx_G {u : p.Point i → ProbeField q} (hu : Over (G q) u)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a : L, ∀ P, ‖u P - P a‖ < ε := by
  obtain ⟨T⟩ := (inferInstance : Nonempty (p.Frame q))
  obtain ⟨C,hc⟩ := T.bound_exists
  choose x hx h using fun n => closure_approx _
    (T.coord_mem hu FG (rigidG q).modest n) (div_pos hε hc.pos)
  obtain ⟨a,ha⟩ := T.expand_F (i := i) hx
  exact ⟨a, fun P => ha P ▸ hc.approx hε h P⟩

variable (p)
include p

open Filter Topology in
/-- Weak approximation at the vertices. Targets specified by elements of L
allowed to depend on vertex. -/
lemma weak (a : (v : Widget q L) → v.Gauss s → L)
    (ε : (v : Widget q L) → v.Gauss s → ℝ)
    (hε : ∀ v h, 0 < ε v h) :
    ∃ b, ∀ v h, v (b - a v h) < ε v h := by
  let i := Spot.origin q
  let A (P : p.Point i) := a P.vert P.gauss_s
  have hu : Over (G q) (fun P => P (A P)) := by
    intro _ h P Q c
    have he : A P = A Q := by
      unfold A
      congr 1
      exact c.vert h.steady
    exact (c _).trans (congrArg Q he)
  have hd : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ P : p.Point i, δ < ε P.vert P.gauss_s :=
    eventually_all.mpr fun _ => (eventually_lt_nhds (hε _ _)).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ,hδ,d⟩ := ((show ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ from self_mem_nhdsWithin).and hd).exists
  obtain ⟨b,hb⟩ := hu.approx_G hδ
  refine ⟨b,fun v hv => ?_⟩
  obtain ⟨P,rfl⟩ := p.at_vertex i hv
  rw [Point.vert_apply,map_sub,norm_sub_rev]
  exact (hb P).trans (d P)

end Projects
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
