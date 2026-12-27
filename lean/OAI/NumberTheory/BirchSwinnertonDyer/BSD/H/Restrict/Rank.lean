module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Microscope
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.UL

/-!
# Weighted ultralimit

Given a sequence of bounded length lattices with scaled ranks
bounded, form the ultralimit. We also allow component lattices
aggregating sectors, so we work directly with the valuation.

The ultrafilter will be countably incomplete, so we have saturation
for completeness and for closed cost bounds on the limit lattice.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set Filter Topology

namespace BSD.H.Restrict
open SharedCat

/-! ### Faithful quotient of a monotone valuation -/

private theorem factor {L : Type} [Lattice L] [BoundedOrder L]
    (s : L → ℝ) (sb : s ⊥ = 0) (sm : Monotone s)
    (sv : ∀ x y, s (x ⊓ y) + s (x ⊔ y) = s x + s y) :
    ∃ (T : Type) (_ : Lattice T) (_ : BoundedOrder T)
      (_ : MetricSpace T) (_ : LengthLattice T)
      (q : BoundedLatticeHom L T),
      Function.Surjective q ∧ ∀ x, size (q x) = s x := by
  let R (x y : L) := s x ≤ s (x ⊓ y)
  have mono {x y} (h : R x y) : s x ≤ s y := le_trans h (sm inf_le_right)
  have ofle {x y : L} (h : x ≤ y) : R x y := by simp [R,inf_eq_left.mpr h]
  have dual {x y} : R x y ↔ s (x ⊔ y) ≤ s y := by
    unfold R; constructor <;> intro h <;> linarith only [h,sv x y]

  have left {x y z : L} (h : x ≤ y) (k : R y z) : R x z :=
    dual.mpr ((sm (sup_le_sup h le_rfl)).trans (dual.mp k))
  have right {x y z : L} (h : R x y) (k : y ≤ z) : R x z :=
    le_trans h (sm (inf_le_inf le_rfl k))
  have trans {x y z} (h : R x y) (k : R y z) : R x z :=
    le_trans h (le_trans (left inf_le_right k)
      (sm (inf_le_inf inf_le_left le_rfl)))
  have meet {x y z} (h : R x y) (k : R x z) : R x (y ⊓ z) := by
    unfold R
    rw [← inf_assoc]
    exact le_trans h (left inf_le_left k)
  have join {x y z} (h : R x z) (k : R y z) : R (x ⊔ y) z := by
    rw [dual,sup_assoc]
    exact le_trans (dual.mp (right h le_sup_right)) (dual.mp k)
  let A (x : L) := {z | R z x}
  let T := range A
  let q (x : L) : T := ⟨A x,x,rfl⟩
  let p (a : T) := a.2.choose
  have qp (a : T) : q (p a) = a := Subtype.ext a.2.choose_spec
  have qle {x y} : q x ≤ q y ↔ R x y :=
    ⟨fun h => h (ofle le_rfl),fun h _ k => trans k h⟩
  have qmono : Monotone q := fun _ _ h => qle.mpr (ofle h)
  have qmeet {a : T} {x y} (hx : a ≤ q x) (hy : a ≤ q y) : a ≤ q (x ⊓ y) := by
    rw [← qp a,qle] at hx hy ⊢
    exact meet hx hy
  have qjoin {a : T} {x y} (hx : q x ≤ a) (hy : q y ≤ a) : q (x ⊔ y) ≤ a := by
    rw [← qp a,qle] at hx hy ⊢
    exact join hx hy
  let : Lattice T := {
    (inferInstance : PartialOrder T) with
    inf := fun a b => q (p a ⊓ p b)
    sup := fun a b => q (p a ⊔ p b)
    inf_le_left := fun a _ => le_trans (qmono inf_le_left) (qp a).le
    inf_le_right := fun _ b => le_trans (qmono inf_le_right) (qp b).le
    le_sup_left := fun a _ => le_trans (qp a).ge (qmono le_sup_left)
    le_sup_right := fun _ b => le_trans (qp b).ge (qmono le_sup_right)
    le_inf := fun a b c h k => qmeet (h.trans (qp b).ge) (k.trans (qp c).ge)
    sup_le := fun a b _ h k => qjoin (le_trans (qp a).le h) (le_trans (qp b).le k) }
  let : BoundedOrder T := {
    bot := q ⊥
    top := q ⊤
    bot_le := fun a => le_trans (qmono bot_le) (qp a).le
    le_top := fun a => le_trans (qp a).ge (qmono le_top) }
  have sq (x) : s (p (q x)) = s x :=
    le_antisymm (mono (qle.mp (qp _).le)) (mono (qle.mp (qp _).ge))
  have hs : IsSize (fun a => s (p a)) := by
    refine ⟨(sq _).trans sb, ?_, ?_⟩
    · intro a b h
      rw [← qp a, ← qp b] at h
      have h₁ := qle.mp h.le
      have h₂ : ¬ R (p b) (p a) := mt qle.mpr h.not_ge
      unfold R at h₂
      rw [inf_comm] at h₂
      exact lt_of_le_of_lt h₁ (not_le.mp h₂)
    · intro a b
      exact (congrArg₂ (· + ·) (sq _) (sq _)).trans (sv ..)
  let Q : BoundedLatticeHom L T := {
    toFun := q
    map_inf' := fun _ _ => le_antisymm (le_inf (qmono inf_le_left) (qmono inf_le_right))
      (qmeet inf_le_left inf_le_right)
    map_sup' := fun _ _ => le_antisymm (qjoin le_sup_left le_sup_right)
      (sup_le (qmono le_sup_left) (qmono le_sup_right))
    map_bot' := rfl
    map_top' := rfl }
  exact ⟨T,_,_,hs.metricSpace, hs.lengthLattice,Q, fun a => ⟨_,qp a⟩,sq⟩

variable {I : Type}

private theorem diagonal {l : Filter I} {N : I → ℕ} (hl : Tendsto N l atTop)
    {P : ℕ → I → Prop} (hp : ∀ k, ∀ᶠ n in l, P k n) :
    ∃ f, Tendsto f l atTop ∧ ∀ᶠ n in l, P (f n) n := by
  classical
  let f n := Nat.findGreatest (fun k => P k n) (N n)
  refine ⟨f,tendsto_atTop.mpr fun k => ?_,?_⟩
  · filter_upwards [hp k, hl.eventually (eventually_ge_atTop k)] with n hn hkn
    exact Nat.le_findGreatest hkn hn
  · filter_upwards [hp 0] with n hn
    exact Nat.findGreatest_spec (P := fun k => P k n) (Nat.zero_le (N n)) hn

public section
variable {v : Ultrafilter I}

lemma ul_bdd {g : I → ℝ} {a b : ℝ} (h : ∀ᶠ n in v, g n ∈ Icc a b) :
    ∃ r, Tendsto g ↑v (𝓝 r) :=
  let ⟨r,_,hr⟩ := isCompact_Icc.ultrafilter_le_nhds (v.map g)
    (le_principal_iff.mpr h)
  ⟨r,hr⟩

section
variable {L : I → Type} [∀ i, Lattice (L i)] [∀ i, BoundedOrder (L i)]

structure Pool (v : Ultrafilter I) (s : ∀ i, L i → ℝ) where
  T : Type
  [lat : CompleteLattice T]
  [met : MetricSpace T]
  [len : LengthLattice T]
  [complete : CompleteSpace T]
  q : BoundedLatticeHom (∀ i, L i) T
  surj : Function.Surjective q
  size_limit : ∀ x, Tendsto (fun i => s i (x i)) ↑v (𝓝 (size (q x)))

attribute [instance] Pool.lat Pool.met Pool.len Pool.complete

variable {s : ∀ i, L i → ℝ}

lemma Pool.congr (P : Pool v s) {x y} (h : ∀ᶠ i in v, x i = y i) : P.q x = P.q y := by
  suffices dist (P.q x) (P.q y) = 0 by exact dist_eq_zero.mp this
  rw [LengthLattice.dist_eq,← SupHomClass.map_sup, ← InfHomClass.map_inf, sub_eq_zero]
  exact tendsto_nhds_unique (P.size_limit _) ((P.size_limit _).congr' (h.mono fun i hi => by simp [hi]))

lemma Pool.mono (P : Pool v s) {x y} (h : ∀ᶠ i in v, x i ≤ y i) : P.q x ≤ P.q y := by
  rw [← inf_eq_left,← InfHomClass.map_inf]
  exact P.congr (h.mono fun _ => inf_eq_left.mpr)

private lemma complete_aux {T : Type} [Lattice T] [BoundedOrder T] [MetricSpace T] [LengthLattice T]
    (q : BoundedLatticeHom (∀ i, L i) T)
    (hs : ∀ x, Tendsto (fun i => s i (x i)) ↑v (𝓝 (size (q x))))
    {N : I → ℕ} (hv : Tendsto N ↑v atTop) (hq : Function.Surjective q) :
    CompleteSpace T := by
  let ρ i a b := s i (a ⊔ b) - s i (a ⊓ b)
  have lim x y : Tendsto (fun i => ρ i (x i) (y i)) ↑v (𝓝 (dist (q x) (q y))) := by
    rw [LengthLattice.dist_eq,← SupHomClass.map_sup, ← InfHomClass.map_inf]
    exact (hs _).sub (hs _)
  apply Metric.complete_of_cauchySeq_tendsto
  intro f hf
  choose x hx using fun k => hq (f k)
  have hp (k : ℕ) : ∀ᶠ n in v, ∀ m ≤ k,
      ρ n (x m n) (x k n) ≤ dist (f m) (f k) + 1/(k+1:ℝ) := by
    refine (eventually_all_finite (finite_Iic k)).mpr (fun m _ => ?_)
    rw [← hx, ← hx]
    exact (lim _ _).eventually (ge_mem_nhds (lt_add_of_pos_right _ (by positivity)))
  obtain ⟨d,hd,he⟩ := diagonal hv hp
  let y (i : I) := x (d i) i
  refine ⟨q y, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hf (ε/3) (by positivity)
  filter_upwards [eventually_ge_atTop N] with m hm
  rw [← hx]
  suffices dist (q (x m)) (q y) ≤ ε/3 + ε/3 from this.trans_lt (by linarith only [hε])
  apply le_of_tendsto (lim _ _)
  filter_upwards [he,hd.eventually (eventually_ge_atTop m),
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hd).eventually
      (ge_mem_nhds (by positivity : 0 < ε/3))] with n he hn hε'
  exact (he m hn).trans (add_le_add (hN m hm _ (hm.trans hn)).le hε')

lemma pool {N : I → ℕ} (hv : Tendsto N ↑v atTop)
    {B : ℝ} (hb : ∀ᶠ i in v, s i ⊤ ≤ B)
    (bot : ∀ i, s i ⊥ = 0) (mono : ∀ i, Monotone (s i))
    (val_eq : ∀ i x y, s i (x ⊓ y) + s i (x ⊔ y) = s i x + s i y) :
    Nonempty (Pool v s) := by
  have hconv (x : ∀ i, L i) : ∃ r, Tendsto (fun i => s i (x i)) ↑v (𝓝 r) :=
    ul_bdd (a := 0) (hb.mono fun i hi => ⟨(bot i).ge.trans (mono i bot_le),
      (mono i le_top).trans hi⟩)
  choose σ hs using hconv
  have sb : σ ⊥ = 0 := tendsto_nhds_unique (hs _) (tendsto_const_nhds.congr fun i => (bot i).symm)
  have sm : Monotone σ := fun x y h =>
    le_of_tendsto_of_tendsto' (hs x) (hs y) fun i => mono i (h i)
  have sv (x y) : σ (x ⊓ y) + σ (x ⊔ y) = σ x + σ y := by
    apply tendsto_nhds_unique ((hs _).add (hs _))
    exact ((hs x).add (hs y)).congr fun i => (val_eq _ _ _).symm
  obtain ⟨T,_,_,_,_,q,hq,hsize⟩ := factor σ sb sm sv
  simp only [← hsize] at hs
  have := complete_aux q hs hv hq
  exact ⟨@Pool.mk _ _ _ _ _ _ T LengthLattice.completeLattice _ _ _ q hq hs⟩

end

namespace Microscope
variable {u : Ultrafilter ℕ} {p : Plate u}
  {Y : ℕ → Type} [∀ n, CompleteLattice (Y n)]
  [∀ n, MetricSpace (Y n)] [∀ n, LengthLattice (Y n)]
  (M : Microscope Y p)

structure Film extends Pool p.v (fun i (x : M.Piece i) => (M.row i).w * size x) where
  cofinal : ↑u ≤ (atTop : Filter ℕ)

theorem film (hu : ↑u ≤ (atTop : Filter ℕ)) {W : ℝ}
    (hr : Tendsto (fun i => (M.row i).rank) ↑p.v (𝓝 W)) :
    Nonempty M.Film := by
  refine Nonempty.map (fun P => ⟨P,hu⟩) (pool (p.tendsto.mono_right hu)
    (hr.eventually (ge_mem_nhds (lt_add_one _))) (fun i => by simp)
    (fun i _ _ h => mul_le_mul_of_nonneg_left (size_mono h) (M.row i).w_pos.le)
    (fun _ _ _ => by rw [← mul_add, ← mul_add, size_inf_add_size_sup]))

namespace Film
variable {M} (F : M.Film)

lemma dist_limit (x y) :
    Tendsto (fun i => (M.row i).w * dist (x i) (y i)) ↑p.v (𝓝 (dist (F.q x) (F.q y))) := by
  simp only [LengthLattice.dist_eq,mul_sub]
  rw [← SupHomClass.map_sup, ← InfHomClass.map_inf]
  exact (F.size_limit _).sub (F.size_limit _)

lemma mass : Tendsto (fun i => (M.row i).rank) ↑p.v (𝓝 (size (⊤ : F.T))) := by
  rw [← TopHomClass.map_top F.q]
  exact F.size_limit ⊤

/-- Witnessed cost bound on a film. -/
@[expose] def Good (k : ∀ n, Y n → WithTop ℝ) (X : F.T) (b : ℝ) : Prop :=
  ∃ x, F.q x = X ∧ M.CostLE k x b

variable {F} {k : ∀ n, Y n → WithTop ℝ}

lemma Good.mono {X b c} (h : F.Good k X b) (le : b ≤ c) : F.Good k X c :=
  let ⟨x,hx,r,hk,hr⟩ := h
  ⟨x,hx,r,hk,fun d hd => hr d (le.trans_lt hd)⟩

lemma Good.nonneg {X b} (h : F.Good k X b) (hk : ∀ n y, 0 ≤ k n y) : 0 ≤ b := by
  obtain ⟨x,_,r,hx,hr⟩ := h
  have h0 (i) : 0 ≤ r i := by
    have hi : 0 ≤ r i * (M.row i).Δ :=
      WithTop.coe_le_coe.mp (le_trans (hk _ _) (hx i))
    exact nonneg_of_mul_nonneg_left hi (M.row i).Δ_pos
  by_contra! hb
  obtain ⟨n,hn⟩ := (hr 0 hb).exists
  exact hn.not_ge (mul_nonneg (M.row n).w_pos.le (h0 n))

lemma Good.closed {X b}
    (h : ∀ ε : ℝ, 0 < ε → ∃ Z, dist Z X < ε ∧ F.Good k Z (b+ε/2)) :
    F.Good k X b := by
  obtain ⟨x,rfl⟩ := F.surj X
  let ε (m : ℕ) := 1/(m+1:ℝ)
  have hε (m) : 0 < ε m := by unfold ε; positivity
  have hp (m) :
      ∃ (z : ∀ i, M.Piece i) (r : p.I → ℝ),
        (∀ i, k (p.n i) (z i) ≤ ((r i * (M.row i).Δ : ℝ) : WithTop ℝ)) ∧
        ∀ᶠ i in p.v, (M.row i).w * dist (z i) (x i) < ε m ∧ (M.row i).w * r i < b + ε m := by
    obtain ⟨_,hd,z,rfl,r,hz,hr⟩ := h (ε m) (hε m)
    exact ⟨z,r,hz, ((F.dist_limit z x).eventually (gt_mem_nhds hd)).and
      (hr _ (by linarith only [hε m]))⟩
  choose z r hz hr using hp
  obtain ⟨d,hd,hp⟩ := diagonal (p.tendsto.mono_right F.cofinal) hr
  have ht : Tendsto (ε ∘ d) ↑p.v (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp hd
  refine ⟨fun i => z (d i) i, ?_, fun i => r (d i) i, fun i => hz _ i, ?_⟩
  · exact dist_le_zero.mp (le_of_tendsto_of_tendsto (F.dist_limit _ _) ht
      (hp.mono fun _ hn => hn.1.le))
  · intro c hc
    filter_upwards [hp, ht.eventually (gt_mem_nhds (sub_pos.mpr hc))] with n hn hd'
    exact hn.2.trans (lt_sub_iff_add_lt'.mp hd')

end Film
end Microscope
end
end BSD.H.Restrict

end OAI.NumberTheory.BirchSwinnertonDyer
