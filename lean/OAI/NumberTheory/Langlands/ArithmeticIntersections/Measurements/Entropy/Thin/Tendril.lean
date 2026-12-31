module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Thin.Shell

/-!
# The local substitution

Hold box tendrils yᵢ at center; each lives on its cone
and has axial tag. When x has its wall:

* the sum-record at v gives the requested test;
* conversely the sum-record can be bought at upper cost;
* if the record of ∑ yᵢ at v is held, buy each yᵢ copy
at asking speed for just the lag.

Single request, single view; inequalities robust via Covers.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

namespace Thin
open PF Desk NumberField Filter
open scoped Topology
open Real (log)

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

variable [VerticalSystem] {V : Venue} {L M X : Type}
  [Finite L] [Finite M]

abbrev Tendrils (r : Request) (L : Type) := r.idx → L → 𝓞 r.P.F

variable {r : Request}

/-- Names omit the ambient request index. -/
def spiral (y : Tendrils r L) := ∑ᶠ i, y i

def weave (x : Signal r X) (e : L → X) (y : Tendrils r L) :=
  (x.y ∘ (x.π ∘ e)) + spiral y

omit [VerticalSystem] [Finite L] [Finite M] in
lemma spiral_comp (y : Tendrils r L) (f : M → L) :
    spiral y ∘ f = spiral (fun i => y i ∘ f) := by
  let := Fintype.ofFinite r.idx
  ext m
  simp [spiral,finsum_eq_sum_of_fintype, Finset.sum_apply]

variable [Nonempty L] [Nonempty M]

structure Thrives (w : View V) (s : Raster V L) (y : Tendrils r L) : Prop where
  box i : r.P.Box (y i) r.N
  typed i : w.Typed s (r.bin i).s (r.bin i).c (info (y i))
  tag i : w.Tag s r.P (r.bin i).s
    (r.a/(r.bin i).c.h) (r.b/(r.bin i).c.l) r.q (y i)


omit [VerticalSystem] [Finite L] [Nonempty L] in
lemma spiral_le (y : Tendrils r L) : info (spiral y) ≤ ⨆ i, info (y i) := by
  let := Fintype.ofFinite r.idx
  refine (info_le_iSup ..).mpr fun i j hij => ?_
  simp only [spiral,finsum_eq_sum_of_fintype, Finset.sum_apply]
  exact Finset.sum_congr rfl fun k _ => hij k

omit [VerticalSystem] [Finite L] [Nonempty L] in
lemma weave_eq (x : Signal r X) (e : L → X) (y : Tendrils r L) :
    info (x.π ∘ e) ⊔ info (weave x e y) =
    info (x.π ∘ e) ⊔ info (spiral y) := by
  refine le_antisymm
    (sup_le le_sup_left ((info_le_sup ..).mpr ?_))
    (sup_le le_sup_left ((info_le_sup ..).mpr ?_))
  · intro l l' h k
    exact congrArg₂ (· + · : 𝓞 r.P.F → _ → _) (congrArg x.y h) k
  · intro l l' h k
    exact add_left_cancel ((show x.y ((x.π ∘ e) l) + _ = x.y _ + _ from k).trans
      (congrArg (· + spiral y l') (congrArg x.y h).symm))

variable [SaveAPI]

open View

variable {E : Finset Nat.Primes} {w : View V} {s : Raster V L}
  {x : Signal r X} {e : L → X} {y : Tendrils r L} {t : ℝ}

namespace Thrives
variable (h : Thrives w s y)
include h


lemma more {u} (k : w.Free u s) : Thrives w u y :=
  ⟨h.box, fun i => (h.typed i).more k, fun i => (h.tag i).more k⟩

lemma along {u : Raster V M} (f : M → L) (k : w.Free u (s.pull f)) :
    Thrives w u (fun i => y i ∘ f) :=
  ⟨fun i => (h.box i).comp f, fun i => (h.typed i).along f k, fun i => (h.tag i).along f k⟩

omit [SaveAPI] in
lemma home : w.Home s (info (spiral y)) :=
  (Sees.iSup fun i => (h.typed i).home).mono (spiral_le y)

omit [SaveAPI] in
lemma woven (hx : w.Home s (info (x.π ∘ e))) : w.Home s (info (weave x e y)) :=
  (hx.sup h.home).mono ((le_sup_right).trans_eq (weave_eq ..))

lemma off :
    ∀ᵐ q ∂Λ Plane, ∀ i, q ∉ r.insideBin i → ∀ a d, w.Deep s a q d (y i) :=
  eventually_all.mpr fun i => (h.typed i).off

variable (v : r.Valid E)
include v

lemma band :
    ∀ᵐ q ∂Λ Plane, r.bandH q → ∀ i d, w.Deep s (w.beam r.P r.q) q d (y i) := by
  filter_upwards [h.off] with q hq b i d
  by_cases g : q ∈ r.insideBin i
  · exact (h.tag i).deep (v.bandV_in g b) d
  · exact hq i g _ _


/-- Record of the woven sum gives branch test. -/
lemma branch (hx : w.Home s (info (x.π ∘ e)))
    (site : w.Sees s (V.ap.site (t • r.v)) (info (weave x e y))) :
    w.Free s (still (chisel r.P r.q (x.π ∘ e) x.y (r.level t) 0)) := by
  rw [chisel_deep_iff (v.cheap _) hx]
  filter_upwards [h.band v] with q hq
  by_cases b : r.bandH q
  · rw [Request.level_in _ b]
    have k : w.Deep s (w.beam r.P r.q) q ⟪t • r.v,q⟫ (weave x e y) :=
      deep_site (h.woven hx) site
    unfold weave spiral at k
    simpa using k.sub (Deep.finsum fun i => hq b i _)
  · rw [Request.level_out _ b]
    exact deep_nonpos (hx.comp _) le_rfl

lemma shadow (ht : 0 ≤ t) (hx : w.Home s (info (x.π ∘ e)))
    (wall : ∀ u ∈ x.w, w.Sees s (V.ap.site (t • u)) (info (x.π ∘ e))) :
    ∀ᵐ q ∂Λ Plane, ¬ r.insideWedge q →
      ∀ a, w.Deep s a q ⟪t • r.v,q⟫ (weave x e y) := by
  filter_upwards [h.off,x.shadow] with q hq hxq g a
  obtain ⟨u,hu,k⟩ := hxq g
  apply View.Deep.add
  · apply (deep_site (hx.comp _) ((wall u hu).comp _)).weak
    rw [real_inner_smul_left,real_inner_smul_left]
    exact (mul_le_mul_of_nonneg_left k ht).trans (le_posPart _)
  · exact Deep.finsum fun i => hq i (fun b => g (v.bin_wedge b)) _ _


lemma upper (hp : w.p ∈ E)
    (wall : ∀ u ∈ x.w, w.Sees s (V.ap.site ((1:ℝ) • u)) (info (x.π ∘ e)))
    (test : w.Free s (still (chisel r.P r.q (x.π ∘ e) x.y (r.level 1) 0))) :
    w.Covers s (dot (V.ap.site ((1:ℝ) • r.v)) (info (weave x e y))) r.upper := by
  have hx : w.Home s (info (x.π ∘ e)) := by
    have k := wall _ x.origin; simp at k; exact k
  have eq : r.K + r.P.d * log (1 + Nat.card r.idx) =
      r.P.d * log (((1 + Nat.card r.idx) * r.N : ℕ) : ℝ) - r.q * log (r.b/r.a) := by
    have n := v.side
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one, Real.log_mul (by positivity) (by positivity)]
    unfold Request.K; ring
  rw [Request.upper, eq]
  apply save_box (h.woven hx) one_ne_zero v.a_pos v.lt.le (v.shell _)
    (Nat.mul_pos (by simp) v.side) (dvd_mul_of_dvd_right (v.dvd _ hp) _)
    ((x.box.comp (x.π ∘ e)).gather h.box) (v.debit_ink)
  rw [chisel_deep_iff (v.cheap _) hx] at test
  filter_upwards [test,h.shadow v (t := 1) zero_le_one hx wall,h.band v] with q tq sq bq _
  by_cases g : r.insideWedge q
  · refine ⟨Trim.full (h.woven hx) (by simpa using Request.pay_ink g),fun slab => ?_⟩
    have b := v.bandH_slab g slab
    rw [Request.level_in _ b] at tq
    exact tq.add (Deep.finsum fun i => bq b i _)
  · exact ⟨.ofDeep (sq g), fun _ => sq g _⟩


lemma chase (hp : w.p ∈ E) (ht : 0 ≤ t)
    (site : w.Sees s (V.ap.site (t • r.v)) (info (spiral y))) (i) :
    w.Covers s (dot (V.ap.site ((t*(r.bin i).A) • (r.bin i).s.axis)) (info (y i)))
      (t * r.run i) := by
  classical
  let := Fintype.ofFinite r.idx
  rw [Request.run,mul_left_comm]
  apply save_box (h.typed i).home one_ne_zero v.a_pos v.lt.le (v.shell _)
    v.side (v.dvd _ hp) (h.box i) ((v.debit_lag i).mul ht)
  filter_upwards [h.off,h.band v] with q hq bq _
  by_cases g : q ∈ r.insideBin i
  · refine ⟨⟨_,v.pay_lag ht g, fun a => ?_⟩,fun sl =>
      bq (v.bandH_slab (v.bin_wedge g) sl) i _⟩
    have k : w.Deep s a q ⟪t • r.v,q⟫ (spiral y) := deep_site h.home site
    rw [spiral,finsum_eq_sum_of_fintype,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at k
    rw [← add_sub_cancel_right (y i) (∑ j ∈ Finset.univ.erase i, y j)]
    exact k.sub (View.Deep.sum _ fun j hj => hq j
      (Set.disjoint_right.mp (v.apart_bin (Finset.mem_erase.mp hj).1) g) _ _)
  · exact ⟨.ofDeep (fun a => hq i g a _),fun _ => hq i g _ _⟩

end Thrives

end Thin

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
