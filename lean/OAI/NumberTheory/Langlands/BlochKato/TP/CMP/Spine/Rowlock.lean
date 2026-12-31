module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Dial
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Spine.Receiver
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Force
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Spine.Ship
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Stone

/-!
# Taking the excess to zero

Test a local Laurent discrepancy in a finite pin readout.
If a move kills a certain leaf-side discrepancy across an excess band,
it kills the test, by leaf propagation and root detection.
The cost of forcing the leaf condition tends to zero with the excess.
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

open Studio
open scoped DC

namespace Spine
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
variable {S : Stage K} (J : Spine S)
variable {M N O : Coef} {X Y T : Test}

variable {v : VPlace} {U V : Set PinPoint} {p q : Pin} {t u : ℝ}

/-- Pay to step deeper, with arbitrarily small budget. -/
lemma step_band (r : Radiance S) {z} (h : z ∈ J.air M X v t) {ε} (pos : 0 < ε) :
    ∃ u > t, S.E.Force ε (fun m => S.E.of m • z ∈ J.air M X v u) := by
  suffices ∀ d : Holes, d v = t → ∃ u > t, S.E.Force ε (fun m => S.E.of m • z ∈ J.air M X v u) from
    this (Finsupp.single v t) (by simp)
  rintro d rfl
  let c := logCard M * (X.bunch K).weight S.b * Pin.width (Pin.base v)
  let b := ε / max c 1
  have n : 0 < max c 1 := lt_max_of_lt_right zero_lt_one
  have g : 0 < b := div_pos pos n
  have tag := Port.tag (J.on M X).toOK d v b g.le
  rw [drip_single] at tag
  let w := b • Pin.base v
  have wn : 0 ≤ w := smul_nonneg g.le (Pin.base_nonneg v)
  let D := Hold (S.F M) (insert (tack K X.root w) (X.cut K)) X.root d
  have bd : S.E.length (D.cycles 0) ≤ ENNReal.ofReal ε := by
    rw [show S.E.length (D.cycles 0) = D.betti 0 from r.size ..,(r.solar M X d wn).2]
    apply ENNReal.ofReal_le_ofReal
    simp only [w,map_smul,smul_eq_mul]
    rw [mul_comm b,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (le_max_left c 1) g.le).trans (mul_div_cancel₀ _ n.ne').le
  let a : J.air M X v (d v) := ⟨z,h⟩
  let f : J.air M X v (d v) →ₗ[S.E.R] D.cycles 0 :=
    (J.port M X).raft.bandRead _ (J.stamp M X) d v (d v+b) ((S.F M).cut _ _ _)
  refine ⟨_,lt_add_of_pos_right _ g,(Point.Force.of_length pos.le bd (f a)).imp (fun m k =>
    ((J.on M X).bandRead_zero tag (S.E.of m • a)).mp ?_)⟩
  change f (S.E.of m • a) = 0
  rw [map_smul]
  exact k

lemma in_band (c : Checkers v U p) {z} (h : z ∈ J.bay M X v U t) :
    ∃ y ∈ J.air M X v t, z - y ∈ J.dark M X v U := by
  obtain ⟨b,n,k⟩ := Port.dark_split (J.on M X) (J.tight M X) c z
  exact ⟨z-b,Port.bay_compl (J.on ..) (J.tight ..) ⟨Submodule.sub_mem _ h
    (J.bay_dark _ _ _ _ _ n), J.bay_dark _ _ _ _ _ k⟩,by simpa⟩

lemma bay_act (f : M →+ N) (c : Checkers v U p) {z} (h : z ∈ J.bay M X v U t) :
    (J.act f X).loc v z ∈ J.bay N X v U t := by
  obtain ⟨y,n,k⟩ := J.in_band c h
  rw [← sub_add_cancel z y,map_add]
  exact Submodule.add_mem _ (J.bay_dark _ _ _ _ _ (J.dark_act f X k))
    ((J.port N X).tail_bay _ _ (J.act_tail f X v t n))

lemma step_bay (r : Radiance S) (c : Checkers v U p)
    {z} (h : z ∈ J.bay M X v U t) {ε} (pos : 0 < ε) :
    ∃ u > t, S.E.Force ε (fun m => S.E.of m • z ∈ J.bay M X v U u) := by
  obtain ⟨y,n,k⟩ := J.in_band c h
  obtain ⟨u,d,g⟩ := J.step_band r n pos
  rw [← sub_add_cancel z y]
  refine ⟨u,d,g.imp (fun m a => ?_)⟩
  rw [smul_add]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (J.bay_dark _ _ _ _ _ k))
    ((J.port M X).tail_bay _ _ a)

private lemma cost_zero {E : Point} {p : E.M → Prop}
    (h : ∀ ε : ℝ, 0 < ε → E.Force ε p) : E.Force 0 p := by
  refine ⟨le_rfl,?_⟩
  by_contra! k
  obtain ⟨d,n,f⟩ := exists_between k
  have fin := ne_top_of_lt (f.trans_le le_top)
  have pos : 0 < d := by simpa using n
  exact f.not_ge ((h d.toReal (ENNReal.toReal_pos pos.ne' fin)).2.trans
    (ENNReal.ofReal_toReal fin).le)

lemma bay_reflect (r : Radiance S) (c : Checkers v U p) (n : 0 ≤ t)
    {y} (l : y ∈ J.lit M X v) (h : S.E.Force 0 (fun m => S.E.of m • y ∈ J.bay M X v U t)) :
    y ∈ J.bay M X v U t := by
  let z : J.lit M X v := ⟨y,l⟩
  have g : S.E.Force 0 (fun m => m • J.listen c n M X z ∈ ({0} : Set _)) :=
    h.imp fun m a => by
      have e := (J.listen_zero c n (S.E.of m • z)).mpr a
      rw [map_smul _ (S.E.of m)] at e
      exact e
  exact (J.listen_zero c n z).mp (g.reflect
    (r.solid M (X.sunlit (smul_nonneg n c.nonneg)) _)
    (Point.compact_singleton (fun _ => smul_zero _)))

variable {j : ℕ}

/-- Root detection after widening to an edge. -/
lemma root_detect (r : Radiance S)
    (a : X ≤ Y) (nil : Y.cut K = ∅) (root : X.root = Y.root)
    (edge : X.leaves = {j}) (wide : S.b j ≤ (X.edge K j).mass)
    (c : Checkers v U p) (n : 0 ≤ t)
    {y} (l : y ∈ J.lit M Y v)
    (hit : (J.thin M a).loc v y ∈ J.bay M X v U t) :
    y ∈ J.bay M Y v U t := by
  let z : J.lit M Y v := ⟨y,l⟩
  obtain ⟨h,-,m⟩ := J.line_exists t z.property
  obtain ⟨x,rfl⟩ := (S.F M).rf_surj _ _ h
  have mx : J.Line t (((S.F M).rf _ _).f x) ((J.thin M a).loc v y) := by
    have e := (J.sync_plain M a).matched (J.on ..) (J.on ..)
      ((J.fare_plain M a).same (J.root _ _) rfl root.symm v t) m
    rw [J.fits_plain M a .zero _] at e
    exact e
  let b := tack K Y.root (t • p)
  let k := insert b (Y.cut K)
  have arbor : Arbor k {Y.root} {Y.root} := by
    rw [show k = insert b ∅ from by rw [← nil]]
    exact (Arbor.nil (u:=∅)).dot (by simp) (smul_nonneg n c.nonneg)
  have ne : j ≠ Y.root :=
    root ▸ (Finset.mem_erase.mp (show j ∈ X.leaves from by simp [edge])).1
  let d := seam j Y.root (X.edge K j) (P:=Pole K)
  have mo : (S.F M).Monic k d :=
    arbor.mono_arc (r.loom M).reg (by simp) (by simpa) (X.bud K j)
  have sp : ((S.F M).slot k (0 - d)).Van 0 := by
    apply Clear.spectator r.toPrimed M arbor (i:=j) (by simpa)
    rw [Bed.w_sub]
    simp [d,S.bed.shift_seam ne,ne.symm]
    exact wide
  apply (J.listen_zero c n z).mp
  apply Clear.h_zero_inj (mo.short 0) ((r.loom M).pos.slot _ _) sp
  apply Subtype.ext
  rw [map_zero]
  change ((S.F M).cut k d 0).f (J.listen c n M Y z).val = 0
  rw [J.hears_line c n z m]
  change ((S.F M).rf (insert d k) 0).f x = 0
  rw [show insert d k = insert (tack K X.root (t • p)) (X.cut K) from by
    unfold k
    rw [nil]
    simp [Test.cut,edge,d,b,root,Set.pair_comm]]
  exact (J.bay_line c n mx).mp hit

/-- Transport test. `Y` center vertex, `T` leaf vertex.
One may choose a different connecting arc for each excess. -/
theorem rowlock (r : Radiance S) (nil : Y.cut K = ∅)
    (c : Checkers v U p) (d : Checkers v V q) (n : 0 ≤ t)
    {y z} (l : y ∈ J.lit M Y v) (w : z ∈ J.lit M T v) (g : z ∈ J.bay M T v V u)
    (lift : ∀ u' > u, ∃ X : Test, X.root = Y.root ∧ X.leaves = {T.root} ∧
      S.b T.root ≤ (X.edge K T.root).mass ∧
      (J.port M X).Gain (tack K T.root (u' • q) - tack K X.root (t • p)) ∧
      ∃ (a : X ≤ Y) (b : X ≤ T), (J.thin M a).loc v y = (J.thin M b).loc v z) :
    y ∈ J.bay M Y v U t := by
  apply J.bay_reflect r c n l
  apply cost_zero
  intro ε pos
  obtain ⟨u',e,h⟩ := J.step_bay r d g pos
  obtain ⟨X,root,edge,wide,pay,a,b,eq⟩ := lift _ e
  refine h.imp fun m k =>
    J.root_detect r a nil root edge wide c n (Submodule.smul_mem _ _ l) ?_
  rw [map_smul,eq,← map_smul]
  simpa using J.ship_bay b d c (d:=0) (e:=0)
    (by simpa using Port.gain_zero (J.port M X))
    pay (Submodule.smul_mem _ (S.E.of m) w) (by simpa)

end Spine
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
