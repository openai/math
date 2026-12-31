module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clear
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Shade
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Benchmark
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Obs
import OAI.NumberTheory.Langlands.BlochKato.TP.LiftChain

/-!
# Completed tail readings: compactness and exact coefficients
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

open Studio
open scoped DC

open Function

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
variable {S : Stage K} (J : Spine S)
variable {M N O : Coef} {X Y T : Test}

structure Radiance (S : Stage K) : Prop extends S.Primed where
  power (M : Coef) : StarPower (S.F M) S.b (logCard M)

namespace Radiance

variable (r : Radiance S)
include r

lemma exact_nominal : S.nominal.Exact := by
  refine Spools.Vertical.exact_nominal _ (fun M => ?_) r.vertical
  exact (r.loom M).upper ∅ (by simpa using Clear.base_wide r.toPrimed) 1 (by simp)

variable {k : Set (Paint K)}

lemma shine (M) (h : Forest (shortRoad K) k) (d) :
    ((S.F M).slot k d).Polished :=
  r.toPrimed.perfect _ h.finite ((r.loom M).reg h) d

lemma nonneg (M k d) : ((S.F M).slot k d).Nonneg := (r.loom M).pos.slot _ _

lemma solid (M) (h : Forest (shortRoad K) k) (d) :
    S.E.Stone (((S.F M).slot k d).cycles 0) :=
  ((r.shine M h d).stone 0).of_bijective (S.E.equivar_linearMap _) (r.nonneg _ _ _).bij

lemma size (M k d) :
    S.E.length (((S.F M).slot k d).cycles 0) = ((S.F M).slot k d).betti 0 :=
  S.E.length_equiv (LinearEquiv.ofBijective _ (r.nonneg _ _ _).bij)

lemma scale : S.nominal.Scale where
  stone M := (r.polished M).stone _
  length M := by
    have h := r.invoice M (l:=.nil) trivial rfl (I:=∅) (by simp)
      (d:=0) (by simp) (Clear.free S _)
    have e : ((S.F M).slot ∅ 0).euler = logCard M := by
      simpa [Stage.k,logCard] using h
    rw [S.E.length_equiv (LinearEquiv.ofBijective _ (Clear.source_bij S M rfl)), r.size,
      ← e, DC.euler_of_single 0
        (Clear.white r.toPrimed M (Clear.base_wide r.toPrimed))]
    have fo : Forest (shortRoad K) ∅ := (Arbor.nil (u:=∅)).forest
    simp [ENNReal.ofReal_toReal ((r.shine M fo 0).finite 0)]

lemma ses (h : Forest (shortRoad K) k) (f : M →+ N) (g : N →+ O)
    (i : Injective f) (e : Exact f g) (u : Surjective g) {d}
    (p : ((S.F M).slot k d).Pure 0) :
    SES ((S.spools.slot f k d).cycles 0) ((S.spools.slot g k d).cycles 0) :=
  (DC.Short.ofSES (r.vertical.slot_ses f g i e u ((r.loom O).reg h) d)).ses_cycles
    0 (p _ (by decide))

lemma solar (M) (X : Test) (d) {p} (n : 0 ≤ p) :
    let Y := Hold (S.F M) (insert (tack K X.root p) (X.cut K)) X.root d
    Y.Pure 0 ∧ Y.betti 0 =
      ENNReal.ofReal (logCard M * (X.bunch K).weight S.b * Pin.width p) := by
  have h := (r.power M).tagged _ (X.closed ..) d p n
  unfold Bunch.tag at h
  rw [Test.twist,Test.out_empty,Finset.card_empty,Nat.cast_zero] at h
  exact h

end Radiance

lemma Test.sunlit (X : Test) {p} (n : 0 ≤ p) :
    Forest (shortRoad K) (insert (tack K X.root p) (X.cut K)) :=
  ((X.arbor K).dot (by simp [Fan.leaves]) n).forest

namespace Spine

abbrev paperSlot (M X d) := Hold (S.F M) (Test.cut K X) X.root d

abbrev edition (f : M →+ N) (X) (d) :
    paperSlot (S:=S) M X d ⟶d paperSlot (S:=S) N X d := S.spools.slot f _ _

theorem edition_over (f : M →+ N) (X) (d) :
    (J.port M X).raft.Over (J.port N X).raft (J.map f X) (d:=d) (d':=d) (edition f X d) :=
  ⟨J.fits_map f X (Pegs.drip X.rooted _).neg⟩

abbrev air (M X v t) := (J.fil M X).tail v t

def colorize (f : M →+ N) (X v t) : J.air M X v t →ₗ[S.E.R] J.air N X v t :=
  ((J.act f X).loc v).restrict (J.act_tail f X v t)

private abbrev Δ (v : VPlace) (n : ℕ) := (n : ℝ) • Pin.base v
private lemma delta (v n) : 0 ≤ Δ v n := smul_nonneg (Nat.cast_nonneg _) (Pin.base_nonneg _)

private lemma tag (M X) (d : Holes) (v n) :
    (J.port M X).raft.Tag d v (d v + (n:ℕ))
      ((S.F M).cut (X.cut K) (tack K X.root (Δ v n)) _) := by
  unfold Δ
  rw [← drip_single]
  exact Port.tag (J.on M X).toOK d v _ (Nat.cast_nonneg _)

variable (r : Radiance S)
include r

private def seq (M X) (d : Holes) (v) :
    Obs.Seq (J.fil M X) v (d v) where
  Q n := Ob.of _ ((Hold (S.F M) (insert (tack K X.root (Δ v n)) (X.cut K)) X.root d).cycles 0)
  eye n := (J.port M X).raft.bandRead _ (J.stamp M X) d v (d v+n) ((S.F M).cut _ _ _)
  surj n := (J.on ..).bandRead_surj (J.tag M X d v n) (by simp)
  zero n := (J.on ..).bandRead_zero (J.tag M X d v n)
  stone n := r.solid M (X.sunlit (delta v n)) _
  complete := (J.on M X).good.toComplete

private def dyed (f : M →+ N) (X d v n) :
    (J.seq r M X d v).Q n →ₗ[S.E.R] (J.seq r N X d v).Q n :=
  (S.spools.slot f (insert (tack K X.root (Δ v n)) (X.cut K)) (-drip K X.root d)).cycles 0

private lemma eye_color (f : M →+ N) (X d v n x) :
    (J.seq r N X d v).eye n (J.colorize f X v _ x) =
      J.dyed r f X d v n ((J.seq r M X d v).eye n x) :=
  ((J.sync_map f X).band (J.on ..) (J.on ..) (J.edition_over f X d)
    (J.act_moves f X v _) (J.tag M X d v n) (J.tag N X d v n)
    (S.spools.slot f _ _) ((S.spools.goes f).map_cut _ _ _) x (J.colorize f X v _ x) rfl).symm

lemma air_stone (M X v t) : S.E.Stone (J.air M X v t) := by
  rw [show t = Finsupp.single v t v by simp]
  exact (J.seq r M X _ v).solid

lemma ses_air (f : M →+ N) (g : N →+ O)
    (i : Injective f) (e : Exact f g) (u : Surjective g) (X v t) :
    SES (J.colorize f X v t) (J.colorize g X v t) := by
  let d : Holes := Finsupp.single v t
  rw [show t = d v by simp [d]]
  exact Obs.seq_ses _ _ _ _ _ _ _
    (fun n => r.ses (X.sunlit (delta v n)) f g i e u (r.solar M X d (delta v n)).1)
    (J.eye_color r f X d v) (J.eye_color r g X d v)

lemma exact_air (f : M →+ N) (g : N →+ O)
    (e : Exact f g) (X v t) :
    Exact (J.colorize f X v t) (J.colorize g X v t) := by
  have h : Spools.PreservesSES (fun M => Ob.of _ (J.air M X v t))
      (fun f => J.colorize f X v t) :=
    fun {_ _ _} _ _ i e u => J.ses_air r _ _ i e u X v t
  refine h.exact ?_ f g e
  exact fun g f => LinearMap.ext fun x => Subtype.ext
    (congrArg (fun a => a.loc v x.val) (J.act_comp g f X))

theorem exactL : J.ExactL := by
  intro M N O f g X v e y
  constructor
  · intro h
    obtain ⟨t,m⟩ := (J.on ..).good.exhaust v y
    obtain ⟨x,j⟩ := (J.exact_air r f g e X v t ⟨y,m⟩).mp (Subtype.ext h)
    exact ⟨_,congrArg Subtype.val j⟩
  · rintro ⟨x,rfl⟩
    obtain ⟨t,m⟩ := (J.on ..).good.exhaust v x
    exact congrArg Subtype.val
      ((J.exact_air r f g e X v t).apply_apply_eq_zero ⟨x,m⟩)

end Spine
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
