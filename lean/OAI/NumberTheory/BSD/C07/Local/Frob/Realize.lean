module
import OAI.NumberTheory.BSD.C03.Lit.Approx
public import OAI.NumberTheory.BSD.C07.Local.Frob.Matrix
public import OAI.NumberTheory.BSD.C07.Local.Frob.Point
public import OAI.NumberTheory.BSD.Central.Point.Regular
public import OAI.NumberTheory.BSD.C03.Coord.Local
public import OAI.NumberTheory.BSD.AG.Metric.ValRing
public import OAI.NumberTheory.BSD.C07.Horiz.Unary
public import OAI.NumberTheory.BSD.AG.Unary.Monomial
public import OAI.NumberTheory.BSD.C04.Small.UnaryDefs
import OAI.NumberTheory.BSD.Central.Point.RegularOps
import OAI.NumberTheory.BSD.C03.Lit.Regional
import OAI.NumberTheory.BSD.C03.Lit.Rank
import OAI.NumberTheory.BSD.AG.Metric.Unary

/-!
# Matrix action at a residue point

On a supported residue point, pull through the local literal matrix action.
This works with costs at a *single* extension of the valuation,
since support lets us assume any finite-depth sector selection.

The resulting matrix is independent of the choice of sufficiently fine
sector and short duration. We prove this by synchronization with the
global approximation used in constructing the local matrix maps.

A close pair of integral matrices is identified by this action since
the point sees arbitrarily short durations. This gives the realizer
needed for the Frobenius construction.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C07.Frob
open Lit Filter IsLocalRing
open RankCircuits.EC (Geo)
open ShaFiniteness Stage Obj

open AC Function RankCircuits
open RankCircuits.EC (World)

variable {S : ArithSys} {P : S.A.Point} {p : Nat.Primes} {e : ℂ ≃+* Cp p}
  {F G : Amb} [NumberField F] [NumberField G] {t : ℝ}
  {X Y Z : Space}

/-- Selected sector. -/
def sector (e : ℂ ≃+* Cp p) (F : Amb) [NumberField F] : Region ⊤ :=
  ((World.fin e).spot F).region le_top

lemma sector_mem (w : World) :
    w ∈ sector e F ↔ ∀ x : F, (World.fin e).v x = w.v x := by
  simp only [sector, Spot.mem_region, World.spot_abs]

lemma sector_anti (h : F ≤ G) : sector e G ≤ sector e F :=
  Region.le_iff.mpr fun _ hw => (sector_mem _).mpr fun x =>
    (sector_mem _).mp hw (IntermediateField.inclusion h x)

/-- Local cost on some selected sector. -/
def AtCost (e : ℂ ≃+* Cp p) (f : X.Mat Y) (s : ℝ) : Prop :=
  ∃ (F : Amb) (_ : NumberField F), f.LocalCost (sector e F) s

lemma atCost_of_bound {f : X.Mat Y} (hF : f.Over F) {s : ℝ}
    (hf : f.localBound (World.fin e).v s) : AtCost e f s := by
  refine ⟨F, inferInstance, ⟨F, le_top, inferInstance, hF⟩, ?_⟩
  intro w hw ε he
  filter_upwards [hF, hf ε he] with D h b i j
  exact ((sector_mem _).mp hw ⟨_, h i j⟩).symm.trans_le (b i j)

lemma AtCost.pair {W : Space} {f : X.Mat Y} {g : Z.Mat W} {r s}
    (hf : AtCost e f r) (hg : AtCost e g s) :
    ∃ (F : Amb) (_ : NumberField F), f.LocalCost (sector e F) r ∧ g.LocalCost (sector e F) s := by
  obtain ⟨F,_,hf⟩ := hf
  obtain ⟨G,_,hg⟩ := hg
  exact ⟨F ⊔ G, inferInstance, hf.anti (sector_anti le_sup_left), hg.anti (sector_anti le_sup_right)⟩

lemma AtCost.mul {f : Y.Mat Z} {g : X.Mat Y} (hf : AtCost e f 0) (hg : AtCost e g 0) :
    AtCost e (f * g) 0 := by
  obtain ⟨_,_,h,k⟩ := hf.pair hg
  exact ⟨_, inferInstance, h.mul_zero_left k⟩

namespace Supported
variable (hs : Supported S P e)

/-- Identify the reduction of a bundle in the point category. -/
def link (hs : Supported S P e) (F : Amb) [NumberField F] (ht : 0 < t) (B : S.A.Bundle) :
    P.F.Link ((S.coord.here (sector e F)).R t B) (P.obj B) :=
  ⟨(Iso.mk _ (hs F t ht B)).symm.trans (P.link B).iso⟩

lemma rel_proj (F : Amb) [NumberField F] (ht : 0 < t) (B : S.A.Bundle) :
    (P.link B).relHom (hs.link F ht B) ((S.coord.here (sector e F)).proj t B.obj)
      (P.obj B).id := by
  rw [AddFun.Link.relHom_iff_apply]
  intro x
  let i := Iso.mk _ (hs F t ht B)
  change (P.link B).iso (i.symm (i x)) = (P.link B).iso x
  rw [Iso.symm_apply_apply]

lemma rel_red (F : Amb) [NumberField F] (ht : 0 < t) {B D : S.A.Bundle} (f : B ⟶ᵦ D) :
    (hs.link F ht B).relHom (hs.link F ht D)
      (((S.coord.here (sector e F)).red t).map f.obj) (P.map f) := by
  have h := (hs.link F ht B).rel_map (hs.link F ht D)
    (((S.coord.here (sector e F)).red t).map f.obj)
  exact (h.comp (hs.rel_proj ..)).congr_eq
    ((hs.rel_proj F ht D).comp (P.rel_map f)) rfl

def sample (hs : Supported S P e) (F : Amb) [NumberField F] (ht : 0 < t) (f : X.Mat Y) :
    P.obj (S.coord.obj X) ⟶ₒ P.obj (S.coord.obj Y) :=
  (hs.link F ht _).map (hs.link F ht _) (S.coord.lmap (sector e F) t f)

variable [Coord.LocalAPI] {f g : X.Mat Y}

omit [Coord.LocalAPI] in
private lemma sync_span {B D W : S.A.Bundle} (a : W ⟶ᵦ B) (b : W ⟶ᵦ D)
    (ha : Bijective (P.map a))
    {f : B.fiber ⟶ₒ D.fiber} {g : P.obj B ⟶ₒ P.obj D}
    (hf : f ∘ₒ a.fiber = b.fiber) (hg : g ∘ₒ P.map a = P.map b) :
    P.Sync B D f g := by
  let i : W.fiber ≅ₒ B.fiber :=
    ⟨a.fiber,P.fiber_injective ha.1,P.fiber_surjective ha.2⟩
  let j := Iso.mk (P.map a) ha
  have h : P.Sync W D (f ∘ₒ i.hom) (g ∘ₒ j.hom) := by
    change P.Sync W D (f ∘ₒ a.fiber) (g ∘ₒ P.map a)
    rw [hf, hg]
    exact P.sync_map b
  have h' : P.Sync W B i.hom j.hom := P.sync_map a
  simpa [Hom.assoc] using h.comp h'.symm

lemma sync_sample (ht : 0 < t)
    (hf : f.LocalCost (sector e F) 0)
    (hg : g.Good ⊤) (hd : (f-g).LocalCost (sector e F) (-t)) :
    P.Sync (S.coord.obj X) (S.coord.obj Y)
      (S.coord.map g) (hs.sample F ht f) := by
  have lg := hf.sub (hd.mono (neg_nonpos.mpr ht.le))
  rw [sub_sub_cancel] at lg
  obtain ⟨W,a,b,hab,ha⟩ := S.coord.exists_span hg lg
  have ra := hs.rel_red F ht a
  apply sync_span a b _ hab
  · have rl := (hs.link F ht _).rel_map (hs.link F ht _)
      (S.coord.lmap (sector e F) t f)
    refine (rl.comp ra).congr_eq (hs.rel_red F ht b) ?_
    have h := S.coord.compatible_lmap t hf hg hd a (S.coord.obj Y).id b hab
    rw [Bundle.id_obj, AddFun.map_id] at h
    exact h
  · rw [← ra.eq]
    exact ((hs.link F ht W).mapIso (hs.link F ht _) (Iso.mk _ (ha t))).bijective


lemma sample_refine {t' : ℝ} (ht : 0 < t) (ht' : 0 < t') (ht't : t' ≤ t)
    (h : X.grade = Y.grade) (hf : f.LocalCost (sector e F) 0) (hG : F ≤ G) :
    hs.sample F ht f = hs.sample G ht' f := by
  obtain ⟨g,hg,hd⟩ := hf.approx (-t) h
  exact (hs.sync_sample ht hf hg hd).unique (hs.sync_sample ht' (hf.anti (sector_anti hG))
    hg ((hd.anti (sector_anti hG)).mono (neg_le_neg ht't)))

lemma sample_independent {t' : ℝ} (ht : 0 < t) (ht' : 0 < t')
    (h : X.grade = Y.grade) (hf : f.LocalCost (sector e F) 0) (hf' : f.LocalCost (sector e G) 0) :
    hs.sample F ht f = hs.sample G ht' f :=
  (hs.sample_refine (G:=F ⊔ G) ht (lt_min ht ht') (min_le_left ..) h hf le_sup_left).trans
    (hs.sample_refine ht' _ (min_le_right ..) h hf' le_sup_right).symm

open scoped Classical in
def run (hs : Supported S P e) (f : X.Mat Y) :
    P.obj (S.coord.obj X) ⟶ₒ P.obj (S.coord.obj Y) :=
  if h : AtCost e f 0 then
    letI : NumberField h.choose := h.choose_spec.choose
    hs.sample h.choose zero_lt_one f
  else 0

lemma run_eq (ht : 0 < t) (h : X.grade = Y.grade) (hf : f.LocalCost (sector e F) 0) :
    hs.run f = hs.sample F ht f := by
  have h' : AtCost e f 0 := ⟨F, inferInstance,hf⟩
  rw [run, dite_eq_left h']
  let : NumberField h'.choose := h'.choose_spec.choose
  exact hs.sample_independent _ _ h h'.choose_spec.choose_spec hf

lemma sync_run (hg : f.Good ⊤) (hf : AtCost e f 0) :
    P.Sync (S.coord.obj X) (S.coord.obj Y)
      (S.coord.map f) (hs.run f) := by
  obtain ⟨F,_,hf⟩ := hf
  rw [hs.run_eq zero_lt_one hg.1 hf]
  refine hs.sync_sample _ hf hg ?_
  rw [sub_self]
  exact .zero

lemma run_one (X) :
    hs.run 1 = (P.obj (S.coord.obj X)).id := by
  rw [hs.run_eq (F:=⊥) zero_lt_one rfl .one, sample, Coord.lmap_one]
  exact AddFun.Link.map_id _

lemma run_mul {f : Y.Mat Z} {g : X.Mat Y} (h : Y.grade = Z.grade) (h' : X.grade = Y.grade)
    (hf : AtCost e f 0) (hg : AtCost e g 0) :
    hs.run (f*g) = hs.run f ∘ₒ hs.run g := by
  obtain ⟨_,_,hf,hg⟩ := hf.pair hg
  rw [hs.run_eq zero_lt_one (h'.trans h) (hf.mul_zero_left hg),
    hs.run_eq zero_lt_one h hf, hs.run_eq zero_lt_one h' hg]
  unfold sample
  rw [Coord.lmap_mul _ _ h h' hf hg]
  exact AddFun.Link.map_comp ..

lemma run_add (h : X.grade = Y.grade)
    (hf : AtCost e f 0) (hg : AtCost e g 0) :
    hs.run (f+g) = hs.run f + hs.run g := by
  obtain ⟨_,_,hf,hg⟩ := hf.pair hg
  rw [hs.run_eq zero_lt_one h (hf.add hg),
    hs.run_eq zero_lt_one h hf, hs.run_eq zero_lt_one h hg]
  unfold sample
  rw [Coord.lmap_add _ _ h hf hg]
  exact AddFun.Link.map_add ..

lemma run_eq_of_close (h : X.grade = Y.grade) (hf : AtCost e f 0)
    (ht : 0 < t) (hd : AtCost e (f-g) (-t)) :
    hs.run f = hs.run g := by
  obtain ⟨_,_,hf,hd⟩ := hf.pair hd
  have hg := hf.sub (hd.mono (neg_nonpos.mpr ht.le))
  rw [sub_sub_cancel] at hg
  rw [hs.run_eq ht h hf, hs.run_eq ht h hg, sample, sample, Coord.lmap_congr _ h hf hd]

lemma run_congr (h : X.grade = Y.grade) (hf : AtCost e f 0)
    (hfg : ∀ᶠ D in dlarge, f D = g D) : hs.run f = hs.run g :=
  hs.run_eq_of_close h hf zero_lt_one
    ⟨⊥, inferInstance, Space.Mat.LocalCost.zero.congr (hfg.mono fun D eq => by simp [eq])⟩

end Supported

abbrev RingAt (e : ℂ ≃+* Cp p) := valRing Kalg e

variable {U V W : LinearSize}

/-- Literal complex matrix. -/
def Fam.lit {A : ValuationSubring Kalg} (f : Fam A U V) : U.space.Mat V.space :=
  ⟨fun D => (f D).map (toC A)⟩

variable {f g : Fam (RingAt e) U V}

lemma Fam.Ok.nf (hf : f.Ok) :
    ∃ (F : Amb), NumberField F ∧ f.lit.Over F :=
  let ⟨F,hF,h⟩ := (nfs_nf.and hf).exists
  ⟨F,hF,h⟩

lemma Fam.Ok.atCost (hf : f.Ok) : AtCost e f.lit 0 := by
  obtain ⟨F,_,h⟩ := hf.nf
  refine atCost_of_bound h fun ε he => .of_forall fun D i j =>
    le_trans (valRing.bound (f D i j)) (Real.one_le_exp (by positivity))

lemma Fam.Near.close (hf : f.Ok) (hg : g.Ok) (h : f.Near g) :
    ∃ t : ℝ, 0 < t ∧ AtCost e (f.lit - g.lit) (-t) := by
  obtain ⟨F,_,hF,hG⟩ := (nfs_nf.and (hf.and hg)).exists
  have hd : (f.lit - g.lit).Over F := Space.Mat.Over.sub hF hG
  obtain ⟨a,ha,q,hq,h⟩ := h
  rw [valRing.unit_iff] at ha
  let v := (World.fin e).v
  let emb := toC (RingAt e)
  have hb : v (emb a) < 1 := (valRing.bound a).lt_of_ne ha
  obtain ⟨c,hc,hc'⟩ := exists_between hb
  have hc0 := (v.nonneg _).trans_lt hc
  refine ⟨-(q*Real.log c), neg_pos.mpr (mul_neg_of_pos_of_neg (Rat.cast_pos.mpr hq)
    (Real.log_neg hc0 hc')), atCost_of_bound hd ?_⟩
  intro ε he
  filter_upwards [h,eventually_powerNat_cast_real hq.le] with D h eD i j
  obtain ⟨x,e⟩ := h i j
  change v (emb (f D i j) - emb (g D i j)) ≤ _
  rw [← map_sub, e, map_mul, map_pow, map_mul, map_pow]
  calc
    _ ≤ c ^ powerNat q D * 1 := mul_le_mul (pow_le_pow_left₀ (v.nonneg _) hc.le _)
      (valRing.bound x) (v.nonneg _) (by positivity)
    _ ≤ _ := by
      rw [mul_one]
      nth_rw 1 [← Real.exp_log hc0]
      rw [← Real.exp_nat_mul, eD, mul_comm (q:ℝ), mul_assoc, neg_neg]
      gcongr
      exact le_add_of_nonneg_right he.le

lemma LinearSize.grade_eq (U V : LinearSize) : U.space.grade = V.space.grade :=
  U.grade_one.trans V.grade_one.symm

open scoped Topology in
lemma vol_limit (S : ArithSys) (P : S.A.Point) (U : LinearSize) :
    Tendsto (fun D => (Fintype.card (U.idx D):ℝ) / K D)
      S.coord.U (𝓝 (P.obj (S.coord.obj U.space)).vol) := by
  have h := S.coord.len_range (Space.Mat.Good.one (X:=U.space))
  rw [S.coord.map_one, ← Hom.rk_eq, Hom.rk_id, Space.Mat.rank_one] at h
  rw [P.vol_obj, Bundle.rank, h]
  simpa only [U.grade_one, pow_one] using U.space.tendsto_rank S.coord.large

namespace Supported
variable [Coord.LocalAPI]

/-- Integral matrix action in the residue point. -/
@[implicit_reducible] def realize (hs : Supported S P e) :
    Realizer (RingAt e) P.D where
  obj U := P.obj (S.coord.obj U.space)
  vol_lower U _ h := ge_of_tendsto (vol_limit S P U) ((h.filter_mono S.coord.large).mono
    fun D h => (le_div_iff₀ (Nat.cast_pos.mpr (K_pos D))).mpr h)
  vol_upper U _ h := le_of_tendsto (vol_limit S P U) ((h.filter_mono S.coord.large).mono
    fun D h => (div_le_iff₀ (Nat.cast_pos.mpr (K_pos D))).mpr h)
  act f := hs.run f.lit
  act_one U := by
    classical
    have h : (1 : Fam (RingAt e) U U).lit = 1 := by
      apply Space.Mat.ext
      intro D
      rw [Fam.lit, Space.Mat.mk_apply, Space.Mat.one_apply, Fam.one_val,
        Matrix.map_one _ (map_zero _) (map_one _)]
    rw [h,hs.run_one]
  act_mul {U V W f g} hf hg := by
    have h : (f*g).lit = f.lit * g.lit := by
      ext D i j : 2
      exact RingHom.map_matrix_mul (f D) (g D) i j (toC _)
    rw [h, hs.run_mul (V.grade_eq _) (U.grade_eq _) hf.atCost hg.atCost]
  act_add {U V f g} hf hg := by
    have h : (f+g).lit = f.lit + g.lit := Space.Mat.ext fun _ => Matrix.map_add _ (map_add _) _ _
    rw [h,hs.run_add (U.grade_eq _) hf.atCost hg.atCost]
  act_near hf hg h := by
    obtain ⟨_,ht,h⟩ := h.close hf hg
    exact hs.run_eq_of_close (LinearSize.grade_eq ..) hf.atCost ht h

end Supported
end OAI.NumberTheory.BSD.C07.Frob

/-!
## Unary monomial rebase

Use this local matrix action also to change basis from the small basis
defining the neutral horizontal section bundle to the monomial basis.
This identifies the specialization of that bundle at the point with
our line space, and intertwines actions coming from good literal
multipliers and their local matched polynomials in the matrix action.
This requires good reduction; both change-of-basis matrices have
zero local cost.
-/

namespace OAI.NumberTheory.BSD.C07.Frob
open AG Air Lit Filter IsLocalRing
open RankCircuits.EC (Geo)
open ShaFiniteness Stage Obj

open RankCircuits
open RankCircuits.EC (Pt Weight World)

variable {S : ArithSys} {P : S.A.Point} {p : Nat.Primes} {e : ℂ ≃+* Cp p}

open scoped Classical in
def toMon (E : Geo) (u : ℚ) : (Horiz.unarySpace u).Mat (lineSpace u).space :=
  ⟨fun D =>
    if _h : NeZero (powerNat u D) then
      (basisS E _).toMatrix (unaryBasis E _)
    else 0⟩

open scoped Classical in
def ofMon (E : Geo) (u : ℚ) : (lineSpace u).space.Mat (Horiz.unarySpace u) :=
  ⟨fun D =>
    if _h : NeZero (powerNat u D) then
      (unaryBasis E _).toMatrix (basisS E _)
    else 0⟩

variable {u v w : ℚ} {E : Geo}

lemma eventually_neZero (hu : 0 < u) :
    ∀ᶠ D in dlarge, NeZero (powerNat u D) :=
  (eventually_powerNat_pos (Rat.cast_pos.mpr hu)).mono fun _ h => ⟨h.ne'⟩

lemma toMon_apply {D} [NeZero (powerNat u D)] :
    toMon E u D = (basisS E _).toMatrix (unaryBasis E _) := by
  rw [toMon, Space.Mat.mk_apply, dite_eq_left (by infer_instance)]

lemma ofMon_apply {D} [NeZero (powerNat u D)] :
    ofMon E u D = (unaryBasis E _).toMatrix (basisS E _) := by
  rw [ofMon, Space.Mat.mk_apply, dite_eq_left (by infer_instance)]

lemma to_of_Mon (E : Geo) (hu : 0 < u) :
    ∀ᶠ D in dlarge,
      (toMon E u * ofMon E u) D = (1 : (lineSpace u).space.Mat _) D := by
  classical
  filter_upwards [eventually_neZero hu] with D h
  let : DecidableEq ((lineSpace u).space.idx D) := (inferInstance : DecidableEq (Weight (powerNat u D)))
  rw [Space.Mat.mul_apply, Space.Mat.one_apply, toMon_apply, ofMon_apply]
  exact Module.Basis.toMatrix_mul_toMatrix_flip ..

lemma of_to_Mon (E : Geo) (hu : 0 < u) :
    ∀ᶠ D in dlarge,
      (ofMon E u * toMon E u) D = (1 : (Horiz.unarySpace u).Mat _) D := by
  classical
  filter_upwards [eventually_neZero hu] with D h
  let : DecidableEq ((Horiz.unarySpace u).idx D) := (inferInstance : DecidableEq (Fin (powerNat u D)))
  rw [Space.Mat.mul_apply, Space.Mat.one_apply, toMon_apply, ofMon_apply]
  exact Module.Basis.toMatrix_mul_toMatrix_flip ..

variable [UnaryBasisAPI]

lemma over_toMon (E : Geo) (hu : 0 < u) (F : Amb) :
    (toMon E u).Over F := by
  filter_upwards [eventually_neZero hu] with D h i j
  rw [toMon_apply]
  exact (basisS_covariant_iff E _ F (unaryBasis E _ j)).mp
    (fun g _ => UnaryBasisAPI.cov E _ j g) i

lemma over_ofMon (E : Geo) (hu : 0 < u) (F : Amb) :
    (ofMon E u).Over F := by
  filter_upwards [eventually_neZero hu] with D h i j
  rw [ofMon_apply]
  let b := unaryBasis E (powerNat u D)
  let f := basisS E (powerNat u D) j
  change b.equivFun f i ∈ F
  refine (covariant_iff b (act:=fun g => E.auto g)
    (fun j g _ => UnaryBasisAPI.cov E _ j g) (b.equivFun f)).mp ?_ i
  rw [LinearEquiv.symm_apply_apply]
  exact basisS_covariant E _ F j

lemma cost_toMon (hu : 0 < u) (hp : E.Good p) :
    AtCost e (toMon E u) 0 := by
  refine atCost_of_bound (over_toMon E hu ⊥) fun ε he => ?_
  filter_upwards [eventually_neZero hu] with D h i j
  rw [toMon_apply]
  apply le_trans _ (Real.one_le_exp (by positivity))
  have h := basisS_coeff_bound E _ (.fin e) (unaryBasis E _ j)
    (fun P => (feeS_le_supS _ (unaryBasis E _ j).property P).trans (UnaryBasisAPI.fin ..)) i
  rw [E.slack_good _ hp, one_pow, one_mul] at h
  exact h

lemma cost_ofMon (hu : 0 < u) (hp : E.Good p) :
    AtCost e (ofMon E u) 0 := by
  refine atCost_of_bound (over_ofMon E hu ⊥) fun ε he => ?_
  filter_upwards [eventually_neZero hu] with D h i j
  rw [ofMon_apply]
  refine (UnaryBasisAPI.good E _ hp e (basisS E _ j) i).trans
    (le_trans (supS_le ?_) (Real.one_le_exp (by positivity)))
  intro P
  have h := basisS_feeS E _ (.fin e) j P
  rw [E.slack_good _ hp, one_pow] at h
  exact h

abbrev UnaryMat (u v : ℚ) :=
  (Horiz.unarySpace u).Mat (Horiz.unarySpace v)

/--
A global unary multiplier matched to a local affine-polynomial model.
The condition is simply the matrix identity against the monomial basis.
-/
structure Match {u v : ℚ} (M : UnaryMat u v) (s : SeqA E (RingAt e)) (w : ℚ) : Prop where
  src : 0 < u
  nonneg : 0 ≤ w
  width : w + u = v
  weight : ∀ᶠ D in dlarge, Wt (s D) (powerNat w D)
  good : M.Good ⊤
  conjugate : ∀ᶠ D in dlarge,
    (toMon E v * M * ofMon E u) D = (cutMatrix u v (multiplier s)).lit D

namespace Match
variable {M : UnaryMat u v} {s : SeqA E (RingAt e)}

omit [UnaryBasisAPI] in
lemma tgt (h : Match M s w) : 0 < v :=
  (add_pos_of_nonneg_of_pos h.nonneg h.src).trans_eq h.width

lemma fit (h : Match M s w) : Fit s w := by
  refine ⟨h.nonneg, ?_, h.weight⟩
  obtain ⟨_,c⟩ := h.good.2
  obtain ⟨F,_,_,hF⟩ := c.over_nf
  filter_upwards [nfs_ge F inferInstance] with G hG
  have hm := ((over_toMon E h.tgt G).mul (hF.mono hG)).mul (over_ofMon E h.src G)
  filter_upwards [hm, h.conjugate, h.weight] with D hM eq wt
  rw [eq] at hM
  apply defined_iff.mpr
  intro i
  by_cases hi : i = 1
  · simp [hi]
  by_cases hle : i ≤ powerNat v D
  · let j : Weight (powerNat u D) :=
      ⟨0, RankCircuits.EC.mem_weights.mpr ⟨Nat.zero_le _, by decide⟩⟩
    have hh := hM ⟨i, RankCircuits.EC.mem_weights.mpr ⟨hle,hi⟩⟩ j
    change wtCoeff i (s D * mon 0) ∈ overRing _ G at hh
    rwa [mon_zero, mul_one] at hh
  · have hwv : w ≤ v := (le_add_of_nonneg_right h.src.le).trans_eq h.width
    rw [wt.coeff i ((powerNat_mono (Rat.cast_le.mpr hwv) D).trans_lt (not_le.mp hle))]
    exact Subring.zero_mem _

lemma cost (h : Match M s w) (hp : E.Good p) :
    AtCost e M 0 := by
  obtain ⟨l⟩ := exists_lift hp
  have hc := ((cost_ofMon (e:=e) h.tgt hp).mul ((h.fit.soft l).op.ok u v).atCost).mul
    (cost_toMon h.src hp)
  obtain ⟨F,_,hc⟩ := hc
  refine ⟨F,inferInstance,hc.congr ?_⟩
  filter_upwards [h.conjugate, of_to_Mon E h.tgt, of_to_Mon E h.src] with D eq ha hb
  classical
  simp only [Space.Mat.mul_apply, Space.Mat.one_apply] at *
  rw [← eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ha, Matrix.one_mul,
    Matrix.mul_assoc,hb,Matrix.mul_one]

end Match

namespace Supported
variable [AC.Coord.LocalAPI] (hs : Supported S P e)

/-- Identify the specialized horizontal section bundle with monomial coordinates. -/
def rebase (E : Geo) (u : ℚ) :
    P.obj (Horiz.Z S.coord u) ⟶ₒ hs.realize.line u :=
  hs.run (toMon E u)

lemma rebase_bijective (hp : E.Good p) (hu : 0 < u) :
    Function.Bijective (hs.rebase E u) := by
  have c := cost_toMon (e:=e) hu hp
  have d := cost_ofMon (e:=e) hu hp
  have l : hs.run (ofMon E u) ∘ₒ hs.run (toMon E u) = (P.obj (Horiz.Z S.coord u)).id := by
    rw [← hs.run_mul (by rfl) (by rfl) d c, hs.run_congr (by rfl) (d.mul c) (of_to_Mon E hu)]
    exact hs.run_one _
  have r : hs.run (toMon E u) ∘ₒ hs.run (ofMon E u) = (hs.realize.line u).id := by
    rw [← hs.run_mul (by rfl) (by rfl) c d, hs.run_congr (by rfl) (c.mul d) (to_of_Mon E hu)]
    exact hs.run_one _
  exact Function.bijective_iff_has_inverse.mpr ⟨hs.run (ofMon E u),
    fun _ => DFunLike.congr_fun l _, fun _ => DFunLike.congr_fun r _⟩

lemma rebase_match (hp : E.Good p)
    {M : UnaryMat u v} {s : SeqA E (RingAt e)} (h : Match M s w) :
    hs.rebase E v ∘ₒ P.rhom _ _ (S.coord.map M) =
      hs.realize.mu u v s ∘ₒ hs.rebase E u := by
  let T := (cutMatrix u v (multiplier s)).lit
  obtain ⟨l⟩ := exists_lift hp
  have hc : AtCost e T 0 := ((h.fit.soft l).op.ok u v).atCost
  have cm := h.cost hp
  have cu := cost_toMon (e:=e) h.src hp
  have cv := cost_toMon (e:=e) h.tgt hp
  change hs.run _ ∘ₒ P.rhom (S.coord.obj _) (S.coord.obj _) _ =
    hs.run T ∘ₒ hs.run (toMon E u)
  rw [(hs.sync_run h.good cm).rhom_eq,
    ← hs.run_mul (by rfl) (by rfl) cv cm, ← hs.run_mul (by rfl) (by rfl) hc cu]
  apply hs.run_congr (by rfl) (cv.mul cm)
  filter_upwards [h.conjugate, of_to_Mon E h.src] with D hc h1
  classical
  rw [Space.Mat.mul_apply T, ← hc, Space.Mat.mul_apply (_ * _), Matrix.mul_assoc,
    ← Space.Mat.mul_apply, h1, Space.Mat.one_apply, Matrix.mul_one]

end Supported

omit [UnaryBasisAPI] in
lemma conjugate_of_linear {D}
    [NeZero (powerNat u D)] [NeZero (powerNat v D)]
    {M : UnaryMat u v} {s : SeqA E (RingAt e)}
    (T : Sects E 1 (powerNat u D) →ₗ[ℂ] Sects E 1 (powerNat v D))
    (hm : M D = LinearMap.toMatrix (unaryBasis E _) (unaryBasis E _) T)
    (ha : ∀ i j,
      (basisS E _).repr (T (basisS E _ j)) i =
        toC _ (wtCoeff i.val (s D * mon j.val))) :
    (toMon E v * M * ofMon E u) D =
      (cutMatrix u v (multiplier s)).lit D := by
  rw [Space.Mat.mul_apply, Space.Mat.mul_apply, hm, toMon_apply, ofMon_apply,
      basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix]
  ext i j
  rw [LinearMap.toMatrix_apply]
  exact ha i j


omit [UnaryBasisAPI] in
lemma conjugate_of_functions {D}
    [NeZero (powerNat u D)] [NeZero (powerNat v D)]
    {M : UnaryMat u v} {s : SeqA E (RingAt e)}
    (t : Pt → ℂ)
    (hm : ∀ j, ∑ i : Fin (powerNat v D), M D i j • (unaryBasis E _ i).val =
      t * (unaryBasis E (powerNat u D) j).val)
    (ha : ∀ j : Weight (powerNat u D), ∑ i : Weight (powerNat v D),
        toC _ (wtCoeff i.val (s D * mon j.val)) • (basisS E _ i).val =
      t * (basisS E _ j).val) :
    (toMon E v * M * ofMon E u) D =
      (cutMatrix u v (multiplier s)).lit D := by
  let X := Sects E 1 (powerNat u D)
  let Y := Sects E 1 (powerNat v D)
  let b := unaryBasis E (powerNat u D)
  let b' := unaryBasis E (powerNat v D)
  let T := Matrix.toLin b b' (M D)
  have hT : LinearMap.toMatrix b b' T = M D := LinearMap.toMatrix_toLin ..
  apply conjugate_of_linear T hT.symm
  have eq : Y.subtype.comp T = (Algebra.lmul ℂ _ t).comp X.subtype := by
    apply b.ext
    intro j
    change (T (b j)).val = t * (b j).val
    rw [← b'.sum_repr (T (b j))]
    simp_rw [← LinearMap.toMatrix_apply, hT]
    rw [Submodule.coe_sum]
    exact hm j

  intro i j
  let c (i : Weight (powerNat v D)) := toC _ (wtCoeff i.val (s D * mon j.val))
  have h : T (basisS E _ j) = (basisS E _).equivFun.symm c := by
    rw [Module.Basis.equivFun_symm_apply]
    apply Subtype.ext
    rw [Submodule.coe_sum]
    exact (DFunLike.congr_fun eq _).trans (ha j).symm
  rw [h]
  exact congrFun ((basisS E _).equivFun.apply_symm_apply c) i

end OAI.NumberTheory.BSD.C07.Frob
