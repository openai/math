module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model.Adjust
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model.Feed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Slot.Prism
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Slot.Radix
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Atlas.AtlasMore

/-!
# Native predicates at tint prices

An F box over a smaller-field K branch is recognized using an integral
comparison with several copies on K. Though the comparison has an
integer denominator, it is invertible on counting categories and
intertwines kernels in both directions, including at ramified places.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory H2 P2 Count SharedCat Slot _root_.Filter Filter Topology
open scoped ENNReal

variable {σ : Scale} {p : Nat.Primes}

section
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

variable {C : Cabinet.{0} (CountCat σ)}

lemma codim_pull_iso {D E : CountCat σ} (g : D ⟶ E) [IsIso g] (Y : C.Cut E) :
    codim (C.pull g Y) = codim Y :=
  codim_pull_split _ _ (IsIso.inv_hom_id _) _

namespace Film.TrueTo
variable {h : ℝ} {T : Film p C} (R : T.TrueTo h)
include R

/-- A spread comparison identifies evaluated cuts and costs. -/
lemma compare {s : Spread K L} {c : Coords σ} {U : Job p L c} {W : Job p K (s.copies c)}
    (hu : U.Finishes h) (hw : W.Finishes h)
    (hf : U ≤ Job.pull (s.fwLines c) W) (hb : W ≤ Job.pull (s.bwLines c) U) :
    U.cost = W.cost ∧ ∀ M, T.eval h M U = C.pull (s.toCopies c M) (T.eval h M W) := by
  have a (M) : T.eval h M U = C.pull (s.toCopies c M) (T.eval h M W) := by
    refine eq_of_codim ?_ ?_
    · rw [R.eval_pull hw (s.digitizes_toCopies c p M)]
      exact R.eval_mono M hu (hw.pull _) (.of_le hf)
    · rw [codim_pull_iso, ← codim_pull_iso (s.fromCopies c M) (T.eval h M U),
        R.eval_pull hu (s.digitizes_fromCopies c p M)]
      exact codim_anti (R.eval_mono M hw (hu.pull _) (.of_le hb))
  obtain ⟨_,h₁,h₂⟩ := (hu.eventually.and hw.eventually).exists
  refine ⟨?_,a⟩
  rw [← R.eval_digit_cost h₁,← R.eval_digit_cost h₂,a,codim_pull_iso]

lemma raise (s : Spread K L) (c : Coords σ) (W : Wash p K) (B : FreqBox) :
    ((W.raise (algebraMap K L)).job B c h).cost = (W.job B (s.copies c) h).cost ∧
      ∀ M, T.eval h M ((W.raise (algebraMap K L)).job B c h) =
        C.pull (s.toCopies c M) (T.eval h M (W.job B (s.copies c) h)) :=
  R.compare ((Wash.steep ..).finishes R.nn) ((Wash.steep ..).finishes R.nn)
    (s.fw_job c W B h) (s.bw_job c W B h)

lemma raise_scale (s : Spread K L) (c : Coords σ) (W : Wash p K) (B : FreqBox) (e : ℕ → ℕ) :
    (Job.pull (pScale p _ c e) ((W.raise (algebraMap K L)).job B c h)).cost =
      (Job.pull (pScale p _ _ e) (W.job B (s.copies c) h)).cost :=
  (R.compare (((Wash.steep ..).finishes R.nn).pull _)
    (((Wash.steep ..).finishes R.nn).pull _)
    (scal_pull_le _ (s.fw_job c W B h) _) (scal_pull_le _ (s.bw_job c W B h) _)).1

end Film.TrueTo
end

variable {F : Level} {A : Plan σ F}

def tintWash (v : FPlace F) (s : Shade F) : Wash v.p F :=
  (Wash.basic (s.branch v)).raise s.incl.toRingHom

private lemma spread_weight (s : Shade F) [Algebra s.K F]
    (k : Spread s.K F) (c : Coords σ) : (k.copies c).volume = s.units c := by
  rw [k.copies_volume,Shade.units,Primary.cap,Level.degree,k.card,Nat.cast_mul,
      eq_div_iff (by exact_mod_cast s.deg_pos.ne'),Shade.deg]
  ring

namespace Venue

variable (V : Venue A Set.univ)

def lens : Lens A where
  eval v h c u B s := (V.cinema v trivial).eval h (width σ u) ((tintWash v s).job B c h)

/-- Chinese remainder independence at active width. -/
lemma chinese (v : FPlace F) : Chinese V.lens v (prism σ v) := by
  intro h hh c u hu ι _ B s hm he
  refine (V.cinema v trivial).codim_joint (M := width σ u)
    (fun i => tintWash v (s i)) c B (by simpa [posPart_of_nonneg hu] using hm)
    (fun i => (s i).units c * (B i).μ) hh ?_ he
  intro i t ht
  let := (s i).incl.toAlgebra
  obtain ⟨k⟩ := spread_exists (s i).K F
  exact (((V.cinema v trivial).good ht).raise k c (Wash.basic ((s i).branch v)) _).1.trans
    ((Wash.cost_basic _ _ _ ht).trans (by rw [spread_weight (s i)]))

/-- Every request admissible at paid width. -/
def Supplied (t : Tariff) : Prop :=
  ∀ (r : Request σ F) (M : Radix σ), r.B.h * Real.log 2 ≤ M.width → ∃ X, V.Winner t r M X

lemma native {t : Tariff} (ht : V.Supplied t) : Native V.lens t := by
  intro c B s H hH u hu
  let := s.incl.toAlgebra
  obtain ⟨k⟩ := spread_exists s.K F
  let r : Request σ F := ⟨s,B,k.copies c,H,hH⟩
  let M := width σ u
  have hw : M.width = u := by
    have : 0 < B.h*Real.log 2 := mul_pos B.pos (Real.log_pos (by norm_num))
    exact (width_eq _).trans (posPart_of_nonneg (this.trans hu).le)
  obtain ⟨X,w⟩ := ht r M (by rw [hw]; exact hu.le)
  refine ⟨A.gen.pull (k.toCopies c M) X, ?_,?_,?_⟩
  · rw [← spread_weight s k]
    exact (codim_pull_iso (C := A.gen) (k.toCopies c M) X).trans w.rank
  · have hp := w.price
    rw [hw] at hp
    rw [← spread_weight s k]
    exact (A.ht_pull_le (k.toCopies c M) X).trans hp
  intro v h hh
  refine (A.red_le_pull v hh (k.toCopies c M) X).trans ?_
  exact (Subobject.pull_mono _ (w.red v trivial h hh)).trans
    ((((V.cinema v trivial).good hh).raise k c (Wash.basic (s.branch v)) B).2 M).ge

variable {c : Coords σ}
open Primary

private def beamLines (r : Beam F c) : Lines F c F r.d :=
  fun n => (r.f n).mulVecLin.toAddMonoidHom

private def beamJob (v : FPlace F) (r : Beam F c) (h : ℝ) : Job v.p F c :=
  Job.pull (beamLines r) ((tintWash v r.s).job r.B r.d h)

private lemma beam_mem (v : FPlace F) (r : Beam F c) (h : ℝ) (n a z) :
    z ∈ beamJob v r h n a ↔ r.mem (prism σ v) h n a z := by
  rw [beamJob,Job.pull,Submodule.mem_comap,beamLines,Work.act_matrix,Wash.mem_job]
  rfl

private lemma beam_fin (v : FPlace F) (r : Beam F c) {h : ℝ} (hh : 0 ≤ h) :
    (beamJob v r h).Finishes h :=
  ((Wash.steep ..).finishes hh).pull _

private lemma beam_test (v : FPlace F) {r : Beam F c} {h u : ℝ} (hh : 0 ≤ h)
    (hr : r.ok u) :
    r.pull V.lens v h u = (V.cinema v trivial).eval h (width σ u) (beamJob v r h) := by
  have he : Digitizes (M := width σ u) (N := width σ r.w) v.p (beamLines r) (feed F u r.w r.M) :=
    feed_digit hr.2.1 (f := r.f) hr.2.2 v.p
  exact ((V.cinema v trivial).good hh).eval_pull (((tintWash v r.s).steep ..).finishes hh) he

lemma horn (v : FPlace F) : Horn V.lens v (prism σ v) := by
  intro h hh c u _ ι _ r y hr hy hcell
  have g := (V.cinema v trivial).good hh
  simp_rw [fun i => V.beam_test v hh (hr i),V.beam_test v hh hy]
  have hf (i) := beam_fin v (r i) hh
  have he := g.eval_iInf (width σ u) hf
  refine he.ge.trans (g.eval_mono _ (Job.Finishes.iInf hf) (beam_fin v y hh) ?_)
  filter_upwards [hcell] with n hn a ha z hz
  rw [beam_mem]
  refine hn a ha z ?_
  simpa only [iInf_apply,Submodule.mem_iInf,beam_mem] using hz

include V in
lemma lenPres : A.gen.inc.LenPres := by
  obtain ⟨v,_⟩ := place_two F
  intro X
  have h := ((V.cinema v trivial).good zero_le_one).length X
  rwa [A.len_loc _ zero_le_one,one_mul,one_mul,←CountCat.len_eq] at h

private lemma save_aux (v : FPlace F) (c : Coords σ) (B : FreqBox) (s : Shade F) (u w : ℝ)
    {e : ℕ → ℕ} (he : Tendsto (fun n => e n * Real.log v.p.val / σ.k n) σ.f (𝓝 (w-u)))
    (f : wire F c u ⟶ wire F c w)
    (hf : Digitizes (M := width σ u) (N := width σ w) v.p (pScale v.p F c e) f) :
    ∃ h : ℝ, 0 ≤ h ∧ codim ((A.loc v h).pull f (V.lens.eval v h c w B s)) ≤
      h * (s.units c * B.μ) - s.units c * B.ν * (w-u) := by
  let := s.incl.toAlgebra
  obtain ⟨k⟩ := spread_exists s.K F
  obtain ⟨h,hh,hc⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (Wash.cost_saving (s.branch v) B (k.copies c) he)).exists
  rw [spread_weight s] at hc
  have g := (V.cinema v trivial).good hh
  have ju := ((tintWash v s).steep B c).finishes hh
  refine ⟨h,hh,?_⟩
  exact (congrArg codim (g.eval_pull ju hf)).le.trans ((g.eval_le_cost _ (ju.pull _)).trans_eq
    ((g.raise_scale k c (Wash.basic (s.branch v)) B e).trans hc))

lemma savings : Savings V.lens := by
  intro v c B s u w _ huw
  have d := sub_nonneg.mpr huw.le
  have hp := logPeriod_pos v.p
  have hl : Tendsto (fun n => expo σ v.p (w-u) n * Real.log v.p.val / σ.k n)
      σ.f (𝓝 (w-u)) := by
    have h := (rounds_tendsto σ (div_nonneg d hp.le)).mul_const (logPeriod v.p)
    rw [div_mul_cancel₀ _ hp.ne'] at h
    exact h.congr fun n => div_mul_eq_mul_div ..
  apply V.save_aux v c B s u w hl
  have eq : pScale v.p F c (expo σ v.p (w-u)) =
      (fun n => (radInt F c v.p (w-u) n).mulVecLin.toAddMonoidHom) := by
    refine funext fun n => AddMonoidHom.ext fun x => funext fun i => ?_
    have h := radInt_vec F c v.p (u := w-u) (RingHom.id _) n x i
    change (v.p.val ^ expo σ v.p (w-u) n) • x i = _
    rw [nsmul_eq_mul,Nat.cast_pow]
    exact h.symm
  rw [eq]
  exact feed_digit (f := radInt F c v.p (w-u)) (allowed_radMap F c v.p d)
    (Eventually.of_forall (radInt_spec F c v.p)) v.p

lemma ready {t : Tariff} (ht : V.Supplied t) : Ready V.lens t (prism σ) :=
  ⟨V.lenPres,V.native ht,V.savings,V.horn,V.chinese⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model.Venue
