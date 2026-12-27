module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ember
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cruise
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Eval
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Wheel.Bight
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Conductor.Character.Gale

/-!
# Selmer control for prime-conductor characters

Specialize `Stage`, `Ashore`, `Quiet`, `Firm`, using local
trace calculations and Shapiro. Run the contact test and propagation.
Impl of `Launch`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory _root_.Function Function
open BSDSpec Conductor
open BSD Common P8

namespace BSD.P8.Wheel

variable {E : AV ℚ} {p q : Nat.Primes} {n m : ℕ} [NeZero n] [NeZero m]
    {W : Wheel E n} {V : Wheel E m} {χ : Character q n}
    (L : W.Step V)

include L in
lemma Step.total (h : W.Total q) : V.Total q := by
  intro a
  obtain ⟨b,rfl⟩ := L.red_surjective a
  obtain ⟨σ,hσ,rfl⟩ := h b
  exact ⟨σ,hσ,(L.lower σ).symm⟩

lemma degree_absolute (W : Wheel E n) : W.absolute.degree = n :=
  Nat.div_one _

namespace Cyclo

variable (hw : W.Cyclo χ) (hg : E.GoodAt (ratPlace q))

include hw hg

lemma firm : L.Firm := by
  by_cases h : n = 1
  · subst n
    have e : L.degree * m = 1 := L.degree_mul
    exact Step.firm_one (Nat.eq_one_of_dvd_one ⟨_,e.symm⟩)
  · exact fun x => W.stiff hw.total hg (χ.small h) x _


omit hw hg in
private lemma degree_small (χ : Character q n) : ¬ q.val ∣ L.degree := by
  exact fun h => Nat.not_dvd_of_pos_of_lt χ.pos χ.lt
    (h.trans ⟨_,L.degree_mul.symm⟩)

lemma defect (x : W.X.pts ℚ_[q]) :
    ∃ y, L.degree • y = L.tr.onPts ℚ_[q] x := by
  obtain ⟨a,z,rfl⟩ := W.diag_total hw.total hg (degree_small L χ) x
  rw [map_add,map_nsmul, ← L.diag_Δ]
  have : L.tr.onPts ℚ_[q] ((V.diag ≫ L.Δ).onPts ℚ_[q] a) =
      L.degree • V.diag.onPts ℚ_[q] a :=
    L.tr_Δ_onPts _
  rw [this, ← smul_add]; exact ⟨_,rfl⟩

include L in
lemma berthed (hp : ¬ q.val ∣ p.val) (h : E.Berthed (.finite (ratPlace q)) p.val) :
    V.X.Berthed (.finite (ratPlace q)) p.val := by
  rw [AV.berthed_iff] at h ⊢
  intro x
  obtain ⟨a,z,rfl⟩ := V.diag_total (L.total hw.total) hg hp x
  obtain ⟨b,c,rfl⟩ := h a
  refine ⟨V.diag.onPts ℚ b,V.diag.onPts ℚ_[q] c + z,?_⟩
  rw [map_add,map_nsmul,smul_add,add_assoc]
  unfold GS.extend
  erw [V.diag.onPts_mapPts]
  rfl


variable (hn : ∃ a, n = p.val ^ a) (hc : E.ComponentUnit p.val)
include hn hc

lemma ashore : L.Ashore (.finite (ratPlace q)) :=
  ⟨hw.off hn hc L, hw.defect L hg⟩

lemma hushed (hs : ∀ y : E.pts ℚ_[q], ∃ z, p.val • z = y) :
    L.Hushed := by
  have u (k : ℕ) (y : E.pts ℚ_[q]) : ∃ z, p.val ^ k • z = y := by
    induction k generalizing y with
    | zero => exact ⟨y,by simp⟩
    | succ k ih =>
      obtain ⟨x,rfl⟩ := hs y
      obtain ⟨z,rfl⟩ := ih x
      exact ⟨z,by rw [pow_succ',mul_smul]⟩
  apply (hw.ashore L hg hn hc).hushed
  intro y
  obtain ⟨x,z,rfl⟩ := V.diag_total (L.total hw.total) hg (degree_small L χ) y
  obtain ⟨k,hk⟩ := hn
  obtain ⟨a,rfl⟩ := u k x
  rw [map_nsmul, ← hk]
  have : n • V.diag.onPts ℚ_[q] a = L.degree • (m • V.diag.onPts ℚ_[q] a) := by
    rw [← mul_smul,L.degree_mul]
  rw [this, ← smul_add]; exact ⟨_,rfl⟩

end Cyclo
end BSD.P8.Wheel


namespace BSDSpec.Conductor.Character

variable {q : Nat.Primes} {n : ℕ} [NeZero n]
    (χ : Character q n) (E : AV ℚ)

theorem sound : (χ.wheel E).absolute.Sound :=
  (Wheel.bight E χ.κ (Wheel.basisEmb _)).sound_absolute

theorem sound_layer {m : ℕ} [NeZero m] (h : m ∣ n) :
    (χ.layer E h).Sound :=
  (Wheel.bight E χ.κ (Wheel.basisEmb _)).sound
    (Wheel.bight E (χ.lower h).κ (Wheel.basisEmb _))
    (χ.layer E h) (Wheel.basisEmb_comp (K_mono q h))

def pierPts : (χ.wheel E).X.pts ℚ ≃+ E.pts (K q n) :=
  Wheel.evalPts E _ _

lemma pier_rank : (χ.wheel E).X.rank = (E.bc (algebraMap ℚ (K q n))).rank :=
  (χ.wheel E).X.rank_congr _ (χ.pierPts E)

lemma pierPts_diag (y : E.pts ℚ) :
    χ.pierPts E ((χ.wheel E).diag.onPts ℚ y) = E.extend ℚ (K q n) y :=
  Wheel.evalPts_diag E _ _ y

lemma pierPts_layer {m : ℕ} [NeZero m] (h : m ∣ n) (y) :
    χ.pierPts E ((χ.layer E h).Δ.onPts ℚ y) =
      E.mapPts (IntermediateField.inclusion (K_mono q h)) ((χ.lower h).pierPts E y) :=
  Wheel.Step.evalPts_Δ (χ.layer E h) _ (Wheel.basisEmb_comp _) y

variable [Places (K q n)]

def pierSha : (χ.wheel E).X.Sha ≃+ (E.bc (algebraMap ℚ (K q n))).Sha :=
  GS.resSha ℚ _

def pierSel (D : Slice) :
    (χ.wheel E).X.SelSlice D ≃+ (E.bc (algebraMap ℚ (K q n))).SelSlice D :=
  GS.selEval ℚ _ _

end BSDSpec.Conductor.Character


namespace BSD.Common

lemma AV.berthed_iff_surjective (E : AV ℚ) (q : Nat.Primes) (n : ℕ) :
    E.Berthed (.finite (ratPlace q)) n ↔ Surjective (E.localizeShort n q) := by
  rw [berthed_iff]
  change (∀ x, ∃ y z, E.extend ℚ ℚ_[q] y + n • z = x) ↔ _
  constructor
  · intro h x
    obtain ⟨x,rfl⟩ := Modn.mk_surjective _ x
    obtain ⟨y,z,rfl⟩ := h x
    refine ⟨Modn.mk _ y,Eq.symm ((Modn.mk_eq_mk ..).mpr ⟨z,?_⟩)⟩
    rw [add_sub_cancel_left]
  · intro h x
    obtain ⟨y,hy⟩ := h (Modn.mk _ x)
    obtain ⟨y,rfl⟩ := Modn.mk_surjective _ y
    obtain ⟨z,hz⟩ := (Modn.mk_eq_mk ..).mp hy.symm
    exact ⟨y,z, by rw [hz,add_sub_cancel]⟩

namespace Cruise

variable {E : AV ℚ} {P : Biext E.toGS E.toGS} {p q : Nat.Primes}
    (c : Cruise P p q) {n : ℕ}
    (χ : Character q n) (hn : ∃ a, n = p.val ^ a)

include c χ

lemma points_impl (hr : (E.bc (algebraMap ℚ (K q n))).rank = E.rank) :
    Surjective (E.extend ℚ (K q n)) := by
  have := χ.neZero
  have h := ((χ.wheel_cyclo E).firm (χ.wheel E).absolute c.good).point_eq
    ((χ.pier_rank E).trans hr)
  intro x
  obtain ⟨x,rfl⟩ := (χ.pierPts E).surjective x
  obtain ⟨y,rfl⟩ := h x
  exact ⟨_,(χ.pierPts_diag E y).symm⟩


include hn

lemma stage [NeZero n] : (χ.wheel E).Stage p :=
  ⟨hn,c.base⟩

lemma noP_impl : NoP (E.pts (K q n)) p :=
  have := χ.neZero
  (c.stage χ hn).noP.of_injective
    (χ.pierPts E).symm.toAddMonoidHom (χ.pierPts E).symm.injective

section
variable [NeZero n]

lemma ashore {m : ℕ} [NeZero m] {V : Wheel E m}
    (L : (χ.wheel E).Step V) :
    L.Ashore (.finite (ratPlace q)) :=
  (χ.wheel_cyclo E).ashore L c.good hn c.tame

lemma perfect_iff :
    (χ.wheel E).absolute.Perfect P ↔ χ.Perfect P := by
  unfold Character.Perfect Character.contact
  simp_rw [← χ.isLocal_iff hn c.tame c.good]
  unfold Wheel.Step.Perfect Wheel.Step.Resonates
  rw [Wheel.degree_absolute]
  refine forall_congr' fun y => forall_congr' fun hy => imp_congr ?_ Iff.rfl
  refine forall_congr' fun z => forall_congr' fun hz => ?_
  rw [Wheel.contact_eq _ _ hy hz]

lemma clear_iff_run :
    (χ.wheel E).absolute.Clear p ↔ χ.Run P := by
  rw [(c.ashore χ hn (χ.wheel E).absolute).test (χ.sound E)
    (c.stage χ hn) c.dual c.sha (fun h => χ.funnel E c.good (by
      rw [Wheel.degree_absolute] at h; exact h)),
    c.perfect_iff χ hn, Wheel.degree_absolute, Character.Run]
  exact and_congr_left' (E.berthed_iff_surjective _ _)

lemma minSel_iff_clear [Places (K q n)] :
    E.MinSel p (K q n) ↔ (χ.wheel E).absolute.Clear p := by
  rw [(χ.wheel E).absolute.clear_iff_card (χ.sound E) (c.stage χ hn) c.sha]
  exact iff_of_eq (congrArg (· = _) (Nat.card_congr (χ.pierSel E (.lev p.val)).symm.toEquiv))

lemma run_impl [Places (K q n)] :
    E.MinSel p (K q n) ↔ χ.Run P :=
  (c.minSel_iff_clear χ hn).trans (c.clear_iff_run χ hn)

lemma propagate_clear (hd : p.val ∣ n)
    (h : ((χ.lower hd).wheel E).absolute.Clear p) :
    (χ.wheel E).absolute.Clear p := by
  let L := χ.layer E hd
  have he : ∃ a : ℕ, p.val = p.val ^ a := ⟨1,(pow_one _).symm⟩
  have st := c.stage χ hn
  apply L.propagate rfl st c.sha h
  have hs := ((((χ.lower hd).wheel E).absolute.clear_iff
    ((χ.lower hd).sound E) (st.down L) c.sha).mp h).2
  apply (c.ashore χ hn L).calm (χ.sound_layer E hd) st c.dual hs
  apply (χ.wheel_cyclo E).berthed L c.good
    (fun h => Nat.not_dvd_of_pos_of_lt χ.pos χ.lt (h.trans hd))
  exact (E.berthed_iff_surjective _ _).mpr (((c.clear_iff_run (χ.lower hd) he).mp h).1)

end

lemma propagate_impl [Places (K q n)] [Places (K q p.val)] (h : E.MinSel p (K q p.val)) :
    E.MinSel p (K q n) := by
  have := χ.neZero
  apply (c.minSel_iff_clear χ hn).mpr
  obtain ⟨_ | a,ha⟩ := hn
  · apply (χ.wheel E).absolute.clear_degree_one
    rw [Wheel.degree_absolute, ha, pow_zero]
  · have hd : p.val ∣ n := by rw [ha,pow_succ']; exact dvd_mul_right ..
    exact c.propagate_clear χ ⟨_,ha⟩ hd
      ((c.minSel_iff_clear _ ⟨1,(pow_one _).symm⟩).mp h)

end Cruise
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
