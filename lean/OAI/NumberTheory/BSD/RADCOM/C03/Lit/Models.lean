module
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.LocalOps
import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Approx

/-! # Global models of local matrices -/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Filter

variable {r : RP} {S : Zone r} {c d h : ℝ}

lemma Bill.exists_zero_deg_at (g : Ground) (r : RP) (u : ℝ) :
    ∃ a : Bill, a.Over g ∧ a.deg = 0 ∧ ∀ v : Abs r, a v = u := by
  obtain ⟨q,hq⟩ := exists_ne r
  refine ⟨u • (atRP r - atRP q), ((over_atRP _).sub (over_atRP _)).smul u,
    by simp, fun v => by simp [atRP_apply,hq.symm]⟩

namespace Budget

lemma val_crt {ι : ℕ → Sort*} {x : ∀ D, ι D → KB}
    {g : Ground} {a b : Bill} (ha : a.Over g) (hd : 0 ≤ a.deg)
    (hs : S.Over g) (le : a ≤ b) (hx : Based g (values x))
    (hl : ∀ v ∈ S, Low v (b v) (values x)) :
    ∃ y : ∀ D, ι D → KB, Based g (values y) ∧ Pays b (values y) ∧
      ∀ v ∈ S, Low v (a v) (values (fun D i => x D i - y D i)) := by
  obtain ⟨F,hFg,haF,hsF,hxF⟩ :=
    (g.viaNF_le.and (ha.eventually.and (hs.eventually.and hx.eventually))).exists
  obtain ⟨y,hyF,clean,yes,no⟩ := approximate_mask haF hd hxF
    (fun _ v => S.Has v) (fun _ _ _ e => hsF.has_iff e)
    ((eventually_cofinite_ne r).mono fun _ ne _ h => ne h.eq)
  refine ⟨y,hyF.mono hFg,clean.pays hyF ?_,fun v hv => yes v (Zone.has_iff.mpr hv)⟩
  intro q v
  by_cases hv : S.Has v
  · obtain rfl := hv.eq
    simpa using val_sub (hl v (Zone.has_iff.mp hv)) ((yes v hv).mono (le v))
  · exact (no v hv).mono (le v)

lemma ent_crt {m n : ℕ → Type*} {A : ∀ D, Matrix (m D) (n D) KB}
    {g : Ground} {a b : Bill} (ha : a.Over g) (hd : 0 ≤ a.deg)
    (hs : S.Over g) (le : a ≤ b) (hx : Based g (entries A))
    (hl : ∀ v ∈ S, Low v (b v) (entries A)) :
    ∃ B : ∀ D, Matrix (m D) (n D) KB, Based g (entries B) ∧ Pays b (entries B) ∧
      ∀ v ∈ S, Low v (a v) (entries (A-B)) := by
  simp only [entries_values] at hx hl ⊢
  obtain ⟨y,hy⟩ := val_crt ha hd hs le hx hl
  exact ⟨fun D => Matrix.of (fun i j => y D (i,j)),hy⟩

end Budget

namespace Mold.Mat
open Budget

variable {X Y Z T : Mold} {A A' : X.Mat Y}

lemma Good.crt {g : Ground} {a b : Bill} (ha : A.Good g)
    (hx : a.Over g) (hd : 0 ≤ a.deg) (hs : S.Over g) (le : a ≤ b)
    (hl : ∀ v ∈ S, Low v (b v) (entries A)) :
    ∃ B : X.Mat Y, B.Good g ∧ Pays b (entries B) ∧
      ∀ v ∈ S, Low v (a v) (entries (A-B)) := by
  obtain ⟨B,hb,hp,h⟩ := ent_crt hx hd hs le ha.based hl
  refine ⟨_,good_sandwich ha.src ha.tgt ha.grade hb, pays_sandwich ha.src ha.tgt hp, fun v hv => ?_⟩
  apply ent_same (low_sandwich ha.src ha.tgt (h v hv))
  rw [sandwich_sub]
  exact ha.sandwich.sub (.refl _)

/-- Existence, also for formal negative durations. -/
lemma Local.models (ha : A.Local S c) (h : ℝ) : Models S h c A (A.model S h c) := by
  apply Classical.epsilon_spec
  obtain ⟨a,hx,hd,eq⟩ := Bill.exists_zero_deg_at ⊤ r (c - max h 0)
  let b := a + max h 0 • Bill.atRP r
  have le : a ≤ b :=
    le_add_of_nonneg_right (smul_nonneg (le_max_right ..) (Bill.atRP_nonneg _))
  have be (v : Abs r) : b v = c := by simp [b,eq]
  obtain ⟨B,hb,hp,err⟩ := ha.toGood.crt hx hd.ge S.over_all le (by simpa [be] using ha.low)
  refine ⟨B,hb.global hp,hb.loc hp (fun v _ => (be v).le),fun v hv => ?_⟩
  exact (err v hv).mono (by rw [eq]; gcongr; exact le_max_left ..)

namespace Models
variable {B B' : X.Mat Y}

lemma self (ha : A.Global ⊤) (hl : A.Local (⊤ : Zone r) c) :
    Models S h c A A :=
  ⟨ha,hl,fun _ _ => by rw [sub_self]; exact ent_zero⟩

lemma low (hm : Models S h c A B) (hh : 0 ≤ h) (v) (hv : v ∈ S) :
    Low v c (entries A) := by
  simpa using ent_add ((hm.err v hv).mono (sub_le_self _ hh)) (hm.loc.low_all v)

lemma shrink (hm : Models S h c A B) {R : Zone r} (le : R ≤ S) :
    Models R h c A B :=
  ⟨hm.gl,hm.loc,fun v hv => hm.err v (le hv)⟩

lemma down (hm : Models S h c A B) {t : ℝ} (le : t ≤ h) :
    Models S t c A B :=
  ⟨hm.gl,hm.loc,fun v hv => (hm.err v hv).mono (by gcongr)⟩

lemma mono (hm : Models S h c A B) (le : c ≤ d) :
    Models S h d A B :=
  ⟨hm.gl,hm.loc.mono le,fun v hv => (hm.err v hv).mono (by gcongr)⟩

lemma congr (hm : Models S h c A B) (err : ∀ v ∈ S, Low v (c-h) (entries (A-A'))) :
    Models S h c A' B :=
  ⟨hm.gl,hm.loc,fun v hv => by simpa using ent_sub (hm.err v hv) (err v hv)⟩

lemma diff (hm : Models S h c A B) (hm' : Models S h c A B') (v) (hv : v ∈ S) :
    Low v (c-h) (entries (B-B')) := by
  simpa using ent_sub (hm'.err v hv) (hm.err v hv)

lemma add (hm : Models S h c A B) (hm' : Models S h c A' B') :
    Models S h c (A+A') (B+B') := by
  refine ⟨hm.gl.add hm'.gl, hm.loc.add hm'.loc, fun v hv => ?_⟩
  rw [add_sub_add_comm]
  exact ent_add (hm.err v hv) (hm'.err v hv)

lemma comp {P Q : Z.Mat X} (hm : Models S h c A B) (hm' : Models S h d P Q)
    (hh : 0 ≤ h) :
    Models S h (c+d) (A ⊚ₘ P) (B ⊚ₘ Q) := by
  refine ⟨hm.gl.comp hm'.gl, hm.loc.comp hm'.loc, fun v hv => ?_⟩
  rw [← sub_add_sub_cancel (A ⊚ₘ P) (B ⊚ₘ P), ← sub_comp, ← comp_sub]
  apply ent_add
  · rw [add_sub_right_comm]
    exact ent_comp (hm.err v hv) (hm'.low hh v hv) hm.gl.src
  · rw [add_sub_assoc]
    exact ent_comp (hm.loc.low_all v) (hm'.err v hv) hm.gl.src

lemma ten {P Q : Z.Mat T} (hm : Models S h c A B) (hm' : Models S h d P Q)
    (hh : 0 ≤ h) :
    Models S h (c+d) (A.ten P) (B.ten Q) := by
  refine ⟨hm.gl.ten hm'.gl, hm.loc.ten hm'.loc, fun v hv => ?_⟩
  rw [← sub_add_sub_cancel (A.ten P) (B.ten P), ← sub_ten, ← ten_sub]
  apply ent_add
  · rw [add_sub_right_comm]
    exact ent_ten (hm.err v hv) (hm'.low hh v hv)
  · rw [add_sub_assoc]
    exact ent_ten (hm.loc.low_all v) (hm'.err v hv)

end Models
end Mold.Mat
end OAI.NumberTheory.BSD.RADCOM
