module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Gear
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Votive
import OAI.NumberTheory.Langlands.Price.CompareBasic
import OAI.NumberTheory.Langlands.Price.ProfileMap
import OAI.NumberTheory.Langlands.DG.SeqTri
import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.BenchFare
import OAI.NumberTheory.Langlands.QuotesUtil
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay

/-! # Moving fares on scripts -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Beacon

open _root_.CategoryTheory DG LatticeModifications Lab Peak Sweep UpperHalfPlane

/-- A scale factor on fares at the positive-imaginary point `z` is understood here
to be positive. We usually use its reciprocal convention `k⁻¹`.
This estimate is used in verifying safety *before* the sharp clutch estimates.
Here no smallness in aperture `a` or displacement `b` is assumed. -/
theorem crude_motion {d : ℕ} {X : Dial} {K : Key} {C : TriCat.{0}}
    (ok : K.OK) (spin : X.Spins d) {a k : ℝ} (ha : 0 ≤ a) (hk : 0 < k)
    (b : ℝ) (z : ℍ) (Q : Price C) :
    ∃ δ M : ℝ,
      ∀ {v : X.C.Obj} {w : C} {s : Score} {inp : ℂ → Fare},
        inp (K.source a b z) = (X.price (origin K a b z)).fare v →
        s.Rates K inp a b z (k⁻¹ • Q.fare w) →
        ((∀ p, (X.price z).Ge p v → Q.Ge (p-δ) w) ∧
        (∀ p, (X.price z).Low p v → Q.Low (p+δ) w) ∧
        Q.mass w ≤ M * (X.price z).mass v) := by
  let t := origin K a b z
  let c := orbit d z t
  let L := K.bound (a/z.im) * (a/z.im)^K.γ
  have hL : 0 ≤ L := mul_nonneg (zero_le_one.trans (ok.one_le _))
    (Real.rpow_nonneg (div_nonneg ha z.im_pos.le) _)
  have close : (X.price z).Close (X.price t) c := spin z t
  have hr : 0 < k⁻¹ := inv_pos.mpr hk
  refine ⟨c + L, k * (1 + L) * Real.exp c, ?_⟩
  intro v w s inp hin rate
  constructor
  · intro p hp
    have ge : (X.price t).Ge (p-(c+L)) v :=
      (close.disp.mono (le_add_of_nonneg_right hL)).ge hp
    simpa only [Fare.smul_ge _ _ hr, Price.fare_ge] using
      rate.ge (p-(c+L)) (by rw [hin, Price.fare_ge]; exact ge)
  constructor
  · intro p hp
    have low := rate.low _ le_rfl (p+c) (by rw [hin, Price.fare_low]; exact close.disp.low hp)
    rw [Fare.smul_low _ _ hr, Price.fare_low] at low
    rw [← add_assoc]
    exact low
  · have ma := rate.mass _ le_rfl
    rw [hin] at ma
    calc _
      _ ≤ k * ((1+L)*(X.price t).mass v) := (inv_mul_le_iff₀ hk).mp ma
      _ ≤ k * ((1+L)*(Real.exp c*(X.price z).mass v)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (close.mass v) (by positivity)) hk.le
      _ = _ := by rw [← mul_assoc (1+L), ← mul_assoc, ← mul_assoc]

def fares (X : Dial) (v : X.C.Obj) (z : ℂ) : Fare :=
  if hz : 0 < z.im then (X.price ⟨z, hz⟩).fare v else (X.price I).fare v

@[simp]
theorem fares_coe (X : Dial) (v : X.C.Obj) (z : ℍ) :
    fares X v z = (X.price z).fare v := dite_eq_left z.im_pos

variable {K : Key} {inp : ℂ → Fare} {s : Score} {i : Side} {a b k : ℝ}

/-- A quote (`Answer`) remains a quote after changing model. -/
theorem answer_replace {fare fare' : ℂ → Fare} {bill bill' : ℂ}
    (h : Answer K inp s i a b k fare bill)
    (charge : bill = bill') (matchFare : ∀ z : ℍ, fare z = fare' z) :
    Answer K inp s i a b k fare' bill' := by
  rw [← charge]
  refine ⟨fun z hz => ?_, h.panel⟩
  rw [← show fare z = fare' z from matchFare ⟨z, hz⟩]
  exact h.rates z hz

/-- Gear drift for a single object from its quote.
Here `k` is the scale `amount * a^d` of the award; in the drift convention
we use reciprocal scale. -/
theorem quote_drift [Price.Brody] {d : ℕ} {X : Dial} (ok : K.OK) (spin : X.Spins d)
    (ha : 0 ≤ a) (hk : 0 < k)
    {v : X.C.Obj} {fare : ℂ → Fare} {bill : ℂ}
    (hquote : Answer K (fares X v) s i a b k fare bill)
    {z : ℍ} {δ : ℝ} (small : (gear d K).Small z a b δ)
    {D : TriCat.{0}} {Q : Price D} {w : D} (value : fare z = Q.fare w) :
    Drift (X.price z) Q k⁻¹ δ v w := by
  have rate := hquote.rates z z.im_pos
  rw [value] at rate
  exact gear_drift ok ha spin (inv_pos.mpr hk) small (fares_coe X v (origin K a b z)) rate

/-- An apex up to isomorphism for an SRC script. -/
def Arrives {C : DGCat.{0}} [Stable C] (P : Price C.triCat)
    (Z : Diag DG.seq C) (v : C.Obj) : Prop :=
  ∃ W, ∃ u : Z ⟶ W, P.SRC u ∧ Nonempty (W.ob 0 ≅ v)

def Heard (K : Key) (inp : ℂ → Fare) (s : Score) (i : Side) (a b k : ℝ)
    (Y : Dial) (bill : Y.C.Obj → ℂ) (Z : Diag DG.seq Y.C) : Prop :=
  ∃ w, Arrives (Y.price I) Z w ∧ Answer K inp s i a b k (fares Y w) (bill w)

/-- Hearing a quote from the grade on an oxygen pack. -/
abbrev receiver {ι σ : Type} {S : Test ι} {L : Lab σ}
    (B : Branch S L) (H : σ → ℚ) (M : Metal) (f : S.Feasible M.C) : Dial :=
  { C := (B.face M f).C, price := fun z => B.primary H M f z }

theorem heard {ι σ : Type} {S : Test ι} {L : Lab σ}
    {B : Branch S L} {H : σ → ℚ} {M : Metal} {Z : Diag DG.seq (S.Rep M.C)}
    (assessed : B.Assessed H M K inp s i a b k Z) (f : S.Feasible M.C) :
    Heard K inp s i a b k (receiver B H M f) (B.bill M f) ((B.showRep M f).rep.comp Z) := by
  obtain ⟨W, u, src, h⟩ := assessed f
  refine ⟨W.ob 0, ⟨W, u, src, ⟨Iso.refl _⟩⟩,
    answer_replace h rfl fun z => (fares_coe (receiver B H M f) (W.ob 0) z).symm⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Beacon

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Beacon

open _root_.CategoryTheory DG LatticeModifications Lab Peak Sweep UpperHalfPlane

variable {K : Key} {inp : ℂ → Fare} {s : Score} {i : Side} {a b k : ℝ}
    {Y : Dial} {bill : Y.C.Obj → ℂ} {Z Z' : Diag DG.seq Y.C}

section

variable {C D : DGCat.{0}} [Stable C] [Stable D]
    {P : Price C.triCat} {Q : Price D.triCat}
    {X X' : Diag DG.seq C} {v v' : C.Obj}

theorem Arrives.iso (h : Arrives P X v) (e : X ≅ X') (e' : v ≅ v') :
    Arrives P X' v' := by
  obtain ⟨W, u, src, ⟨j⟩⟩ := h
  exact ⟨W, e.inv ≫ u, src.iso e (Iso.refl _) (by simp), ⟨j ≪≫ e'⟩⟩

theorem Arrives.map (h : Arrives P X v) {F : Enh C D}
    (hf : P.MapBounded Q F.h) :
    Arrives Q (F.comp X) (F.ob v) := by
  obtain ⟨W, u, src, ⟨j⟩⟩ := h
  exact ⟨_, _, src.comp hf, ⟨F.h.mapIso j⟩⟩

theorem Arrives.unique (h : Arrives P X v) (h' : Arrives P X v')
    (hp : P.Complete) : Nonempty (v ≅ v') := by
  obtain ⟨W, u, src, ⟨j⟩⟩ := h
  obtain ⟨W', u', src', ⟨j'⟩⟩ := h'
  obtain ⟨e, _⟩ := (src.isColim hp.directComplete).uniq (src'.isColim hp.directComplete)
  exact ⟨j.symm ≪≫ isoV e 0 ≪≫ j'⟩

lemma _root_.OAI.NumberTheory.Langlands.DG.DMap.Shows.fare_one {F : C ⟶ D} (h : F.Shows P Q 1)
    (v : C.Obj) : Q.fare (F.obj v) = P.fare v := by
  simpa only [one_smul] using h.fare v

end

theorem Heard.iso (h : Heard K inp s i a b k Y bill Z) (e : Z ≅ Z') :
    Heard K inp s i a b k Y bill Z' := by
  obtain ⟨w, hw, m⟩ := h
  exact ⟨w, hw.iso e (Iso.refl _), m⟩

theorem Heard.value (h : Heard K inp s i a b k Y bill Z)
    (full : (Y.price I).Complete)
    (congr : ∀ {u w : Y.C.Obj}, (u ≅ w) → bill u = bill w)
    {w} (arr : Arrives (Y.price I) Z w) :
    Answer K inp s i a b k (fares Y w) (bill w) := by
  obtain ⟨v, hv, m⟩ := h
  obtain ⟨e⟩ := hv.unique arr full
  refine answer_replace m (congr e) fun z => ?_
  simpa only [fares_coe] using (Y.price z).fare_iso e

variable {C : DGCat.{0}} {X : Dial} {j : Enh C X.C}
    {T : Diag DG.seq C} {v : X.C.Obj}

theorem Heard.echo {F : Enh C Y.C}
    (h : Heard K inp s i a b k Y bill (F.comp T))
    (full : (Y.price I).Complete)
    (congr : ∀ {u w : Y.C.Obj}, (u ≅ w) → bill u = bill w)
    (arr : Arrives (X.price I) (j.comp T) v)
    {R : Dial} {g : R.C ⟶ Y.C} (shows : R.Shows Y g 1)
    {f : Enh X.C R.C} (hf : (X.price I).MapBounded (R.price I) f.h)
    (sq : DMap.mk j ≫ DMap.mk f ≫ g = DMap.mk F) :
    Answer K inp s i a b k (fares R (f.ob v)) (bill (g.obj (f.ob v))) := by
  have ar : Arrives (Y.price I) (F.comp T) (g.obj (f.ob v)) := by
    refine ((arr.map hf).map (F := g.rep) (shows I).bounded).iso ?_ (Iso.refl _)
    rw [← g.rep.comp_assoc, ← DGCat.Obj.comp_assoc]
    refine (T.pre _).h.mapIso (DMap.isoOfEq ?_)
    rwa [DMap.mk_comp, DMap.mk_comp, DMap.mk_rep]
  refine answer_replace (h.value full congr ar) rfl fun z => ?_
  rw [fares_coe, fares_coe]
  exact (shows z).fare_one _

theorem Heard.static {F : Enh C Y.C}
    (h : Heard K inp s i a b k Y bill (F.comp T))
    (arr : Arrives (X.price I) (j.comp T) v)
    {R : Dial} (full : (R.price I).Complete)
    {g : Y.C ⟶ R.C} (shows : Y.Shows R g 1)
    {f : X.C ⟶ R.C} (hf : (X.price I).MapBounded (R.price I) f.h)
    (sq : DMap.mk j ≫ f = DMap.mk F ≫ g) :
    ∃ c, Answer K inp s i a b k (fares R (f.obj v)) c := by
  obtain ⟨w, hw, m⟩ := h
  have ar : Arrives (R.price I) (g.rep.comp (F.comp T)) (f.obj v) := by
    refine (arr.map (F := f.rep) hf).iso ?_ (Iso.refl _)
    rw [← f.rep.comp_assoc, ← g.rep.comp_assoc]
    refine (T.pre _).h.mapIso (DMap.isoOfEq ?_)
    rwa [DMap.mk_comp, DMap.mk_comp, DMap.mk_rep, DMap.mk_rep]
  obtain ⟨e⟩ := ar.unique (hw.map (F := g.rep) (shows I).bounded) full
  refine ⟨_, answer_replace m rfl fun z => ?_⟩
  rw [fares_coe, fares_coe, (R.price z).fare_iso e]
  exact ((shows z).fare_one _).symm

/-- The chime emitted by an object at the beacon can be realized there
even if its dial is not itself complete. -/
theorem Arrives.realizes
    (arr : Arrives (X.price I) (j.comp T) v)
    {d : ℕ} (spin : X.Spins d)
    {chime : Hear C}
    (val : ∀ (z : ℍ) u, chime z u = (X.price z).fare (j.ob u))
    (visible : ∀ z, ∃ (A : Metal) (g : X.C ⟶ A.C), A.price.Complete ∧
      g.Shows (X.price z) A.price 1) :
    Realizes chime T (fares X v) := by
  rintro z hz
  let w : ℍ := ⟨z, hz⟩
  obtain ⟨A, g, full, hg⟩ := visible w
  refine ⟨A, g.rep.comp j, full, fun u => (hg.fare_one _).trans (val w u).symm, ?_⟩
  have hb : (X.price I).MapBounded A.price g.h := by
    have t := ((DMap.toll_id_of_close (spin I w)).trans
      (hg.toll (le_refl (0:ℝ)) (by simp))).bounded
    rwa [Category.id_comp] at t
  obtain ⟨W, u, src, ⟨e⟩⟩ := arr.map (F := g.rep) hb
  rw [g.rep.comp_assoc]
  exact ⟨W, u, src, (A.price.fare_iso e).trans
    ((hg.fare_one _).trans (fares_coe _ _ w).symm)⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Beacon
