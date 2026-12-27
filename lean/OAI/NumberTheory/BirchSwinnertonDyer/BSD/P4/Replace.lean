module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station.Shows
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Zone

/-!
# Equality and substitution on a single gate
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Log

variable {α I : Type}
variable {R : Realization} [R.World] {b : Budget α} {B : α → AxBlock ℝ I}
variable {T : Type} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
variable [Finite I] [LinearOrder I] {D : Dial b I T}


omit [Finite I] [LinearOrder I] in
lemma Gate.WF.key_wfAt {k : Gate b I} (h : k.WF) (i : α) (p : Nat.Primes) :
    (k.key i).WFAt p := by
  refine ⟨h.key i, ?_⟩
  cases k <;> simp

lemma Sonde.accurate_gate (s : Sonde R b B) (D : Dial b I T)
    {k : Gate b I} (hk : k.WF) :
    s.sense.Accurate (k.key s.i).zone.Fits (s.cuts D (k.cuts D)) (k.key s.i).Labels := by
  rw [Sonde.cuts_gate]
  exact s.sense.accurate_key (hk.key_wfAt ..)

namespace Station

variable {S : Station R B D} {k : Gate b I} {ps qs : List (Cut T)} {d d' e : T}
variable {x y z u v : α → Wrd I}
variable {f f' : ∀ i, WOp (x i) (y i)} {g : ∀ i, WOp (y i) (z i)} {j : ∀ i, WOp (u i) (v i)}


lemma Shows.rel_gate (hk : k.WF)
    {s : Sonde R b B} {a : Sat (S.slot x (k.cuts D)) (S.slot y (k.cuts D)) d}
    {M : s.sense.TestMat (x s.i) (y s.i)}
    (ha : S.Shows s (k.key s.i).zone.Fits a M)
    {j : WOp (x s.i) (y s.i)} (hc : j.cost ≤ D.eval s.i d)
    (hs : j.Single (k.key s.i)) (hv : j.Avail)
    (he : ∀ l, (k.key s.i).Labels l → M l = j.testMat s.p s.n l) :
    (ha.src.test s).Rel (ha.tgt.test s) a (j.eval s.sense (s.cuts D (k.cuts D))) :=
  ha.rel_eval (s.accurate_gate D hk) hc (hs.admits_gate s D hv).heard
    (hs.fits (WZone.fits_zone _)) he

namespace Has

variable (hf : S.Has (k.cuts D) d f)
    (hs : ∀ i, (f i).Single (k.key i))
include hf hs

lemma shows_gate (s : Sonde R b B) :
    S.Shows s (k.key s.i).zone.Fits (S.eval (k.cuts D) d f) ((f s.i).testMat s.p s.n) :=
  hf.shows s ((hs s.i).fits (WZone.fits_zone _))

lemma replace (hk : k.WF)
    (hs' : ∀ i, (f' i).Single (k.key i))
    (hv : ∀ i, (f' i).Avail)
    (hc : ∀ i, (f' i).cost ≤ D.eval i d)
    (he : ∀ i p l, (k.key i).Labels l → (f i).mat p l = (f' i).mat p l) :
    S.Has (k.cuts D) d f' :=
  ⟨hf.src,hf.tgt,hc,fun s => (hs' _).admits_gate s D (hv _),
    S.eval (k.cuts D) d f, fun s =>
    (hf.shows_gate hs s).rel_gate hk (hc _) (hs' _) (hv _) fun l hl => by
      rw [WOp.testMat, he _ _ _ hl]; rfl⟩

lemma eval_eq (hk : k.WF)
    (hf' : S.Has (k.cuts D) d f')
    (hs' : ∀ i, (f' i).Single (k.key i))
    (he : ∀ i p l, (k.key i).Labels l → (f i).mat p l = (f' i).mat p l) :
    S.eval (k.cuts D) d f = S.eval (k.cuts D) d f' :=
  ext_shows hf.src hf.tgt fun s =>
    (hf.shows_gate hs s).compared (hf'.shows_gate hs' s) (s.accurate_gate D hk)
      fun l hl => by rw [WOp.testMat, he _ _ _ hl]; rfl

end Has

namespace Works

variable (hf : S.Works k d f)
include hf

lemma shows (s : Sonde R b B) :
    S.Shows s (k.key s.i).zone.Fits (S.eval (k.cuts D) d f) ((f s.i).testMat s.p s.n) :=
  hf.has.shows_gate hf.single s

lemma replace (hs : ∀ i, (f' i).Single (k.key i)) (hv : ∀ i, (f' i).Avail)
    (hc : ∀ i, (f' i).cost ≤ D.eval i d)
    (he : ∀ i p l, (k.key i).Labels l → (f i).mat p l = (f' i).mat p l) :
    S.Works k d f' :=
  ⟨hf.wf, hs, hv, hf.has.replace hf.single hf.wf hs hv hc he,
    fun hw => (hf.has_right hw).replace (fun i => (hf.single i).right _) hf.wf
      (fun i => (hs i).right _) (fun i => (hv i).right _) (by simpa)
      (fun i p l h => by rw [WOp.mat_right, WOp.mat_right, he _ _ _ h])⟩

lemma eval_eq (hf' : S.Works k d f')
    (he : ∀ i p l, (k.key i).Labels l → (f i).mat p l = (f' i).mat p l) :
    S.eval (k.cuts D) d f = S.eval (k.cuts D) d f' :=
  hf.has.eval_eq hf.single hf.wf hf'.has hf'.single he

lemma eval_zero (he : ∀ i p l, (k.key i).Labels l → (f i).mat p l = 0) :
    S.eval (k.cuts D) d f = 0 :=
  ext_shows hf.has.src hf.has.tgt fun s =>
    (hf.shows s).compared_zero (s.accurate_gate D hf.wf)
      fun l hl => by rw [WOp.testMat, he _ _ _ hl]; simp


end Works

section Linear

variable (hk : k.WF)
    (hx : S.Slot (k.cuts D) x) (hy : S.Slot (k.cuts D) y)
    {ι : Type*} (t : Finset ι) (n : ι → ℤ)
    (F : ι → ∀ i, WOp (x i) (y i))
    (hs : ∀ j ∈ t, ∀ i, (F j i).Single (k.key i))
    (hh : ∀ j ∈ t, S.Has (k.cuts D) d (F j))
    (hf : ∀ i, (f i).Single (k.key i))
    (hv : ∀ i, (f i).Avail)
    (hc : ∀ i, (f i).cost ≤ D.eval i d)

include hx hy hs hh

private lemma shows_linear (s : Sonde R b B) :
    S.Shows s (k.key s.i).zone.Fits (∑ j ∈ t, n j • S.eval (k.cuts D) d (F j))
      (∑ j ∈ t, n j • (F j s.i).testMat s.p s.n) :=
  .sum hx hy t fun j hj => ((hh j hj).shows_gate (hs j hj) s).zsmul _

include hk

lemma linear_zero (he : ∀ i p l, (k.key i).Labels l →
    ∑ j ∈ t, n j • (F j i).mat p l = 0) :
    ∑ j ∈ t, n j • S.eval (k.cuts D) d (F j) = 0 :=
  ext_shows hx hy fun s =>
    (shows_linear hx hy t n F hs hh s).compared_zero (s.accurate_gate D hk)
      fun l hl => by
        rw [Finset.sum_apply]
        simp only [Pi.smul_apply]
        rw [WOp.sum_zsmul_testMat, he _ _ _ hl]
        simp


variable (he : ∀ i p l, (k.key i).Labels l →
      ∑ j ∈ t, n j • (F j i).mat p l = (f i).mat p l)
include hf hv hc he

lemma rel_linear (s : Sonde R b B) :
    (hx.test s).Rel (hy.test s) (∑ j ∈ t, n j • S.eval (k.cuts D) d (F j))
      ((f s.i).eval s.sense (s.cuts D (k.cuts D))) :=
  (shows_linear hx hy t n F hs hh s).rel_gate hk (hc _) (hf _) (hv _) fun l hl => by
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply]
    rw [WOp.sum_zsmul_testMat, he _ _ _ hl]
    rfl

lemma has_linear : S.Has (k.cuts D) d f :=
  ⟨hx,hy,hc,fun s => (hf _).admits_gate s D (hv _),
    _, rel_linear hk hx hy t n F hs hh hf hv hc he⟩

lemma eval_linear :
    S.eval (k.cuts D) d f = ∑ j ∈ t, n j • S.eval (k.cuts D) d (F j) :=
  (has_linear hk hx hy t n F hs hh hf hv hc he).eval_unique _
    (rel_linear hk hx hy t n F hs hh hf hv hc he)

end Linear

lemma works_linear [S.Standard]
    (hk : k.WF) (hx : S.Valid x) (hy : S.Valid y)
    {ι : Type*} (t : Finset ι) (n : ι → ℤ)
    (F : ι → ∀ i, WOp (x i) (y i))
    (hh : ∀ j ∈ t, S.Works k d (F j))
    (hf : ∀ i, (f i).Single (k.key i))
    (hv : ∀ i, (f i).Avail)
    (hc : ∀ i, (f i).cost ≤ D.eval i d)
    (he : ∀ i p l, (k.key i).Labels l →
      ∑ j ∈ t, n j • (F j i).mat p l = (f i).mat p l) :
    S.Works k d f where
  wf := hk
  single := hf
  avail := hv
  has := has_linear hk (S.gate hk hx) (S.gate hk hy) t n F
    (fun j hj => (hh j hj).single) (fun j hj => (hh j hj).has) hf hv hc he
  has_right {w} hw :=
    has_linear hk (S.gate hk (S.valid_mul hx hw)) (S.gate hk (S.valid_mul hy hw))
      t n (fun j i => (F j i).right (w i))
      (fun j hj i => ((hh j hj).single i).right _)
      (fun j hj => (hh j hj).has_right hw)
      (fun i => (hf i).right _) (fun i => (hv i).right _) (by simpa)
      (fun i p l hl => by
        simp only [WOp.mat_right]
        rw [← he i p l hl]
        ext
        simp [Matrix.sum_apply, Finset.sum_mul, mul_assoc])

end Station
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
