module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Twice.Lantern.LanternBase
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineGen
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Panel

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Twice.Lantern

open Common BSDSpec.P8.VII

open CategoryTheory LineBundle LineMod

variable {R S : Type} [CommRing R] [CommRing S]
  {f : ℚ →+* R} {g : ℚ →+* S}
  {M N : LineBundle J.space}


structure Symmetry (M : LineBundle J.space) where
  app {R : Type} [CommRing R] {f : ℚ →+* R} (x y : J.pt f) (h : -x = y) :
    (M.fiber x).LEq (M.fiber y)
  natural {R S : Type} [CommRing R] [CommRing S] {f : ℚ →+* R} {g : ℚ →+* S}
    {x y : J.pt f} {x' y' : J.pt g} (i : R →+* S) (hi : i.comp f = g)
    (hx : J.toGS.map i hi x = x') (hy : J.toGS.map i hi y = y')
    (h : -x = y) (h' : -x' = y') :
    Sq (M.map i hi hx) (M.map i hi hy) (app x y h) (app x' y' h')
  norm {R : Type} [Field R] {f : ℚ →+* R} :
    app (f := f) 0 0 neg_zero = .refl _ _

abbrev neg : J.space ⟶ J.space := (-𝟙 J.toGS).space

namespace Symmetry

def iso (s : Symmetry M) : M.Iso (M.pull neg) where
  app x := s.app x _ rfl
  naturality i hi hx := s.natural i hi hx (point_naturality neg hx) _ _

theorem uniq (s t : Symmetry M) (x y : J.pt f) (h : -x = y) :
    s.app x y h = t.app x y h := by
  have zero (z : J.pts ℚ) (hz : -0 = z) : s.app 0 z hz = t.app 0 z hz := by
    obtain rfl : 0 = z := neg_zero.symm.trans hz
    rw [s.norm, t.norm]
  obtain ⟨b⟩ : Nonempty (M.fiber (0 : J.pts ℚ)).Frame := inferInstance
  have e : s.iso = t.iso := by
    exact Iso.rigid _ _ (.of (0 : J.pts ℚ)) (J.toGS.rigid_eval _) b
      (congrArg b.map (zero _ rfl))
  subst y
  exact congrArg (fun u => Iso.app u x) e

def via (s : Symmetry M) (u : M.Iso N) : Symmetry N where
  app x y h := (u.app x).symm.trans ((s.app x y h).trans (u.app y))
  natural i hi hx hy h h' :=
    Sq.trans (Sq.symm (u.naturality i hi hx))
      ((s.natural i hi hx hy h h').trans (u.naturality i hi hy))
  norm := by intros; rw [s.norm]; simp

def tensor (s : Symmetry M) (t : Symmetry N) : Symmetry (M * N) where
  app x y h := tcongr (s.app x y h) (t.app x y h)
  natural i hi hx hy h h' :=
    (s.natural i hi hx hy h h').tensor (t.natural i hi hx hy h h')
  norm := by
    intro k _ f
    rw [s.norm,t.norm]
    ext x
    induction x using tensor_ind <;> simp [*]
    rfl

def pull (s : Symmetry M) (m : J.toGS ⟶ J.toGS) : Symmetry (M.pull m.space) where
  app x y h := s.app (m.app _ x) (m.app _ y) ((map_neg ..).symm.trans (congrArg _ h))
  natural i hi hx hy _ _ := s.natural i hi
    (point_naturality m.space hx) (point_naturality m.space hy) _ _
  norm := by
    intro k _ f
    have e (a : J.pt f) (ha : a = 0) (h : -a = a) :
        s.app a a h = .refl _ _ := by subst a; rw [s.norm]
    exact e _ (map_zero _) _

end Symmetry

def Safe (t : M.Section) : Prop :=
  ∃ s : Symmetry M, ∀ {R : Type} [CommRing R] {f : ℚ →+* R}
    (x y : J.pt f) (h : -x = y), s.app x y h (t.app x) = t.app y

variable {t : M.Section}

theorem Safe.app (ht : Safe t) (s : Symmetry M) (x y : J.pt f) (h : -x = y) :
    s.app x y h (t.app x) = t.app y := by
  obtain ⟨s',e⟩ := ht
  rw [s.uniq s', e]

theorem Safe.via (ht : Safe t) (u : M.Iso N) : Safe (u.sections t) := by
  obtain ⟨s,e⟩ := ht
  refine ⟨s.via u, ?_⟩
  intro R _ f x y h
  simp [Symmetry.via,e]

theorem Safe.pull (ht : Safe t) (m : J.toGS ⟶ J.toGS) :
    Safe (t.pull m.space) := by
  obtain ⟨s,e⟩ := ht
  exact ⟨s.pull m, fun _ _ _ => e _ _ _⟩

theorem Safe.mul (ht : Safe t) {w : N.Section} (hw : Safe w) : Safe (t.mul w) := by
  obtain ⟨s,e⟩ := ht
  obtain ⟨s',e'⟩ := hw
  refine ⟨s.tensor s', ?_⟩
  intro R _ f x y h
  exact (tcongr_tmul ..).trans (congrArg₂ tmul (e x y h) (e' x y h))

theorem section_sum {ι : Type} (a : Finset ι) (v : ι → M.Section) (x : J.pt f) :
    (∑ i ∈ a, v i).app x = ∑ i ∈ a, (v i).app x :=
  map_sum (M.evalSection x) _ _

theorem Safe.sum {ι : Type} [Fintype ι] [Nonempty ι]
    (c : ι → ℚ) (v : ι → M.Section) (h : ∀ i, Safe (v i)) :
    Safe (∑ i, c i • v i) := by
  obtain ⟨s,-⟩ := h (Classical.arbitrary ι)
  refine ⟨s, ?_⟩
  intro R _ f x y e
  rw [section_sum, section_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Safe.app (h i)]

abbrev fold (M : LineBundle J.space) := M * M.pull neg

def folded (t : M.Section) : (fold M).Section := t.mul (t.pull neg)

namespace Fold

def turn (M : LineBundle J.space) (x y x' y' : J.pt f) (h : y = x') (h' : x = y') :
    (M.fiber x * M.fiber y).LEq (M.fiber x' * M.fiber y') :=
  h ▸ h' ▸ comm _ _

theorem turn_mul (t : M.Section) (x y x' y' : J.pt f) (h : y = x') (h' : x = y') :
    turn M x y x' y' h h' (tmul (t.app x) (t.app y)) =
    tmul (t.app x') (t.app y') := by subst x' y'; exact comm_tmul ..

theorem turn_natural
    {x y x₂ y₂ : J.pt f} {x' y' x₂' y₂' : J.pt g}
    (i : R →+* S) (hi : i.comp f = g)
    (hx : J.toGS.map i hi x = x') (hy : J.toGS.map i hi y = y')
    (hx₂ : J.toGS.map i hi x₂ = x₂') (hy₂ : J.toGS.map i hi y₂ = y₂')
    (a : y = x₂) (b : x = y₂) (a' : y' = x₂') (b' : x' = y₂') :
    Sq ((M.map i hi hx).tensor (M.map i hi hy)) ((M.map i hi hx₂).tensor (M.map i hi hy₂))
      (turn M _ _ _ _ a b) (turn M _ _ _ _ a' b') := by
  subst x₂ y₂
  cases a'
  cases b'
  exact Sq.comm

theorem turn_same [IsLocalRing R] {x y : J.pt f} (h : y = x) :
    turn M x y x y h h.symm = .refl _ _ := by
  subst y
  obtain ⟨e⟩ : Nonempty (M.fiber x).Frame := inferInstance
  ext a
  rw [← (e.mul e).coord_smul_val a]
  change comm _ _ (_ • tmul e.val e.val) = _
  rw [map_smul,comm_tmul]
  rfl

def symmetry (M : LineBundle J.space) : Symmetry (fold M) where
  app x y h := turn M x (-x) y (-y) h (neg_eq_iff_eq_neg.mp h)
  natural i hi hx hy h h' := turn_natural i hi hx (point_naturality neg hx)
    hy (point_naturality neg hy) h _ h' _
  norm := turn_same neg_zero

end Fold

theorem safe_fold (t : M.Section) : Safe (folded t) :=
  ⟨Fold.symmetry M, fun _ _ _ => Fold.turn_mul ..⟩

abbrev L := fold J.pol.L
def candle : L.Section := folded J.θ

def Thin (t : M.Section) (x : J.pt f) (z : R) : Prop :=
  ∃ b : (M.fiber x).Frame, b.coord (t.app x) ∣ z

structure Burn (n : ℕ) (t : M.Section) : Prop where
  safe : Safe t
  ne {K : Type} [Field K] [CharZero K] (p : PairPt K) : t.app (rep p) ≠ 0
  thin {R : Type} [CommRing R] {f : ℚ →+* R} (x : J.pt f) (z : R) :
    Thin J.θ x z → Thin J.θ (-x) z → Thin t x (z ^ n)

theorem candle_burn : Burn 2 candle where
  safe := safe_fold _
  ne p := by
    change tmul (J.θ.app _) (J.θ.app (-rep p)) ≠ 0
    rw [Ne,tmul_eq_zero,not_or,← rep_flip]
    exact ⟨theta_rep p,theta_rep _⟩
  thin x z := by
    rintro ⟨a,ha⟩ ⟨b,hb⟩
    refine ⟨a.mul b, ?_⟩
    exact (a.coord_mul b _ _).symm ▸ by rw [sq]; exact mul_dvd_mul ha hb

theorem qchar {k : Type} [Field k] (f : ℚ →+* k) : CharZero k :=
  ⟨fun _ _ h => (Nat.cast_injective (R := ℚ)) (f.injective (by rwa [map_natCast,map_natCast]))⟩

namespace Burn

variable {n : ℕ}

theorem sq (ht : Burn n t) : Burn (n+n) (t.mul t) where
  safe := ht.safe.mul ht.safe
  ne p := mt (tmul_eq_zero ..).mp (not_or.mpr ⟨ht.ne p,ht.ne p⟩)
  thin x z hx hy := by
    obtain ⟨a,h⟩ := ht.thin x z hx hy
    refine ⟨a.mul a, ?_⟩
    exact (a.coord_mul a _ _).symm ▸ by rw [pow_add]; exact mul_dvd_mul h h

variable (ht : Burn n t) {K : Type} [Field K] [CharZero K]
include ht

theorem spans (p : PairPt K) : t.SpansAt (rep p) :=
  (t.spansAt_field _).mpr (ht.ne p)

def ratio (u : M.Section) (p : PairPt K) : K :=
  (ht.spans p).frame.coord (u.app _)

theorem ratio_eq (u : M.Section) (p : PairPt K) (c : K) :
    ht.ratio u p = c ↔ u.app (rep p) = c • t.app (rep p) :=
  eq_comm.trans (((ht.spans p).frame.eq_coord_iff ..).trans eq_comm)

theorem ratio_even {u : M.Section} (hu : Safe u) (p : PairPt K) :
    ht.ratio u (flipPair p) = ht.ratio u p := by
  apply (ht.ratio_eq ..).mpr
  obtain ⟨s,_⟩ := ht.safe
  simpa only [map_smul,hu.app s,ht.safe.app s] using
    congrArg (s.app _ _ (rep_flip p).symm) ((ht.ratio_eq u p _).mp rfl)

theorem chart_ne {k : Type} [Field k] (f : ℚ →+* k) (p : PairPt k) :
    t.app (J.chart.app f p) ≠ 0 := by
  have := qchar f
  obtain rfl : algebraMap ℚ k = f := Subsingleton.elim _ _
  rw [chart_pair]
  exact ht.ne p

open PairSpace in
theorem exists_spread {u : M.Section} (hu : Safe u) :
    ∃ f, ∀ {K : Type} [Field K] [CharZero K] (p : PairPt K), ht.ratio u p = spread f p := by
  let x := J.chart.app (algebraMap ℚ _) (universal ℚ)
  obtain ⟨a,ha⟩ : ∃ a, a • t.app x = u.app x := by
    refine t.spansAt_of_field x ?_ _
    intro k _ i
    unfold x
    rw [← J.chart.naturality]
    exact ht.chart_ne _ _
  refine spread_of_even _ (ht.ratio_even hu) a ?_
  intro k _ _ i
  have hi : i.comp (algebraMap ℚ _) = algebraMap ℚ k := Subsingleton.elim _ _
  have hx : J.space.map i hi x = rep ((universal ℚ).map i) :=
    (J.chart.naturality i hi _).symm.trans (chart_pair _)
  apply (ht.ratio_eq ..).mpr
  simpa using congrArg (M.map i hi hx) ha.symm

theorem ratio_bounded (u : M.Section)
    (x : J.pt f) (z : R) (hx : Thin J.θ x z) (hy : Thin J.θ (-x) z)
    (p : PairPt K) (i : R →+* K) (hi : i.comp f = algebraMap ℚ _)
    (h : J.toGS.map i hi x = rep p) :
    ∃ a : R, i a = i z ^ n * ht.ratio u p := by
  obtain ⟨b,k,hk⟩ := ht.thin x z hx hy
  refine ⟨b.coord (u.app x) * k, ?_⟩
  rw [← map_pow,hk,map_mul,map_mul,(M.map i hi h).coord,(M.map i hi h).coord,
    u.naturality,t.naturality,(ht.ratio_eq u p _).mp rfl, map_smul,smul_eq_mul]
  ring

end Burn
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Twice.Lantern
