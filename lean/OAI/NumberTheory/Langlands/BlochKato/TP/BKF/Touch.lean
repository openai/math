module

public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Bench.Division
public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.CongMat

/-!
## Touching along an element

The map identifies quotients. Expands to powers if regular.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.BKF

variable {R : Type*} {S : Type*} {T : Type*} [CommRing R] [CommRing S] [CommRing T]

structure Touch (f : R →+* S) (d : R) : Prop where
  approx (s : S) : ∃ r, f d ∣ s - f r
  reflect {r} : f d ∣ f r → d ∣ r

namespace Touch

variable {f : R →+* S} {g : S →+* T} {d e : R}

lemma comp (h : Touch f d) (k : Touch g (f d)) : Touch (g.comp f) d := by
  constructor
  · intro t
    obtain ⟨s, hs⟩ := k.approx t
    obtain ⟨r, hr⟩ := h.approx s
    refine ⟨r, ?_⟩
    simpa using dvd_add hs (map_dvd g hr)
  · exact fun q => h.reflect (k.reflect q)

lemma right (h : Touch f d) (k : Touch (g.comp f) d) : Touch g (f d) where
  approx t := (k.approx t).elim fun _ q => ⟨_, q⟩
  reflect {s} hg := by
    obtain ⟨r, hr⟩ := h.approx s
    have hd : d ∣ r := k.reflect (by
      change g (f d) ∣ g (f r)
      simpa using dvd_sub hg (map_dvd g hr))
    simpa using dvd_add hr (map_dvd f hd)

lemma middle (h : Touch (g.comp f) d)
    (hg : ∀ s, g (f d) ∣ g s → f d ∣ s) :
    Touch f d where
  approx s := (h.approx (g s)).imp fun _ q => hg _ (by rw [map_sub]; exact q)
  reflect k := h.reflect (map_dvd g k)

lemma equiv (f : R ≃+* S) (d) : Touch f.toRingHom d where
  approx s := ⟨f.symm s, by simp⟩
  reflect h := by simpa using map_dvd f.symm h

lemma mul (h : Touch f d) (k : Touch f e) (reg : IsRegular (f d)) :
    Touch f (d * e) := by
  constructor
  · intro s
    obtain ⟨r, t, h⟩ := h.approx s
    obtain ⟨r', k⟩ := k.approx t
    exact ⟨r + d * r', by rw [map_mul, map_add, map_mul, ← sub_sub, h, ← mul_sub]; exact mul_dvd_mul_left _ k⟩
  · intro r q
    rw [map_mul] at q
    obtain ⟨x, rfl⟩ := h.reflect ((dvd_mul_right _ _).trans q)
    rw [map_mul] at q
    exact mul_dvd_mul_left _ (k.reflect (dvd_cancel reg q))

lemma pow (h : Touch f d) (reg : IsRegular (f d)) (n : ℕ) : Touch f (d ^ n) := by
  induction n with
  | zero => rw [pow_zero]; constructor <;> simp
  | succ _ ih => rw [pow_succ']; exact h.mul ih reg

lemma of_dvd (h : Touch f d) (he : e ∣ d) : Touch f e where
  approx s := (h.approx s).imp (fun _ q => (map_dvd f he).trans q)
  reflect := by
    rintro r ⟨x, hx⟩
    obtain ⟨t, ht⟩ := h.approx x
    have : d ∣ r - e * t := h.reflect (by
      rw [map_sub, map_mul, hx, ← mul_sub]
      exact dvd_mul_of_dvd_right ht _)
    simpa using dvd_add (he.trans this) (dvd_mul_right e t)

lemma lift (h : Touch f d) (k : R →+* T) (hd : k d = 0) :
    ∃ g : S →+* T, ∀ r, g (f r)=k r := by
  let v := (red (f d)).comp f
  have sur : Function.Surjective v := by
    intro s
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
    obtain ⟨r, hr⟩ := h.approx s
    exact ⟨r, (Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr hr)).symm⟩
  have ker : RingHom.ker v ≤ RingHom.ker k := by
    intro x hx
    obtain ⟨y, rfl⟩ := h.reflect (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hx))
    exact RingHom.mem_ker.mpr (by rw [map_mul, hd, zero_mul])
  exact ⟨(v.liftOfSurjective sur ⟨k, ker⟩).comp (red _), fun r => by
    change v.liftOfSurjective sur ⟨k, ker⟩ (v r) = _
    exact RingHom.liftOfSurjective_comp_apply ..⟩

lemma unique (h : Touch f d) {g g' : S →+* T} (hd : g (f d) = 0)
    (e : ∀ r, g (f r) = g' (f r)) (s : S) : g s = g' s := by
  obtain ⟨r, t, ht⟩ := h.approx s
  rw [sub_eq_iff_eq_add.mp ht, map_add, map_add, map_mul, map_mul, ← e d, hd, zero_mul, zero_mul, e]

lemma mat {ι κ : Type*} (h : Touch f d) (A : Matrix ι κ S) :
    ∃ B : Matrix ι κ R, CongMat (f d) A (B.map f) := by
  choose b hb using fun i j => h.approx (A i j)
  exact ⟨Matrix.of b, CongMat.of_entry hb⟩

lemma congr {ι κ : Type*} (h : Touch f d) {A B : Matrix ι κ R}
    (k : CongMat (f d) (A.map f) (B.map f)) : CongMat d A B :=
  CongMat.of_entry fun i j => h.reflect (by rw [map_sub]; exact k.entry i j)

end Touch

variable {p : ℕ}

namespace Bench.Good
variable {b : Bench p R} {n : ℕ} {d : R} {c : ℕ}

lemma touch (h : b.Good n d c) : Touch (b.iQ n) (b.loc d) where
  approx x := by rw [b.iQ_loc]; exact h.approximate x
  reflect hx := h.reflect (by rwa [b.iQ_loc] at hx)

lemma touch' (h : b.Good n d c) [Algebra R S] [IsLocalization.Away (p : R) S]
    (f : S →+* b.B n) (hf : ∀ x, f (algebraMap R S x)=b.i n x) :
    Touch f (algebraMap R S d) := by
  let e := IsLocalization.algEquiv (Submonoid.powers (p : R)) S b.Coeff
  have : f = (b.iQ n).comp e.toRingEquiv.toRingHom :=
    IsLocalization.ringHom_ext (Submonoid.powers (p : R))
      (RingHom.ext fun x => by
        change f _ = b.iQ n (e _)
        rw [hf,e.commutes,b.iQ_loc])
  rw [this]
  apply (Touch.equiv _ _).comp
  change Touch _ (e _)
  rw [e.commutes]
  exact h.touch

end Bench.Good

end OAI.NumberTheory.Langlands.BlochKato.TP.BKF
