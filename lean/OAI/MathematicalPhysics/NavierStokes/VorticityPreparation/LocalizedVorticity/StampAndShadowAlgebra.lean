module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Shadow
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.ClimateBasic
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Compose
import OAI.Analysis.IncompressibleFlow.Vorticity.Algebra

/-!
# Stamp and shadow algebra
-/

open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.NormEstimates
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

public section

namespace VorticityPreparation.LocalizedVorticity

open Set Replay SDK
open scoped FastNormed FastVector Finance

/-! ## Stamp algebra -/

section

variable {x y : ℝ}

namespace Caps

variable (c : Caps) [c.Funds]

omit [c.Funds] in
theorem reserve_deep (h : x ≤ c.u 80000) : c.reserve x = c.D :=
  ite_eq_left h

theorem reserve_low (x) : c.j 7800 ≤ c.reserve x := by
  unfold reserve; split
  · exact c.j_mono (by decide)
  · exact le_rfl

theorem reserve_pos (x) : 0 < c.reserve x := lt_of_lt_of_le (by pay []) (c.reserve_low x)

theorem reserve_high (x) : c.reserve x ≤ c.D := by
  unfold reserve; split
  · exact le_rfl
  · exact c.j_mono (by decide)

theorem reserve_anti : Antitone c.reserve := by
  intro x y h
  by_cases hy : y ≤ c.u 80000
  · rw [c.reserve_deep (h.trans hy)]
    exact c.reserve_high y
  · rw [reserve, ite_eq_right hy]
    exact c.reserve_low x

private theorem err_le (hx : 1 ≤ x) (h : x ≤ y) :
    (c.wallet x).err ≤ (x - 1) / c.reserve y :=
  div_le_div_of_nonneg_left (sub_nonneg.mpr hx) (c.reserve_pos y) (c.reserve_anti h)

theorem wallet_mono (hx : 1 ≤ x) (h : x ≤ y) : c.wallet x ≤ c.wallet y :=
  have h' := sub_le_sub_right h 1
  ⟨le_rfl, h', h, (c.err_le hx h).trans
    (div_le_div_of_nonneg_right h' (c.reserve_pos y).le)⟩

theorem wallet_seq (hx : 1 ≤ x) (hy : 1 ≤ y) :
    (c.wallet x).seq (c.wallet y) ≤ c.wallet (x * y) := by
  have h : (x - 1) + (y - 1) ≤ x * y - 1 := by
    rw [← sub_nonneg, show x * y - 1 - ((x - 1) + (y - 1)) = (x - 1) * (y - 1) by ring]
    exact mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)
  refine ⟨max_le le_rfl le_rfl, h, le_rfl, ?_⟩
  refine (add_le_add (c.err_le hx (show x ≤ x * y by pay [hx, hy]))
    (c.err_le hy (show y ≤ x * y by pay [hx, hy]))).trans ?_
  rw [← add_div]
  exact div_le_div_of_nonneg_right h (c.reserve_pos _).le

end Caps

namespace Stamp

variable {c : Caps} [c.Funds] {S T : MotionSchedule} {e : Env} {F G H : VF} {K K' : Track}

theorem mono (h : Stamp c S x e F G K) (hl : x ≤ y) : Stamp c S y e F G K :=
  Track.Good.mono h (c.wallet_mono h.gain.one_le hl)

theorem seq (h : Stamp c S x e F G K) (k : Stamp c T y e G H K')
    (he : S.b = T.a) :
    Stamp c (S.seq T) (x * y) e F H (splice S.b K K') :=
  Track.Good.mono (Track.Good.seq h k he) (c.wallet_seq h.gain.one_le k.gain.one_le)

end Stamp

end

/-! ## Shadow algebra

Weakening, congruence and sequencing. See also `Cord` for the
algebra of input/output ties and below for transferring
to a new environment.
-/

section

variable {ι κ μ : Type}
variable {c : Caps} {S T : MotionSchedule} {A : Board ι} {B : Board κ} {C : Board μ}
  {e e' : Env} {x : ι → VF} {y : κ → VF} {z : μ → VF}
  {J J' : ℝ → VF} {u u' v g g' t t' : ℝ} {tag tag' : Tag κ} {tag₂ tag₃ : Tag μ}

namespace Replay

variable {f : ι → VF} {y' : κ → VF} {K : Track}

theorem Hit.weaken (h : Hit c S A B y J g t tag e f y' K) (ht : t ≤ t') :
    Hit c S A B y J g t' tag e f y' K :=
  { h with
    near := fun i => (h.near i).mono ht
    emits := fun s hs => (h.emits s hs).mono ht }

theorem Admits.pos (h : Admits c S A e x u t e' f) : 0 < t := by
  pay [h.floor]

theorem Admits.reduce (h : Admits c S A e x u t e' f) (hu : u' ≤ u) :
    Admits c S A e x u' t e' f :=
  { h with cap := (mul_le_mul_of_nonneg_right hu h.pos.le).trans h.cap }

theorem Hit.mono [c.Funds] (h : Hit c S A B y J g t tag e f y' K) (hg : g ≤ g') :
    Hit c S A B y J g' t tag e f y' K :=
  { h with stamp := h.stamp.mono hg }

end Replay

namespace Shadow

theorem retag (h : Shadow c S A B e x y J u g tag)
    (ht : ∀ {E K y'}, tag E K y' → tag' E K y') :
    Shadow c S A B e x y J u g tag' :=
  { h with
    replay := by
      obtain ⟨a, ha⟩ := h.replay
      exact ⟨a, fun h => { ha.hit h with tagged := ht (ha.hit h).tagged }, ha.hol⟩ }

theorem plain (h : Shadow c S A B e x y J u g tag) : Shadow c S A B e x y J u g :=
  h.retag fun _ => trivial

theorem congr (h : Shadow c S A B e x y J u g tag) (he : EqOn J' J S.J) :
    Shadow c S A B e x y J' u g tag :=
  { h with
    replay := by
      obtain ⟨a, ha⟩ := h.replay
      exact ⟨a, fun h => { ha.hit h with emits := fun s hs => he hs ▸ (ha.hit h).emits s hs },
        ha.hol⟩ }

variable [c.Funds]

theorem mono (h : Shadow c S A B e x y J u g tag) (hu : u ≤ u') (hg : g ≤ g') :
    Shadow c S A B e x y J u' g' tag where
  le := h.le
  price := h.price.trans hu
  gain := h.gain.trans hg
  replay := by
    obtain ⟨a, ha⟩ := h.replay
    refine ⟨a, fun h => ?_, fun h => ha.hol (fun z hz => (h z hz).reduce hu)⟩
    exact ((ha.hit (h.reduce hu)).mono hg).weaken (mul_le_mul_of_nonneg_right hu h.pos.le)

theorem seq_tagged (h : Shadow c S A B e x y J u g tag)
    (k : Shadow c T B C e y z J' v g' tag₂) (he : S.b = T.a)
    (ht : ∀ {t E f y' z' K K'},
      Admits c (S.seq T) A e x (u * v) t E f →
      Hit c S A B y J g (u * t) tag E f y' K →
      Hit c T B C z J' g' (v * (u * t)) tag₂ E y' z' K' →
      tag₃ E (splice S.b K K') z') :
    Shadow c (S.seq T) A C e x z (splice S.b J J') (u * v) (g * g') tag₃ where
  le := h.le.trans (he.le.trans k.le)
  price := one_le_mul_of_one_le_of_one_le h.price k.price
  gain := one_le_mul_of_one_le_of_one_le h.gain k.gain
  replay := by
    obtain ⟨a, ha⟩ := h.replay
    obtain ⟨b, hb⟩ := k.replay
    have l := MotionSchedule.left_subset he k.le
    have r := MotionSchedule.right_subset he h.le
    have lp : u ≤ u * v := by pay [h.price, k.price]
    have la {t E f} (d : Admits c (S.seq T) A e x (u * v) t E f) :
        Admits c S A e x u t E f :=
      { d.reduce lp with bias := d.bias.mono l }
    have ra {t E f} (d : Admits c (S.seq T) A e x (u * v) t E f) :
        Admits c T B e y v (u * t) E (a.out E f) :=
      have ht : t ≤ u * t := by pay [h.price, d.floor]
      ⟨(ha.hit (la d)).has, (ha.hit (la d)).near, (d.bias.mono r).relax ht,
        d.floor.trans ht, by rw [← mul_assoc, mul_comm v]; exact d.cap⟩
    let run E f := splice S.b (a.record E f) (b.record E (a.out E f))
    refine ⟨⟨run, fun E f => b.out E (a.out E f)⟩, ?_, ?_⟩
    · intro t E f d
      have L := ha.hit (la d)
      have R := hb.hit (ra d)
      rw [mul_comm u v, mul_assoc]
      refine ⟨R.has, R.near, ?_, L.stamp.seq R.stamp he, ht d L R⟩
      intro s hs
      change SupLe (splice _ _ _ _ - _) _
      rcases lt_or_ge s S.b with hlt | hle
      · simp only [splice, ite_eq_left hlt]
        exact (L.emits s ⟨hs.1, hlt⟩).mono (by pay [k.price, h.price, d.floor])
      · simp only [splice, ite_eq_right hle.not_gt]
        exact R.emits s ⟨he.ge.trans hle, hs.2⟩
    · intro t E f d hE hf
      obtain ⟨L, P⟩ := ha.hol (fun z hz => la (d z hz)) (hE.mono l) hf
      obtain ⟨R, Q⟩ := hb.hol (fun z hz => ra (d z hz)) (hE.mono r) P
      exact ⟨L.seq R he, Q⟩

theorem seq (h : Shadow c S A B e x y J u g tag)
    (k : Shadow c T B C e y z J' v g' tag₂) (he : S.b = T.a) :
    Shadow c (S.seq T) A C e x z (splice S.b J J') (u * v) (g * g') :=
  h.seq_tagged k he fun _ _ _ => trivial

theorem seq_dress (h : Shadow c S A B e x y J u g tag)
    (k : Shadow c T B C e y z J' v g' (Dress c T)) (he : S.b = T.a) :
    Shadow c (S.seq T) A C e x z (splice S.b J J') (u * v) (g * g') (Dress c (S.seq T)) :=
  h.seq_tagged k he fun _ _ R i hi hp =>
    R.tagged i hi (hp.mono (Ico_subset_Ico (h.le.trans he.le) le_rfl))

end Shadow

end

/-!
## Transfer under environment agreement

Agreement is only needed up to, not including, the last instant.
For Shadows we need a little care to transport holomorphic tests.
-/

section

variable {r : Room} {S : MotionSchedule} {e e' : Env} {K : Track}
  {ι κ : Type} {c : Caps} {A : Board ι} {B : Board κ}
  {x : ι → VF} {y : κ → VF} {J : ℝ → VF} {u g δ : ℝ} {tag tag' : Tag κ}
  {F G : VF}

namespace Env.Agrees

variable (h : e.Agrees S.J e') (r : Room) (F G : VF)
include h

theorem drift : EqOn (S.drift e) (S.drift e') S.J :=
  fun _ ht => by simp only [MotionSchedule.drift, Pi.add_apply, h.w ht]

theorem velocity (K) : EqOn (r.velocity S e K) (r.velocity S e' K) S.J :=
  induced_congr _ h.drift (eqOn_refl ..)

theorem run : EqOn (run r S e F) (run r S e' F) S.I :=
  chamber_congr_Ico h.ν h.drift (eqOn_refl ..)

theorem wind : EqOn (wind r S e F) (wind r S e' F) S.J :=
  induced_congr _ h.drift ((h.run r F).mono Ico_subset_Icc_self)

theorem probe : EqOn (probe r S e F G) (probe r S e' F G) S.I :=
  vorts_congr_Ico h.ν (h.wind r F) (eqOn_refl ..)

theorem delivery (c : Caps) (B : Board κ) (le : S.a ≤ S.b) :
    c.delivery S B e F = c.delivery S B e' F :=
  congrArg (B.extract 2) (h.run c.toRoom F (right_mem_Icc.mpr le))

theorem loss (c : Caps) (B : Board κ) (le : S.a ≤ S.b) :
    c.loss S B e F = c.loss S B e' F := by
  rw [Caps.loss, Caps.loss, h.delivery F c B le, h.run _ F (right_mem_Icc.mpr le)]

end Env.Agrees

theorem Track.Good.transfer {p} (h : Track.Good r S e p F G K) (a : e.Agrees S.J e') :
    Track.Good r S e' p F G K :=
  { h with
    gain := h.gain.congr_Ico a.symm.ν (a.symm.velocity ..)
    chopped := h.chopped.congr_Ico a.symm.ν (a.symm.velocity ..) }

theorem Plays.transfer (h : Plays r S e F) (a : e.Agrees S.J e') : Plays r S e' F :=
  h.congr_Ico a.symm.ν (a.symm.wind ..) (a.symm.run ..)

theorem Recovered.transfer (h : Recovered c S B e F y J g δ) (le : S.a ≤ S.b)
    (a : e.Agrees S.J e') : Recovered c S B e' F y J g δ where
  plays := h.plays.transfer a
  gain := h.gain.congr_Ico a.symm.ν (a.symm.wind ..)
  emits t ht := by rw [← a.run _ _ ht]; exact h.emits t ht
  has := by rw [← a.delivery _ _ _ le]; exact h.has
  near := by rw [← a.delivery _ _ _ le]; exact h.near
  residual := by rw [← a.loss _ _ _ le]; exact h.residual
  rough t ht := by rw [← a.run _ _ ht]; exact h.rough t ht

theorem dress_transfer (h : Dress c S e K y) (a : e.Agrees S.J e') : Dress c S e' K y :=
  fun k hk hp => h k hk (hp.congr a.w)

namespace Shadow

variable [c.Funds]

theorem transfer_tagged (h : Shadow c S A B e x y J u g tag)
    (he : e.Regular c.toRoom S.I) (a : e.Agrees S.J e')
    (ht : ∀ {E E' : Env} {K y'}, E.Agrees S.J E' → tag E K y' → tag' E' K y') :
    Shadow c S A B e' x y J u g tag' :=
  { h with
    replay := by
      obtain ⟨b, hb⟩ := h.replay
      let p (E : Env) := e.blow (E.w - e'.w)
      have d {t E f} (hf : Admits c S A e' x u t E f) :
          Admits c S A e x u t (p E) f :=
        { hf with bias := hf.bias.rebase he (by pay []) }
      refine ⟨⟨b.record ∘ p, b.out ∘ p⟩, ?_, ?_⟩
      · intro t E f hf
        have ag : (p E).Agrees S.J E := by
          refine ⟨fun s hs => ?_, ?_⟩
          · change e.w s + (E.w s - e'.w s) = _
            rw [a.w hs, add_sub_cancel]
          · rw [hf.bias.ν]; exact a.ν
        have H := hb.hit (d hf)
        exact { H with stamp := H.stamp.transfer ag, tagged := ht ag H.tagged }
      · intro t E f hf hE hh
        have k : TestEnv .hol S.I (fun _ => e') := TestEnv.hol_const
        exact hb.hol (fun z hz => d (hf z hz))
          (TestEnv.hol_const.blow (fun s hs => (hE.w s hs).sub (k.w s hs))) hh }

theorem transfer (h : Shadow c S A B e x y J u g tag)
    (he : e.Regular c.toRoom S.I) (a : e.Agrees S.J e') :
    Shadow c S A B e' x y J u g :=
  h.transfer_tagged he a fun _ _ => trivial

theorem transfer_dress (h : Shadow c S A B e x y J u g (Dress c S))
    (he : e.Regular c.toRoom S.I) (a : e.Agrees S.J e') :
    Shadow c S A B e' x y J u g (Dress c S) :=
  h.transfer_tagged he a fun a h => dress_transfer h a

end Shadow

end

end VorticityPreparation.LocalizedVorticity

end

end OAI.MathematicalPhysics.NavierStokes
