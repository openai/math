module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Screen
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Shade
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Basic
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Weft

/-!
# Tools for cancellation of alias

The output of a schedule may depend on the phase offsets chosen.
On cyclic schedules with sufficiently fine grid, the output
is invariant under ripple turns. Here we give this argument
for one arbitrary scalar observation, given a cyclic action
principle and a sparsity criterion (`Signal.sweep`). Used both
for the rate argument (I) and for pure / opened colors (III).

We also collect some tools in this setting; in particular
`Shade.tape` to test sparsity after tape integration.
-/

open OAI.Analysis AsymptoticField Hyperfinite
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

/-! ## Ripple, visit and evaluation helpers -/

namespace VorticityPreparation.Asymptotic.Wind.Single

variable [Scale] (s : Single)

lemma ripple_add (l r θ φ) : s.ripple l r (θ + φ) = s.ripple l r θ + s.ripple l r φ := by
  funext t
  simp only [Pi.add_apply, ripple]
  split
  · exact mul_add ..
  · exact (add_zero _).symm

lemma ripple_low (l r θ) {t} (ht : t < l) :
    s.ripple l r θ t = 0 := ite_eq_right fun h => ht.not_ge h.1

lemma ripple_high (l r θ) {t} (ht : r ≤ t) :
    s.ripple l r θ t = 0 := ite_eq_right fun h => h.2.not_ge ht

lemma ripple_empty {l r} (h : r ≤ l) (θ) : s.ripple l r θ = 0 := by
  funext t
  exact ite_eq_right fun h' => h'.2.not_ge (h.trans h'.1)

lemma ripple_split {l a r : Hyper ℕ} (hl : l ≤ a) (hr : a ≤ r)
    (fit : s.fits r) (θ) :
    s.ripple l r θ = s.ripple l a θ + s.ripple a r (s.len (a - l) * θ) := by
  funext t
  rw [Pi.add_apply]
  by_cases ht : t < a
  · rw [s.ripple_low a r _ ht, add_zero]
    simp only [ripple, ht, ht.trans_le hr]
  replace ht := le_of_not_gt ht
  rw [s.ripple_high l a _ ht, zero_add]
  by_cases hu : t < r
  · have e : t - l = (t - a) + (a - l) := by transfer i [hl, ht]; omega
    rw [ripple, ite_eq_left ⟨hl.trans ht, hu⟩, ripple, ite_eq_left ⟨ht, hu⟩, e,
      s.len_add (fit.mono _) (fit.mono _), mul_assoc]
    · transfer i [hu]; omega
    · transfer i [hr]; omega
  · rw [s.ripple_high l _ _ (le_of_not_gt hu), s.ripple_high a _ _ (le_of_not_gt hu)]

lemma ripple_int {r} (fit : s.fits r) (l) {θ} (hθ : θ ∈ cInt) (t) :
    s.ripple l r θ t ∈ cInt := by
  unfold ripple
  split
  · rename_i h
    exact cInt.mul_mem (s.len_int (fit.mono (by transfer i [h]; omega))) hθ
  · exact cInt.zero_mem

end VorticityPreparation.Asymptotic.Wind.Single

namespace VorticityPreparation.LaunchDepth

open AsymptoticField Asymptotic.Wind Set

variable [Scale]

lemma Visit.turn_same (v : Visit) (μ) {δ δ' : Hyper ℕ → 𝓡}
    (h : ∀ t ≤ v.depth, δ t - δ' t ∈ cInt) : (v.turn δ).Same μ (v.turn δ') :=
  ⟨rfl, rfl, fun t ht _ => by simpa using h t ht⟩

lemma Visit.turn_add (v : Visit) (a b) : v.turn (a + b) = (v.turn a).turn b := by
  simp only [Visit.turn, Pi.add_apply, add_assoc]

variable {I : Type} {I₀ : ℕ → Type} [Model I I₀] in
/-- Shade preservation by tape integration. -/
lemma Shade.tape (S : Shade I) {T : Tape} (hs : T.n.Small)
    {v : I → Slot → 𝓡} {w : Weight} {A : ℝ}
    (test : ∀ q ∈ T.slots, S.fit (fun i => v i q) w)
    (ni : NearlyInternalOn (Function.uncurry v) (univ ×ˢ T.slots))
    (bound : ∀ i q, q ∈ T.slots → ‖v i q‖ ≤ A)
    {q} (hq : q ∈ T.times) :
    S.fit (fun i => T.integral (v i) q) w := by
  let inc i k t := AsymptoticField.intervalIntegral 0 t (fun s => v i (k, s))
  have valid {k} (hk : k < T.n) {t} (ht : t ∈ collar) {s} (hs : s ∈ uIcc 0 t) :
      (k, s) ∈ T.slots := ⟨hk, uIcc_collar zero_collar ht hs⟩
  have fit {k} (hk : k < T.n) {t} (ht : t ∈ collar) :
      S.fit (fun i => inc i k t) w :=
    S.ci (fun _ hs => test _ (valid hk ht hs))
      (ni.comp (NearlyInternalOn.id.fst.prod
        ((NearlyInternalOn.const k).prod NearlyInternalOn.id.snd))
        (fun _ h => ⟨trivial, valid hk ht h.2⟩))
      (fun i _ hs => bound i _ (valid hk ht hs))
  have small i {k} (hk : k < T.n) : ‖inc i k 1‖ ≤ ‖(1 : 𝓡) - 0‖ * A :=
    norm_intervalIntegral_le (ni.comp
      ((NearlyInternalOn.const i).prod ((NearlyInternalOn.const k).prod NearlyInternalOn.id))
      (fun _ hs => ⟨trivial, valid hk one_collar hs⟩))
      (fun _ hs => bound i _ (valid hk one_collar hs))
  rcases q with ⟨m, t⟩
  obtain ⟨hm : m ≤ T.n, ht : t ∈ collar⟩ := hq
  simp only [Tape.integral_def, Tape.sumAt]
  apply S.add
  · refine S.hsum_range (hs.mono hm).poly (f := fun i k => inc i k 1)
      (fun k hk => fit (hk.trans_le hm) one_collar) ?_
      (fun i k hk => small i (hk.trans_le hm))
    exact NearlyInternalOn.intervalIntegral_const (ni.comp
      (NearlyInternalOn.id.fst.fst.prod (NearlyInternalOn.id.fst.snd.prod NearlyInternalOn.id.snd))
      (fun _ h => ⟨trivial, valid ((mem_Iio.mp h.1.2).trans_le hm) one_collar h.2⟩))
  · split
    · exact fit (by assumption) ht
    · exact S.zero _

namespace Rate

/-- Bare visit at a schedule instant. -/
def atSlot (U : Excursion.Schedule Excursion.Spot) (q : Slot) : Visit :=
  Screen.visit (U.get q.1).atom (Reader.evtTime (U.get q.1) q.2)

variable {d : Excursion.Drum} in
lemma valid_slot {U} (h : d.Fits U) {q} (hq : q ∈ Iio U.length ×ˢ collar) :
    (atSlot U q).Valid d.cap :=
  Screen.visit_valid (h.atom (Hyper.get_mem hq.1)) (Reader.evtTime_mem _ hq.2)

end Rate
end VorticityPreparation.LaunchDepth

/-! ## Internal twist → external ripple -/

namespace VorticityPreparation.LaunchDepth.Rate

open AsymptoticField Asymptotic.Wind Set
open scoped Asymptotic.Hyper

private lemma get_twist (U : Excursion.Schedule Excursion.Spot) (σ : Hyper (ℕ → Ang))
    {i} (hi : i < U.length) :
    ((U.twistAll σ).get i).dur = (U.get i).dur ∧
    ((U.twistAll σ).get i).atom = (U.get i).atom.twist σ := by
  transfer j [hi]
  simp [Excursion.Word.twist, Excursion.Word.recolor, hi]

/-- Cyclic over an interval of whole chunks, specified by
level endpoints. -/
structure CyclicOver (d : Excursion.Drum)
    (U : Excursion.Schedule Excursion.Spot) (l r : Hyper ℕ) : Prop where
  left : ∃ a, l = d.w.d * a
  right : ∃ b, r = d.w.d * b
  le : r ≤ d.cap
  cyc (a) : l ≤ d.w.d * a → d.w.d * a < r → d.w.Cyclic a U

variable {d : Excursion.Drum} {U : Excursion.Schedule Excursion.Spot} in
lemma cyclic_all (hs : d.w.Sym U) : CyclicOver d U 0 d.cap :=
  ⟨⟨0, (mul_zero _).symm⟩, ⟨_, rfl⟩, le_rfl, fun a _ _ => by transfer i [hs]; exact hs _⟩

variable [Scale] {s : Single} {d : Excursion.Drum}

private lemma visit_twist {δ δ' : Hyper ℕ → 𝓡} (σ : Hyper (ℕ → Ang))
    (he : ∀ t, Asymptotic.Hyper.colAng (σ t) + δ t - δ' t ∈ cInt)
    (s : Excursion.HSpot) (μ) (u) :
    ((Screen.visit (s.twist σ) u).turn δ).Same μ ((Screen.visit s u).turn δ') := by
  have hd : (s.twist σ).depth = s.depth := by transfer i; exact Excursion.Spot.depth_twist ..
  refine ⟨hd, ?_, fun t ht _ => ?_⟩
  · change Excursion.Screen.time _ _ = Excursion.Screen.time _ _
    rw [Excursion.Screen.time, Excursion.Screen.time,
      show (s.twist σ).down = s.down by transfer i; rfl]
  · replace ht : t ≤ s.depth := ht.trans hd.le
    have hb : (Asymptotic.Hyper.bearing (s.twist σ)) t = σ t + (Asymptotic.Hyper.bearing s) t := by
      transfer i [ht]
      exact Spot.bearing_alter _ _ _ ht
    rw [Visit.turn_angle, Visit.turn_angle, Screen.visit_angle, Screen.visit_angle, hb]
    convert cInt.add_mem (Asymptotic.Hyper.colAng_add (σ t)
      (Asymptotic.Hyper.bearing s t)) (he t) using 1
    abel

/-! ## The alias argument -/

/-- A scalar observable amenable to the twist argument.

Dependence on a schedule and phase offsets is semantic: duration-and-visit
congruence suffices. To vary offsets on the sweep (which will telescope
across any number of chunks) we require near-internal dependence. On
single-interval ripples we require a frequency bound - membership in the
notch shade. Finally we test schedule semantics through the action algebra. -/
structure Signal (d : Excursion.Drum) (s : Single) (μ : Mask) (sh : Shade 𝓡)
    (f : Excursion.Schedule Excursion.Spot → (Hyper ℕ → 𝓡) → 𝓡) : Prop where
  valid : d.Valid
  m : d.w.m = s.m
  cap : s.fits d.cap
  notch : Notch sh d.w.scheme.n
  congr {U V δ δ'} : d.Fits U → d.Fits V → NearlyInternal δ →
    NearlyInternal δ' → U.length = V.length →
    (∀ q ∈ Iio U.length ×ˢ collar, (U.get q.1).dur = (V.get q.1).dur ∧
      ((atSlot U q).turn δ).Same μ ((atSlot V q).turn δ')) →
    f U δ = f V δ'
  ni {U S} {δ : Hyper ℕ → Hyper ℕ → 𝓡} :
    d.Fits U → NearlyInternalOn (Function.uncurry δ) (S ×ˢ univ) →
    NearlyInternalOn (fun i => f U (δ i)) S
  sparse {U δ} : d.Fits U → NearlyInternal δ → ∀ l r, r ≤ d.cap →
    sh.fit (fun θ => f U (δ + s.ripple l r θ)) 0
  action {U V δ} : NearlyInternal δ →
    (∀ {X I} (b : Excursion.Action Excursion.Spot X I), d.allowed = b.allowed → b.Laws → b.Same U V) →
    f U δ = f V δ

namespace Signal

variable {μ : Mask} {sh : Shade 𝓡} {out : Excursion.Schedule Excursion.Spot → (Hyper ℕ → 𝓡) → 𝓡}
variable (h : Signal d s μ sh out)
include h

private lemma shift_eq (a)
    (hr : d.w.d * (a + 1) ≤ d.cap) (t) :
    (Asymptotic.Hyper.colAng ((d.w.shift a d.w.inch) t)) -
      s.ripple (d.w.d * a) (d.w.d * (a + 1)) d.w.scheme.n.colNat⁻¹ t ∈ cInt := by
  rw [mul_add, mul_one] at hr ⊢
  rw [Single.ripple]
  split
  · rename_i ht
    have fit := h.cap.mono (show t - d.w.d * a ≤ d.cap by transfer i [hr, ht]; omega)
    have small := (Drum.Valid.ready h.valid).n_small.poly
    have hn' := small.colNat_pos h.valid.n_pos
    have rep := fit.poly.represents.mul (small.represents.inv hn'.ne')
    rw [Single.len, ← rep.col]
    refine Set.mem_of_eq_of_mem ?_ (Asymptotic.Hyper.colAng_mk _ rep.moderate)
    congr 2
    rw [← h.m]
    transfer i [ht]
    rw [Excursion.Weft.shift, ite_eq_left ht,
      Excursion.Weft.inch, ← nsmul_eq_mul, AddCircle.coe_nsmul]
  · rename_i ht
    rw [show (d.w.shift a d.w.inch) t =
      0 by transfer i [ht]; rw [Excursion.Weft.shift, ite_eq_right ht]]
    simp

variable {U} (hU : d.Fits U) {δ : Hyper ℕ → 𝓡} (hδ : NearlyInternal δ)
include hU hδ

/-- No effect of a grid-step ripple in a single chunk:
this corresponds to the discrete twist operation on excursions. -/
private lemma inch {a} (hr : d.w.d * (a + 1) ≤ d.cap) (cyc : d.w.Cyclic a U) :
    out U (δ + s.ripple (d.w.d * a) (d.w.d * (a + 1)) d.w.scheme.n.colNat⁻¹) =
      out U δ := by
  let σ := d.w.shift a d.w.inch
  have len : (U.twistAll σ).length = U.length := by transfer i; exact List.length_map _
  have now : out (U.twistAll σ) δ = out U δ :=
    h.action hδ (fun b ha laws => Drum.Valid.same_cyclic h.valid b laws ha cyc hU)
  refine Eq.trans (h.congr (Sized.twist hU σ) hU hδ
    (hδ.add (s.ni_ripple _ (h.cap.mono hr) _)) len ?_).symm now
  intro q hq
  obtain ⟨hd, ha⟩ := get_twist U σ (i := q.1) (len ▸ hq.1)
  refine ⟨hd, ?_⟩
  rw [atSlot, ha, Reader.evtTime, hd]
  refine visit_twist σ (fun t => ?_) _ _ _
  rw [add_comm _ (δ t), add_sub_add_left_eq_sub]
  exact h.shift_eq a hr t

/-- No effect of arbitrary ripple in one chunk: sparse endpoint
dependence meets grid periodicity. -/
private lemma one_chunk {a} (hr : d.w.d * (a + 1) ≤ d.cap) (cyc : d.w.Cyclic a U) (θ) :
    out U (δ + s.ripple (d.w.d * a) (d.w.d * (a + 1)) θ) =
      out U δ := by
  refine (h.notch.kill (h.sparse hU hδ _ _ hr) ?_ θ).trans
    (by rw [s.ripple_zero, add_zero])
  intro φ
  dsimp only
  rw [s.ripple_add, ← add_assoc]
  exact h.inch hU (hδ.add (s.ni_ripple _ (h.cap.mono hr) _)) hr cyc

/-- Sweep the right endpoint by chunks. -/
lemma sweep {l r} (cyc : CyclicOver d U l r) (θ) :
    out U (δ + s.ripple l r θ) = out U δ := by
  obtain ⟨a, rfl⟩ := cyc.left
  obtain ⟨b, rfl⟩ := cyc.right
  let f k := out U (δ + s.ripple (d.w.d * a) (d.w.d * k) θ)
  have hle {k} (hk : k ≤ b) : d.w.d * k ≤ d.cap :=
    (mul_le_mul_right hk d.w.d).trans cyc.le
  have hd := h.valid.d_pos
  have pb := (h.cap.mono (hle le_rfl)).small.mono
    (show b ≤ _ by transfer i [hd]; exact Nat.le_mul_of_pos_left _ hd)
  refine (Hyper.chain_eq pb.poly (f := f) ?_ ?_).symm.trans ?_
  · exact h.ni hU
      ((hδ.after NearlyInternalOn.id.snd).add
        (s.niOn_ripple (NearlyInternalOn.const _) (by ni_hyper; exact NearlyInternalOn.id.fst)
          (fun _ hq => h.cap.mono (hle hq.1)) (NearlyInternalOn.const _) NearlyInternalOn.id.snd))
  · intro k hk
    symm
    dsimp only [f]
    have next : d.w.d * k ≤ d.w.d * (k + 1) := mul_le_mul_right (le_add_of_nonneg_right zero_le) _
    rcases lt_or_ge k a with ha | ha
    · have ha' : k + 1 ≤ a := by transfer i [ha]; omega
      have le := mul_le_mul_right ha' d.w.d
      rw [s.ripple_empty le, s.ripple_empty (next.trans le)]
    · have hr := hle (show k + 1 ≤ b by transfer i [hk]; omega)
      have hl := mul_le_mul_right ha d.w.d
      rw [s.ripple_split hl next (h.cap.mono hr), ← add_assoc]
      exact h.one_chunk hU
        (hδ.add (s.ni_ripple _ (h.cap.mono (hle hk.le)) _)) hr
        (cyc.cyc k hl (mul_lt_mul_of_pos_left hk hd)) _
  · dsimp only [f]
    rw [mul_zero, s.ripple_empty zero_le, add_zero]

end Signal

end VorticityPreparation.LaunchDepth.Rate

end

end OAI.MathematicalPhysics.NavierStokes
