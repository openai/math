module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Prism.Target

/-!
# Recover the certificate by reading an averaged Hamiltonian
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Prism

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

-- Internal lemmas, fixed collection of optical toolbox assumptions.

set_option linter.unusedSectionVars false

section
open ZoomCalc
open scoped Matrix

variable [Zoom] [Request] [Design] [Forecast]
open Tuning Plate Avg Rotate

section
open OpticK
lemma euler_pow {n r : ℕ} {z : Phase n} {f : Phase n → K}
    (h : ∀ c, High 0 (c - 1) → f (scale c z) = c^r * f z) :
    difZ f z (euler z) = r * f z := by
  apply HasDifZ.difZ
  rw [← hasDifZ_line_iff]
  have k := ((HasDifZ.id (x := (0 : K)) (v := 1)).add (HasDifZ.const 1)).pow r
  replace k := k.mul (HasDifZ.const (f z))
  simp at k
  refine k.congr (mem_nhdsZ.mpr ⟨0, ?_⟩)
  intro t ht
  have e := h (t+1) (by rw [add_sub_cancel_right]; zprice [ht])
  rw [show t+1=1+t from add_comm .., scale_add, scale_one, add_comm 1 t] at e
  exact e.symm

lemma dif_ofK [ArcTheory] {X : Type} [AddCommGroup X] [Module K X]
    [Prices X] [Arcs X] [Cart X] {x : X} {f : X → K} {F : X → KC}
    (h : HolAt f x) (e : (fun u => (f u : KC)) =ᶠ[nhdsZ x] F) (v) :
    KC.ofK (difZ f x v) = difZ F x v :=
  (((h.hasDifZ v).linear (Algebra.linearMap K KC)).congr e).difZ.symm

lemma br_ofK [ArcTheory] {n : ℕ} {z : Phase n} {f g : Phase n → K} {F G : Phase n → KC}
    (h : HolAt f z) (k : HolAt g z)
    (e : (fun u => (f u : KC)) =ᶠ[nhdsZ z] F)
    (t : (fun u => (g u : KC)) =ᶠ[nhdsZ z] G) :
    (OpticK.br f g z : KC) = brC F G z := by
  let L : Phase n →ₗ[K] K := ⟨⟨_, k.difZ_dir_add⟩, k.difZ_dir_smul⟩
  change KC.ofK (L _) = _
  rw [map_eq_xp, ← Finset.sum_add_distrib, KC.ofK_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [OpticK.X, OpticK.dp, OpticK.dx, L, ← dif_ofK h e, ← dif_ofK k t, sub_eq_add_neg]

end

/-! ## Symmetries across the averaging homotopy

Family at v with clock zero: `peelH` Hamiltonian, `peelJ` generator.
`total` is the evaluated retained Hamiltonian. -/

namespace Desk

abbrev Devices := V → Device Key

variable (d : Desk) (D : Devices) (p : d.Program)

/-- Equivariance, reality and dilation package. -/
structure Mobility : Prop where
  zero (v) : (D v).M = 0
  move {v v' : V} {t ζ c : K} :
    d.group.Jump (v ()) (v' ()) t ζ → High 0 (c-1) → ∀ b,
    Track (motion t ζ b) fullBand c (swap d.y b) (run d.y)
      (D v) (D v') (d.H p v) (d.H p v')

abbrev turns (v : V) := (D v).turn (d.H p v)
abbrev total (v : V) := (d.turns D p v).eval d.y.depth
abbrev wave (v : V) := (d.H p v).eval d.y.depth
abbrev pass (v : V) := (D v).passage d.y.depth (d.H p v)
abbrev peelH (v : V) := (d.pass D p v).ham (d.wave p v)
abbrev peelJ (v : V) := (d.pass D p v).gen

def Optic (r : ℕ) (F : V → OH) : Prop :=
  ∀ ⦃v v' : V⦄ ⦃t ζ c⦄, d.group.Jump (v ()) (v' ()) t ζ → High 0 (c-1) → ∀ b,
    PhaseMatch (motion t ζ b) fullBand c r (F v) (F v')

namespace Optic
variable {d} {r : ℕ} {F : V → OH} (h : d.Optic r F)

lemma stationary (c z b) :
    (motion 0 0 b).lift c z = OpticK.scale c z := by
  simp [A, Map.lift, OpticK.scale]

include h

lemma jump {v v' : V} {t ζ} (hj : d.group.Jump (v ()) (v' ()) t ζ) {z} (hz : z ∈ fullBand) :
    F v' (X t ζ z.1, M ζ *ᵥ z.2) = F v z := by
  simpa [Map.lift, Map.scalar_apply, motion] using h hj (c := 1) (by rw [sub_self]; exact .zero) false hz

lemma real (v) {z} (hz : z ∈ fullBand) : KC.ofK (F v z).re = F v z := by
  have e := h (v := v) (v' := v) .refl (c := 1) (by rw [sub_self]; exact .zero) true hz
  rw [stationary, OpticK.scale_one, one_pow, one_smul] at e
  simp [Map.scalar_apply, motion] at e
  have e' := congrArg KC.im e
  ext
  · simp
  · simp at e' ⊢
    exact (eq_zero_of_neg_eq e'.symm).symm

lemma euler (v) {z} (hz : z ∈ fullBand) :
    difZ (fun u => (F v u).re) z (OpticK.euler z) = r * (F v z).re := by
  refine euler_pow fun c hc => ?_
  have e := h (v := v) (v' := v) .refl hc false hz
  rw [stationary, Map.scalar_apply] at e
  change F v _ = c^r • F v z at e
  simp [e]
end Optic

namespace Mobility

variable {d D p} (m : d.Mobility D p)
include m

lemma opt_total : d.Optic 2 (d.total D p) :=
  fun _ _ _ _ _ hj hc b => (m.move hj hc b).turn.eval (fun _ hn => MI.mem_cap.mpr hn)

lemma opt_H (s θ) : d.Optic 2 (fun v z => d.peelH D p v s (θ, z)) :=
  fun _ _ _ _ _ hj hc b =>
    (m.move hj hc b).ham (m.zero _) (m.zero _) (fun _ hn => MI.mem_cap.mpr hn) s (θ := θ) rfl

lemma opt_J (s θ) : d.Optic 1 (fun v z => d.peelJ D p v s (θ, z)) :=
  fun _ _ _ _ _ hj hc b =>
    (m.move hj hc b).generator (fun _ hn => MI.mem_cap.mpr hn) s (θ := θ) rfl
end Mobility

/-! ## Reading on the shell

The Hamiltonian stays close enough to nominal (`priceH`) to apply
`Prize.Frame` methods, and has ample joint width. Thus we can peel it
to give a generator and homotopy in spatial phase space. It suffices
that the device be engaged very near nominal. -/

abbrev rate := d.s 800000
abbrev reserve := pay d.y / 10

lemma room [ArcTheory] [Silo.Foyer.FrameTheory] [Silo.Warden.LowTheory] [ShellTheory] : Passage.Room fullBand d.rate d.reserve :=
  ⟨by prismprice d.y [], fun _ hz _ hu => port _ hz (disc_anti (by prismprice d.y []) hu), by prismprice d.y []⟩

abbrev gate := {z : Screen | z.2 ∈ fullBand}
abbrev smooth (f : V → OH) := Well d.rate gate (Function.uncurry f)

/-- Inputs to the geometric endgame. -/
structure Finish : Prop where
  heard : d.Heard d.y.steps p
  uniform : UniformZ (width d.y) (Function.uncurry (d.L p))
  mobile : d.Mobility D p
  end_cost (v) {z} : z ∈ sphere →
    Price (finish d.y) (d.total D p v (d.test (v ()) z)).re
  claim (v) : ∃ B, (d.pass D p v).Claim fullBand d.rate d.reserve (finish d.y)
    (D v) B (d.wave p v) (d.total D p v)
  cut (v) {z} : z ∈ fullBand → Price d.reserve (d.Q (v ()) z) → (D v).χ z = 1
  wave : d.smooth fun v z => d.wave p v (0, z)
  mean : d.smooth fun v => Clock.mean (d.wave p v)
  add (ℓ) : d.smooth fun v => (d.pass D p v).V ℓ
  gen (ℓ) : d.smooth fun v z => (d.pass D p v).G ℓ (0, z)
  fee (ℓ v) {z} : z ∈ fullBand → Price (Prism.fee d.y) ((d.pass D p v).G ℓ (0, z))
  off (ℓ v) {z} : z ∈ fullBand → z.1 ∉ d.area 1 → (d.pass D p v).G ℓ (0, z) = 0

abbrev HH (v s : K) : FullFn K := fun z => (d.peelH D p (here v) s (0, z)).re
abbrev JJ (v s : K) : FullFn K := fun z => (d.peelJ D p (here v) s (0, z)).re
abbrev bareN (v : K) : Family K := fun _ => Prize.N (d.g v)
abbrev E (v : K) := energy (d.bareN v) (d.HH D p v)
abbrev G (v : K) := generator (d.bareN v) (d.HH D p v) (d.JJ D p v)

namespace Finish

variable {d D p} (f : d.Finish D p)
variable [ArcTheory] [Silo.Foyer.FrameTheory] [Silo.Warden.LowTheory] [ShellTheory] [PeelTheory] [PassageTheory]

private lemma pull {g} (h : d.smooth g) : Well d.rate strips4
    (fun z => g (here z.1) z.2.2) where
  lifts := h.lifts.comp (.pair (.pi fun _ => .fst .id) (.snd (.snd .id))) fun _ hz => hz.2
  hol z hz _ hu hd := h.hol (here z.1, z.2.2) hz.2 (Arc.pair (fun _ => hu.fst) hu.snd.snd)
    fun _ ht => by
      rw [disc_prod]
      obtain ⟨a, ha, p⟩ := (hd ht).fst
      exact ⟨⟨a, ha, fun _ => p⟩, (hd ht).snd.snd⟩

private lemma poly {g : ℕ → V → OH} (h : ∀ ℓ, d.smooth (g ℓ)) (n : ℕ → ℕ) (k : ℕ) :
    Well d.rate strips4 (fun z => ∑ ℓ ∈ Finset.range k, z.2.1^n ℓ • g ℓ (here z.1) z.2.2) where
  lifts := LiftsOn.sum fun ℓ _ => .smul (.pow (.fst (.snd .id)) _) (pull (h ℓ)).lifts
  hol _ hz := Hol.sum fun ℓ _ => .smul (.pow (.fst (.snd .id)) _) ((pull (h ℓ)).hol _ hz)

private lemma real {g : K × K × Full K → KC} {r} (h : Well r strips4 g) :
    Well r strips4 (fun z => (g z).re) :=
  ⟨h.lifts.re, fun _ hz _ hu hd => (h.hol _ hz hu hd).re⟩

private lemma bare_aux {w r : ℝ} {N} (h : Joint w N) (hr : w ≤ r) :
    Well r strips (unpack fun v _ => N v) where
  lifts := by
    exact h.lifts.comp (show LiftsOn (fun z => (z.1, z.2.2)) strips from
      .pair (.fst .id) (.snd (.snd .id))) fun _ hz => hz.2
  hol z hz _ hu hd := h.hol (z.1, z.2.2) hz.2 (hu.fst.pair hu.snd.snd) fun _ ht =>
    disc_anti hr (by
      rw [disc_prod]; exact ⟨(hd ht).fst, (hd ht).snd.snd⟩)

lemma bare : Well d.rate strips (unpack d.bareN) :=
  bare_aux d.ok.film.joint_N (by prismprice d.y [])

include f

lemma wellH : Well d.rate strips4 (unpack (d.HH D p)) := by
  have m := pull f.mean
  have u := pull f.wave
  have a := poly f.add (· + 1) d.y.depth
  unfold unpack HH peelH Passage.ham Passage.addend
  simp only [Pi.add_apply, inert, Finset.sum_apply]
  apply real
  exact ⟨(m.lifts.add (.smul (.sub (.const _) (.fst (.snd .id)))
     (u.lifts.sub m.lifts))).add a.lifts,
    fun _ hz => ((m.hol _ hz).add (.smul (.sub (.const _) (.fst (.snd .id)))
     ((u.hol _ hz).sub (m.hol _ hz)))).add (a.hol _ hz)⟩

lemma wellJ : Well d.rate strips4 (unpack (d.JJ D p)) := by
  unfold unpack JJ peelJ Passage.gen
  simp only [Finset.sum_apply]
  exact real (poly f.gen id d.y.depth)

omit f in lemma start (v) :
    d.HH D p v 0 = d.P v + symbol (d.L p v) := by
  funext z
  rw [HH, peelH, Passage.ham_zero]
  exact d.eval_physical p v z

lemma priceH (v) {s z} (hs : Price 0 s) (hz : z ∈ fullBand) :
    Price d.reserve (d.HH D p v s z - d.Q v z) := by
  have hw : Price d.reserve (d.HH D p v 0 z - d.Q v z) := by
    rw [start, Pi.add_apply, add_sub_right_comm]
    refine ((d.ok.film.price v z hz).mono (by prismprice d.y [])).add ?_
    unfold symbol
    prismprice d.y [f.heard.price_L v z.1, show ExactPrice 0 z.2 from hz]
  obtain ⟨_, h⟩ := f.claim (here v)
  refine Price.sub_trans ?_ hw
  rw [HH, HH, ← KC.sub_re]
  apply Price.re
  rw [peelH, Passage.ham_zero, Passage.ham]
  simp only [Pi.add_apply, Pi.smul_apply, inert, add_sub_right_comm]
  refine Price.add (Price.add ?_ ?_) ?_
  · exact (h.osc _ (show (0, z) ∈ over fullBand from hz)).sub_symm
  · exact (Price.smul (show Price 0 (1-s) by zprice [hs]) (h.osc (0, z) hz)).mono (by simp)
  · rw [Passage.addend, Finset.sum_apply]
    exact Price.sum fun ℓ _ => ((hs.pow _).smul (h.smallV ℓ z hz)).mono (by simp)

lemma priceJ (v) {s z} (hs : Price 0 s) (hz : z ∈ fullBand) :
    Price (Prism.fee d.y) (d.JJ D p v s z) := by
  rw [JJ, peelJ, Passage.gen, Finset.sum_apply]
  exact Price.re (Price.sum fun ℓ _ => ((hs.pow _).smul (f.fee ℓ _ hz)).mono (by simp))

omit f in
private lemma slice {A R : Type} [Sub A] [Prices A] [Arcs A] [Reps A R] {r} {U : Set A}
    {g : K → A → K} (h : Well r {z | z.2 ∈ U} (Function.uncurry g)) (v) :
    Well r U (g v) where
  lifts := h.lifts.comp (.pair (.const _) .id) fun _ hu => hu
  hol z hz := (h.hol (v, z) hz).comp (.pair (.const _) .id) fun _ hu => by
    rw [disc_prod]; exact ⟨mem_disc_self, hu⟩

omit f in
private lemma site {r} {g : K → K → FullFn K} (h : Well r strips4 (unpack g))
    (v) {s} (hs : Price 0 s) :
    Well r fullBand (g v s) where
  lifts := h.lifts.comp (.pair (.const v) (.pair (.const s) .id)) fun _ hu => ⟨hs, hu⟩
  hol z hz := (h.hol (v, s, z) ⟨hs, hz⟩).comp (.pair (.const v) (.pair (.const s) .id))
    fun _ hu => by simp [disc_prod]; exact ⟨hu.fst, hu.snd⟩

lemma frame (v) {s} (hs : Price 0 s) :
    Prize.Frame d.rate d.reserve (d.g v) (d.HH D p v s) where
  width_pos := d.room.pos
  pay := d.room.le
  healthy := d.ok.film.healthy v
  body :=
    let h := (d.ok.film.frame v).body
    ⟨h.lifts, fun x => (h.hol x).mono (disc_anti (by prismprice d.y []))⟩
  hol := (site f.wellH v hs).hol
  lifts := (site f.wellH v hs).lifts
  price _ := f.priceH v hs

lemma group : PeelsGroup d.rate (Prism.fee d.y) d.bareN (d.HH D p) (d.JJ D p) where
  hol_N := bare.hol
  lifts_N := bare.lifts
  hol_H := f.wellH.hol
  lifts_H := f.wellH.lifts
  hol_J := f.wellJ.hol
  lifts_J := f.wellJ.lifts
  at_v v := by
    have sliceB := slice (g := fun v => Function.uncurry (d.bareN v)) bare v
    have sliceH := slice (g := fun v => Function.uncurry (d.HH D p v)) f.wellH v
    have sliceJ := slice (g := fun v => Function.uncurry (d.JJ D p v)) f.wellJ v
    refine ⟨fun _ hs => (f.frame v hs).shell, sliceB.hol, sliceH.hol, sliceJ.hol,
      sliceB.lifts, sliceH.lifts, sliceJ.lifts, fun _ hs _ => f.priceJ v hs, ?_, ?_⟩
    · exact fun _ _ _ hz he =>
        ((f.mobile.opt_H _ _).euler _ hz).trans (mul_eq_zero_of_right _ he)
    · intro s _ _ hz
      simpa using (f.mobile.opt_J s 0).euler (here v) hz

omit f in
private lemma drift_real {H J : K → K → FullFn K} {v} {r}
    (h : Well r strips4 (unpack H)) (j : Well r strips4 (unpack J))
    (F G : K → OP Key)
    (he : ∀ s z, z ∈ fullBand → KC.ofK (H v s z) = F s (0, z))
    (je : ∀ s z, z ∈ fullBand → KC.ofK (J v s z) = G s (0, z))
    {s u} (hs : Price 0 s) (hu : u ∈ fullBand) {q}
    (hf : Price q (difZ (fun t => F t (0, u)) s 1 + Avg.br (G s) (F s) (0, u))) :
    Price q (error4 (H v) (J v) s u) := by
  have ht : HolAt (fun t => H v t u) s :=
    ⟨_, (h.hol (v, s, u) ⟨hs, hu⟩).comp (.pair (.const v) (.pair .id (.const u)))
      fun _ ht => by
        rw [disc_prod, disc_prod]
        exact ⟨mem_disc_self, ht, mem_disc_self⟩⟩
  rw [← price_ofK_iff, error4, ds, KC.ofK_add,
    dif_ofK ht (Filter.Eventually.of_forall fun _ => he _ _ hu),
    br_ofK (F := fun z => G s (0, z)) (G := fun z => F s (0, z))]
  · exact hf
  · exact ⟨_, (site j v hs).hol _ hu⟩
  · exact ⟨_, (site h v hs).hol _ hu⟩
  · exact mem_nhdsZ.mpr ⟨0, fun _ hz => je _ _ (port _ hu hz)⟩
  · exact mem_nhdsZ.mpr ⟨0, fun _ hz => he _ _ (port _ hu hz)⟩

lemma drift (v) {s u} (hs : Price 0 s) (hu : u ∈ fullBand)
    (hq : Price d.reserve (d.Q v u)) :
    Price (finish d.y) (error4 (d.HH D p v) (d.JJ D p v) s u) := by
  obtain ⟨_, h⟩ := f.claim (here v)
  exact drift_real f.wellH f.wellJ (d.peelH D p (here v)) (d.peelJ D p (here v))
    (fun t _ hz => (f.mobile.opt_H t 0).real (here v) hz)
    (fun t _ hz => (f.mobile.opt_J t 0).real (here v) hz) hs hu
    (PassageTheory.homotopy h d.room hs 0 u hu (.inl (f.cut _ hu hq)))

lemma error (v) {s z} (hs : Price 0 s) (hz : z ∈ band) :
    Price (finish d.y) (Plate.error (d.E D p v) (d.G D p v) s z) := by
  apply ((reduced (f.group.at_v v)).error_iff hs hz).mpr
  have fr := f.frame v hs
  have hub := fr.band_read hz
  have hq := (f.priceH v hs hub).sub_symm
  rw [fr.zero hz, sub_zero] at hq
  exact f.drift v hs hub hq

/-- Final graph alignment from the retained Hamiltonian on the target. -/
lemma endpoint (v) {z} (hz : z ∈ sphere) :
    Price (finish d.y) (d.E D p v 1 z - d.target v z) := by
  have hb := sphere_band hz
  rw [←neg_add_eq_sub]
  refine ((f.frame v (show Price 0 (1 : K) by zprice [])).price_iff hb (d.test_t v hb)).mpr ?_
  obtain ⟨_, h⟩ := f.claim (here v)
  have t : (d.pass D p (here v)).tax (D (here v)) = 0 := by
    funext u
    simp [Passage.tax, f.mobile.zero, Avg.trace]
  have e := h.result _ (d.test_mem v hb)
  rw [t, sub_zero, one_mul, Pi.sub_apply] at e
  have e' := e.re
  rw [KC.sub_re] at e'
  have e'' := (f.end_cost (here v) hz).sub e'
  rw [sub_sub_cancel] at e''
  rw [HH, peelH, Passage.ham_one]
  exact e''

lemma high (v) {s z} (hs : Price 0 s) (hz : z ∈ band) :
    High 0 (d.E D p v s z - d.target v z) := by
  have t := d.test_t v hz
  rw [neg_add_eq_sub] at t
  exact ((f.frame v hs).high_read hz).sub_trans t

lemma offG (v) {s z} (hs : Price 0 s) (hz : z ∈ slit) (hx : z.1 ∉ d.area 1) :
    d.G D p v s z = 0 := by
  have hu := (f.frame v hs).band_read (len_mem hz)
  rw [G, generator, limitTo, JJ, peelJ, Passage.gen, Finset.sum_apply]
  refine mul_eq_zero_of_right _ ?_
  rw [Finset.sum_eq_zero, KC.zero_re]
  intro ℓ _
  exact smul_eq_zero_of_right (s^ℓ) (f.off ℓ _ hu hx)

lemma deckE {v v' t ζ s} (hj : d.group.Jump v v' t ζ) (hs : Price 0 s)
    {z} (hz : z ∈ band) :
    d.E D p v' s (rigid t ζ z) = d.E D p v s z := by
  have hb := rigid_band t ζ hz
  have h₁ := f.high v hs hz
  rw [← d.ok.deck_target hj z (mem_band.mp hz).ne_zero] at h₁
  have hi : High 0 (-d.E D p v s z + Prize.N (d.g v') (rigid t ζ z)) := by
    have h₂ := d.test_t v' hb
    rw [neg_add_eq_sub] at h₂ ⊢
    exact h₂.sub_trans h₁.sub_symm
  apply sub_eq_zero.mp
  rw [← neg_add_eq_sub]
  refine PriceGroup.sep fun _ => ((f.frame v' hs).price_iff hb hi).mpr ?_
  have hf := f.frame v hs
  have he := congrArg KC.re ((f.mobile.opt_H s 0).jump
    (v := here v) (v' := here v') hj (hf.band_read hz))
  change d.HH D p v' _ (_, M ζ *ᵥ ktx _ _) = d.HH D p v _ _ at he
  rw [block, hf.zero hz] at he
  rw [rigid_eq]
  exact he.symm ▸ Price.zero

lemma deckG {v v' t ζ s} (hj : d.group.Jump v v' t ζ) (hs : Price 0 s) :
    Like t ζ (d.G D p v s) (d.G D p v' s) :=
  limitTo_like (fun _ hz => (f.frame v hs).band_read hz) (fun _ => f.deckE hj hs)
    fun _ hu => congrArg KC.re ((f.mobile.opt_J s 0).jump
      (v := here v) (v' := here v') hj hu)

lemma done : d.toStage.Claim (d.L p) (d.E D p) (d.G D p) where
  symm := f.heard.symm_L
  deck_L := f.heard.deck_L
  uniform := f.uniform
  price := f.heard.price_L
  off_L hx := f.heard.off_L hx _
  energy := (reduced_group f.group).1.mono (by prismprice d.y []) le_rfl
  generator := (reduced_group f.group).2.mono (by prismprice d.y []) le_rfl
  off_G hs := f.offG _ hs
  deck_G := f.deckG
  error v _ _ hs hz := f.error v hs (sphere_band hz)
  final v _ := f.endpoint v
  initial _ _ _ := by rw [E, energy, start]; rfl

end Finish

end Desk

end

/-! ## Multi-stamp induction with precision-improving aiming -/

namespace Desk
open ZoomCalc
open scoped Matrix
variable [Zoom] [Request] [Design] [Forecast]
open Tuning Plate Avg Rotate

variable (d : Desk) (D : Devices) (p : d.Program)

abbrev gens (v : V) := (D v).gen (d.H p v)

/-- Analytic input from the graded averaging solve through our chosen cap. -/
structure Session (l : ℕ) : Prop where
  heard : d.Heard l p
  mobile : d.Mobility D p
  cut (v) {z} : z ∈ fullBand → Price d.reserve (d.Q (v ()) z) → (D v).χ z = 1
  fault (v ℓ) {n} : n ∈ run d.y → ∀ θ, ∀ z ∈ fullBand,
    (D v).fault (d.H p v) (d.gens D p v) ℓ n (θ, z) = 0
  short (v ℓ) {n} : n ∈ run d.y → MI.size n ≤ ℓ →
    ∀ θ, ∀ z ∈ fullBand, d.gens D p v ℓ n (θ, z) = 0
  well (v) {n} : n ∈ run d.y → Well d.rate (over fullBand) (d.H p v n)
  gen (v ℓ) {n} : n ∈ run d.y → Well d.rate (over fullBand) (d.gens D p v ℓ n)
  gen_price (v ℓ) {n} : n ∈ run d.y → n ≠ 0 → ∀ θ, ∀ z ∈ fullBand,
    Price (tariff n - 10*d.rate) (d.gens D p v ℓ n (θ, z))
  turn {n} : n ∈ run d.y → d.smooth fun v => d.turns D p v n
  turn_price (v) {n} : n ∈ run d.y → n ≠ 0 →
    ∀ z ∈ fullBand, Price (tariff n) (d.turns D p v n z)
  vanish (v) {n} : n ∈ run d.y → balance n ≠ 0 →
    ∀ z ∈ fullBand, d.turns D p v n z = 0
  path {n} : n ∈ run d.y → ∀ z ∈ square, Hol (fun u =>
    d.turns D p (d.path u).1 n (d.path u).2) (d.box (angle d.y l) z)
  strip (v) (i : d.I) : (i : ℕ) < l → ∀ z ∈ sphere, ∀ b,
    Tone.ToneStrip (d.s 300000) (d.scene v) d.badge i b (d.bare (v ()) z)
      (d.gens D p v 0 (voice i b))

/-- What still needs to be added to the retained Hamiltonian, specified
on the desired graph. The retained Hamiltonian is real here. -/
def residual : Goal := fun u => -(d.total D p (d.path u).1 (d.path u).2).re
def Costs (l : ℕ) := ∀ v, ∀ z ∈ sphere,
  Price (reach d.y l) (d.total D p v (d.test (v ()) z)).re

structure Ready : Prop where
  session {p : d.Program} {l} : d.Heard l p → d.Session D p l
  finish {p : d.Program} : d.Heard d.y.steps p →
    (∀ v, ∀ z ∈ sphere, Price (finish d.y) (d.total D p v (d.test (v ()) z)).re) →
      d.Finish D p

variable [ArcTheory] [Silo.Foyer.FrameTheory] [Silo.Warden.LowTheory] [ShellTheory]

namespace Session
variable {d D p} {l} (s : d.Session D p l)
include s

lemma off {z} (hz : z ∈ square) (hx : z.1.2 ∉ d.air l) :
    d.residual D p z = 0 := by
  let u : Pt K := (z.1.2, z.2)
  let v := z.1.1
  have e : d.total D p v (d.path z).2 = d.Pc v (d.path z).2 :=
    s.heard.off_turn v (.inr hx) _ (s.mobile.zero _)
  have hu : u ∈ band := sphere_band hz.2
  have ht := d.ok.off (v := v ()) hu (fun hm => hx
    (d.area_mono (Nat.zero_le _) s.heard.le (by simpa only [air, time_zero])))
  change -(d.total D p v (d.path z).2).re = 0
  rw [e, Pc, KC.ofK_re]
  change -d.P _ (shell _ u) = 0
  rw [shell, ht]
  exact neg_eq_zero.mpr ((d.ok.film.frame _).zero hu)

lemma hol {z} (hz : z ∈ square) :
    Hol (d.residual D p) (d.box (angle d.y l) z) := by
  unfold residual total Series.eval
  simp only [Finset.sum_apply]
  exact fun _ hu hd => (Arc.sum fun n hn => s.path hn _ hz hu hd).re.neg

lemma lifts : LiftsOn (d.residual D p) square := by
  unfold residual total Series.eval
  simp only [Finset.sum_apply]
  exact (LiftsOn.sum fun n hn => (s.turn hn).lifts.comp d.path_lifts
    (fun _ hu => d.test_mem _ (sphere_band hu.2))).re.neg

/-- Under the price invariant, current residual meets all conditions
for a tone request. -/
lemma wanted (i : d.I) (hi : l = i) (hc : d.Costs D p l) :
    d.Wanted i (d.residual D p) := by
  subst l
  refine ⟨fun z P hp => (hc z.1 (z.2, P) hp).neg,
    fun _ _ hp => s.hol ⟨trivial, hp⟩, s.lifts, fun z P hp => s.off (z := (z, P)) ⟨trivial, hp⟩, ?_⟩
  intro v v' t ζ hj x P hp
  change -(d.total D p v' (d.test (v' ()) (X _ _ _, _))).re = _
  rw [d.test_jump hj hp]; exact congrArg (fun z : KC => -z.re) (s.mobile.opt_total.jump (v := v) hj
    (d.test_mem (v ()) (z := (x, P)) (sphere_band hp)))

/-! ### Second-order coefficient and first-order solve -/

lemma pair_flux (v i) {z} (hz : z ∈ fullBand) :
    d.turns D p v (pair i) z =
      quad (d.N p i (v, z.1)) z.2 +
      Tone.crossed (fun b => d.H p v (voice i b)) (fun b => d.gens D p v 0 (voice i b)) z := by
  rw [turns, turn_eq _ (s.mobile.zero v), Series.add_apply, Pi.add_apply]
  refine congrArg₂ (·+·) ?_ (gain_pair i _ (d.gens D p v)
    (by rw [H0, Clock.osc_inert]) (by rw [HN, Clock.osc_inert]) ?_ ?_)
  · rw [meanS, Series.map_apply, HN, Clock.mean_inert]

  · intro b θ
    exact ⟨_, ((s.gen v 0 (run_basis _)).hol (θ, z) hz).comp (.pair (.const θ) .id)
      fun _ hu => by rw [disc_prod]; exact ⟨mem_disc_self, hu⟩⟩
  · exact fun _ _ => mem_nhdsZ.mpr ⟨0, fun _ hu =>
      s.short v 1 (run_basis _) (by simp) _ _ (port _ hz hu)⟩

omit s in private lemma br_zero (G : OP Key) : Avg.br 0 G = 0 := by
  funext ⟨θ, z⟩
  change OpticK.brC (fun _ => 0) _ z = 0
  simp [OpticK.brC, OpticK.dx, OpticK.dp, (HasDifZ.const _).difZ]

lemma unborn (v) (i : d.I) (hi : l ≤ i) {z} (hz : z ∈ fullBand) :
    d.turns D p v (pair i) z = 0 := by
  rw [s.pair_flux v i hz]
  have hq := s.heard.freeN v i hi
  rw [HN] at hq
  have h₁ : quad (d.N p i (v, z.1)) z.2 = 0 := congrFun hq (0, z)
  simp [h₁, Tone.crossed, s.heard.freeW _ i _ hi, Clock.osc_zero, br_zero, Clock.mean_zero]

omit s in
private lemma feed {F : K → FullFn K} {v : V} {z r}
    (h : Hol (fun u : Screen => F (u.1 ()) u.2) (disc r (v, z))) :
    Hol (F (v ())) (disc r z) :=
  h.comp (.pair (.const v) .id) fun _ hy => by rw [disc_prod]; exact ⟨mem_disc_self, hy⟩

lemma solves (v i b) {u} (hu : u ∈ fullBand) :
    Tone.Solves (Tone.nearCone (d.s 300000) (d.Qc v) u)
      (d.Qc v) (d.H p v (voice i b)) (d.gens D p v 0 (voice i b)) := by
  intro θ z hz
  have hb := port _ hu (disc_anti (by prismprice d.y []) hz.1)
  have hq : d.Q (v ()) z = 0 := (KC.ofK_eq_zero _).mp hz.2
  apply mem_nhdsZ.mpr
  refine ⟨d.reserve + w d.y, ?_⟩
  intro z' hz'
  have hw := d.ok.film.width_pos.le
  have md := fun y hy => port _ hb (disc_anti hw (show y ∈ disc _ z from hy))
  have h : Hol (d.Q (v ())) (disc (w d.y) z) :=
    feed (d.Q_hol (v, z))
  have mw := disc_anti (show w d.y ≤ d.reserve + w d.y by prismprice d.y []) hz'
  have hd := h.high_sub_disc (fun _ hy => d.Q_price _ (md _ hy)) mw mem_disc_self hz'
  rw [hq, sub_zero] at hd
  have cut := s.cut v (md _ mw) (by zprice [hd])
  exact eq_neg_of_add_eq_zero_left ((fault_voice i (D v) (d.H p v) (d.gens D p v) (d.H0 _ _) b
    (fun _ => mem_nhdsZ.mpr ⟨0, fun _ hy =>
      s.short v 0 (MI.mem_cap.mpr (by simp)) (by simp) _ _ (port _ (md _ mw) hy)⟩)
    cut θ).symm.trans (s.fault v 0 (run_basis _) θ _ (md _ mw)))

omit s in
private lemma mute {z} {F : OH} (h : ∀ᶠ u in nhdsZ z, F u = 0) {r} :
    Tone.Jet r z F := by
  have hz : F z = 0 := mem_of_mem_nhdsZ (S := {u | F u = 0}) h
  have hd (v) : difZ F z v = 0 :=
    ((HasDifZ.const 0).congr (h.mono (fun _ e => e.symm))).difZ
  exact ⟨by rw [hz]; exact .zero,
    fun _ => by rw [OpticK.dx, hd]; exact .zero,
    fun _ => by rw [OpticK.dp, hd]; exact .zero⟩

lemma dormant (v i) {z : Full K}
    (hd : ¬Tone.Live d.page.y 0 (d.request i (p i)) v z.1) (b θ r) :
    Tone.Jet r z (freeze (d.H p v (voice i b)) θ) := by
  rw [HW]
  refine mute (mem_nhdsZ.mpr ⟨d.s 300000, fun u hu => ?_⟩)
  have he : (d.request i (p i)).η (v, u.1) = 0 :=
    not_not.mp fun hn => hd ⟨_, hu.fst, hn⟩
  have hq : d.W p i b θ (v, u.1) = 0 := (s.heard.log i).shaped.support _ _ _ he
  change quad (d.W p i b θ _) _ = _
  rw [hq, quad_zero]

/-- Certify exactly the hypotheses under which `Tone` guarantees
a good quadratic response. -/
lemma solo (v) {i : d.I} (hi : (i : ℕ) < l) {z} (hz : z ∈ sphere) :
    Tone.Solo d.page.y 0 d.badge i d.scale (d.request i (p i)) (p i).chord v
      (d.bare (v ()) z) (fun b => d.H p v (voice i b)) (fun b => d.gens D p v 0 (voice i b)) := by
  have hu := d.bare_mem (v ()) (sphere_band hz)
  have hr : d.rate ≤ Tone.crude d.page.y := by prismprice d.y []
  have hs : (over (disc (d.s 300000) (d.bare (v ()) z)) : Set (Θ × Full K)) ⊆ over fullBand :=
    fun _ hy => port _ hu (disc_anti (by prismprice d.y []) hy)
  have hn (b) : voice i b ∈ run d.y := run_basis _
  refine ⟨fun b => ⟨(s.well v (hn b)).restrict hs hr, ?_⟩,
    fun b => ⟨(s.gen v 0 (hn b)).restrict hs hr, ?_⟩,
    fun h _ _ => s.dormant _ _ h ..,
    fun _ => ⟨?_, fun b => s.solves v i b hu, s.strip v i hi z hz⟩,
    fun _ => rfl, ?_⟩
  · rintro ⟨θ, y⟩ hy
    refine (s.heard.tariff_H _ (voice i b) _ (hs hy) (MI.basis_ne_zero _)).mono ?_
    rw [tariff_voice]; change reach d.y i / 2 - _ ≤ _
    prismprice d.y []
  · rintro ⟨θ, y⟩ hy
    refine (s.gen_price v 0 (hn b) (MI.basis_ne_zero _) _ _ (hs hy)).mono ?_
    rw [tariff_voice]; change reach d.y i / 2 - _ ≤ _
    prismprice d.y []

  · exact (d.speed (i := i) (g := (p i).goal) (η := (p i).η) (v, z.1) hz).low.mono
      (by change 0 ≤ d.s _; prismprice d.y [])
  · intro _ b θ _ _
    rw [HW]
    exact mute (Filter.Eventually.of_forall fun _ => sub_self _)

lemma response_nom (v) {i : d.I} (hi : (i : ℕ) < l) (ha : d.Accurate i (p i))
    {z} (hz : z ∈ sphere) :
    Price (reach d.y i + d.s 100)
      (d.turns D p v (pair i) (d.bare (v ()) z) - KC.ofK ((p i).goal ((v, z.1), z.2))) := by
  rw [s.pair_flux _ _ (d.bare_mem _ (sphere_band hz)), N, quad_cx]
  exact ha.solo v (d.bare (v ()) z) z.2 _ _ hz rfl (s.solo v hi hz)

/-- Carry the response estimate from nominal graph to target. -/
lemma response (v) {i : d.I} (hi : (i : ℕ) < l) (ha : d.Accurate i (p i))
    {z} (hz : z ∈ sphere) :
    Price (reach d.y (i+1))
      (d.turns D p v (pair i) (d.test (v ()) z) - KC.ofK ((p i).goal ((v, z.1), z.2))) := by
  have hb := sphere_band hz
  have hu := d.bare_mem (v ()) hb
  have hd := d.test_diff (v ()) hb
  have ht := s.turn (run_pair i)

  have hy : Price (pay d.y) ((v, d.test (v ()) z)-(v, d.bare (v ()) z)) :=
    Price.pair (show Price _ (v-v) by rw [sub_self]; exact .zero) hd
  have h := (ht.hol (v, _) hu).price_sub_disc (fun y hm =>
    s.turn_price y.1 (run_pair i) (pair_ne_zero i) y.2 (d.room.wide _ hu hm.snd))
    (hy.high (by prismprice d.y [])) mem_disc_self hy
  have r : reach d.y (i+1) = reach d.y i + d.y.x := by
    simp [reach, add_mul, add_assoc]
  rw [r]
  exact (h.mono (by rw [tariff_pair]; prismprice d.y [])).sub_trans
    ((s.response_nom _ hi ha hz).mono (by prismprice d.y []))

end Session

section
variable {d D p} {q} {i : d.I}
    (s : d.Session D p i) (t : d.Session D q (i+1))
    (he : ∀ j ≠ i, p j = q j)

include s t he

/-- Fresh-slot principle. Program `q` (`t` session) activates stamp i,
keeping everything else the same. Each grade either cancels exactly
or is balanced, thus has *at least two* fresh factors if affected.
The pair itself is the only such grade that matters to new precision.
Compare F B1 estimate on adding slots. -/
lemma other (v) {n} (hn : n ∈ run d.y) (hne : n ≠ pair i)
    {z} (hz : z ∈ fullBand) :
    Price (reach d.y (i+1)) (d.turns D q v n z - d.turns D p v n z) := by
  by_cases hb : balance n = 0
  · by_cases ha : n ∈ apart i
    · have e : d.turns D p v n = d.turns D q v n :=
        Device.agree_turn (apart_down i) (fun _ => d.agree_H p v q i he) ha
      rw [e, sub_self]; exact .zero
    have hn0 : n ≠ 0 := by rintro rfl; exact ha (fun _ => rfl)
    exact ((t.turn_price v hn hn0 z hz).sub (s.turn_price v hn hn0 z hz)).mono
      (extra i hb ha hne)
  rw [s.vanish v hn hb z hz, t.vanish v hn hb z hz, sub_self]; exact .zero

lemma step (ha : d.Accurate i (q i)) (hg : (q i).goal = d.residual D p) :
    d.Costs D q (i+1) := by
  intro v z hz
  have hu := d.test_mem (v ()) (sphere_band hz)
  let g := (q i).goal ((v, z.1), z.2)
  let u := d.test (v ()) z
  have h : Price (reach d.y (i+1))
      (d.total D q v u - d.total D p v u - KC.ofK g) := by
    classical
    have e : (∑ n ∈ MI.cap d.y.depth, if n = pair i then KC.ofK g else 0) = KC.ofK g := by
      simp only [Finset.sum_ite_eq', ite_eq_left (show pair i ∈ MI.cap d.y.depth from run_pair i)]
    simp only [total, Series.eval, Finset.sum_apply]
    rw [← e, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Price.sum fun n hn => ?_
    split
    · next heq =>
        subst n
        rw [s.unborn v i le_rfl hu, sub_zero]
        exact t.response v (Nat.lt_succ_self _) ha hz
    rw [sub_zero]
    exact other s t he v hn (by assumption) hu
  have eg : g = -(d.total D p v u).re := by unfold g; rw [hg]; rfl
  have hc := h.re
  rw [KC.sub_re, KC.ofK_re, KC.sub_re, eg, sub_neg_eq_add, sub_add_cancel] at hc
  exact hc

end

lemma iterate (h : d.Ready D) (l : ℕ) (hl : l ≤ d.y.steps) :
    ∃ p, d.Heard l p ∧ d.Costs D p l := by
  induction l with
  | zero =>
    obtain ⟨p, hp⟩ := d.empty
    refine ⟨p, hp, fun v z hz => ?_⟩
    rw [total, turns, hp.off_turn _ (.inl rfl) _ ((h.session hp).mobile.zero _)]
    simpa [Pc, reach] using d.test_residual _ (sphere_band hz)
  | succ l ih =>
    let i : d.I := ⟨l, hl⟩
    obtain ⟨p, hp, c⟩ := ih i.isLt.le
    have s := h.session hp
    obtain ⟨q, hq, hg, ha, he⟩ := d.extend hp (s.wanted i rfl c)
    exact ⟨q, hq, step (i := i) s (h.session hq) he ha hg⟩

lemma solve [PeelTheory] [PassageTheory] (h : d.Ready D) : ∃ L E G, d.toStage.Claim L E G := by
  obtain ⟨p, hp, c⟩ := d.iterate D h _ le_rfl
  exact ⟨_, _, _, (h.finish hp fun v z hz => (c v z hz).mono (reach_last d.y)).done⟩

end Desk

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Prism
