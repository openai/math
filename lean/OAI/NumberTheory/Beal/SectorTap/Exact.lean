module

public import OAI.NumberTheory.Beal.SectorTap.Basic

import OAI.NumberTheory.Beal.SectorTap.Casting

public section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus

open Cone Filter NumberField

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {K : Type} [Field K]
variable {c : Cut} {d : ℝ}

namespace World

-- Decode in a shadowed setting: x is the signal, y the box variable.
private theorem decode
    {x y : W.Val (fun _ => 𝓞 K)}
    (hdiff : W.HasTapMod c d 0 (x - y))
    (ht : W.Typed c.J y) (hf : W.At 0 y)
    {G : ι → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    (φ : ∀ i, 𝓞 K →+ G i) (hi : ∀ᶠ i in u, Set.InjOn (φ i) (Set.range (y i)))
    (hx : W.Has (Probe.mask (I := c.I) c.J 0 (up d)) (fun i w => φ i (x i w))) :
    W.HasTapMod c d 0 x := by
  have h : W.Has (Probe.mask (I := c.I) c.J 0 (up d)) (fun i w => φ i (y i w)) :=
    (hx.sub (hdiff.send_exact φ)).congr (.of_forall fun _ => by ext; simp)
  have ha : W.At (up d) y :=
    (at_of_mask c.le (ht.map _) h).of_factors (hi.mono fun _ hi w v =>
      hi (Set.mem_range_self w) (Set.mem_range_self v))
  simpa using hdiff.add (hasTapMod_of_at (ht.mono c.le) hf ha (by simp))

end World

variable [NumberField K] {X : Type} [Finite X] [Nonempty X] {A : Env X} {f : X → 𝓞 K}

namespace Read

open SectorTap

private theorem mask_ub_any (hf : A.Typed c.I f) (d ε : ℝ) (hε : 0 < ε) :
    ∃ s : Set (𝓞 K), s.Finite ∧
      ∀ {ι : Type} {u : Ultrafilter ι} {L : Series u}
        {G : ι → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
        (φ : ∀ i, 𝓞 K →+ G i), (∀ᶠ i in u, Set.InjOn (φ i) s) →
        ∀ {H : ι → Type} [∀ i, Finite (H i)] [∀ i, AddCommGroup (H i)]
          (ψ : ∀ i, 𝓞 K →+ H i),
          ((Probe.mask (I := c.I) c.J 0 (up d)).read (fun i x => ψ i (f x)) :
            Read L (fun _ => A)).UB
            ((Probe.mask (I := c.I) c.J 0 (up d)).read (fun i x => φ i (f x)))
            (Asymptotic.const u ε) := by
  let b := RingOfIntegers.basis K
  let S := Module.Free.ChooseBasisIndex ℤ (𝓞 K)
  obtain ⟨R,hR,hx⟩ := exists_bound b f
  obtain ⟨ℓ,hℓ,hsmall⟩ := ((eventually_ge_atTop 0).and
    ((fee_tendsto (Nat.card (Unit × S)) (max d 0) (c.I.hi - c.I.lo) R).eventually
      (ge_mem_nhds (half_pos hε)))).exists
  let g (y : Box S (fun _ : Unit => R+ℓ+ℓ)) := y.val b ()
  refine ⟨Set.range g, Set.finite_range _, ?_⟩
  intro ι u L G _ _ φ hi H _ _ ψ
  obtain ⟨Y,_,_,B,e,p,k,hs⟩ := exists_cast (c := c) (r := fun _ : Unit => R)
    L b le_rfl (le_max_right d 0) hR hℓ
    (hf.post (fun x (_ : Unit) => x)) (fun _ => hR) (fun _ => le_rfl) (fun x _ => hx x)
  refine (k.ub_of_le fun W z hz => ?_).weaken (Asymptotic.const_le.mpr
    (by rw [mul_comm]; exact (le_div_iff₀ (by norm_num)).mp hsmall))
  rw [World.sees_read (by exact .of_forall fun _ => hf.post _),
    World.sees_read (by exact .of_forall fun _ => hf.post _)]
  rintro ⟨ha, hm⟩
  have htd := (hs W z hz ()).mono (le_max_left ..)
  obtain ⟨ht,hf⟩ := World.assigns_atom.mp (World.assigns_prod.mp hz.assigns).2
  refine ⟨ha, (World.decode htd (ht.map fun _ => g)
    (hf.map fun _ => g) φ ?_ hm).send_exact ψ⟩
  refine hi.mono fun _ hi => hi.mono ?_
  rintro _ ⟨w,rfl⟩
  exact Set.mem_range_self _

/-- A sufficiently large fixed modulus suffices, uniformly in series.
Accuracy is measured by universal cost bound. -/
theorem tapMod_ub (hf : A.Typed c.I f) (d ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ {ι : Type} {u : Ultrafilter ι} (L : Series u),
      (tapMod c d 0 f : Read L (fun _ => A)).UB (tapMod c d m f) (Asymptotic.const u ε) := by
  obtain ⟨s, hs, h⟩ := mask_ub_any hf d ε hε
  filter_upwards [eventually_gt_atTop 0, eventually_injOn_modO hs] with m hm hi
  intro ι u L
  have : NeZero m := ⟨hm.ne'⟩
  rw [tapMod_exact, tapMod_ne_zero]
  exact h (fun _ => (modO m).toAddMonoidHom) (.of_forall fun _ => hi)
    (fun i => (modO (SectorTap.seq u i)).toAddMonoidHom)

/-- Exact sector taps supply masked taps on every finite additive image. -/
theorem mask_le_tapMod_exact [Fact (¬ CountableInterFilter u.toFilter)] (hf : A.Typed c.I f)
    {G : ι → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    (φ : ∀ i, 𝓞 K →+ G i) :
    ((Probe.mask (I := c.I) c.J 0 (up d)).read (fun i x => φ i (f x)) :
      Read L (fun _ => A)) ≤ tapMod c d 0 f := by
  rw [tapMod_exact, le_iff_ub_zero]
  refine ub_of_approx fun ε hε => ?_
  obtain ⟨s, hs, h⟩ := mask_ub_any hf d ε hε
  rw [zero_add]
  exact h (fun i => (modO (SectorTap.seq u i)).toAddMonoidHom)
    (seq_tendsto.eventually (eventually_injOn_modO hs)) φ

end Read

variable [Fact (¬ CountableInterFilter u.toFilter)] {m : ℕ}

namespace World

/-- Sector taps realize their semantics, including exact taps. -/
theorem sees_tapMod (hf : A.Typed c.I f) {x : W.Val (fun _ => X)} :
    W.Sees (Read.tapMod (A := A) c d m f) x ↔
      W.Assigns (fun _ => A) x ∧ W.HasTapMod c d m (fun i w => f (x i w)) := by
  rcases eq_or_ne m 0 with rfl | hm
  · refine ⟨fun hx => ⟨hx.assigns, hx.assigns.typed (.of_forall fun _ => hf),
      hx.assigns.zero.map _, fun φ _ => ?_⟩, fun ⟨ha,h⟩ => sees_tapMod_of hf ha h⟩
    exact ((sees_read (by exact .of_forall fun _ => hf.post _)).mp
      (hx.mono (Read.mask_le_tapMod_exact hf φ))).2
  · have : NeZero m := ⟨hm⟩
    exact sees_tapMod_ne_zero hf

end World

namespace Read

theorem tapMod_mono (hf : A.Typed c.I f) {d' : ℝ} (hd : d ≤ d') :
    (tapMod c d m f : Read L (fun _ => A)) ≤ tapMod c d' m f := by
  refine le_iff.mpr fun W x => ?_
  rw [World.sees_tapMod hf, World.sees_tapMod hf]
  exact fun ⟨ha,h⟩ => ⟨ha,h.mono hd⟩

theorem tapMod_dvd (hf : A.Typed c.I f) {m' : ℕ} (hm : m ∣ m') :
    (tapMod c d m f : Read L (fun _ => A)) ≤ tapMod c d m' f := by
  refine le_iff.mpr fun W x => ?_
  rw [World.sees_tapMod hf, World.sees_tapMod hf]
  exact fun ⟨ha,h⟩ => ⟨ha,h.dvd hm⟩

omit [Fact (¬ CountableInterFilter u.toFilter)] in
theorem tapMod_le_tap (hf : A.Typed c.I f) :
    (tapMod c d m f : Read L (fun _ => A)) ≤ tap (up d) (fun _ => f) := by
  refine le_iff.mpr fun W x hx => ?_
  obtain ⟨ha,h⟩ := World.sees_tap.mp hx
  exact World.sees_tapMod_of hf ha (World.hasTapMod_of_at
    (ha.typed (.of_forall fun _ => hf)) (ha.zero.map _) h (by simp))

omit [Fact (¬ CountableInterFilter u.toFilter)] in
theorem tapMod_nonpos (hf : A.Typed c.I f) (hd : d ≤ 0) :
    (tapMod c d m f : Read L (fun _ => A)) = ⊥ := by
  refine le_bot_iff.mp <| le_iff.mpr fun W x hx => ?_
  exact World.sees_tapMod_of hf hx.assigns (World.hasTapMod_of_nonpos
    (hx.assigns.typed (.of_forall fun _ => hf)) (hx.assigns.zero.map _) hd)

theorem comap_tapMod {Y : Type} [Finite Y] [Nonempty Y] {B : Env Y}
    {g : Y → X} (hg : B.Local A g) (hf : A.Typed c.I f) :
    ((tapMod (A := A) c d m f).comap (fun _ => g) : Read L (fun _ => B)) =
      tapMod c d m (fun y => f (g y)) := by
  refine Read.ext fun W x hx => ?_
  rw [World.sees_comap (.of_forall fun _ => hg), World.sees_tapMod hf,
    World.sees_tapMod (by exact hf.comp hg)]
  exact ⟨fun ⟨_,_,h⟩ => ⟨hx,h⟩, fun ⟨_,h⟩ =>
    ⟨hx,hx.map (.of_forall fun _ => hg),h⟩⟩

theorem raise_tapMod (hf : A.Typed c.I f) {t : ℝ} (ht : 0 ≤ t) :
    ((tapMod c d m f : Read L (fun _ => A)).raise t) =
      raise ⊥ t ⊔ tapMod c (d+t) m f := by
  refine Read.ext fun W x hx => ?_
  rw [World.sees_raise ht, World.sees_tapMod hf, World.sees_sup, World.sees_raise ht,
    World.sees_bot, World.sees_tapMod hf, World.shift_hasTapMod ht]
  refine ⟨fun ⟨ha, _, h⟩ => ⟨ha,hx,h⟩, fun ⟨ha,_,h⟩ => ⟨ha, ?_, h⟩⟩
  exact (show W.At (up t) x from by simpa [World.shift_at] using ha.zero).map _

end Read
end OAI.NumberTheory.Beal.ProbeCalculus
