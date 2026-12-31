module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Disk.Raise


open OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace HarmonicTransfer.Meridian.Disk

open Analysis.AsymptoticField
open scoped FastNormed FastCol FastAv

variable [Scale]

/-! ### Truncating the triangular tail -/

structure Path (G : 𝓡 → Plane → Plane) (r : 𝓡) : Prop where
  av : Av2 G
  pos : ∀ s, Limited s → ∀ x, Limited x → Fat (jac (G s) x)
  out : ∀ s, Limited s → ∀ x, Limited x → r < rad x → G s x = x

/-! Truncating the tail: positivity of a Jacobian in transition. -/

namespace Fade

variable {G : 𝓡 → Plane → Plane} {T : 𝓡}

def disp (G : 𝓡 → Plane → Plane) (T s a : 𝓡) := G s (a, T) - (a, T)

lemma av_disp (h : Tail G T) : Av2 (disp G T) := by
  have hg := h.av
  have := h.height.limited
  unfold disp; disk_av

lemma jac_sep {d : 𝓡 → Plane} {u : 𝓡 → 𝓡} (hd : AvReg d) (hu : AvReg u)
    {a b : 𝓡} (ha : Limited a) (hb : Limited b) :
    jac (fun x => x + u x.2 • d x.1) (a, b) =
      wedge ((1, 0) + u b • deriv d a) ((0, 1) + deriv u b • d a) := by
  have h : AvReg (fun x : Plane => x + u x.2 • d x.1) := by disk_av
  have hr := h.reg (ha.prod hb)
  rw [jac, ← der_horizontal hr, ← der_vertical hr]
  dsimp only
  congr 1
  · disk_cd [hd.reg ha]
    simp [← deriv_as_dirDerivWithin]
  · disk_cd [hu.reg hb]
    simp [← deriv_as_dirDerivWithin]

lemma base (h : Tail G T) {s a : 𝓡} (hs : s ∈ Icc 0 1) (ha : Limited a) :
    Fat (1 + (deriv (disp G T s) a).1) := by
  have hb := h.height.limited.add limited_one

  have e : G s =ᶠ[𝓝 (a, T + 1)] fun x => x + (1 : 𝓡) • disp G T s x.1 := by
    filter_upwards [Asymptotic.Limited.loc (ha.prod hb), continuous_snd.continuousAt.eventually
      (lt_mem_nhds (show T < T + 1 by simp))] with x hx hle
    rw [disp, ← h.crown s hs x hx hle.le]
    simp
  have p := h.pos s (slim hs) _ (ha.prod hb)
  rw [jac_congr e, jac_sep ((av_disp h).right (slim hs)) (AvReg.const limited_one) ha hb] at p
  simpa [wedge] using p

def test (G : 𝓡 → Plane → Plane) (T δ s a z : 𝓡) :=
  wedge ((1, 0) + cstep z • deriv (disp G T s) a)
    ((0, 1) + (deriv cstep z * -δ) • disp G T s a)

lemma test_base (h : Tail G T) {s a : 𝓡} (hs : s ∈ Icc 0 1) (ha : Limited a) (z : 𝓡) :
    Fat (test G T 0 s a z) := by
  convert fat_one.mix (base h hs ha) (step_range z) using 1
  simp [test, wedge]
  ring

def Small (G : 𝓡 → Plane → Plane) (T δ : 𝓡) :=
  ∀ s ∈ Icc 0 1, ∀ a ∈ Icc (-1) 1, ∀ z ∈ Icc 0 1, Fat (test G T δ s a z)

lemma exists_small (h : Tail G T) : ∃ δ, Fat δ ∧ Small G T δ := by
  have hd := av_disp h
  have ha : AvReg (fun p : 𝓡 × Plane × 𝓡 => test G T p.1 p.2.1.1 p.2.1.2 p.2.2) := by
    unfold test; disk_av
  have hk := strip_compact.prod (aCompact_Icc limited_zero limited_one)
  have e := hk.uniform_aNhd (P := fun δ p => Fat (test G T δ p.1.1 p.1.2 p.2))
    (y := 0) (fun p hp => by
      have lp := hk.limited hp
      exact (ha (limited_zero.prod lp)).tendsto.eventually
        (test_base h hp.1.1 lp.fst.snd p.2).eventually)
  have ht : Tendsto fixed (𝓝 (0 : ℝ)) (aNhd (0 : 𝓡)) := by
    simpa [show sfixed 𝓡 = fixed from funext sfixed_real] using tendsto_sfixed (X := 𝓡) 0
  obtain ⟨r, hr, h⟩ := (frequently_gt_nhds (0 : ℝ) |>.and_eventually (ht.eventually e)).exists
  exact ⟨fixed r, fat_fixed hr, fun s hs a ha z hz => h ((s, a), z) ⟨⟨hs, ha⟩, hz⟩⟩

end Fade

/-! Cutting off the triangular tail over a sufficiently long interval. -/

namespace Fade

variable {G : 𝓡 → Plane → Plane} {T δ s : 𝓡} {x : Plane}

def stage (T δ b : 𝓡) := 1 + (b - (T + 1)) * (-δ)

def cut (G : 𝓡 → Plane → Plane) (T δ s : 𝓡) (x : Plane) :=
  x + cstep (stage T δ x.2) • (G s x - x)

lemma av (h : Tail G T) (hd : Fat δ) : Av2 (cut G T δ) := by
  have hg := h.av
  have ht := h.height.limited
  have ld := hd.limited
  unfold cut stage; disk_av

lemma high (hd : Fat δ) {b} (h : stage T δ b ≤ 1) : T < b := by
  by_contra! hl
  have : 0 < (b - (T + 1)) * (-δ) := mul_pos_of_neg_of_neg (by linarith) (neg_neg_of_pos hd.pos)
  unfold stage at h
  linarith

lemma low (h : 1 ≤ stage T δ x.2) : cut G T δ s x = G s x := by
  simp [cut, cstep_one_of_one_le h]

lemma top (h : stage T δ x.2 ≤ 0) : cut G T δ s x = x := by
  simp [cut, cstep_zero_of_nonpos h]

lemma out (h : Tail G T) (hs : Limited s) (hx : Limited x)
    (ho : 1 < |x.1| ∨ x.2 < -1) : cut G T δ s x = x := by
  simp [cut, h.below s hs x hx ho]

lemma pos (h : Tail G T) (hd : Fat δ) (hm : Small G T δ)
    (hs : s ∈ Icc 0 1) (hx : Limited x) : Fat (jac (cut G T δ s) x) := by
  rcases lt_or_ge 1 |x.1| with ho | ho
  · have e : cut G T δ s =ᶠ[𝓝 x] fun y => y := by
      filter_upwards [Asymptotic.Limited.loc hx,
        continuous_fst.abs.continuousAt.eventually (lt_mem_nhds ho)] with y hy ho
      exact out h (slim hs) hy (.inl ho)
    rw [jac_congr e, jac_id]; exact fat_one
  have ht := h.height.limited
  have ld := hd.limited
  have hz : AvReg (stage T δ) := by unfold stage; disk_av
  have hc := (hz.reg hx.snd).diff.continuousAt.tendsto.comp
    (continuous_snd.continuousAt (x := x))
  rcases lt_or_ge 1 (stage T δ x.2) with h1 | h1
  · have e : cut G T δ s =ᶠ[𝓝 x] G s :=
      (hc.eventually (lt_mem_nhds h1)).mono fun _ hy => low hy.le
    rw [jac_congr e]
    exact h.pos s (slim hs) x hx
  rcases lt_or_ge (stage T δ x.2) 0 with h0 | h0
  · have e : cut G T δ s =ᶠ[𝓝 x] fun y => y :=
      (hc.eventually (gt_mem_nhds h0)).mono fun _ hy => top hy.le
    rw [jac_congr e, jac_id]; exact fat_one
  have e : cut G T δ s =ᶠ[𝓝 x] fun y =>
      y + cstep (stage T δ y.2) • disp G T s y.1 := by

    filter_upwards [Asymptotic.Limited.loc hx,
      continuous_snd.continuousAt.eventually (lt_mem_nhds (high hd h1))] with y hy hle
    rw [cut, disp, h.crown s hs y hy hle.le]
  have dz : deriv (stage T δ) x.2 = -δ := by unfold stage; disk_cd; simp
  have dc : deriv (fun b => cstep (stage T δ b)) x.2 = deriv cstep (stage T δ x.2) * (-δ) := by
    rw [← dz]
    exact deriv_comp x.2 (av_cstep.reg (hz.limited hx.snd)).diff (hz.reg hx.snd).diff
  rw [jac_congr e,
    jac_sep ((av_disp h).right (slim hs)) (av_cstep.comp hz) hx.fst hx.snd, dc]
  exact hm s hs _ (abs_le.mp ho) _ ⟨h0, h1⟩

theorem truncated {f} (h : Tail G T) (he : RightEnds G f) :
    ∃ H R, Fat R ∧ Path H R ∧ RightEnds H f := by
  obtain ⟨δ, hd, hm⟩ := exists_small h
  let R := T + 2 + δ⁻¹
  have hr : Fat R := (h.height.add fat_two).add hd.inv
  refine ⟨fun s => cut G T δ (cstep s), R, hr,
    ⟨(av h hd).comp ((av_cstep.comp AvReg.id.fst).prod AvReg.id.snd),
      fun s _ _ => pos h hd hm (step_range s), ?_⟩, ?_⟩
  · intro s _ x hx ho
    rcases lt_or_ge 1 |x.1| with h₁ | h₁
    · exact out h (slim (step_range s)) hx (.inl h₁)
    rcases lt_or_ge x.2 (-1) with h₂ | h₂
    · exact out h (slim (step_range s)) hx (.inr h₂)
    apply top
    have h₃ : T + 1 + δ⁻¹ < |x.2| := by unfold R at ho; linarith [rad_le x]
    have h₄ : T + 1 + δ⁻¹ < x.2 :=
      (lt_abs.mp h₃).resolve_right (by linarith [h.height.pos, hd.inv.pos])
    have hm := mul_le_mul_of_nonneg_right
      (show δ⁻¹ ≤ x.2 - (T + 1) by linarith) hd.pos.le
    rw [inv_mul_cancel₀ hd.ne] at hm
    unfold stage
    linarith

  · intro x hx
    have e : cut G T δ 1 x = G 1 x := by
      rcases le_total 1 (stage T δ x.2) with hl | hl
      · exact low hl
      · simp [cut, h.end_top x hx (high hd hl).le]
    obtain ⟨a, b⟩ := he x hx
    exact ⟨by simp [cut, a], by simpa [e]⟩

end Fade

/-! ### Shrinking -/

/-! A homotopy from the identity to a right inverse can be scaled into the disk.
Then while running the homotopy, we also shrink the original map. Composite goes
from the original map to identity. -/

def Ends (G : 𝓡 → Plane → Plane) (f : Plane → Plane) : Prop :=
  ∀ x, Limited x → G 0 x = f x ∧ G 1 x = x

section

variable {G : 𝓡 → Plane → Plane} {r R : 𝓡} {f : Plane → Plane}

lemma Piece.path (hf : Piece f r) : Path (fun _ => f) r where
  av := hf.av.comp AvReg.id.snd
  pos _ _ x hx := by rw [hf.area x hx]; exact fat_one
  out _ _ := hf.out

lemma Path.comp {H : 𝓡 → Plane → Plane} (hh : Path H r) (hg : Path G r) :
    Path (fun s x => H s (G s x)) r where
  av := hh.av.comp (AvReg.id.fst.prod hg.av)
  pos s hs x hx := by
    rw [jac_comp_av (hh.av.right hs) (hg.av.right hs) hx]
    exact (hh.pos s hs _ (hg.av.lim hs hx)).mul (hg.pos s hs x hx)
  out s hs x hx h := by rw [hg.out s hs x hx h, hh.out s hs x hx h]

lemma Fat.jac_scale {c : 𝓡} (hc : Fat c)
    (hf : AvReg f) (hp : ∀ x, Limited x → Fat (jac f x))
    {x} (hx : Limited x) :
    Fat (jac (fun y => c • f (c⁻¹ • y)) x) := by
  have hi := AvReg.smul (AvReg.const hc.inv.limited) (AvReg.id (X := Plane))
  have ho := AvReg.smul (AvReg.const hc.limited) (AvReg.id (X := Plane))
  rw [jac_comp_av ho (hf.comp hi) hx, jac_smul, jac_comp_av hf hi hx, jac_smul]
  exact (hc.pow _).mul ((hp _ (hi.limited hx)).mul (hc.inv.pow _))

lemma Path.scale (hg : Path G R) {c : 𝓡 → 𝓡} (hc : AvReg c)
    (hp : ∀ s, Limited s → Fat (c s)) (hr : ∀ s, Limited s → c s * R ≤ r) :
    Path (fun s x => c s • G s ((c s)⁻¹ • x)) r where
  av := by
    have hi := hc.inv fun s hs => (hp s hs).unit
    exact (hc.comp AvReg.id.fst).smul (hg.av.comp
      (AvReg.id.fst.prod ((hi.comp AvReg.id.fst).smul AvReg.id.snd)))
  pos s hs _ hx := (hp s hs).jac_scale (hg.av.right hs) (hg.pos s hs) hx
  out s hs x hx h := by
    have p := hp s hs
    rw [hg.out _ hs _ (p.inv.limited.smul hx), smul_inv_smul₀ p.ne]
    rw [rad_smul, abs_of_pos p.inv.pos, lt_inv_mul_iff₀ p.pos]
    exact (hr s hs).trans_lt h

lemma shrink (hr : Fat r) (hR : Fat R) (hf : Piece f r)
    (hg : Path G R) (he : RightEnds G f) :
    ∃ H, Path H r ∧ Ends H f := by
  let δ := min 1 (r / R)
  have hδ : Fat δ := fat_one.min (hr.div hR)
  let u (s : 𝓡) := (1 - cstep s) * 1 + cstep s * δ
  have p : AvReg u := by have := hδ.limited; unfold u; disk_av
  have u0 : u 0 = 1 := by simp [u]
  have u1 : u 1 = δ := by simp [u]
  have b (s) : u s ≤ 1 := by
    unfold u
    linarith [mul_le_mul_of_nonneg_left (show δ ≤ 1 from min_le_left ..) (cstep_nonneg s)]

  have hi := hf.path.scale p (fun s _ => fat_one.mix hδ (step_range s)) (fun s _ =>
    mul_le_of_le_one_left hr.pos.le (b s))
  have hj := hg.scale (AvReg.const hδ.limited) (fun _ _ => hδ) (fun _ _ =>
    (le_div_iff₀ hR.pos).mp (min_le_right ..))
  refine ⟨_, hi.comp hj, fun x hx => ?_⟩
  obtain ⟨h₀, h₁⟩ := he _ (hδ.inv.limited.smul hx)
  simp [u0, u1, h₀, h₁, smul_inv_smul₀ hδ.ne, inv_smul_smul₀ hδ.ne]

end

/-! ### Moser correction -/

/-! A compact primitive for the Jacobian defect. -/

section

variable {G : 𝓡 → Plane → Plane} {r : 𝓡} {f : Plane → Plane}

structure Flux (G B : 𝓡 → Plane → Plane) (r : 𝓡) : Prop where
  av : Av2 B
  defect : ∀ s, Limited s → ∀ x, Limited x → div2 (B s) x = jac (G s) x - 1
  out : ∀ s, Limited s → ∀ x, Limited x → r < rad x → B s x = 0
  first : ∀ x, Limited x → B 0 x = 0
  last : ∀ x, Limited x → B 1 x = 0

def flux (f : Plane → Plane) (x : Plane) :=
  (1 / 2 : 𝓡) • (jacAdj f x (f x) - x)

lemma av_flux (hg : Av2 G) : Av2 (fun s => flux (G s)) := by
  unfold flux jacAdj; disk_av

lemma div_flux (hf : AvReg f) {x} (hx : Limited x) :
    div2 (flux f) x = jac f x - 1 := by
  have h : AvReg (fun y => jacAdj f y (f y)) := by unfold jacAdj; disk_av
  unfold flux
  rw [div_scale _ ((h.reg hx).sub .id), div_sub (h.reg hx) .id, div_id,
    div_adj (hf.reg hx) (hf.reg hx), jac]
  ring

lemma flux_zero {x} (e : f =ᶠ[𝓝 x] fun y => y) : flux f x = 0 := by
  unfold flux
  rw [e.self_of_nhds, jacAdj_congr e, jacAdj_id, sub_self, smul_zero]

lemma make_flux (hg : Path G r) (hf : Piece f r) (he : Ends G f) :
    ∃ B, Flux G B r := by
  let Q s := flux (G s)
  have hq : Av2 Q := av_flux hg.av
  have hq₀ := hq.right limited_zero
  refine ⟨fun s x => Q s x - (1 - s) • Q 0 x, by disk_av, ?_, ?_, by simp, ?_⟩
  · intro s hs x hx
    have e : G 0 =ᶠ[𝓝 x] f := (Asymptotic.Limited.loc hx).mono fun y hy => (he y hy).1
    rw [div_sub ((hq.right hs).reg hx) ((RegularAt.const _).smul (hq₀.reg hx)),
      div_scale _ (hq₀.reg hx), div_flux (hg.av.right hs) hx,
      div_flux (hg.av.right limited_zero) hx, jac_congr e, hf.area x hx]
    simp
  · intro s hs x hx ho
    have e (t) (ht : Limited t) : Q t x = 0 := by
      apply flux_zero
      filter_upwards [Asymptotic.Limited.loc hx, loc_rad ho] using hg.out t ht
    rw [e s hs, e _ limited_zero]; simp
  · intro x hx
    rw [sub_self, zero_smul, sub_zero]
    exact flux_zero ((Asymptotic.Limited.loc hx).mono fun y hy => (he y hy).2)

end

/-! A parametric Moser correction. Interpolate the density and flow in auxiliary time.
The correction preserves compact support and vanishes at path endpoints. -/

namespace Moser

variable {G B : 𝓡 → Plane → Plane} {r : 𝓡} {s t : 𝓡} {x : Plane}

def ρ (G : 𝓡 → Plane → Plane) (s t : 𝓡) (x : Plane) :=
  (1 - cstep t) * 1 + cstep t * jac (G s) x

def field (G B : 𝓡 → Plane → Plane) (s t : 𝓡) (x : Plane) :=
  (-deriv cstep t / ρ G s t x) • B s x

lemma pos (hg : Path G r) (hs : Limited s) (hx : Limited x) :
    Fat (ρ G s t x) := fat_one.mix (hg.pos s hs x hx) (step_range t)

lemma av (hg : Path G r) (hb : Flux G B r) : Av3 (field G B) := by
  have h₁ := hg.av
  have h₂ := hb.av
  unfold Av3 field
  refine AvReg.smul (AvReg.div (by disk_av) (by unfold ρ; disk_av) ?_) (by disk_av)
  exact fun _ hp => (pos hg hp.fst hp.snd.snd).unit

lemma zero (t : 𝓡) (hx : B s x = 0) : field G B s t x = 0 := by simp [field, hx]

lemma area (hg : Path G r) (hb : Flux G B r) (hs : Limited s)
    {F} (hf : Flows (field G B s) F) (hx : Limited x) :
    jac (fun y => G s (F 1 y)) x = 1 := by
  have hρ : Av2 (ρ G s) := by have := hg.av; unfold ρ; disk_av
  rw [jac_comp_av (hg.av.right hs) (hf.av.right limited_one) hx]
  suffices ρ G s 1 (F 1 x) * jac (F 1) x = ρ G s 0 x by simpa [ρ]
  refine hf.transport hρ ?_ limited_one hx
  intro t ht z hz
  have e : (fun y => ρ G s t y • field G B s t y) =ᶠ[𝓝 z]
      fun y => -deriv cstep t • B s y := by
    filter_upwards [Asymptotic.Limited.loc hz] with y hy
    rw [field, smul_smul, mul_div_cancel₀ _ (pos hg hs hy).ne]
  rw [div_congr e, div_scale _ ((hb.av.right hs).reg hz), hb.defect s hs z hz,
    ← eq_neg_iff_add_eq_zero]
  unfold ρ
  disk_cd [av_cstep.reg ht]
  rw [← deriv_as_dirDerivWithin]
  ring

lemma correct
    {f} (hg : Path G r) (hf : Piece f r) (hr : Limited r)
    (he : Ends G f) :
    ∃ H, Path H r ∧ Ends H f ∧ AreaPath H := by
  obtain ⟨B, hb⟩ := make_flux hg hf he
  obtain ⟨F, hF, h⟩ := flow (av hg hb) hr limited_zero
    (fun s hs t _ x hx ho => zero t (hb.out s hs x hx ho))
  have hfix s (hs : Limited s) x (hx : Limited x) (he : B s x = 0) :
      F s 1 x = x :=
    (h s hs).1.fixed hx (fun t _ => zero t he) limited_one
  have ha : AreaPath (fun s x => G s (F s 1 x)) :=
    fun s hs _ hx => area hg hb hs (h s hs).1 hx
  refine ⟨_, ⟨?_, ?_, ?_⟩, ?_, ha⟩
  · exact hg.av.comp (AvReg.id.fst.prod (hF.comp
      (AvReg.id.fst.prod ((AvReg.const limited_one).prod AvReg.id.snd))))
  · intro s hs x hx
    rw [ha s hs x hx]; exact fat_one
  · intro s hs x hx ho
    rw [hfix s hs x hx (hb.out s hs x hx ho), hg.out s hs x hx ho]
  · intro x hx
    dsimp only
    rw [hfix _ limited_zero x hx (hb.first x hx), hfix _ limited_one x hx (hb.last x hx)]
    exact he x hx

end Moser

/-! ### Hamiltonian generation -/

/-! Compact stream for a divergence-free field. -/

section

variable {x : Plane} {r : 𝓡} {X : Plane → Plane}

attribute [local fun_prop] AvReg.ci

lemma av_potential {V} (hv : Av2 V) : Av2 (fun s : 𝓡 => streamPot (V s) 2) := by
  unfold streamPot
  disk_av

lemma potential_spec (hr : r < 2) (h : AvReg X) (hp : AvReg (streamPot X 2))
    (hd : ∀ y, Limited y → div2 X y = 0)
    (ho : ∀ y, Limited y → r < rad y → X y = 0)
    (hx : Limited x) :
    ham (streamPot X 2) x = X x ∧ (r < rad x → streamPot X 2 x = 0) := by
  have e y (hy : Limited y) : ham (streamPot X 2) y = X y := by
    obtain ⟨z, hz, h⟩ := streamPot_error h.regOn hp.regOn fat_two.limited hy
    rw [hd _ hz, zero_mul] at h
    exact (sub_eq_zero.mp h).symm
  refine ⟨e x hx, fun hxe => (exterior hr hp ?_ hx hxe).trans (by simp [streamPot])⟩
  intro y hy hye v
  rw [← wedge_ham, e y hy, ho y hy hye]
  simp [wedge]

end

/-! From a path of area-preserving maps, ending at identity, to a Hamiltonian motion.

If G_t denotes the maps, use the field X_t that makes G_t constant along trajectories.
Thus G₀ itself is the resulting final map. We did not need to assume bijectivity. -/

namespace Generate

variable {G : 𝓡 → Plane → Plane} {r t : 𝓡} {x : Plane}

def push (G : 𝓡 → Plane → Plane) (t : 𝓡) (x : Plane) :=
  -jacAdj (G t) x (deriv (fun s => G s x) t)

lemma av (h : Av2 G) : Av2 (push G) := by unfold push jacAdj; disk_av

lemma div (h : Av2 G) (ha : AreaPath G) (ht : Limited t) (hx : Limited x) :
    div2 (push G t) x = 0 := by
  have hcomp : AvReg (fun y => jacAdj (G t) y (deriv (fun s => G s y) t)) := by
    unfold jacAdj; disk_av
  have e : (fun s => jac (G s) x) =ᶠ[𝓝 t] fun _ => 1 :=
    (Asymptotic.Limited.loc ht).mono fun s hs => ha s hs x hx
  unfold push
  rw [div_neg (hcomp.reg hx), div_rate (h.reg₂ ht hx), e.deriv_eq]
  simp

lemma out (h : Path G r) (ht : Limited t) (hx : Limited x) (ho : r < rad x) :
    push G t x = 0 := by
  have e : (fun s => G s x) =ᶠ[𝓝 t] fun _ => x :=
    (Asymptotic.Limited.loc ht).mono fun s hs => h.out s hs x hx ho
  simp [push, e.deriv_eq]

lemma final_map {f} (h : Av2 G) (ha : AreaPath G) (he : Ends G f)
    {F} (hf : Flows (push G) F) (hx : Limited x) : F 1 x = f x := by
  have hF := hf.av
  have hc : AvReg (fun s => G s (F s x)) := by disk_av
  calc F 1 x
    _ = G 1 (F 1 x) := (he _ (hF.lim limited_one hx)).2.symm
    _ = G 0 (F 0 x) := by
      refine endpoint hc limited_zero limited_one fun s hs => ?_
      rw [h.der_comp (hF.left hx) hs, hf.dt s hs x hx, push, map_neg, push_jacAdj,
        ha s hs _ (hF.lim hs hx), one_smul, add_neg_cancel]
    _ = f x := by rw [hf.start x hx, (he x hx).1]

theorem motion
    {f} (h : Path G r) (ha : AreaPath G) (he : Ends G f)
    (hr : Limited r) (hr' : r < 2) :
    ∃ m : Motion, (∀ x, Limited x → m.F 1 x = f x) ∧
      (∀ t, Limited t → ∀ x, Limited x → r < rad x → m.H t x = 0) := by
  have hp := av h.av
  obtain ⟨F, _, hf⟩ := flow (X := fun _ => push G) (hp.comp AvReg.id.snd) hr
    limited_zero (fun _ _ _ ht _ hx => out h ht hx)
  obtain ⟨hf, Y, hi⟩ := hf _ limited_zero
  have hpot t (ht : Limited t) x (hx : Limited x) :=
    potential_spec hr' (hp.right ht) ((av_potential hp).right ht) (fun _ => div h.av ha ht)
      (fun _ => out h ht) hx

  refine ⟨⟨F 0, Y, _, hf.av, av_potential hp, hi, hf.start, ?_⟩,
    fun _ => final_map h.av ha he hf, fun t ht x hx => (hpot t ht x hx).2⟩
  exact fun t ht x hx => (hf.dt t ht x hx).trans (hpot t ht _ (hf.av.lim ht hx)).1.symm

end Generate

/-- Realize a disk-supported area-preserving map by Hamiltonian motion
with the same support constraint. -/
theorem smale
    {f r} (hf : Piece f r) (hr : Fat r) (hr' : r ≤ 1) :
    ∃ m : Motion, (∀ x, Limited x → m.F 1 x = f x) ∧
      (∀ t, Limited t → ∀ x, Limited x → r < rad x → m.H t x = 0) := by
  have h : Piece f 1 :=
    ⟨hf.av, hf.area, fun x hx h => hf.out x hx (hr'.trans_lt h)⟩
  obtain ⟨_, _, ht, he⟩ := raise_path h
  obtain ⟨_, _, hR, hg, he⟩ := Fade.truncated ht he
  obtain ⟨_, hg, he⟩ := shrink hr hR hf hg he
  obtain ⟨_, hg, he, ha⟩ := Moser.correct hg hf hr.limited he
  exact Generate.motion hg ha he hr.limited (hr'.trans_lt (by norm_num))

/-! ### Exact disk realization

Remove the autonomous collar flow from the sample. Apply `smale`
inside a smaller disk, compose back with the collar flow and spin.
-/

private lemma piece_sheet {f} {r} (hf : Piece f r) (hr : Fat r) (hd : Fat (1 - r)) :
    ∃ m : Sheet 0, ∀ x, Limited x → m.F 1 x = f x := by
  have hl : r ≤ 1 := sub_nonneg.mp hd.pos.le
  obtain ⟨m, hm, ho⟩ := smale hf hr hl
  obtain ⟨p, hp, he⟩ := soft_inv hd
  let R (t : 𝓡) (x : Plane) := (-p (-q x)) ^ 3 * m.H t x
  refine ⟨⟨m, R, by unfold R; disk_av, ?_⟩, hm⟩
  intro t ht x hx
  rw [zero_mul, zero_add]
  rcases lt_or_ge r (rad x) with h | h
  · simp [R, ho t ht x hx h]
  · have hi := he (-q x) (by unfold q; rw [← sq_rad]; nlinarith [rad_nonneg x])
    unfold R
    rw [← mul_assoc, ← mul_pow, mul_neg, ← neg_mul, hi, one_pow, one_mul]

theorem exact_sheet {D marks} (h : Sample D marks) :
    ∃ m : Sheet cpi, m.Models D := by
  obtain ⟨R, K, C, hR, hK, hC, h0, ht, ho⟩ := h.collar
  change Av2 C at hC
  let d := min R 1 / 2
  let r := 1 - d
  have hd : Fat d := (hR.min fat_one).div fat_two
  have hd' : Fat (1 - r) := by simpa [r]

  have hr : Fat r := hd.mono (limited_one.sub hd.limited)
    (by unfold r d; linarith [min_le_right R 1])
  let H (x : Plane) := q x ^ 3 * K x
  have hH : AvReg H := by unfold H; disk_av
  have hc : Flows (fun _ => ham H) C := ⟨by disk_av, hC, h0, ht⟩
  let c : Sheet 0 :=
    ⟨⟨C, _, fun _ => H, hC, by disk_av, hc.inverse, h0, ht⟩,
      fun _ => K, by disk_av, fun _ _ _ _ => by change H _ = _; simp [H]⟩
  have h1 := limited_one.neg
  have hf : Piece (fun x => C (-1) (D x)) r := by
    refine ⟨(hC.right h1).comp h.avr, ?_, ?_⟩
    · intro x hx
      have e : jac (C (-1)) (D x) = 1 := c.area _ h1 _ (h.avr.limited hx)
      rw [jac_comp_av (hC.right h1) h.avr hx, e, h.area x hx, one_mul]
    · intro x hx hl
      rw [ho x hx]
      · exact hc.inverse.left _ limited_one x hx
      unfold q; rw [← sq_rad]
      unfold r at hl
      have : 2 * d ≤ R := by unfold d; linarith [min_le_left R 1]
      nlinarith [sq_nonneg (rad x - 1)]
  obtain ⟨m, hm⟩ := piece_sheet hf hr hd'
  refine spin_sheet (c.over m) h.avr (fun x hx => ?_)
  change C 1 (m.F 1 x) = _
  rw [hm x hx]
  exact hc.inverse.right _ limited_one _ (h.avr.limited hx)

end HarmonicTransfer.Meridian.Disk

end

end OAI.MathematicalPhysics.NavierStokes
