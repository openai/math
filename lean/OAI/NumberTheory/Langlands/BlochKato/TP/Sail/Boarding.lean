module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Linear
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Weave
import OAI.NumberTheory.Langlands.BlochKato.TP.Creek
import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Film.Lit.Hyphen
import OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Shore.Pass

/-!
# Boarding from the creek

TP Paper 9, AV Sail engine.
In order to have peel-compatible triangle estimates on promoted pigments,
it suffices to do **one-modulus** selector packing estimates.

Indeed the selected outputs are unambiguous and respect reduction,
even though the selected inputs need not be. So we can promote directly
by the creek entrance lemma.
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Sail

open Peel Shore Studio

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

/-- Single-modulus estimate.
Input x is in a box at prefee f; ticket A,B pays up to port fee.
One witness u matching x at B and zero at A has a cheap packet. -/
@[expose] public def Paid (s : Shore K) (p : Port K) : Prop :=
  ∀ {A B : Profile K} {f r H : ℝ} {t} {x : s.A},
    1 ≤ r → 2 ≤ H → p.F = A + B → Coupon A B (p.f - f) →
    s.Placed f 0 t → x ∈ s.X t → x ∈ s.low t r →
    ∃ u v, u ∈ s.Z p.f 0 A ∧ u - x ∈ s.Z p.f 0 B ∧ s.Packet p u v ∧
      s.D.E.Force (32 * s.vol p.t / H) (fun g => g • v ∈ s.low p.t (H ^ (32 : ℝ) * r / 2))

public lemma stipend {H r : ℝ} (hH : 2 ≤ H) (hr : 1 ≤ r) :
    1000 * H * r ≤ H ^ (32 : ℝ) * r / 2 := by
  have h : (2 : ℝ) ^ 31 ≤ H ^ 31 := pow_le_pow_left₀ (by norm_num) hH _
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), Real.rpow_ofNat, pow_succ,
    mul_right_comm _ r 2, mul_right_comm 1000 H 2]
  gcongr
  linarith

private abbrev resize (s : Shore K) (n : ℕ) [NeZero n] : Shore K :=
  { s with m := n, nz := ‹_› }

private abbrev promote (s : Shore K) : Shore K :=
  { s with dye := s.D.weave s.dye }

variable {s : Shore K} {p : Port K} {n : ℕ} [NeZero n]

private def red (s : Shore K) (n : ℕ) [NeZero n] (d : s.m ∣ n) :
    (resize s n).A →ₗ[s.D.E.R] s.A :=
  s.D.map (bellPair d)

section
omit [Stabilizers K] [SecondCountableTopology K] [HasContact K]
variable (s) (d : s.m ∣ n)

private lemma red_X (t) : ((resize s n).X t).map (red s n d) ≤ s.X t :=
  Submodule.map_le_iff_le_comap.mpr (s.D.goes ..)

open Light

private lemma red_W (f g) : ((resize s n).W f g).map (red s n d) ≤ s.W f g := by
  simp only [W, Film.wAway, Submodule.map_iSup]
  exact iSup_mono fun _ => iSup_mono fun _ => red_X s d _

private lemma red_Z (f g F) : ((resize s n).Z f g F).map (red s n d) ≤ s.Z f g F := by
  simp only [Z, Film.zAway, Submodule.map_iSup]
  refine iSup_mono fun _ => iSup_mono fun _ => ?_
  simp only [film, Rectangular.film, Rectangular.J, Cadre.rect]
  refine (Submodule.map_inf_le _).trans (inf_le_inf (red_X s d _) ?_)
  simp only [Submodule.map_le_iff_le_comap, Submodule.comap_iInf]
  refine iInf_mono fun _ => iInf_mono fun _ => iInf_mono fun _ => ?_
  rw [← Submodule.map_le_iff_le_comap, Submodule.map_sup]
  exact sup_le_sup (red_X s d _) (red_X s d _)

private lemma red_packet {u v} (h : (resize s n).Packet p u v) :
    s.Packet p (red s n d u) (red s n d v) where
  output := red_X s d _ ⟨_, h.output, rfl⟩
  corner a := by
    apply (sup_le_sup (red_X s d _) (red_X s d _))
    rw [← Submodule.map_sup]
    exact ⟨_, h.corner a, rfl⟩
  spot a := by
    apply (sup_le_sup (red_Z s d _ _ _) (red_W s d _ _))
    rw [← Submodule.map_sup]
    exact ⟨_, h.spot a, map_sub ..⟩

end

variable {R : Rates K} [R.Valid] {A B : Profile K} {f H r : ℝ}

open scoped unitInterval

private lemma selected_unique (l : s.film.Lit R) (interp : s.Interpolates p)
    (he : p.F = A + B) (ticket : Coupon A B f)
    {x u u' v v' : s.A}
    (ha : u ∈ s.Z p.f 0 A) (hb : u - x ∈ s.Z p.f 0 B) (q : s.Packet p u v)
    (ha' : u' ∈ s.Z p.f 0 A) (hb' : u' - x ∈ s.Z p.f 0 B) (q' : s.Packet p u' v') :
    v = v' := by
  have hz : u - u' ∈ s.Z p.f 0 p.F := by
    rw [he, Z, l.hyphenAway ticket.left ticket.right ticket.dry]
    exact ⟨Submodule.sub_mem _ ha ha',
      sub_sub_sub_cancel_right u u' x ▸ Submodule.sub_mem _ hb hb'⟩
  refine interp.unique q ⟨q'.output, q'.corner, fun a => ?_⟩
  rw [← sub_add_sub_cancel u u' v']
  refine Submodule.add_mem _ (Z_le_J (Z_anti l ?_ ?_ ?_ hz)) (q'.spot a)
  · rw [he]
    exact (ticket.left.add ticket.right).smul _
  · exact he.symm ▸ ticket.left.add ticket.right
  · intro z
    rw [Profile.smul_apply]
    exact mul_le_of_le_one_left (Profile.nonneg_apply ..) (σ a).2.2

variable (cr : s.D.Creek s.dye) (l : s.film.Lit R) (interp : s.Interpolates p)

include cr l interp

private lemma enter (pay : ∀ n [NeZero n], Paid (resize s n) p) (hr : 1 ≤ r) (hH : 2 ≤ H)
    {u x : s.A} (hx : (promote s).Cheap f r x)
    (he : p.F = A + B) (ticket : Coupon A B (p.f - f))
    (ha : u ∈ s.Z p.f 0 A) (hb : u - x ∈ s.Z p.f 0 B) :
    ∃ v, s.Packet p u v ∧ s.D.E.Force (32 * s.vol p.t / H)
      (fun g => g • v ∈ (promote s).low p.t (H ^ (32 : ℝ) * r)) := by
  obtain ⟨v, hv⟩ := interp.fill (Z_le l ticket.left ha)
  let boxed : s.X p.t := ⟨v, hv.output⟩
  have hpay : 1 ≤ H ^ (32 : ℝ) * r / 2 := by
    refine le_trans ?_ (stipend hH hr)
    exact one_le_mul_of_one_le_of_one_le (by linarith) hr
  rw [← mul_div_cancel₀ (H ^ (32 : ℝ) * r) (show (2 : ℝ) ≠ 0 by norm_num)]
  refine ⟨v, hv, ((cr p.t).enters (x := boxed) hpay ?_).imp fun g hg => ⟨_, hg, rfl⟩⟩
  intro n _ d
  obtain ⟨t, ht, -, _, ⟨z, hz, rfl⟩, rfl⟩ := hx
  let y := (s.D.tower t).proj n z
  obtain ⟨w, k, hw, hwy, q, hk⟩ := pay n hr hH he ticket ht y.property (hz n)
  let lifted : (s.D.tower p.t).V n := ⟨k, q.output⟩
  have eq : boxed = (s.D.tower p.t).red d lifted := by
    refine Subtype.ext (selected_unique l interp he ticket ha hb hv
      (red_Z s d _ _ _ ⟨_, hw, rfl⟩) (red_Z s d _ _ _ ⟨_, hwy, ?_⟩)
      (red_packet s d q))
    rw [map_sub]
    exact congrArg (red s n d w - ·)
      (congrArg Subtype.val ((s.D.tower t).red_proj d z))
  rw [eq]
  exact hk.imp fun g hg => ⟨g • lifted, hg, s.D.E.equivar_linearMap ..⟩

private lemma served (pay : ∀ n [NeZero n], Paid (resize s n) p)
    (fit : s.Fit p) : (promote s).Service p 32 (s.Packet p) where
  zero := packet_zero
  add := Packet.add
  output := Packet.output
  track := interp.track
  read := interp.read
  bit hr hH hx he ticket :=
    enter cr l interp pay hr hH hx he (by simpa)
  plain hr hH hx := by
    refine enter cr l interp pay hr hH hx (zero_add p.F).symm ?_ ?_ (by simp)
    · refine ⟨Gentle.zero, fit.gentle, ?_, by simp, 0, le_rfl, by simp, ?_⟩
      · exact inf_eq_left.mpr zero_le
      · intro x
        exact SealAt.shield (SealAt.miss (by simp))
    · obtain ⟨_, ht, -, y, -, rfl⟩ := hx
      rw [Z_zero l]
      exact ht.leW l y.property

omit cr l interp

/-- Promote single-modulus estimates to the required triangle estimates
for the upgraded gauge. -/
public theorem board (D : Cadre K) (dye : D.Pigment) (creek : D.Creek dye)
    (rect : ∀ U, (D.rect U).OK R.catalog.pulse) (lin : LinearAPI R)
    (paid : ∀ (m : ℕ) [NeZero m] (x y : ℕ) (d : ℕ →₀ Pole K) (p : Port K),
      let s : Shore K := { D, dye, m, x, y, d }
      s.Warm → s.Fit p → s.film.Lit R → s.Interpolates p → Paid s p) :
    Tec D (D.weave dye) := by
  refine ⟨32, by norm_num, ?_⟩
  intro m _ x y d h p i
  cases h
  cases i
  let s : Shore K := { D, dye, m, x, y, d }
  have warm (n) [NeZero n] : (resize s n).Warm := by constructor <;> assumption
  have fit (n) [NeZero n] : (resize s n).Fit p := by constructor <;> assumption
  have lit (n) [NeZero n] : (resize s n).film.Lit R := (rect _).litPulse (warm n).ne
  have interp (n) [NeZero n] := lin (warm n) (lit n) (fit n)
  exact ⟨s.Packet p, served creek (lit m) (interp m)
    (fun n _ => paid n x y d p (warm n) (fit n) (lit n) (interp n)) (fit m)⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Sail
