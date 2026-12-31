module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.Cable
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Ward
public import OAI.Analysis.AsymptoticField.GridCutoff.Window

/-!
# Straight entries and their taper upgrades

Global linear longitude; possibly also constant transverse
derivative. Easy Rail/Truss criteria. Applied here in three
situations:

* Regular winding: a cable. Given an eligible string of rotations,
  kick the longitude and insert many little offsets; the Memory
  algebra says the resulting fold is compatible with composition.
  We get push on an inner tube so long as these entries fit inside
  and are injective modulo deck shifts.
* Splitting a room: a short step, with variable transverse
  rotation. Rail but not necessarily Truss.
* Spine of the ward: a cable (length only). Use compatibility
  with the ambient placements of a twin.

The criteria are also used later when splicing different types of
steps and gates.
-/

open OAI.Analysis.AsymptoticField Hyperfinite
open PlanarIsometry
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.Asymptotic.Wind

open Set Filter
open scoped FastCol Topology

variable [Scale]

open scoped Hyper

namespace Taper

/-! ## Straight and linear -/

/-- Linear longitude; in the curved case a map on circular coordinates. -/
structure Straight (A : Gate) (F : AsymptoticVector3 → AsymptoticVector3) (l : 𝓡) : Prop where
  reg : Regular F
  axial (p) : F p 2 = l * p 2
  repeats : A.curved → Repeats (hor ∘ F)
  jet : ∀ p ∈ A.scope, CJetOffset (directions ‖l‖⁻¹) F p 1
  pos : 0 < l
  fast : 1 ≤ ‖l‖
  degree : A.curved → l ∈ cInt

/-- Also scalar multiplication in transverse coordinates (locally). -/
structure Linear (A : Gate) (F : AsymptoticVector3 → AsymptoticVector3) (l s : 𝓡) : Prop
    extends Straight A F l where
  shrink : 0 < s
  shape : ‖s‖ ^ 2 * ‖l‖ = 1
  transverse : ∀ p ∈ A.scope, ∀ v : AsymptoticVector3, v 2 = 0 → dirDerivWithin univ v F p = s • v

variable {A : Gate} {F : AsymptoticVector3 → AsymptoticVector3} {l s : 𝓡} {p : AsymptoticVector3}

namespace Straight

variable (h : Straight A F l)
include h

private theorem dirDerivWithin_axial (p v) : dirDerivWithin univ v F p 2 = l * v 2 := by
  rw [← dirDerivWithin_lon h.reg, show lon F = _ from funext h.axial,
    ((HasRegularDerivAlongAt.id.apply 2).const_mul l).eqn]

theorem rate (p) : stretch F p = l := stretch_of_axial h.reg (h.dirDerivWithin_axial p)

theorem rail : Rail A F where
  reg := h.reg
  deck a n hn := by
    refine ⟨l * n, cInt.mul_mem (h.degree a) hn, fun p => ?_⟩
    apply ext_hor
    · rw [hor_shift]
      exact h.repeats a n hn p
    rw [shift_z, h.axial, h.axial, shift_z, mul_add]
  positive _ _ := by rw [h.rate]; exact h.pos
  fast _ _ := by rw [h.rate]; exact h.fast
  axial p _ v := by rw [h.rate, h.dirDerivWithin_axial]
  stretch_jet _ _ := by rw [funext h.rate]; exact .const _
  jet p hp := by rw [h.rate]; exact h.jet p hp

theorem tune (hp : p ∈ A.scope) {t : 𝓡} (ht : ‖t‖ < 1) :
    wiggle F p t = t / l := by
  have e := h.rail.shift_wiggle hp ht
  rw [h.axial, h.axial, shift_z, mul_add, add_right_inj] at e
  exact (eq_div_iff_mul_eq h.pos.ne').mpr ((mul_comm ..).trans e)

omit h in
theorem stride (T : Leaf) {d} (hd : ‖d‖ < 1) (p) :
    T.stride 1 d p = T.fly d p := by
  have e := mk3_hor (T.disp d p)
  rw [T.axial d hd] at e
  rw [Leaf.stride, one_mul, e]
  rfl

/-- Specialize a push to unit input and output test speeds; the
longitude reparametrization in this case is just division by length. -/
theorem push {L} (large : 1 ≤ L) (cp : CanPush A F L)
    (T : Leaf) (ht : A.curved → T.Periodic) :
    ∃ S : Leaf, S.Periodic ∧ ∀ t, ‖t‖ < 1 → ∀ p ∈ A.core,
      S.fly t (F p) = F (T.fly (t / l) p) := by
  obtain ⟨S, r, e⟩ := cp 1 1 (by simp) (by simpa) T ht
  refine ⟨S, r, fun t hd p hp => ?_⟩
  rw [← stride S hd, e _ hp t (by simpa), stride T (h.rail.wiggle_small (A.mem hp) hd),
    h.tune (A.mem hp) hd]

end Straight

namespace Linear

variable (h : Linear A F l s)
include h

theorem width_eq (hp : p ∈ A.scope) : width F p = s :=
  width_of_transverse (h.transverse _ hp)

theorem truss : Truss A F where
  toRail := h.toStraight.rail
  transverse _ hp := by rw [h.width_eq hp]; exact h.transverse _ hp
  volume := ⟨s ^ 2 * l, by rw [norm_mul, norm_pow, h.shape], fun _ hp => by
    rw [h.width_eq hp, h.toStraight.rate]; exact ⟨h.shrink, rfl⟩⟩

end Linear

/-! ## Square gates -/

open GridCutoff

/-- Transverse square compactly contained in the circular domain.
Used to make a curved gate containing every longitude. -/
structure Square where
  radius : 𝓡
  size : radius ≤ 2.5

namespace Square
variable (s : Square)

def gate : Gate where
  curved := True
  warmth := pane s.radius s.radius
  reg := regular_pane _ _
  jet := jetNorm_pane _ _
  repeats _ _ _ _ := by simp [pane, window, shift]
  rim p h _ :=
    let k := pane_support h.ne'
    ⟨(k.1.trans s.size).trans (by norm_num), k.2.trans s.size⟩
  ball _ _ h := (h trivial).elim

theorem strip_of (hp : p ∈ s.gate.scope) : p ∈ strip s.radius :=
  pane_support (s.gate.pos hp).ne'

theorem core {r} (hr : r ≤ s.radius - 0.01) (hp : p ∈ strip r) :
    p ∈ s.gate.core := by
  show (0.5 : 𝓡) ≤ pane s.radius s.radius p
  rw [pane_one (hp.1.trans hr) (hp.2.trans hr)]
  norm_num

end Square

end Taper

/-! ## Elementary entries

Jet estimates and a deck-injectivity criterion via the ambient map.
-/

section

variable {p q : AsymptoticVector3}

theorem cjet_hor_of_rim (hp : p ∈ rim) : JetBound {v | ‖v‖ ≤ 1} hor p 1 :=
  (CJetOffset.hor (varJet p)).cjet (hor_bound_of_rim hp)

/-- Linear longitude; adding the vertical jet. -/
theorem entry_jet {f : AsymptoticVector3 → AsymptoticVector3} {m : 𝓡}
    (axial : ∀ p, f p 2 = m * p 2)
    (jet : JetBound {v | ‖v‖ ≤ ‖m‖⁻¹} (hor ∘ f) p 1) :
    CJetOffset {v | ‖v‖ ≤ ‖m‖⁻¹} f p 1 := by
  apply CJetOffset.of_hor jet.toOffset
  simp only [axial]
  have z : CJetOffset {v | ‖v‖ ≤ ‖m‖⁻¹} (· 2) p ‖m‖⁻¹ :=
    (CJetOffset.id_box p (inv_nonneg.mpr (norm_nonneg m))).offset.apply 2
  exact (z.const_mul m).mono mul_inv_le_one

private theorem reflects {g : AsymptoticVector3 → AsymptoticVector3}
    {u : 𝓡} {x y : AsymptoticVector3} (inj : Function.Injective g)
    (hp : p ∈ rim) (hq : q ∈ rim)
    (a : g (ring p) = u • ring x) (b : g (ring q) = u • ring y)
    (e : Same x y) : Same p q :=
  (ring_eq hp hq).mp (inj (by rw [a, b, ring_repeats.on_same e]))

end

/-! ## Regular -/

section
variable {p : AsymptoticVector3}

theorem fold_entry_jet {s : Single} {l} (good : (s.fold l).Good univ) (hp : p ∈ rim) :
    CJetOffset {v | ‖v‖ ≤ ‖s.len l.length‖⁻¹} (s.fold l) p 1 := by
  apply entry_jet (fun _ => rfl)
  have hz := Fold.subset_box univ (mem_univ (p 2))
  rw [← Single.fold_g (z := p 2)]
  have fast := good.radius_small hz
  simp only [Function.comp_def, Fold.hor_apply]
  have hr := CJetOffset.id_box p (good.radius_pos hz).le
  have z : CJetOffset {v | ‖v‖ ≤ ‖(s.fold l).g (p 2)‖⁻¹} (· 2) p ‖(s.fold l).g (p 2)‖⁻¹ :=
    hr.offset.apply 2
  exact (((z.mono fast).feed (good.h_unit hz)).smul_one_left
    (((CJetOffset.hor hr).mono fast).cjet (hor_bound_of_rim hp))).add_same (z.feed (good.c_jet _ hz))

end

namespace Lower

open Taper

def square : Square := ⟨1, by norm_num⟩
/-- Gate for regular winding. -/
abbrev snug := square.gate

variable (s : Single) {l : Hyper (List Ang)} {p : AsymptoticVector3}

theorem snug_strip (hp : p ∈ snug.scope) : p ∈ strip 1 := square.strip_of hp

theorem snug_core : strip 0.4 ⊆ snug.core :=
  fun _ => square.core (by norm_num [square])

/-- Unit jet at scale inverse length, by summing memory contributions.
Earlier contributions see only a smaller length. -/
theorem memory_jet (h : s.fits l.length) (z : 𝓡) :
    JetBound (directions ‖s.len l.length‖⁻¹) (s.memory l) z 1 := by
  have pos := one_pos.trans_le (s.norm_len_ge h)
  have pv := inv_nonneg.mpr pos.le
  have v : CJetOffset (directions ‖s.len l.length‖⁻¹) (fun x => x) z ‖s.len l.length‖⁻¹ :=
    CJetOffset.id_box z pv
  have c : l.length.range.card.Small := by simpa using h.small
  refine ((s.family_entry h).jetNorm_hyperSum c.poly (.of_isOpen isOpen_univ)
    uniqueDiffOn_univ univ_mem (A := 1) ?_).mono (by rw [mul_one]; exact c.norm_colNat_le)
  intro i hi
  have d : ‖s.len i‖ * ‖s.len l.length‖⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one pos]
    exact s.norm_len_mono h (Hyper.mem_range.mp hi).le
  exact (JetBound.const_of (s.norm_wid_le _)).smul_one_left
    ((((v.const_mul _).add_const _).mono d).feed (s.jet_c _))

theorem fold_good (h : s.fits l.length) : (s.fold l).Good univ where
  regular_h := RegularOn.const _
  regular_c := s.regular_memory h
  regular_f := (RegularOn.const _).mul .id
  h_pos _ _ := s.wid_pos h
  g_pos _ _ := by rw [s.fold_g]; exact s.len_pos h
  fast _ _ := by rw [s.fold_g]; exact s.norm_len_ge h
  match_norm _ _ := by rw [s.fold_g]; exact s.balance h
  h_jet _ _ := .const _
  g_jet _ _ := by rw [funext (s.fold_g l)]; exact .const _
  c_jet _ _ := by rw [s.fold_g]; exact memory_jet s h _

theorem linear (h : s.fits l.length) :
    Taper.Linear snug (s.fold l) (s.len l.length) (s.wid l.length) where
  reg := (fold_good s h).reg
  axial _ := rfl
  repeats _ _ hn p := by simp [s.memory_period h hn (p 2)]
  jet _ hp := fold_entry_jet (fold_good s h) (snug.on_rim hp trivial)
  pos := s.len_pos h
  fast := s.norm_len_ge h
  degree _ := s.len_int h
  shrink := s.wid_pos h
  shape := s.balance h
  transverse p _ v hv := by
    rw [(fold_good s h).dirDerivWithin_apply, hv, dirDerivWithin_zero_dir,
      dirDerivWithin_zero_dir, zero_smul, zero_add, add_zero,
      mul_zero, s.fold_h]
    exact ext_hor (by simp) (by simp [hv])

end Lower

namespace Single.Filled
open Lower Taper
variable {s : Single} {l : Hyper (List Ang)} (f : s.Filled)

include f

theorem returns (h : s.fits l.length) :
    Returns snug.scope snug.core l.length (s.fold l) :=
  (f.strip_returns h).mono (fun _ => snug_strip) snug_core

private theorem cable : Cable snug s (fun l => s.fold l) where
  curved := trivial
  link h :=
    { truss := (linear s h).truss
      returns := f.returns h
      seated :=
        { rim := fun _ hp => snug.on_rim ((f.returns h).maps.1 hp) trivial
          reflects := fun _ hp _ hq v =>
            Or.inr ⟨trivial, (f.same h (snug_strip hp) (snug_strip hq)).mp v⟩ }
      bound := fun _ _ => by rw [(linear s h).toStraight.rate] }
  append a b p _ := s.fold_append a b p
  ni := s.ni_fold NearlyInternalOn.id.fst NearlyInternalOn.id.snd (fun _ hz => hz.1)

theorem push (h : s.fits l.length) :
    CanPush snug (s.fold l) ‖s.len l.length‖ :=
  f.cable.push h (fun _ _ => by rw [(linear s h).toStraight.rate])

/-- This gives all the regular-fold laws; in fact we have shown the
stronger push for a range of test speeds. -/
theorem law : s.Law where
  good := fold_good s
  toFilled := f
  push {l} h T g := by
    obtain ⟨S, r, e⟩ := (linear s h).toStraight.push (s.norm_len_ge h) (f.push h) T (fun _ => g)
    refine ⟨S, r, ?_⟩
    intro p hp d hd
    rw [s.fold_g] at hd
    have hm : ‖s.len l.length * d‖ < 1 := by
      rw [norm_mul, mul_comm]
      rwa [← lt_div_iff₀ (one_pos.trans_le (s.norm_len_ge h)), one_div]
    rw [s.fold_f, s.fold_f, mul_add, add_sub_cancel_left, e _ hm _
      (square.core (by norm_num [square]) hp),
      mul_div_cancel_left₀ _ (s.len_pos h).ne']

end Single.Filled

/-! ## Split -/

section
variable {p q : AsymptoticVector3}

theorem Cast.norm_degree (c : Cast) : ‖(c.degree : 𝓡)‖ = 1 :=
  norm_natCast_col c.pos.ne'

namespace Split.Base

variable {w : Ward} {s : Split} {c : Cast} (h : s.Base w c)
include h

theorem regular_place : Regular (s.place c) :=
  let z := (RegularOn.id (S := (univ : Set AsymptoticVector3))).apply 2
  let spin := RegOn.rotate2 (h.angle_regular.after z) (RegularOn.id.clm hor)
  (RegOn.mk3 (((RegularOn.const _).smul spin).add (h.offset_regular.after z)))
    ((RegularOn.const _).mul z)

theorem place_entry_jet (hp : p ∈ rim) :
    CJetOffset {v | ‖v‖ ≤ ‖(c.degree : 𝓡)‖⁻¹} (s.place c) p 1 := by
  apply entry_jet (fun _ => rfl)
  rw [c.norm_degree, inv_one]
  simp only [Function.comp_def, place, hor_mk3]
  have z : CJetOffset {v | ‖v‖ ≤ 1} (· 2) p 1 := (varJet p).offset.apply 2
  have a := z.feed (h.angle_jet _)
  exact ((JetBound.const_of h.shrink_norm.le).smul_one_left
    (CJet.rotate2 a (cjet_hor_of_rim hp) le_rfl)).add_same (z.feed (h.offset_jet _))

theorem reflects_place (hp : p ∈ strip 1.2) (hq : q ∈ strip 1.2)
    (e : Same (s.place c p) (s.place c q)) : Same p q :=
  let sub : strip 1.2 ⊆ rim := fun _ hx =>
    ⟨hx.1.trans (by norm_num), hx.2.trans (by norm_num)⟩
  reflects (h.request.left_inv 1).injective (sub hp) (sub hq)
    (h.placed _ hp) (h.placed _ hq) e

end Split.Base

end

namespace Taper

section Split
variable {w : Ward} {t : Twin}
variable {s : Split} {c : Cast} (h : s.Base w c)

/-- Square for the split entry. -/
def alcove : Square := ⟨1.2, by norm_num⟩

include h

theorem place : Straight alcove.gate (s.place c) c.degree where
  axial _ := rfl
  pos := Nat.cast_pos.mpr c.pos
  fast := c.norm_degree.ge
  degree _ := natCast_mem cInt _
  repeats _ n hn p := by
    simp only [Function.comp_apply, Split.place, hor_mk3, shift_z, hor_shift,
      h.angle_periodic hn (p 2), h.offset_periodic hn (p 2)]
  reg := h.regular_place
  jet _ hp := h.place_entry_jet (alcove.gate.on_rim hp trivial)

theorem dirDerivWithin_place (p v : AsymptoticVector3) (hv : v 2 = 0) :
    dirDerivWithin univ v (s.place c) p = mk3 (s.shrink • O2.rotate2 (s.angle (p 2)) (hor v)) 0 := by
  have z := (HasRegularDerivAlongAt.id (x := p) (v := v)).apply 2
  rw [hv] at z
  have a := z.after s.angle (h.angle_regular.regAt univ_mem)
  have b := z.after s.offset (h.offset_regular.regAt univ_mem)
  rw [dirDerivWithin_zero_dir] at a b
  have e := (CDAt.mk3
    (((CDAt.rotate2 a (HasRegularDerivAlongAt.id.clm hor)).const_smul s.shrink).add b)
    (z.const_mul (c.degree : 𝓡))).eqn
  simpa only [mul_zero, zero_smul, add_zero, zero_add] using! e

-- The transverse derivative here isn't scalar: the split pre-rotates
-- by an angle depending on the slot. It's still a similarity.
theorem lower_place : Lower alcove.gate (s.place c) := by
  apply (place h).rail.lower_of_transverse
  intro p _ v hv
  rw [weight, (place h).rate, c.norm_degree,
    norm_asymptoticVector3 v, hv, dirDerivWithin_place h p v hv]
  simp [norm_smul, h.shrink_norm]

/-- Upgrade splitting with push. -/
theorem split (b : w.Base t) : s.Law w c where
  toBase := h
  push T periodic := by
    have seat : Seated alcove.gate (s.place c) :=
      { rim := fun _ hp => b.rim (w.heart_subset (h.heart (alcove.strip_of hp)))
        reflects := fun _ hp _ hq e => Or.inr ⟨trivial,
          h.reflects_place (alcove.strip_of hp) (alcove.strip_of hq) e⟩ }
    have st := place h
    have cp := st.rail.push_short seat (lower_place h) (fun _ _ => by rw [st.rate, c.norm_degree])
    obtain ⟨S, r, e⟩ := st.push le_rfl cp T (fun _ => periodic)
    exact ⟨S, r, fun _ ht _ hp => e _ ht _ (alcove.core (by norm_num [alcove]) hp)⟩

end Split

end Taper

/-! ## Ward -/

section
variable {p q : AsymptoticVector3}

variable {w : Ward} {t : Twin}

theorem Ward.Base.reflects_spine (b : w.Base t) {n} (hn : t.s.fits n)
    (hp : p ∈ w.zone) (hq : q ∈ w.zone) (e : Same (w.spine n p) (w.spine n q)) :
    Same p q :=
  reflects (t.ambient _).injective (b.rim hp) (b.rim hq)
    ((b.spine hn).placed _ hp) ((b.spine hn).placed _ hq) e

/-! At the spine we specialize to words with zero angles. -/

theorem off_zero {s : Single} {i} (h : s.fits i) : s.off (zeros i) = 0 := by
  rw [Single.off, zeros_length]
  have k := h.small.poly.card_range
  refine (Hyper.sum_congr k ?_).trans (Hyper.sum_zero k)
  intro j hj
  rw [zeros_get (Hyper.mem_range.mp hj), Hyper.colAng_zero, mul_zero]

theorem append_zero {r} (law : t.Law r) {i j}
    (hi : t.s.fits i) (hj : t.s.fits j) (x) :
    t.ambient (zeros (i + j)) x =
      t.s.size i • t.ambient (zeros j) ((t.s.size i)⁻¹ • t.ambient (zeros i) x) := by
  rw [zeros_add, law.append hi.zeros hj.zeros,
    zeros_length, off_zero hi]
  simp [rehearse]

end

namespace Taper

variable {w : Ward} {t : Twin}

theorem pin {p q} (hp : p ∈ rim) (hq : q ∈ rim)
    (z : p 2 = q 2) (e : ring p = ring q) : p = q :=
  ((ring_eq hp hq).mp e).eq z

variable {r : 𝓡} (b : w.Base t) (law : t.Law r)

/-- Gate buffered by the ward's own warmth. -/
def enclosure : Gate where
  curved := True
  warmth := w.warm
  reg := b.warm_regular
  jet := b.warm_jet
  repeats _ := b.warm_repeats
  rim _ h _ := b.rim h
  ball _ _ h := (h trivial).elim

variable {i j : Hyper ℕ}

theorem track (h : t.s.fits i) :
    Linear (enclosure b) (w.spine i) (t.s.len i) (t.s.wid i) where
  reg := (b.spine h).reg
  axial := (b.spine h).longitude
  repeats _ := (b.spine h).repeats
  jet p _ := entry_jet (b.spine h).longitude ((b.spine h).jet p)
  pos := t.s.len_pos h
  fast := t.s.norm_len_ge h
  degree _ := t.s.len_int h
  shrink := t.s.wid_pos h
  shape := t.s.balance h
  transverse _ hp := (b.spine h).horizontal _ ((enclosure b).pos hp)

theorem track_link (h : t.s.fits i) : Link (enclosure b) t.s i (w.spine i) where
  truss := (track b h).truss
  seated :=
    { rim := fun _ hp => b.rim ((b.spine h).image ((enclosure b).pos hp))
      reflects := fun _ hp _ hq e => Or.inr ⟨trivial,
        b.reflects_spine h ((enclosure b).pos hp) ((enclosure b).pos hq) e⟩ }
  returns := (b.spine h).returns.mono
    (fun _ hp => (enclosure b).pos hp)
    (fun _ hp => (show 0.5 ≤ w.warm _ from hp.1 ▸ (by norm_num : (0.5 : 𝓡) ≤ 1)))
  bound _ _ := by rw [(track b h).toStraight.rate]

include law b

/-- Ward spines compose: true in physical space by their
ambient realization; calibrate longitude to lift that identity. -/
theorem track_comp (hi : t.s.fits i) (hj : t.s.fits j) {p} (hp : p ∈ w.zone) :
    w.spine (i + j) p = w.spine j (w.spine i p) := by
  have c := b.spine (hi.add hj)
  have a := b.spine hi
  have d := b.spine hj
  refine pin (b.rim (c.image hp)) (b.rim (d.image (a.image hp))) ?_ ?_
  · rw [c.longitude, d.longitude, a.longitude, t.s.len_add hi hj, mul_comm (t.s.len i),
      mul_assoc]
  · apply smul_right_injective _ (t.s.size_pos (hi.add hj)).ne'
    dsimp only
    rw [← c.placed _ hp, append_zero law hi hj, a.placed _ hp,
      inv_smul_smul₀ (t.s.size_pos hi).ne', d.placed _ (a.image hp), smul_smul, t.s.size_add hi hj]

/-- Upgrade ward spine with push. -/
theorem upgrade : w.Law t where
  toBase := b
  push {n} hn T ht := by
    have cp := push_length hn trivial (fun _ => track_link b)
      (fun a c _ hp => track_comp b law a c ((enclosure b).pos hp))
      (b.ni.mono (fun _ hz => hz.1))
    exact (track b hn).toStraight.push le_rfl cp T (fun _ => ht)

end Taper

end VorticityPreparation.Asymptotic.Wind

end

end OAI.MathematicalPhysics.NavierStokes
