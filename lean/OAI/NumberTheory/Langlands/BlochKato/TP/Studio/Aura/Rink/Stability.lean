module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Rink.Catch
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust.Shank
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.StageLights.SingleTrace
public import OAI.NumberTheory.Langlands.BlochKato.TP.Alloy
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust.Lit.LightCast

/-!
# Stability of a lifted needle

For inserted slides, using inserted representatives, the tracing by
rays (Y moves) is zero off the first column, yielding
fixedness by the first-column idempotent.
Then upon changing perch, the difference section lifts from
the gap space. Indeed rays are already compatible in that space;
the traced light representatives thus have difference lifted from there,
and this descends.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Rink

open ED Scale _root_.Filter Horizontal
open Y hiding badge

private lemma spread {R T : Type} [Ring R] [PartialOrder T] {F : Fabric R T}
    {a : Dust F} {b c e : T} (p : b ≤ c) (q : e ≤ c)
    (h : a.Lit b) (k : a.Lit c) (l : a.Lit e)
    {x y u v} {w : F.W e}
    (r : h.lightWin.Rep Flash x u)
    (s : k.lightWin.Rep Flash y v)
    (d : (w : F.W e).val = (y - F.Wup p x).val) :
    v.val - u.val ∈ a.X.W e := by
  have rd := s.sub (h.up den_flash r k p)
  have eq : F.Wup q w = y - F.Wup p x := Subtype.ext d
  rw [← eq] at rd
  obtain ⟨z, _, hz⟩ := l.descend den_flash k q rd
  have e : z.val = v.val - u.val := congrArg Subtype.val hz
  rw [← e]
  exact z.property

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
variable [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {d : Type} [Fintype d] {A : Aura K} {R : Rates K} {χ : Chime K d}
variable {r : A.Rink R χ} {I : Batch}
variable (s : A.Shines R) (q : QBatch I)
variable {x : ℕ} {p : d → GaussRat}
variable (v : Place ℚ)
variable {h : HB I}
variable (hx : r.active x) (hp : OnPitch χ p)

include hx hp

lemma receive_fixed (l : r.lamp.X) (hh : 1 ≤ h) (a : A.Alloy) :
    ((a.sky I).spin.mix I.e).f (r.receive s q x p v h (r.lamp.insert I l)).val =
      (r.receive s q x p v h (r.lamp.insert I l)).val := by
  obtain ⟨t, ht⟩ := r.lamp.scope.exists_rep 1 l
  obtain ⟨_, hy, k⟩ := receive_flash s q hx hp (r.lamp.insert_rep I ht) hh
    (A.perch_table (x := x) (v := v) hh (draw h))
  refine (a.stir I).fixed_light _ den_flash hy (k.single I _ ?_)
  filter_upwards [A.solo_ae I t] with ω eq i ne
  rw [ray, eq, ite_eq_right ne, map_zero]

variable (l : r.lamp.Slides I)

lemma receive_gap {k : HB I} (hh : 1 ≤ h) (le : h ≤ k) :
    (r.receive s q x p v k l).val - (r.receive s q x p v h l).val ∈
      (A.dust I).X.W (perch x berth v k - pun x v h) := by
  let th := A.perch_table (x := x) (v := v) hh (draw h)
  let tk := A.perch_table (x := x) (v := v) (hh.trans le) (draw k)
  have td : A.Tableau (perch x berth v k - pun x v h)
      (fun n i => banner x v (reps k) n i - pennon x v (reps h) n i) :=
    ⟨sub_self _, A.perch_high_gap hx.2 le, tk.draw.sub (pun_draw (draw h))⟩
  have up : perch x berth v h ≤ (perch x berth v k : HD I K) :=
    pun_mono (sub_le_sub_right le _)
  have edge : perch x berth v k - pun x v h ≤ (perch x berth v k : HD I K) :=
    sub_le_self _ (pun_nonneg (zero_le_one.trans hh))
  obtain ⟨_, ht⟩ := (r.lamp.drum I).exists_rep 1 l
  obtain ⟨_, rh, dh⟩ := receive_flash s q hx hp ht hh th
  obtain ⟨_, rk, dk⟩ := receive_flash s q hx hp ht (hh.trans le) tk
  have dd := dk.sub (dh.rise tk up)
  obtain ⟨u, _, hu⟩ := dd.descend td (ray_gap hx hp hh (draw h) le (draw k))
  exact spread up edge _ _ (s.lit q td.high) rh rk hu

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Rink
