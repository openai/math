module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue.Rhythm.Vista.VistaCover
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue.Rhythm.Vista.VistaPay

/-!
# Stable denominators

On full windows, a scalar denominator is stable if its kernel at each
precision is killed by a Teichmüller element. In fact for long enough
windows the shortening kills it.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue

open Studio DC BKF

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {R₀ : Type} [Ring R₀]
  {p : ℕ} [Fact p.Prime] {W : Warp R₀ (Paint K)}
  {V : Venue p W}

namespace Rhythm.Vista

variable {g : V.Rhythm} (v : g.Vista)


/-- Bubble-free after some shortening depending on the desired window. -/
def Tight (a : Duet p) : Prop :=
  ∀ n d {s} (hs : 0 ≤ s), ∃ t, ∃ le : s ≤ t, ∀ z,
    (g.run (v.win n d (hs.trans le)) a).f z = 0 →
      ((W.F n).shortenTo v.e {V.cut} d hs le).map.f z = 0

variable {v} {a : Duet p}

theorem Tight.stable (h : v.Tight a) (I J : Gap p) :
    (g.deposit I J a).Stable := by
  intro j
  obtain ⟨s,hs,k⟩ := v.to_exists j
  obtain ⟨t,le,u⟩ := h j.n j.d hs
  let c := (W.F j.n).shortenTo v.e {V.cut} j.d hs le
  refine ⟨v.win j.n j.d (hs.trans le),(c.trans k).map.f.toAddMonoidHom,
    v.cover j (hs.trans le) (c.trans k), ?_⟩
  intro z hz
  rw [g.deposit_act, mul_comm _ a, map_mul] at hz
  change (c.trans k).map.f ((g.run (v.win j.n j.d (hs.trans le)) (Duet.gap I J)).f z) = _
  rw [← c.map_trans k, u _ hz, map_zero]

theorem Tight.cancel (h : v.Tight a) {I J : Gap p}
    (b : g.vault I J) (n d)
    (hb : ∀ {t} (ht : 0 ≤ t),
      g.run (v.win n d ht) a * g.pay I J (v.win n d ht) b = 0)
    {s} (hs : 0 ≤ s) :
    g.pay I J (v.win n d hs) b = 0 := by
  obtain ⟨t,le,u⟩ := h n d hs
  ext z
  obtain ⟨z,rfl⟩ := ((W.F n).shortenTo v.e {V.cut} d hs le).same_surj z
  rw [← v.pay_shorten n d hs le]
  exact u _ (DFunLike.congr_fun (congrArg Hom.f (hb (hs.trans le))) z)

variable (v)

theorem tight_of_teich
    (h : ∀ n d, ∃ b : TiltO p, b ≠ 0 ∧ ∀ {t} (ht : 0 ≤ t) z,
      (g.run (v.win n d ht) a).f z = 0 →
        (g.run (v.win n d ht) (v.copy (Light.teich b))).f z = 0) :
    v.Tight a := by
  intro n d s hs
  obtain ⟨b,hb,h⟩ := h n d
  refine ⟨s + tv b, le_add_of_nonneg_right (tv_nonneg _), fun z hz => ?_⟩
  have hx := h _ z hz
  rw [run_win] at hx
  have hi := (v.speed n).sat_ker (v.reg n) ⊤ b hb hs
    (le_add_of_nonneg_right (tv_nonneg _))
    (fun x _ => by simpa using mul_le_of_le_one_left (tv_nonneg b) x.h_le_one) z hx
  simpa only [Sector.ind_top,map_one,Hom.one_f,LinearMap.id_apply] using hi

theorem tight_teich (b : TiltO p) (hb : b ≠ 0) :
    v.Tight (v.copy (Light.teich b)) :=
  v.tight_of_teich fun _ _ => ⟨b,hb,fun _ _ hz => hz⟩

theorem nil_teich (b : TiltO p) (hb : b ≠ 0) (hpos : 0 < tv b)
    (i : V.Box) :
    IsNilpotent (g.run i (v.copy (Light.teich b))) := by
  obtain ⟨t,ht,k⟩ := v.to_exists i
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨m,hm⟩ := exists_nat_gt (t * p / tv b)
  refine ⟨m, ?_⟩
  rw [← map_pow, ← map_pow, ← map_pow]
  ext z
  obtain ⟨z,rfl⟩ := k.same_surj z
  refine (g.run_natural (v.to_straight i ht k) _ z).symm.trans ?_
  rw [v.run_win]
  have eqn := (v.speed i.n).sat_send {V.cut} i.d ⊤ _ (pow_ne_zero m hb) ht fun x _ =>
    calc
      t ≤ (p:ℝ)⁻¹ * tv (b^m) := by
        rw [tv_pow hb, ← div_eq_inv_mul, le_div_iff₀ hp]
        exact ((div_lt_iff₀ hpos).mp hm).le
      _ ≤ _ := mul_le_mul_of_nonneg_right x.inv_lt_h.le (tv_nonneg _)
  rw [Sector.ind_top,one_mul] at eqn
  rw [eqn]
  simp

end Rhythm.Vista
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue
