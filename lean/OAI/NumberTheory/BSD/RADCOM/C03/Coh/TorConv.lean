module
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Gap
public import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.ChargeGap

/-!
# Convergence of cuts on torsion hosts

Unbundled domain predicate for charge-distance convergence.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Filter Topology Sheet

variable {ι : Type*}

/-- X tends to U along l; cuts (eventually) on torsion object A. -/
structure TorConv (W : Coh) (A : W.C.Ob) (l : Filter ι)
    (X : ι → W.C.Cut) (U : W.C.Cut) : Prop where
  tor : W.Tor A
  le : U ≤ A.full
  eventually_le : ∀ᶠ i in l, X i ≤ A.full
  tends : Tendsto (fun i => W.charge.d1 (X i) U) l (𝓝 0)

namespace TorConv
variable {W : Coh} {A B : W.C.Ob} {l : Filter ι}
  {X Y : ι → W.C.Cut} {U V : W.C.Cut}

theorem const (t : W.Tor A) (u : U ≤ A.full) : W.TorConv A l (fun _ => U) U :=
  ⟨t, u, .of_forall fun _ => u, by simp [Charge.d1_self, tendsto_const_nhds]⟩

theorem congr (x : W.TorConv A l X U) (e : X =ᶠ[l] Y) : W.TorConv A l Y U :=
  ⟨x.tor, x.le, (x.eventually_le.and e).mono (fun _ ⟨u, h⟩ => h ▸ u),
    x.tends.congr' (e.mono (fun _ => congrArg (W.charge.d1 · U)))⟩

theorem comp (x : W.TorConv A l X U)
    {κ : Type*} {m : Filter κ} {f : κ → ι} (h : Tendsto f m l) :
    W.TorConv A m (fun j => X (f j)) U :=
  ⟨x.tor, x.le, h.eventually x.eventually_le, x.tends.comp h⟩

theorem of_bound (t : W.Tor A) (u : U ≤ A.full)
    {b : ι → ℝ} (h : Tendsto b l (𝓝 0))
    (bd : ∀ᶠ i in l, X i ≤ A.full ∧ W.charge.d1 (X i) U ≤ b i) :
    W.TorConv A l X U :=
  ⟨t, u, bd.mono (fun _ => And.left),
    squeeze_zero' (bd.mono (fun _ e => t.strict.d1_nonneg e.1 u))
      (bd.mono (fun _ => And.right)) h⟩

theorem transfer (x : W.TorConv A l X U) (yle : ∀ᶠ i in l, Y i ≤ A.full)
    (d : Tendsto (fun i => W.charge.d1 (Y i) (X i)) l (𝓝 0)) : W.TorConv A l Y U :=
  of_bound x.tor x.le ((add_zero (0 : ℝ)) ▸ d.add x.tends)
    ((x.eventually_le.and yle).mono fun _ e => ⟨e.2, x.tor.strict.d1_triangle e.2 e.1 x.le⟩)

theorem charge (x : W.TorConv A l X U) :
    Tendsto (fun i => W.charge (X i)) l (𝓝 (W.charge U)) := by
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ x.tends)
  filter_upwards [x.eventually_le] with i hi
  rw [Real.dist_eq]; exact x.tor.strict.abs_sub_le_d1 hi x.le

theorem inf (x : W.TorConv A l X U) (y : W.TorConv A l Y V) :
    W.TorConv A l (fun i => X i ⊓ Y i) (U ⊓ V) := by
  have b := x.tends.add y.tends
  rw [add_zero] at b
  refine of_bound x.tor (inf_le_left.trans x.le) b ?_
  filter_upwards [x.eventually_le, y.eventually_le] with i u v
  exact ⟨inf_le_left.trans u, x.tor.strict.d1_inf_le u v x.le y.le⟩

theorem sup (x : W.TorConv A l X U) (y : W.TorConv A l Y V) :
    W.TorConv A l (fun i => X i ⊔ Y i) (U ⊔ V) := by
  have b := x.tends.add y.tends
  rw [add_zero] at b
  refine of_bound x.tor (sup_le x.le y.le) b ?_
  filter_upwards [x.eventually_le, y.eventually_le] with i u v
  exact ⟨sup_le u v, x.tor.strict.d1_sup_le u v x.le y.le⟩

theorem gap (x : W.TorConv A l X U) (y : W.TorConv A l Y V) :
    Tendsto (fun i => W.charge.gap (X i) (Y i)) l (𝓝 (W.charge.gap U V)) :=
  x.charge.sub (x.inf y).charge

theorem d1 (x : W.TorConv A l X U) (y : W.TorConv A l Y V) :
    Tendsto (fun i => W.charge.d1 (X i) (Y i)) l (𝓝 (W.charge.d1 U V)) :=
  (x.gap y).add (y.gap x)

theorem le_of_le [l.NeBot] (x : W.TorConv A l X U) (y : W.TorConv A l Y V)
    (h : ∀ᶠ i in l, X i ≤ Y i) : U ≤ V :=
  (x.tor.strict.gap_eq_zero x.le).mp <|
    tendsto_nhds_unique_of_eventuallyEq (x.gap y) tendsto_const_nhds
      (h.mono fun _ le => W.charge.gap_of_le le)

theorem eq [l.NeBot] (x : W.TorConv A l X U) (y : W.TorConv A l Y V)
    (h : X =ᶠ[l] Y) : U = V :=
  le_antisymm (x.le_of_le y (h.mono fun _ => Eq.le))
    (y.le_of_le x (h.mono fun _ => Eq.ge))

theorem unique [l.NeBot] (x : W.TorConv A l X U) (y : W.TorConv A l X V) :
    U = V := x.eq y .rfl

theorem map (x : W.TorConv A l X U) {f : W.C.Arr} (t : f.tgt = B) (b : W.Tor B) :
    W.TorConv B l (fun i => f.map (X i)) (f.map U) :=
  of_bound b (by wt) x.tends
    (x.eventually_le.mono fun _ u => ⟨by wt, x.tor.strict.d1_map_le f u x.le⟩)

theorem comap (y : W.TorConv B l Y V) {f : W.C.Arr} (s : f.src = A) (a : W.Tor A) :
    W.TorConv A l (fun i => f.comap (Y i)) (f.comap V) :=
  of_bound a (by wt) y.tends
    (y.eventually_le.mono fun _ v => ⟨by wt, W.charge.loc.d1_comap_le f
      (y.tor.strict.of_le v) (y.tor.strict.of_le y.le)
      (a.strict.of_le (by wt)) (a.strict.of_le (by wt))⟩)

/-! ## Products -/

private theorem d1_mul_right (x : W.TorConv A l X U) (b : ∀ᶠ i in l, Y i ≤ B.full) :
    Tendsto (fun i => W.charge.d1 (X i * Y i) (U * Y i)) l (𝓝 0) := by
  obtain ⟨p, t, a, e⟩ := W.exists_cover B
  have h := x.tends.mul_const (W.r p.src)
  rw [zero_mul] at h
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [x.eventually_le, b] with i u v
    exact (x.tor.mul_right B).strict.d1_nonneg (Cut.mul_le_full u v) (Cut.mul_le_full x.le v)
  · filter_upwards [x.eventually_le, b] with i u v
    exact W.d1_mul_right ⟨rfl, t⟩ a e u x.le
      ((x.tor.cut u).trans (x.tor.cut x.le).symm) v

theorem mul_const (x : W.TorConv A l X U) (v : V ≤ B.full) :
    W.TorConv (A * B) l (fun i => X i * V) (U * V) :=
  ⟨x.tor.mul_right B, Cut.mul_le_full x.le v,
    x.eventually_le.mono (fun _ u => Cut.mul_le_full u v), x.d1_mul_right (.of_forall fun _ => v)⟩

theorem const_mul (y : W.TorConv B l Y V) (u : U ≤ A.full) :
    W.TorConv (A * B) l (fun i => U * Y i) (U * V) := by
  obtain ⟨p, t, b, e⟩ := W.exists_cover A
  have h := y.tends.const_mul (W.r p.src)
  rw [mul_zero] at h
  refine of_bound (y.tor.mul_left A) (Cut.mul_le_full u y.le) h ?_
  filter_upwards [y.eventually_le] with i v
  exact ⟨Cut.mul_le_full u v, W.d1_mul_left ⟨rfl, t⟩ b e v y.le
    ((y.tor.cut v).trans (y.tor.cut y.le).symm) u⟩

theorem mul (x : W.TorConv A l X U) (y : W.TorConv B l Y V) :
    W.TorConv (A * B) l (fun i => X i * Y i) (U * V) :=
  (y.const_mul x.le).transfer
    ((x.eventually_le.and y.eventually_le).mono fun _ e => Cut.mul_le_full e.1 e.2)
    (x.d1_mul_right y.eventually_le)

end TorConv
end OAI.NumberTheory.BSD.RADCOM.Coh
