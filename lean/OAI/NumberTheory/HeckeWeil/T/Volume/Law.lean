module
public import OAI.NumberTheory.HeckeWeil.T.Volume.Transport
public import OAI.NumberTheory.HeckeWeil.T.Scored

/-!
# Volume under averaging
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open Filter Topology
open scoped Classical

variable {K R D : Type} [Field K] [Finite R] [Finite D]

open Gen

variable {C : Tariff K} {r : ℝ} {s : Finset Plane} {g h : Gen K R} {c : ℝ}

lemma Price.hub_bnd (r : ℝ) (g : Gen K R) (J : ℝ) :
    Bounded (fun P : Price Site C => P.hubReal r g J) :=
  Price.bounded_sc C (Ctx.sep_place g r (hub J)) (Ctx.sc_place ..) _

lemma Price.net_bnd (r : ℝ) (g : Gen K R) (J : ℝ) :
    Bounded (fun P : Price Site C => P.net r g J) :=
  (Price.hub_bnd ..).sub (.const _)

lemma Price.continuous_net (r : ℝ) (g : Gen K R) (J : ℝ) :
    Continuous (fun P : Price Site C => P.net r g J) :=
  (Price.continuous_scReal C (Ctx.sep_place ..) (Ctx.sc_place ..) _).sub continuous_const

lemma dist_cloud_lim (r : ℝ) (x : Plane) :
    Tendsto (fun J => dist (hub J) (cloud r x) - J) atTop (𝓝 0) := by
  simpa [width_pair, width_singleton] using width_hub r (Finset.singleton_nonempty x)

namespace Law

variable (L : Law Site C) (r)

/-- Average price net of rent. -/
def net (g : Gen K R) (J : ℝ) := L.hubReal r g J - rent C R J

lemma avg_net (g : Gen K R) (J : ℝ) : L.avg (fun P => P.net r g J) = L.net r g J := by
  rw [net]; unfold Price.net; rw [avg_sub, L.const]; rfl

lemma net_ge (hg : g.Full) (J : ℝ) : L.vol r g ≤ L.net r g J := by
  rw [← avg_net]
  exact L.mono (Price.vol_bnd r hg) (Price.net_bnd ..) fun P _ => P.net_ge r hg _

lemma net_lim (hg : g.Full) : Tendsto (L.net r g) atTop (𝓝 (L.vol r g)) := by
  refine tendsto_iff_seq_tendsto.mpr fun x hx => ?_
  obtain ⟨m, hm⟩ := Price.net_bound (C := C) r hg
  let y n := max (x n) 0
  have hy : Tendsto y atTop atTop := tendsto_atTop_mono (fun n => le_max_left ..) hx
  have hc (n) : Price.Cyl (fun P : Price Site C => P.net r g (y n)) :=
    Price.cyl (Price.continuous_net ..)
  refine (L.dct hc ⟨m, fun n P => hm P _ (le_max_right ..)⟩
    (fun P => (P.net_lim r hg).comp hy)).congr' ?_
  filter_upwards [hx.eventually (eventually_ge_atTop 0)] with n hn
  rw [avg_net, show y n = x n from max_eq_left hn]; rfl

lemma v_empty [IsEmpty R] (g : Gen K R) : L.vol r g = 0 := by
  simp only [vol, Price.vol, ite_eq_right (not_nonempty_iff.mpr ‹IsEmpty R›), L.const]

lemma t_empty [IsEmpty R] (g : Gen K R) : L.total r g = 0 := by simp [total]

lemma v_wire (x : Plane) : L.vol r (wire K R x) = 0 := by
  refine tendsto_nhds_unique (L.net_lim r (full_wire ..)) ?_
  have h := (dist_cloud_lim r x).mul_const (Real.log (Nat.card R))
  rw [zero_mul] at h
  refine h.congr fun J => ?_
  simp only [net, hubReal, Price.hub_wire, L.const, rent]; ring

lemma v_one [Subsingleton R] (g : Gen K R) (i : R) :
    L.vol r g = L.score (g.view.map (cloud r)) g.s (g.T i) := by
  have : Nonempty R := ⟨i⟩
  unfold vol score
  refine congrArg L.avg (funext fun P => ?_)
  rw [Price.vol, ite_eq_left this]
  change limUnder _ (P.net r g) = _
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr fun J => ?_)
  rw [Price.net, P.hub_subsingleton r g i]; simp [rent]

lemma v_transfer (j : Gen K D) (e : D ≃ R)
    (he : ∀ (P : Price Site C) J, P.band r g (hub J) 0 = P.band r j (hub J) 0) :
    L.vol r g = L.vol r j := by
  unfold vol
  refine congrArg L.avg (funext fun P => ?_)
  simp only [Price.vol, Price.hub_band, he, Nat.card_congr e, e.nonempty_congr]

lemma v_iso {e} (he : Iso g h e) : L.vol r g = L.vol r h :=
  L.v_transfer r _ (.refl R) fun P _ => P.band_iso r he ..

lemma v_rows (g : Gen K R) (e : D ≃ R) : L.vol r (g.rows e) = L.vol r g :=
  L.v_transfer r _ e.symm fun P _ => P.band_rows r g e _ 0

lemma t_rows (g : Gen K R) (e : D ≃ R) : L.total r (g.rows e) = L.total r g := by
  rw [total, total, Nat.card_congr e, v_rows]

lemma v_shift [Nonempty R] (hg : g.Full) (c : ℝ) :
    L.vol r (g.shift c) = L.vol r g + c := by
  refine tendsto_nhds_unique (L.net_lim r (hg.shift c))
    (((L.net_lim r hg).add_const c).congr fun J => ?_)
  simp only [net, hubReal, Price.hub_shift r _ hg.tensor_ne_zero, avg_add, L.const]; ring

lemma t_shift (hg : g.Full) (c : ℝ) :
    L.total r (g.shift c) = L.total r g + Nat.card R * c := by
  cases isEmpty_or_nonempty R
  · simp [t_empty]
  rw [total, total, L.v_shift r hg, mul_add]

lemma v_product [Nonempty R] [Nonempty D]
    {h : Gen K D} (hg : g.Full) (hh : h.Full) :
    L.vol r (g.prod h) = L.vol r g + L.vol r h := by
  refine tendsto_nhds_unique (L.net_lim r (hg.prod hh))
    (((L.net_lim r hg).add (L.net_lim r hh)).congr fun J => ?_)
  simp only [net, hubReal, Price.hub_product r _ hg.tensor_ne_zero hh.tensor_ne_zero, avg_add, rent]
  rw [Nat.card_prod, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  ring

lemma t_product {h : Gen K D} (hg : g.Full) (hh : h.Full) :
    L.total r (g.prod h) = Nat.card D * L.total r g + Nat.card R * L.total r h := by
  cases isEmpty_or_nonempty R
  · simp [t_empty]
  cases isEmpty_or_nonempty D
  · simp [t_empty]
  rw [total, total, total, L.v_product r hg hh, Nat.card_prod, Nat.cast_mul]
  ring

lemma v_bound [Nonempty R] (hg : g.Full) (hh : h.Full)
    (p : ∀ P ∈ L.support, ∀ J, P.hubPrice r g J ≤ P.hubPrice r h J + ↑c) :
    L.vol r g ≤ L.vol r h + c := by
  refine le_of_tendsto_of_tendsto' (L.net_lim r hg) ((L.net_lim r hh).add_const c) fun J => ?_
  rw [← avg_net, ← avg_net, ← L.const c, ← avg_add]
  refine L.mono (Price.net_bnd ..) ((Price.net_bnd ..).add (.const _)) fun P hp => ?_
  have h := p P hp J
  rw [← P.hub_coe r hg.tensor_ne_zero, ← P.hub_coe r hh.tensor_ne_zero,
    ← WithBot.coe_add, WithBot.coe_le_coe] at h
  unfold Price.net; linarith

lemma v_get {r} [Nonempty R] (p : Gets C r s c g h) (hg : g.Full) :
    L.vol r g ≤ L.vol r h + c :=
  L.v_bound r hg (p.k_full hg L.exists_price) (fun P _ => p.k_hub P)

lemma t_get {r} (p : Gets C r s c g h) (hg : g.Full) :
    L.total r g ≤ L.total r h + Nat.card R * c := by
  cases isEmpty_or_nonempty R
  · simp [t_empty]
  rw [total, total, ← mul_add]
  exact mul_le_mul_of_nonneg_left (L.v_get p hg) (by positivity)

lemma v_mono (hg : g.Full) (hh : h.Full)
    (p : ∀ P ∈ L.support, ∀ J, P.hubPrice r g J ≤ P.hubPrice r h J) :
    L.vol r g ≤ L.vol r h := by
  cases isEmpty_or_nonempty R
  · rw [v_empty, v_empty]
  simpa using L.v_bound r (c := 0) hg hh (fun P hp J => by simpa using p P hp J)

lemma v_face (hg : g.Full) {U : Matrix R g.X K} (hu : (g.set U).Full)
    (a : R → ℝ) {b} (hb : g.view.Score b)
    (nn : ∀ i x, g.T i x ≠ 0 → a i ≤ b x)
    (face : ∀ i x, U i x = if a i = b x then g.T i x else 0) :
    L.vol r (g.set U) ≤ L.vol r g := by
  refine L.v_mono r hu hg fun P _ J => ?_
  have hw : (g.place r (hub J)).Score (fun i => b i.2 - a i.1) := by
    simp only [sub_eq_add_neg]
    exact .add ((hb.map _).comap Prod.snd (fun _ _ _ h => h.2))
      (.site (hub J) (fun _ _ e => congrArg (fun i => -a i) (e.1 rfl)))
  refine P.sc_face (Ctx.sc_place g r _) hw (T := g.tensor)
    (fun i hi => sub_nonneg.mpr (nn _ _ hi)) (U := (g.set U).tensor) ?_
  rintro ⟨i, x⟩
  simp only [tensor, Gen.set, face, sub_eq_zero, eq_comm]

end Law

end OAI.NumberTheory.HeckeWeil.T
