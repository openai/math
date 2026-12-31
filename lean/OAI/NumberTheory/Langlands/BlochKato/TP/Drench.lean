module

public import OAI.NumberTheory.Langlands.BlochKato.TP.BellTower.Pour
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Pigment.HueSwatch
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fixture
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Pigment.Sculpt
public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Ghost
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Gnomon.Early
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Unary
import OAI.NumberTheory.Langlands.BlochKato.TP.Creek
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Trammel
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Stone

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Scale

/-! ## Swatch (unary patching via strict uniqueness for sections) -/

private lemma ball_image {E : Point} {X Y : Type}
    [AddCommGroup X] [Module E.R X] [AddCommGroup Y] [Module E.R Y]
    {low} (f : X →ₗ[E.R] Y) (h : Expense.Ball E low) :
    Expense.Ball E (fun r => f '' low r) where
  mono hr hs := Set.image_mono (h.mono hr hs)
  stable hr g := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, h.stable hr g hx, E.equivar_linearMap f g x⟩
  zero hr := ⟨0, h.zero hr, map_zero _⟩
  zsmul hr n := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, h.zsmul hr n hx, map_zsmul _ _ _⟩
  add hr hs := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨_, h.add hr hs hx hy, map_add _ _ _⟩

private lemma shore_radius {E : Point} {T : BellTower E} {low} {i c : ℕ} {v C : ℝ}
    (p : T.Pour low i c v) (h4 : 4 ≤ C) (hi : i ≤ C) (hc : c + 1 ≤ C)
    (m) [NeZero m] (b : Expense.Ball E (T.shore low m)) :
    Radius E m v C (T.shore low m) where
  nonneg := p.nn
  one_le := by linarith
  zero := b.zero le_rfl
  stable := b.stable
  mono := b.mono
  add {r} hr _ _ hx hy := by
    have s := b.add hr hr hx hy
    rw [max_self] at s
    have r0 := zero_le_one.trans hr
    exact b.mono (by linarith) (by gcongr) s
  zsmul {r} hr n hn _ hx := by
    have n1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    have s := b.zsmul hr n hx
    rw [max_eq_left n1] at s
    have r0 := zero_le_one.trans hr
    exact b.mono (one_le_mul_of_one_le_of_one_le (by linarith) hr) (by gcongr) s
  detect {r} hr {n} hn h x hx :=
    p.ink.detect m n hn hr
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hi (zero_le_one.trans hr)) h)
      x (T.shore_le low m r hx)
  cover {n} hn hd {H} hH := by
    have : NeZero n := ⟨hn.ne_zero⟩
    have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn.pos
    have H0 : 0 ≤ H := by linarith
    have log := Real.log_nonneg (show (1 : ℝ) ≤ m by exact_mod_cast NeZero.pos m)
    have cost : c * v ≤ C * v * (1 + Real.log m) := by
      apply le_trans (mul_le_mul_of_nonneg_right (by linarith : (c : ℝ) ≤ C) p.nn)
      exact le_mul_of_one_le_right (mul_nonneg (by linarith) p.nn) (by linarith)
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right cost H0))
    apply p.quote_cost n n 1 hn.two_le (pow_one n).symm hH _ (p.tuned.finite_res hd)
    intro z hz
    refine ⟨_, ⟨z, p.ink.lake_mono ?_ ?_ hz, rfl⟩, T.red_proj hd z⟩
    · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀
        (one_le_mul_of_one_le_of_one_le (by linarith) n1)) n1
    · have hn' : 1 ≤ H * n := one_le_mul_of_one_le_of_one_le (by linarith) n1
      refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le hn' hc)
      rw [Real.rpow_add_one (by linarith : H * n ≠ 0), Real.rpow_natCast]
      gcongr
      exact le_mul_of_one_le_left (by positivity) (by linarith)

namespace Studio.Cadre

section

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {D : Cadre K} {p : D.Pigment} {d : ℕ →₀ Pole K}

private lemma shore_ball {L : ℝ} (s : p.Sane L) (hd : BoxHigh D.b d)
    (m) [NeZero m] :
    Expense.Ball D.E ((D.tower d).shore (p.banks d) m) := by
  apply ball_image
  constructor
  · exact fun hr hs _ hx n _ => ((s n).ball hd).mono hr hs (hx n)
  · intro r hr g x hx n _
    rw [D.E.equivar_linearMap _ g x]
    exact ((s n).ball hd).stable hr g (hx n)
  · intro r hr n _
    rw [map_zero]
    exact ((s n).ball hd).zero hr
  · intro r hr z x hx n _
    rw [map_zsmul]
    exact ((s n).ball hd).zsmul hr z (hx n)
  · intro r r' hr hr' x y hx hy n _
    rw [_root_.map_add]
    exact ((s n).ball hd).add hr hr' (hx n) (hy n)

private lemma weave_lift {m n} [NeZero m] [NeZero n] (h : m ∣ n) {r} {x}
    (hx : x ∈ (D.weave p).low m d r) :
    ∃ y ∈ D.X (.pair n) d, y ∈ p.low n d r ∧ D.map (bellPair h) y = x := by
  obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hx
  exact ⟨_, ((D.tower d).proj n z).property, hz n,
    congrArg Subtype.val ((D.tower d).red_proj h z)⟩

end

section

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {D : Cadre K} {R : Rates K} {p : D.Pigment}
variable {L : ℝ}

private lemma wider (a : D.Equipped R) (s : p.Sane L)
    {d e} (hd : BoxHigh D.b d) (h : d ≤ e) {r} (hr : 1 ≤ r) (m) [NeZero m] :
    (D.weave p).low m d r ⊆ (D.weave p).low m e r := by
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  let y := (D.tower e).assemble (fun n _ =>
      ⟨_, (a.rect _).toRect.mono h ((D.tower d).proj n x).property⟩)
    (fun u => by
      have q := congrArg Subtype.val ((D.tower d).red_proj u x)
      exact Subtype.ext q)
  refine ⟨_, ⟨y, ?_, rfl⟩, ?_⟩
  · intro n _
    unfold y
    rw [BellTower.proj_assemble]
    exact (s n).larger hd h hr (hx n)
  · unfold y
    rw [BellTower.proj_assemble]

private lemma patch_fine (a : D.Equipped R) (s : p.Sane L)
    {m} [NeZero m]
    {d} (hd : BoxHigh D.b d) (i : ℕ)
    {g} (hg : Grid.Apart g) (hc : Pole.width (Grid.whole g) = boxWidth D.b d i)
    {r} (hr : 1 ≤ r) (x : (D.tower d).V m)
    (read : ∀ j ∈ g, ∃ w y, w ⊓ j = 0 ∧
      y ∈ (D.weave p).low m (d + Finsupp.single i w) r ∧
      x.val - y ∈ D.X (.pair m) (d + Finsupp.single i w - Finsupp.single i j))
    {H : ℝ} (hH : 2 ≤ H) (n) [NeZero n] (h : m ∣ n) :
    D.E.Force (L * boxVol D.b d / H) (fun t =>
      t • x ∈ (D.tower d).red h '' p.banks d n (H ^ L * r)) := by
  choose w y off hy read using fun j : g => read j.val j.property
  choose z hz hz' eq using fun j => weave_lift h (hy j)
  -- Patch at n; reduction must give the original x.
  obtain ⟨u, ⟨hu, hu'⟩, -⟩ := a.patch i hg hc w off z hz
  let v : (D.tower d).V n := ⟨u, hu⟩
  let f : (Coef.pair n) →+ Coef.pair m := bellPair h
  have e : (D.tower d).red h v = x := by
    apply Subtype.ext
    refine (a.patch i hg hc w off y ?_).unique
      ⟨((D.tower d).red h v).property, ?_⟩ ⟨x.property, read⟩
    · intro j
      rw [← eq j]
      exact D.goes f _ (hz j)
    · intro j
      change D.map f u - _ ∈ D.X _ _
      rw [← eq j, ← map_sub]
      exact D.goes f _ (hu' j)
  have high := (s n).patch hd i hg hc hr u hu
    (fun j hj => ⟨_, _, off ⟨j, hj⟩, hz' _, hu' _⟩) hH
  exact high.imp fun t ht => ⟨t • v, ht, by rw [D.E.equivar_linearMap _ t v, e]⟩

public theorem weave_ok (a : D.Equipped R) (ok : p.OK)
    {b c} (u : ∀ d, (D.tower d).Pour (p.banks d) b c (boxVol D.b d)) :
    (D.weave p).OK := by
  obtain ⟨L, s⟩ := ok
  have hL := (s 1).one_le
  obtain ⟨C, h4, hb, hc, hc'⟩ : ∃ C : ℝ, 4 ≤ C ∧ b ≤ C ∧ c + 1 ≤ C ∧ 1 + L ≤ C :=
    ⟨4 + b + c + L, by linarith, by linarith, by linarith, by linarith⟩
  refine ⟨C, ?_⟩
  intro m _
  constructor
  · linarith
  · rintro d _ r _ _ ⟨x, _, rfl⟩
    exact x.property
  · exact fun hd h _ hr => wider a s hd h hr m
  · intro d hd
    exact ball_image (D.X (.pair m) d).subtype (shore_ball s hd m)
  · intro d hd
    change Radius _ _ _ _ ((D.weave p).banks d m)
    rw [D.weave_banks]
    exact shore_radius (u d) h4 hb hc m (shore_ball s hd m)
  · intro d hd i g hg hw r hr x hx read H hH
    have H1 : 1 ≤ H := by linarith
    have H0 := zero_lt_one.trans_le H1
    have Hp := Real.one_le_rpow H1 (zero_le_one.trans hL)
    have hR := one_le_mul_of_one_le_of_one_le Hp hr
    let z : (D.tower d).V m := ⟨x, hx⟩
    have h := (u d).creek.enters hR (patch_fine a s hd i hg hw hr z read hH)
    have cost : L * boxVol D.b d / H ≤ C * boxVol D.b d / H := by
      have := (u d).nn
      gcongr
      linarith
    refine (h.mono cost).imp fun t ht => ⟨t • z, (u d).ink.shore_mono _ ?_ ?_ ht, rfl⟩
    · linarith
    · rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans hr)
      refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le H1 hc')
      rw [Real.rpow_add H0, Real.rpow_one]
      exact mul_le_mul_of_nonneg_right hH (zero_le_one.trans Hp)

/-!
## Paired masks and ghost

Use solutions to finer mask problems. Apply `Creek.choose` with
the compact relation of differences in the mask kernel.
-/

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
private lemma sluice (cur : D.Creek p) {d} {ι : Type} {cuts}
    (tr : D.Trammel (ι := ι) d cuts)
    {H r c : ℝ} (hH : 1 < H) (hr : 1 ≤ r)
    (fine : ∀ n [NeZero n] (z : ι → D.M (.pair n)), (∀ i, z i ∈ p.low n d r) →
      ∃ t ∈ D.X (.pair n) d, (∀ i, t - z i ∈ cuts _ i) ∧
        D.E.Force c (fun g => g • t ∈ p.low n d ((100 * H) ^ 3 * (r / 2))))
    {m} [NeZero m] (z : ι → D.M (.pair m))
    (hz : ∀ i, z i ∈ (D.weave p).low m d r) :
    ∃ t ∈ D.X (.pair m) d, (∀ i, t - z i ∈ cuts _ i) ∧
      D.E.Force c (fun g => g • t ∈ (D.weave p).low m d ((100 * H) ^ 3 * r)) := by
  let T := D.tower d
  let L := (100 * H) ^ 3 * (r / 2)
  have hL : 1 ≤ L := by
    calc
      _ ≤ (2 : ℝ) ^ 3 * (1 / 2) := by norm_num
      _ ≤ L := by unfold L; gcongr; linarith
  let fits (t : T.V m) := ∀ i, t.val - z i ∈ cuts _ i
  have step (n) [NeZero n] (h : m ∣ n) :
      ∃ t : T.V m, fits t ∧
      D.E.Force c (fun g => g • t ∈ T.red h '' p.banks d n L) := by
    choose y _ hy eq using fun i => weave_lift h (hz i)
    obtain ⟨t, ht, fit, f⟩ := fine n y hy
    let x : T.V n := ⟨t, ht⟩
    refine ⟨T.red h x, fun i => ?_, f.imp fun g hg =>
      ⟨g • x, hg, D.E.equivar_linearMap _ g x⟩⟩
    let b : (Coef.pair n) →+ Coef.pair m := bellPair h
    change D.map b t - z i ∈ cuts _ i
    rw [← eq i, ← map_sub]
    exact tr.goes b i (fit i)

  obtain ⟨u, hu, -⟩ := step m (dvd_refl m)
  let A : Set (T.V m × T.V m) :=
    (fun x => x.2 - x.1) ⁻¹' ↑((⨅ i, cuts _ i).comap (D.X (.pair m) d).subtype)
  have s := (cur d).stone m
  have cp : D.E.Compact A :=
    (s.prod s).preimage s (fun g x => (smul_sub g x.2 x.1).symm) (tr.compact _)
  have rel (t : T.V m) : (u, t) ∈ A ↔ fits t := by
    change t.val - u.val ∈ ⨅ i, cuts _ i ↔ _
    rw [Submodule.mem_iInf]
    refine forall_congr' fun i => ?_
    rw [← sub_sub_sub_cancel_right t.val u.val (z i)]
    exact (cuts _ i).sub_mem_iff_left (hu i)
  obtain ⟨t, ht, f⟩ := (cur d).choose s cp hL (x := u) (fun n _ h => by
    obtain ⟨x, hx, f⟩ := step n h
    exact ⟨x, (rel x).mpr hx, f⟩)
  rw [show (100 * H) ^ 3 * r = 2 * L by unfold L; ring]
  exact ⟨_, t.property, (rel t).mp ht, f.imp fun g hg => ⟨g • t, hg, rfl⟩⟩

public theorem weave_face (cur : D.Creek p) (eqp : D.Equipped R) (api : Light.GhostAPI R)
    (s : p.Sculpt R) : (D.weave p).Face R where
  rectangle := by
    intro m _ x y ne ι κ _ _ a b ha xa hb xb d wa wb H r hH hr z hz
    obtain ⟨t, ht, fit, f⟩ := sluice cur (Trammel.pair eqp (d := d)
      (fun i : ι × κ => d - Finsupp.single x (a i.1))
      (fun i => d - Finsupp.single y (b i.2)))
      hH hr (c := 1000 * boxVol D.b d / H) (fun n _ z hz => by
        obtain ⟨t, ht, fit, f⟩ := s.rectangle n ne a b ha xa hb xb d wa wb hH hr
          (fun i j => z (i, j)) (fun _ _ => hz _)
        exact ⟨t, ht, fun i => fit i.1 i.2, f⟩)
      (fun i => z i.1 i.2) (fun i => hz i.1 i.2)
    exact ⟨t, ht, fun i j => fit (i, j), f⟩
  ghost := by
    intro m _ x y ne v a b ha hb σ _ e hc hp d wa wb H r hH hr z hz
    exact sluice cur (Trammel.ghost eqp api ne ha hb hc hp wa wb) hH hr
      (fun n _ => s.ghost n ne v ha hb e hc hp d wa wb hH hr) z hz

end

/-! ## Gnomon (operation cost transfer across the tower) -/

open Local

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {D : Cadre K} {p : D.Pigment}

private lemma fee (cur : D.Creek p)
    (f : ∀ U, Module.End D.E.R (D.M U))
    (nat : ∀ {U V : Coef} (u : U →+ V), (D.map u).comp (f U) = (f V).comp (D.map u))
    {d e} (pay : ∀ U, D.X U d ≤ (D.X U e).comap (f U))
    {a c : ℝ} (fee : ∀ n [NeZero n],
      Expense D.E (p.low n d) (p.low n e) (f (.pair n)) a c)
    (m) [NeZero m] :
    Expense D.E ((D.weave p).low m d) ((D.weave p).low m e) (f (.pair m)) (2 * a) c := by
  have o := (fee m).one_le
  refine ⟨by linarith, (fee m).nonneg, fun r hr => ?_⟩
  rw [mul_assoc, (D.E.equivar_linearMap _).h_preimage]
  apply Point.Force.h_le
  rintro _ ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
  let y (n) [NeZero n] : (D.tower e).V n :=
    ⟨_, pay _ ((D.tower d).proj n x).property⟩
  have h : D.E.Force c (fun g => g • y m ∈ (D.tower e).shore (p.banks e) m (2 * (a * r))) := by
    apply (cur e).enters (one_le_mul_of_one_le_of_one_le o hr)
    intro n _ h
    have red : (D.tower e).red h (y n) = y m := by
      apply Subtype.ext
      let u : (Coef.pair n) →+ Coef.pair m := bellPair h
      refine (DFunLike.congr_fun (nat u) ((D.tower d).proj n x).val).trans ?_
      exact congrArg (fun z => f _ z.val) ((D.tower d).red_proj h x)
    have high := (fee n).le r hr
    rw [(D.E.equivar_linearMap _).h_preimage] at high
    have cost := Point.Force.of_h (fee n).nonneg high
      (x := (y n).val) ⟨_, hx n, rfl⟩
    exact cost.imp fun g hg => ⟨g • y n, hg, by rw [D.E.equivar_linearMap _ g _, red]⟩
  exact h.imp fun g hg => ⟨_, hg, rfl⟩

private lemma enough_pow {H : ℝ} (h : 2 ≤ H) : H ^ 200 ≤ H ^ 1000 / 2 := by
  rw [le_div_iff₀ (by norm_num)]
  calc
    _ ≤ H ^ 200 * H := mul_le_mul_of_nonneg_left h (pow_nonneg (by linarith) _)
    _ ≤ _ := by rw [← pow_succ]; exact pow_le_pow_right₀ (by linarith) (by decide)

public theorem weave_balanced (cur : D.Creek p) {G : ℕ → Globe}
    {g : D.Gnomon G} (h : g.Early p) : g.Balanced (D.weave p) where
  rates := h.rates
  lever i m _ a L d H hH := by
    rw [← mul_div_cancel₀ (H ^ 1000) (by norm_num : (2 : ℝ) ≠ 0)]
    exact fee cur (fun U => g.run i U ((G i).lever a L)) (g.natural i _)
      (fun U => g.pays i U _ _ ((G i).pays_lever a L) d)
      (fun n _ => h.lever i n a L d H _ hH (enough_pow hH)) m

end Studio.Cadre
end OAI.NumberTheory.Langlands.BlochKato.TP
