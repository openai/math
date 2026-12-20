module

public import OAI.NumberTheory.BSD.C14.Separate.Bin

/-!
# Sensitivity on the base grid, and doubling

Induct on grid level, holding fixed the full word `y`, and considering
any word `f(y)` with values in the current grid, equivariant under its
translations. This facilitates recoding for two-position-grid comparisons.
The enlargement uses both bits at once.

The fixed sensing shift adds to `y` an independent uniform multiple of
a first-coordinate generator of the starting grid.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.C14.Separate
open ShaFiniteness HeckeWeil.AR RankCircuits.EC

variable {u : Param} {n : ℕ}

private def Cov (n : ℕ) (f : u.Γ → u.Γ) : Prop :=
  ∀ x z, n • z = 0 → f (x + z) = f x + z

variable {f : u.Γ → u.Γ}

private lemma Cov.spins (h : Cov n f) (y : Reg u.Γ) : Spins n (f ∘ y) :=
  ⟨⟨_, y.dep.map f⟩, fun z hz =>
    ⟨y.gate (Equiv.addRight z), fun w => by
      dsimp only [Function.comp]; rw [y.gate_apply]; exact h _ _ hz⟩⟩

private def slide (dig : u.Γ → Fin 2 → ℕ) (z : Site u 2) (x : u.Γ) : u.Γ :=
  ∑ i, dig x i • z i

private def pos (f : u.Γ → u.Γ) (dig : u.Γ → Fin 2 → ℕ)
    (z : Site u 2) : u.Γ → u.Γ := fun x => f x + slide dig z x

private def lens0 : Lens := .refl Pt

private def basis : Fin 2 → Grid 2 := ![Grid.ofPair (1,0), Grid.ofPair (0,1)]

private lemma digits (x : Grid 2) : ∃ d : Fin 2 → ℕ, (∀ i, d i ≤ 1) ∧
    ∑ i, d i • basis i = x := by
  obtain ⟨⟨a,b⟩,rfl⟩ := Grid.ofPair.surjective x
  refine ⟨![a.val,b.val], ?_, ?_⟩
  · intro i; fin_cases i
    · exact Nat.le_of_lt_succ a.val_lt
    · exact Nat.le_of_lt_succ b.val_lt
  rw [Fin.sum_univ_two]
  change a.val • Grid.ofPair (1,0) + b.val • Grid.ofPair (0,1) = _
  rw [← map_nsmul, ← map_nsmul, ← map_add]
  congr 1
  ext <;> simp

private lemma root [NeZero n] (h : 2*n ∣ u.D) (x : Grid 2) :
    ∃ z : u.Γ, (2*n) • z = 0 ∧ see lens0 (n • z) = x := by
  obtain ⟨w,hw⟩ := pr_surjective x
  let p := pr (Z.frac n w)
  have np : n • p = x := by rw [← hw, ← map_nsmul, Z.nsmul_frac]
  let y : Grid (2*n) := ⟨p, by rw [mem_grid, mul_smul, np, Grid.val_killed]⟩
  exact ⟨zoom lens0 h y, zoom_killed .., by rw [map_nsmul, see_zoom]; exact np⟩

private def Fixed {α : Type*} (n : ℕ) (g : u.Γ → α) : Prop :=
  ∀ x z, n • z = 0 → g (x + z) = g x

private lemma halve [NeZero n] (h : 2*n ∣ u.D)
    (hf : Cov n f) (hk : ∀ x, (2*n) • f x = 0) :
    ∃ (dig : u.Γ → Fin 2 → ℕ) (off : Site u 2), Fixed n dig ∧
      (∀ x i, (dig x i : ℝ) ≤ 1) ∧ (2*n) • off = 0 ∧
      ∀ x, n • pos f dig off x = 0 := by
  let t (x) : Grid 2 := ⟨- see lens0 (n • f x), by
    rw [mem_grid, smul_neg, ← map_nsmul, ← mul_smul, hk, map_zero, neg_zero]⟩
  choose bits hb he using digits
  choose off ho hr using fun i => root h (basis i)
  refine ⟨bits ∘ t, off, ?_, fun x i => Nat.cast_le_one.mpr (hb (t x) i),
    funext ho, ?_⟩
  · intro x z hz
    apply congrArg bits
    apply Subtype.ext
    dsimp only [t]; rw [hf x z hz, smul_add, hz, add_zero]
  · intro x
    apply see_inj lens0
    rw [map_zero, pos, smul_add, map_add]
    refine (add_eq_zero_iff_neg_eq).mpr ?_
    change (grid 2).subtype (t x) = _
    rw [← he (t x), map_sum, slide, Finset.smul_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_nsmul, smul_comm n, map_nsmul, hr]; rfl

variable {dig : u.Γ → Fin 2 → ℕ}

private lemma cov_pos (hf : Cov n f) (hd : Fixed n dig) (z : Site u 2) :
    Cov n (pos f dig z) := by
  intro x a ha
  rw [pos, pos, hf x a ha, slide, hd x a ha, add_right_comm]
  rfl

private lemma recode (y : Reg u.Γ)
    (c : TapeBits → u.Γ) (hc : y.Control c) (hc' : ∀ w, n • c w = 0)
    (a : u.Γ → u.Γ) (ha : Fixed n a) (ha' : ∀ x, n • a x = 0) :
    ∃ g : Gate, g.On y.bits ∧ Commute g (y.subGate c) ∧
      ∀ w, y (g⁻¹ w) = y w + a (y w) := by
  let p : Equiv.Perm u.Γ :=
    { toFun := fun x => x - a x
      invFun := fun x => x + a x
      left_inv := fun x => by
        dsimp only
        rw [sub_eq_add_neg, ha x _ (by rw [smul_neg, ha', neg_zero]),
          neg_add_cancel_right]
      right_inv := fun x => by dsimp only; rw [ha x _ (ha' x), add_sub_cancel_right] }
  refine ⟨y.gate p, y.gate_on p, ?_, y.gate_inv_apply p⟩
  apply Gate.ext; intro w
  rw [Gate.mul_apply, Gate.mul_apply, y.gate_eq, hc.subGate_eq, hc.subGate_eq, y.gate_eq,
    y.put_apply, y.put_apply, hc.put, y.put_put, y.put_put]
  dsimp only [p, Equiv.coe_fn_mk]
  rw [sub_eq_add_neg (y w), ha _ _ (by rw [smul_neg, hc', neg_zero]), ← sub_eq_add_neg, sub_right_comm]

private lemma recode_pos (hf : Cov n f) (hd : Fixed n dig)
    (y : Reg u.Γ) (c : TapeBits → u.Γ) (hc : y.Control c) (hc' : ∀ w, n • c w = 0)
    (z z' : Site u 2) (h : GridCell n z z') :
    ∃ g : Gate, g.On y.bits ∧ Commute g (y.subGate c) ∧
      ∀ w, pos f dig z (y (g⁻¹ w)) = pos f dig z' (y w) := by
  have kill (x) : n • slide dig (z'-z) x = 0 := by
    rw [slide, Finset.smul_sum]
    exact Finset.sum_eq_zero fun i _ => by
      have eq : n • (z'-z) i = 0 := congrFun h i
      rw [smul_comm n, eq, smul_zero]
  obtain ⟨g,hg,hc,he⟩ := recode y c hc hc' (slide dig (z'-z))
    (fun x a ha => by rw [slide, slide, hd x a ha]) kill
  refine ⟨g,hg,hc,fun w => ?_⟩
  rw [he, cov_pos hf hd z _ _ (kill _)]
  simp [pos, slide, smul_sub, Finset.sum_sub_distrib, add_assoc]

variable {σ : Type*} {B : Bank σ} {V : Type*} {s : Seed}
  (M : Market B V) (m : Gauge B) (hs : s.Active u) (y : Reg u.Γ)

private def light (f : u.Γ → u.Γ) (v : V) : B.X :=
  quant u (beacon (M.lens v) m hs (f ∘ y))

private def price (f : u.Γ → u.Γ) : B.X :=
  M.price y.bits (light M m hs y f)

private lemma light_input (hf : Spins s.H (f ∘ y)) :
    Input B y.bits (light M m hs y f) := by
  intro v
  have h := beacon_candidate (M.lens v) m hs hf (y.dep.map f)
  exact step_quant u h.on_bits h.neutral

private lemma price_ok (hf : Spins s.H (f ∘ y)) :
    Boxed (price M m hs y f) ∧ -τ u ≤ len (price M m hs y f) := by
  have hi := light_input M m hs y hf
  refine ⟨M.boxed hi (fun _ => boxed_quant ..), M.lower hi fun v => ?_⟩
  have h := beacon_candidate (M.lens v) m hs hf (y.dep.map f)
  exact (h.boxed.quant_len u h.trace).1

variable {I : Finset ℕ} {c : TapeBits → u.Γ}

private lemma transfer (hf : Cov n f) (hd : Fixed n dig)
    (hb : ∀ x i, (dig x i : ℝ) ≤ 1)
    (hy : y.bits ⊆ I) (hc : y.Control c) (hc' : ∀ w, n • c w = 0)
    (hdep : DependsOn c I)
    {w a r : ℝ} (fit : Fits s u n 2 w a 1 r) (hn : ∃ k, n = dy k)
    (T : Test M I u n 2 (2*s.C / Real.sqrt w) (1/r))
    (off : Site u 2) (ho : (2*n) • off = 0) :
    move B (y.subGate c) (price M m hs y (pos f dig off)) ≤
      move B (y.subGate c) (price M m hs y f) + 12 * (1/r) := by
  classical
  let S := Finset.univ.filter fun z : Site u 2 => (2*n) • z = 0
  let p := fun z => light M m hs y (pos f dig z)
  have spin (z) := (cov_pos hf hd z).spins y
  have sh (z) := (spin z).mono fit.H_dvd
  have hp : Listed M I (2*s.C / Real.sqrt w) (1/r) S p :=
    beacon_budget m hs M fit hn
      (fun _ h i => congrFun (Finset.mem_filter.mp h).2 i)
      (x := dig ∘ y) (fun t => hb (y t)) (f ∘ y) spin
      (fun z v => beacon_candidate _ _ _ (sh z) ((y.dep.map _).mono hy))
      (fun _ _ _ _ => le_rfl)
  have cp (z) (hz : (2*n) • z = 0) :
      Copies M I n (y.subGate c) S p (price M m hs y (pos f dig z)) := by
    refine ⟨z, fun z' h => ?_⟩
    obtain ⟨g,hg,hcomm,he⟩ := recode_pos hf hd y c hc hc' z z' h
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, g, hcomm, ?_⟩
    · have hh : (2*n) • (z'-z) = 0 := by rw [mul_smul, h, smul_zero]
      rwa [smul_sub, hz, sub_zero] at hh
    · have eq : p z' = fun v => B.act g (p z v) := by
        funext v
        dsimp only [p,light]
        rw [← quant_act, act_beacon _ _ hs (sh z)]
        exact congrArg (fun a => quant u (beacon _ _ hs a)) (funext he).symm
      rw [eq, M.act (hp.input _) (hg.mono hy),
        M.extend (show Input B _ (p z) from light_input M m hs y (sh z)) hy]
      rfl
  have ok (z) := price_ok M m hs y (sh z)
  have low : -(1/r) ≤ -τ u := neg_le_neg (by money only [fit.τ_le, fit.big])
  have p0 : pos f dig 0 = f := by funext x; simp [pos,slide]
  simpa only [p0] using T.compare (Reg.subGate_on hy hdep) hp (ok off).1 (ok 0).1
    (low.trans (ok off).2) (low.trans (ok 0).2) (cp off ho) (cp 0 (smul_zero _))

/-! ### Base displacement -/

private def finZ (n : ℕ) [NeZero n] : Fin n ≃ ZMod n where
  toFun i := i.val
  invFun a := ⟨a.val,a.val_lt⟩
  left_inv i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)
  right_inv a := ZMod.natCast_zmod_val a

private def first (n : ℕ) [NeZero n] : Grid n →+ ZMod n :=
  (AddMonoidHom.fst ..).comp Grid.ofPair.symm.toAddMonoidHom

private def e₁ (n : ℕ) [NeZero n] : Grid n := Grid.ofPair (1,0)

private lemma pair_bal [NeZero n] {p : TapeBits → Grid n} {b : TapeBits → Fin n}
    (hp : Balanced (fun w => (p w, b w))) :
    Balanced (fun w => (p w + (b w).val • e₁ n, first n (p w))) := by
  let col (x : Fin n) := x.val • e₁ n
  have h (x) : first n (col x) = finZ n x := by
    have e : first n (e₁ n) = 1 := by simp [first,e₁]
    unfold col
    rw [map_nsmul, e, nsmul_eq_mul, mul_one]
    rfl
  let sh (x : Grid n × Fin n) := (x.1 + col x.2, first n x.1)
  have hi : Function.Injective sh := by
    rintro ⟨a,i⟩ ⟨b,j⟩ he
    obtain ⟨he₁,he₂⟩ : a + col i = b + col j ∧ first n a = first n b := Prod.mk.inj he
    have d := congrArg (first n) he₁
    rw [map_add, map_add, he₂, h, h, add_right_inj, EmbeddingLike.apply_eq_iff_eq] at d
    subst j
    exact Prod.ext (add_right_cancel he₁) rfl
  have bij : Function.Bijective sh := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hi, by simp [ZMod.card]⟩
  exact hp.equiv (Equiv.ofBijective sh bij)

open Real

private lemma normRead_lower {p q : TapeBits → Grid s.m}
    (hp : Balanced p) (h : Balanced (fun w => (q w, first s.m (p w)))) :
    0.07 ≤ d1 (normRead s m p) (normRead s m q) := by
  let r := fun w => first s.m (p w)
  have hr : Balanced r := h.snd
  have cs := (le_abs_self _).trans (abs_pair_sub_left (m.read p) (m.read q) (m.read r))
  rw [m.toMeter.pair_read_zero (r := q) (s := r) h, sub_zero,
    m.toMeter.pair_read hp hr (fun _ _ => congrArg (first _)),
    B.rate_eq, one_mul, Nat.card_eq_fintype_card, ZMod.card] at cs
  have sz := m.toMeter.size_read_sq hr
  rw [B.rate_eq, one_mul, Nat.card_eq_fintype_card, ZMod.card] at sz
  have lo := Gaussian.lower (show Gaussian (m.read p) (m.read q) from m.displ_read hp h.fst)
  rw [normRead, normRead, d1_dil (by money only)]
  money only [lo,cs,sz]

private lemma normRead_clip {p : TapeBits → Grid s.m} (hp : Balanced p) :
    d1 (normRead s m p) (flash s m p) ≤ 0.001 := by
  refine (gaussian_normRead s m hp).clip_d1 ?_
  rw [dist_origin_left, normRead, size_dil (by money only), mul_pow,
    m.toMeter.size_read_sq hp, B.rate_eq, one_mul,
    Nat.card_eq_fintype_card, Grid.card, Nat.cast_pow, log_pow]
  rw [inv_pow, Seed.β, mul_pow, sq_sqrt (by money only)]
  have : 0 < log s.m := by money only
  norm_num
  field_simp
  norm_num

private lemma price_close {p : TapeBits → Grid s.m} (hf : Spins s.H (f ∘ y))
    (hp : Balanced p) (hd : DependsOn p y.bits)
    (h : ∀ w w', p w = p w' → f (y w) = f (y w')) :
    d1 (normRead s m p) (price M m hs y f) ≤ 0.002 := by
  have tiny : τ u ≤ 0.00001 := by money only
  let x := flash s m p
  have cx := flash_candidate s m hp hd
  have hx := step_quant u cx.on_bits cx.neutral
  have near : d1 (quant u x) (price M m hs y f) ≤ 2 * 0.0001 := by
    rw [← M.reproduce hx]
    apply M.d1_bound (fun _ => hx) (light_input M m hs y hf)
    intro v
    have cand := beacon_candidate (M.lens v) m hs hf (y.dep.map f)
    apply (to_d1 ..).trans
    unfold light
    apply (dist_triangle4 _ (flash s m p) (beacon (M.lens v) m hs (f ∘ y)) _).trans
    rw [dist_comm (beacon ..) (quant u _)]
    exact (add_le_add (add_le_add (cx.boxed.dist_quant u) (beacon_close _ _ _ hf hp h))
      (cand.boxed.dist_quant u)).trans (by linarith only [tiny])
  have q : d1 x (quant u x) ≤ τ u := by
    rw [d1_comm]
    exact (to_d1 ..).trans (cx.boxed.dist_quant u)
  have nc : d1 (normRead s m p) x ≤ 0.001 := normRead_clip m hp
  apply (d1_triangle _ x _).trans
  linarith only [nc,q,near,tiny,d1_triangle x (quant u x) (price M m hs y f)]

variable (b : Reg (Fin s.m))

private def tick (w : TapeBits) : u.Γ :=
  (b w).val • zoom lens0 hs.m_dvd (e₁ s.m)

private lemma tick_eq (w) :
    tick hs b w = zoom lens0 hs.m_dvd ((b w).val • e₁ s.m) := by rw [tick, map_nsmul]

private lemma tick_killed (w) : s.m • tick hs b w = 0 := by rw [tick_eq, zoom_killed]

private lemma tick_dep : DependsOn (tick hs b) b.bits := by
  intro _ _ e
  rw [tick,tick,b.dep e]

private lemma base (hd : Disjoint y.bits b.bits)
    (hf : Cov s.m f) (hk : ∀ x, s.m • f x = 0) :
    0.06 ≤ move B (y.subGate (tick hs b)) (price M m hs y f) := by
  let p := bin lens0 hs.m_dvd ∘ (f ∘ y)
  have hs' := hf.spins y
  have hp : Balanced p := hs'.bal _ _
  have dep : DependsOn p y.bits := (y.dep.map f).map _
  have close := price_close M m hs y (hs'.mono s.H_dvd_m) hp dep (fun w w' e => by
    have zoom_eq (t) : zoom lens0 hs.m_dvd (p t) = f (y t) :=
      zoom_bin lens0 hs.m_dvd _ (hk _)
    rw [← zoom_eq, ← zoom_eq, e])
  let g := y.subGate (tick hs b)
  have shift (w) : p (g⁻¹ w) = p w + (b w).val • e₁ s.m := by
    dsimp only [p,g,Function.comp]
    rw [(Reg.control hd (tick_dep hs b)).apply_subGate_inv,
      hf _ _ (tick_killed ..), tick_eq, bin_add]
  have lo : 0.07 ≤ move B g (normRead s m p) := by
    rw [move, act_normRead _ _ hp, funext shift]
    exact normRead_lower m hp (pair_bal
      (hp.prod b.balanced dep b.dep (Finset.disjoint_coe.mpr hd)))
  change _ ≤ move B g _
  linarith only [close,lo,move_le B g (normRead s m p) (price M m hs y f)]

/-! ### Doubling and conclusion -/

private lemma dy_succ (k) : dy (k+1) = 2 * dy k := by rw [dy_eq, dy_eq, pow_succ']

private lemma summable_bound (k : ℕ) (hk : 100 ≤ k) :
    1 / ((k:ℝ)+1) + 12 * (1 / (k:ℝ)^4) ≤ 1 / (k:ℝ) := by
  have hp : (100:ℝ) ≤ k := by exact_mod_cast hk
  have : (0:ℝ) < k := by linarith
  rw [← le_sub_iff_add_le', div_sub_div _ _ this.ne' (by positivity)]
  rw [one_mul, mul_one, add_sub_cancel_left]
  money only [hp]

private lemma sense (avail : Available M s u) (hd : Disjoint y.bits b.bits)
    (k : ℕ) (hk : s.start ≤ k) (hl : k ≤ last u)
    (hf : Cov (dy k) f) (kill : ∀ x, dy k • f x = 0) :
    0.05 + 1 / (k:ℝ) ≤ move B (y.subGate (tick hs b)) (price M m hs y f) := by
  induction k, hk using Nat.le_induction generalizing f with
  | base =>
    apply le_trans _ (base M m hs y b hd hf kill)
    money only
  | succ k hk ih =>
    rw [dy_succ] at hf kill
    have hf' : Cov (dy k) f := fun x z hz =>
      hf x z (killed_of_dvd (dvd_mul_left ..) hz)
    obtain ⟨dig,off,hfix,hb,ho,hk'⟩ :=
      halve (dy_succ k ▸ dy_dvd_D hl) hf' kill
    have old := ih (Nat.le_of_succ_le hl) (cov_pos hf' hfix off) hk'
    have fit := hs.bridge hk (Nat.le_of_succ_le hl)
    obtain ⟨T⟩ := avail (y.bits ∪ b.bits) _ fit
    have le := transfer M m hs y hf' hfix hb Finset.subset_union_left
      (Reg.control hd (tick_dep hs b))
      (fun w => killed_of_dvd (dy_dvd hk) (tick_killed ..))
      ((tick_dep hs b).mono Finset.subset_union_right)
      fit ⟨_,rfl⟩ T off ho
    rw [Nat.cast_succ]
    linarith only [old.trans le, summable_bound k (by money only [hk])]

private lemma starter (avail : Available M s u) :
    Starter M s m y (fun v => beacon (M.lens v) m hs y) where
  candidate v := beacon_candidate _ _ _ (spins_of_balanced y.balanced) y.dep
  stable v := stable_beacon _ _ _ _
  motion b hd := by
    refine ⟨zoom lens0 hs.m_dvd (e₁ s.m), ?_⟩
    exact (le_add_of_nonneg_right (by positivity)).trans
      (sense M m hs y b avail hd (last u) hs.start_le le_rfl
        (f := id) (fun _ _ _ => rfl) (by rw [dy_last]; exact all_killed))
  listed _ _ hy _ hp hd _ _ _ _ _ fit _ hx hb := beacon_listed m hs M hy hp hd fit hx hb

include hs in
public theorem target_exists [Finite V] (avail : Available M s u) :
    ∃ e : Separator u B, Target M m s e := by
  have size : Nat.card u.Γ = 2 ^ (last u * 2) := by
    rw [u.card_Γ, ← dy_last, dy_eq, pow_mul]
  obtain ⟨y,_⟩ := Reg.exists_disjoint size ∅
  exact (starter M m hs y avail).finish hs

end OAI.NumberTheory.BSD.C14.Separate
