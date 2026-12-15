module

public import OAI.NumberTheory.Beal.Jets.Base

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets.Build

open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile Filter OAI.NumberTheory.ABC.Witt

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) [Z.WindowLaws] (hκ : 0 < κ) (b : Budget v.resPrime)
variable {k s : ℕ}

local notation "p" => v.resPrime.val

variable {I : Sector} {Ω : World Z.series}
variable {D : Band} {t : ℝ}

omit [Z.WindowLaws] in
private lemma small_int (i : Z.I) (z : ℤ) :
    (Z.lab i).av z < 1 ↔ (z : ZMod p) = 0 := by
  rw [← map_intCast Z.emb, Z.av_emb, ← v.norm_embedding, map_intCast,
    ← map_intCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap',
    ← Real.one_rpow (Z.t i), Real.rpow_lt_rpow_iff (norm_nonneg _) zero_le_one (Z.t_pos i),
    Padic.norm_intCast_lt_one_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- Reading a period taps a literal digit. -/
private lemma digit (hD : Period v.resPrime D) {g : Strip b} (hg : g.Flat D t)
    {a : ℝ} (ha : 0 < a)
    (x : Ω.Val (fun _ => ZMod p))
    (hx : Ω.Has (Z.win I .id 0 (fun r => g (r/a))) (fun j ω => (x j ω).val)) :
    Ω.At (up t) x := by
  have hi := D.isBand.dilate (inv_pos.mpr ha)
  refine Z.at_of_win hi ⟨1, one_pos, (pow_one _).symm⟩
    ((D.covers (prime_gt _) hD.ge).dilate (inv_pos.mpr ha))
    (fun _ c => c.val) (Eventually.of_forall fun i => ⟨?_,?_,?_⟩) (I := I) ?_
  · exact fun _ => natCast_mem _ _
  · intro c
    simpa [ZMod.pow_card] using small_int Z i ((c.val:ℤ)^p - c.val)
  · intro c d hne
    refine le_antisymm ((Z.lab i).av_le_one
      (sub_mem (natCast_mem _ _) (natCast_mem _ _))) (not_lt.mp ?_)
    simpa [hne, sub_eq_zero] using small_int Z i ((c.val:ℤ) - d.val)
  · rw [← Z.win_congr (radial_strip ha g) (hi.window_rise 0 t).toRadial
      (fun r hr => by rw [hg.2 _ (div_pos hr ha), div_eq_inv_mul]; rfl)]
    simpa only [ScaledModel.red, LocalModel.red_natCast]

private lemma cast_mod {R : Type} [CommRing R] {n : ℕ} (h : (n:R) = 0) (x : ℕ) :
    ((x % n : ℕ) : R) = x := by
  simpa [h] using congrArg (Nat.cast (R := R)) (Nat.mod_add_div x n)

omit [Z.WindowLaws] in
private lemma final_eq (k : ℕ) (j : Z.ι) (x : ℕ) :
    W.map (Red.mk p) (W.final (x : Z.R j)) =
      (p : T Z (k+1) j)^k * (x : T Z (k+1) j) := by
  rw [W.map_final, map_natCast, W.p_pow_final Red.cast_self, mul_comm]
  simpa using map_nsmul (W.final («p» := p) (n := k)) x (1 : Red p (Z.R j))

include hκ

private lemma deep_trunc (hk : k+1 ≤ b.n) (g : Strip b)
    (x : Ω.Val (fun _ => ℕ))
    (hx : Ω.Has ((deep Z hκ b hk).heights I g).raw (fun j ω => (x j ω : T Z (k+1) j))) :
    Ω.Has ((deep Z hκ b (show k ≤ b.n by omega)).heights I g).raw
      (fun j ω => (x j ω : T Z k j)) := by
  obtain ⟨y,hy,he⟩ := Project.has _ |>.mp hx
  rw [← Z.view_full] at hy
  have hz := hy.mono
    (Z.view_pull_trunc_le («p» := p) (c := .full I) (radial_strip (deep Z hκ b hk).pos g) k.le_succ)
  have hz := (World.has_pull.mp hz).2
  rw [Z.view_full] at hz
  refine (Project.has _).mpr ⟨_,hz,funext fun j => funext fun ω => ?_⟩
  exact (congrArg (W.trunc k.le_succ) (congrFun (congrFun he j) ω)).trans (map_natCast ..)

private lemma deep_digit (hk : k+1 ≤ b.n)
    (hD : Period v.resPrime D) {g : Strip b} (hg : g.Flat D t)
    {x : Ω.Val (fun _ => ZMod p)} (ht : Ω.Typed I x) (ha : Ω.At 0 x)
    (hx : Ω.Has ((deep Z hκ b hk).heights I g).raw
      (fun j ω => (p:T Z (k+1) j)^k * (x j ω).val)) :
    Ω.At (up t) x := by
  let M := deep Z hκ b hk
  let a : ℝ := κ / p^(2*b.n)
  have hp := one_pos.trans (prime_gt v.resPrime)
  have hr := radial_strip M.pos g
  let y : Ω.Val Z.R := fun j ω => (x j ω).val
  have hy : Ω.Has (Probe.tap 0 : Probe Z.series I _) y :=
    World.has_tap.mpr ⟨ht.map (fun j z => (z.val : Z.R j)), ha.map (fun j z => (z.val : Z.R j))⟩
  refine digit Z b hD hg (a := p^k*a) (mul_pos (pow_pos hp _) M.pos) (I := I) x ?_
  have e := Z.view_pull_final («p» := p) (c := .full I) (n := k) hr
  simp only [← div_eq_inv_mul, div_div, Z.view_full, up_zero] at e
  rw [← e, ← M.pull]
  exact World.has_pull.mpr ⟨hy,BProbe.has_pull.mpr
    ⟨BProbe.tap_map hy _, hx.congr
      (Eventually.of_forall fun j => funext fun ω => (final_eq Z k j _).symm)⟩⟩

private lemma deep_at (hD : Period v.resPrime D) {g : Strip b} (hg : g.Flat D t)
    (x : Ω.Val (fun _ => ℕ)) (ht : Ω.Typed I x) (ha : Ω.At 0 x) (hk : k ≤ b.n)
    (hx : Ω.Has ((deep Z hκ b hk).heights I g).raw (fun j ω => (x j ω : T Z k j))) :
    Ω.At (up t) (fun j ω => x j ω % p^k) := by
  induction k with
  | zero => simpa [Nat.mod_one] using Ω.at_const (up t) (fun _ => (0:ℕ))
  | succ k ih =>
    have hy := ih (by omega) (deep_trunc Z hκ b hk g x hx)
    let d (m : ℕ) : ZMod p := ((m / p^k : ℕ) : ZMod p)
    have he (m : ℕ) : m % p^(k+1) = m % p^k + p^k * (d m).val := by
      rw [pow_succ, Nat.mod_mul]
      simp [d, ZMod.val_natCast]
    simp_rw [he]
    apply hy.map₂ _ (fun _ m z => m + p^k * (z : ZMod p).val)
    refine deep_digit Z hκ b hk hD hg (ht.map (fun _ => d)) (ha.map (fun _ => d)) ?_
    refine (hx.sub ((World.has_tap.mpr
      ⟨(ht.map (fun _ m => m % p^k)).map _, hy.map (fun j m => (m:T Z (k+1) j))⟩).mono
      (((deep Z hκ b hk).tracks I).ceil hg.ceil))).congr ?_
    refine Eventually.of_forall fun j => funext fun ω => ?_
    have := cast_mod (t_cast Z (k+1) j) (x j ω)
    rw [he, Nat.cast_add, Nat.cast_mul, Nat.cast_pow] at this
    exact (sub_eq_iff_eq_add'.mpr this.symm)

lemma base_at (hD : Period v.resPrime D) {g : Strip b} (hg : g.Flat D t)
    (f : ∀ j, ZMod (p^b.n) →+* T Z b.n j) (x : Ω.Val (fun _ => ZMod (p^b.n)))
    (ht : Ω.Typed I x) (ha : Ω.At 0 x)
    (hx : Ω.Has (base Z hκ b I g).raw (fun j ω => f j (x j ω))) :
    Ω.At (up t) x := by
  have hm (j) (z : ZMod (p^b.n)) : f j z = z.val := by
    simpa using map_natCast (f j) z.val
  simp only [hm] at hx
  have h := deep_at Z hκ b hD hg _ (ht.map (fun _ => ZMod.val)) (ha.map _) le_rfl hx
  exact (h.map (fun _ m => (m : ZMod (p^b.n)))).congr (Eventually.of_forall fun _ =>
    funext fun _ => by rw [Nat.mod_eq_of_lt (ZMod.val_lt _), ZMod.natCast_zmod_val])

omit hκ in
private lemma cap_le_of_input {ι : Type} {u : Ultrafilter ι} {L : Series u}
    {A B : ι → Type}
    [∀ i, Finite (A i)] [∀ i, AddCommGroup (A i)]
    [∀ i, Finite (B i)] [∀ i, AddCommGroup (B i)]
    {P : BProbe L I A} {F : BProbe L I B} (f : ∀ i, A i → B i)
    (h : ∀ (W : World L) (x : W.Val A), W.Typed I x → W.At 0 x →
      W.Has F.raw (fun i ω => f i (x i ω)) → W.Has P.raw x) :
    P.cap ≤ F.cap := by
  have ht : ∀ᶠ i in u, (Env.atom I (A i)).Typed I (f i) :=
    Eventually.of_forall fun _ => Env.typed_atom
  have hm : (P.raw.read (fun _ => id) : Read L (fun i => Env.atom I (A i))) ≤
      F.raw.read f := by
    refine Read.le_iff.mpr fun W x => ?_
    rw [World.sees_read ht, World.sees_read (Eventually.of_forall fun _ => Env.typed_atom)]
    exact fun ⟨hx,hf⟩ => ⟨hx,h W x (World.assigns_atom.mp hx).1 (World.assigns_atom.mp hx).2 hf⟩
  have hc := (Read.cost_mono hm).trans (F.raw.read_ub_bot ht).cost
  rw [Probe.cost_read_id, Probe.defect_of_ge P.floor, Probe.defect_of_ge F.floor,
    Probe.len_tap_zero, sub_zero, Probe.len_tap_zero, sub_zero, Read.cost_bot, zero_add] at hc
  rwa [← BProbe.scale_le u I, BProbe.scale_cap, BProbe.scale_cap]

/-- Ghost reading costs at least the normalized area, by comparison on
input of a literal digit. -/
lemma le_cap_high (hs : s ≤ b.shifts) (I : Sector)
    (hD : Period v.resPrime D) {g : Strip b} (hg : g.Flat D t)
    (f : ∀ j, X Z b j →+* Q Z b j) :
    g.area ≤ (((high Z hκ b hs).heights I g).pull (fun j => (f j).toAddMonoidHom)).cap := by
  have he : (BProbe.tap t : BProbe Z.series I (fun _ => ZMod p)).cap = g.area := by
    rw [BProbe.cap_tap hg.1, hg.area, hD.len, Nat.card_eq_fintype_card, ZMod.card, mul_comm]
  rw [← he]
  refine cap_le_of_input (fun j z => (z.val : X Z b j)) (fun W x ht ha hx => ?_)
  let H := high Z hκ b hs
  rw [BProbe.raw_tap hg.1, World.has_tap]
  refine ⟨ht, digit Z b hD hg H.pos (I := I) x ?_⟩
  rw [← H.pull, BProbe.has_pull]
  refine ⟨World.has_tap.mpr ⟨ht.map (fun j z => (z.val : Z.R j)),
    ha.map (fun j z => (z.val : Z.R j))⟩, ?_⟩
  exact (BProbe.has_pull.mp hx).2.congr (Eventually.of_forall fun j => funext fun ω =>
    (map_natCast (f j) _).trans (map_natCast (Red.mk _) _).symm)

end OAI.NumberTheory.Beal.Jets.Build
