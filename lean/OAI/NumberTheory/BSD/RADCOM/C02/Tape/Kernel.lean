module
public import OAI.NumberTheory.BSD.RADCOM.C02.Tape.ImageRate
public import OAI.NumberTheory.BSD.RADCOM.C02.Tape.Product
public import OAI.NumberTheory.BSD.RADCOM.C02.Tape.Carry

/-!
# Loss on digit tape endomorphisms
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Tape

open OAI.NumberTheory.HeckeWeil Ent AR Filter Function

lemma Growth.eventually_lt {f : ℕ → ℝ} {a : ℝ} (h : Growth f a)
    {N : Modulus} (hw : a < N.width) :
    ∀ᶠ i in limFilter, f i < N.val i := by
  filter_upwards [h ((N.width - a)/2) (by linarith),
    N.tendsto_width.eventually (lt_mem_nhds
      (show a + (N.width-a)/2 < N.width by linarith))] with i hi hi'
  exact hi.trans_lt ((Real.lt_log_iff_exp_lt (N.pos_real i)).mp
    (by rw [mul_comm, ← lt_div_iff₀ (n_pos_real i)]; exact hi'))

variable {M : WeightPlan} {F : Type} [Field F] [NumberField F] {d : Dim M}
variable {K : Type} [Field K] [NumberField K] {e : Dim M}
variable {N L : Modulus} {a : ℝ}

namespace Op

variable {A : Op F d K e}


lemma Bound.eventually_read_eval (h : A.Bound a) (hw : N.width + a < L.width) :
    ∀ᶠ i in limFilter, ∀ x, read (A.eval N L i x) = A i (read x) := by
  obtain ⟨c,hc,hg,hb⟩ := h.exists_growth
  have h' := (((N.growth.const_mul (Tile.cd_pos F).le).mul hg hc).const_mul
    (Tile.cd_pos K).le).mul_const (by norm_num : (0:ℝ) ≤ 2)
  filter_upwards [hb, h'.eventually_lt hw] with i hi hi'
  intro x
  refine read_encode_of_mag _ (lt_of_le_of_lt ?_ ((lt_div_iff₀ (by norm_num)).mpr hi'))
  refine mul_le_mul_of_nonneg_left ((hi _).trans ?_) (Tile.cd_pos K).le
  rw [mul_comm _ (c i)]
  exact mul_le_mul_of_nonneg_left (mag_read _) (hc i)


lemma Bound.eventually_injective (h : A.Bound a)
    (hinj : ∀ᶠ i in limFilter, Injective (A i))
    (hw : N.width + a < L.width) :
    ∀ᶠ i in limFilter, Injective (A.eval N L i) := by
  filter_upwards [hinj, h.eventually_read_eval hw] with i hi hr
  intro x y hxy
  have h' : read x = read y := hi (by rw [← hr, ← hr, hxy])
  rw [← encode_read x, ← encode_read y, h']

abbrev endHom (A : Op F d K e) (N : Modulus) :
    RHom (label F d N) (label K e N) :=
  A.reduce N N

lemma endHom_val (A : Op F d K e) (N : Modulus) :
    (A.endHom N).val = A.eval N N := by
  funext i x; exact A.reduce_apply dvd_rfl x

lemma Bound.rate_le_image (h : A.Bound a)
    (hinj : ∀ᶠ i in limFilter, Injective (A i))
    (hw : N.width + a < L.width) :
    (label F d N).rate ≤ (imageReg (A.endHom L)).rate := by
  apply rate_le_of_card
  refine (h.eventually_injective hinj hw).mono ?_
  intro i hi
  let f (x : Cell F d N i) : imageReg (A.endHom L) i :=
    ⟨A.eval N L i x, encode _ _ _ _ (read x), A.reduce_encode dvd_rfl _⟩
  exact Nat.card_le_card_of_injective f (fun _ _ hxy => hi (congrArg Subtype.val hxy))


/-- Kernel rate. -/
def defect (A : Op F d K e) (N : Modulus) :=
  (label F d N).rate - (imageReg (A.endHom N)).rate

lemma defect_nonneg (A : Op F d K e) (N : Modulus) : 0 ≤ A.defect N :=
  sub_nonneg.mpr (rate_le_of_card (.of_forall fun i =>
    Nat.card_le_card_of_surjective _ (A.endHom N i).rangeRestrict_surjective))

lemma Bound.defect_le (h : A.Bound a)
    (hinj : ∀ᶠ i in limFilter, Injective (A i)) (N : Modulus) :
    A.defect N ≤ d.ratio * absDeg F * a := by
  rw [defect, rate_label, sub_le_comm, ← mul_sub]
  by_cases hn : 0 < N.width - a
  · have hd : ContinuousWithinAt (fun t => d.ratio * absDeg F * t) (Set.Iio (N.width-a))
        (N.width-a) := by fun_prop
    refine le_of_tendsto hd ?_
    filter_upwards [Ioo_mem_nhdsLT hn] with t ht
    let p : Nat.Primes := ⟨2, Nat.prime_two⟩
    have hw := width_radix p ht.1.le
    have hb : (radix p t).width + a < N.width := by
      rw [hw, ← lt_sub_iff_add_lt]; exact ht.2
    simpa only [rate_label, hw] using h.rate_le_image hinj hb
  · exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg d.ratio_nonneg (absDeg_pos F).le)
      (not_lt.mp hn)).trans (Reg.rate_nonneg _)


lemma encode_mem_range (A : Op F d K e) (N : Modulus) {i} (x : Vec F d i) :
    encode K e N i (A i x) ∈ (A.endHom N i).range :=
  ⟨_, A.reduce_encode dvd_rfl _⟩

lemma exists_encode (A : Op F d K e) {i} (y : imageReg (A.endHom N) i) :
    ∃ x, encode K e N i (A i x) = y.val := by
  obtain ⟨x,hx⟩ := y.property
  exact ⟨read x, (A.reduce_apply dvd_rfl x).symm.trans hx⟩

lemma defect_times (A : Op F d K e)
    (h : ∀ᶠ i in limFilter, (N.val i).Coprime (L.val i)) :
    A.defect N + A.defect L ≤ A.defect (N.times L) := by
  rw [defect, defect, defect, rate_label, rate_label, rate_label, Modulus.width_times, mul_add,
    sub_add_sub_comm, sub_le_sub_iff_left, ← Reg.rate_prod]
  apply rate_le_of_card
  refine h.mono ?_
  intro i hi
  choose x hx using (A.exists_encode (N := N.times L) (i := i))
  refine Nat.card_le_card_of_injective
    (fun y => (⟨_, A.encode_mem_range N (x y)⟩, ⟨_, A.encode_mem_range L (x y)⟩)) ?_
  intro y z hyz
  apply Subtype.ext
  apply crtMap_injective hi
  rw [← hx, ← hx, crtMap_encode, crtMap_encode]
  exact Prod.ext (congrArg Subtype.val (congrArg Prod.fst hyz)) (congrArg Subtype.val
    (congrArg Prod.snd hyz))


private def Sparse (N : Modulus) :=
  ∀ᶠ p in (cofinite : Filter Nat.Primes), ∀ s i, (N.val i).Coprime ((radix p s).val i)

private lemma sparse_radix (p : Nat.Primes) (s : ℝ) : Sparse (radix p s) := by
  filter_upwards [eventually_cofinite_ne p] with q hq
  exact fun _ _ => coprime_radix hq.symm ..

private lemma Sparse.times (hN : Sparse N) (hL : Sparse L) : Sparse (N.times L) :=
  (hN.and hL).mono fun _ h s i => Nat.Coprime.mul_left (h.1 s i) (h.2 s i)

lemma Bound.eventually_defect (h : A.Bound a)
    (hinj : ∀ᶠ i in limFilter, Injective (A i)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in (cofinite : Filter Nat.Primes), ∀ s, A.defect (radix p s) ≤ ε := by
  let S := A.defect '' {N | Sparse N}
  have hn : S.Nonempty := Set.Nonempty.image _ ⟨_, sparse_radix ⟨2, Nat.prime_two⟩ 0⟩
  have hb : BddAbove S := ⟨_, by rintro _ ⟨N,_,rfl⟩; exact h.defect_le hinj N⟩
  obtain ⟨_, ⟨N,hN,rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hn (sub_lt_self _ hε)
  change Sparse N at hN
  filter_upwards [hN] with p hp
  intro s
  have hf := A.defect_times (.of_forall (hp s))
  have hg : A.defect (N.times (radix p s)) ≤ sSup S :=
    le_csSup hb ⟨_, hN.times (sparse_radix p s), rfl⟩
  linarith


/-- Eventual approximate length preservation on digit tapes under bounded
injective endomorphisms. Uniform in widths, geometries and points in the cap. -/
lemma Bound.eventually_loss [MapAPI] {A : Op F d F d} (h : A.Bound a)
    (hinj : ∀ᶠ i in limFilter, Injective (A i)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in (cofinite : Filter Nat.Primes), ∀ (s : ℝ)
      {G : Geo M.scale} [GroupLaw G] [EA G] {t : ℝ}, 0 ≤ t →
      ∀ y : Em G (label F d (radix p s)), y ≤ anchor t →
        len y - len (pull 0 (A.eval (radix p s) (radix p s)) y) ≤ ε * t := by
  filter_upwards [h.eventually_defect hinj hε] with p hp
  intro s G _ _ t ht y hy
  rw [← A.endHom_val]
  exact (loss_pull (A.endHom _) ht hy).trans (mul_le_mul_of_nonneg_right (hp s) ht)

end Op
end OAI.NumberTheory.BSD.RADCOM.Tape
