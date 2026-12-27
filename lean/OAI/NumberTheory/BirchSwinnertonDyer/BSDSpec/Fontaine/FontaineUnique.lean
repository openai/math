module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Fontaine.FontaineDR

/-!
# Uniqueness in the standalone Fontaine criterion

We finish the proof that the criterion pinpoints all rings and maps up to unique isomorphism.
The divided-power envelope is intrinsic by the set formula; Frobenius is then pinned
by completion.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Fontaine
open BSD.Common.Hodge

variable {p : Nat.Primes} {ζ : ℕ → PadicAlgCl p} (M N : Fontaine p ζ)

instance : CharZero M.D :=
  charZero_of_injective_ringHom M.ι.injective

lemma dp_f (c) : M.f c ∈ M.dp := by
  have h : M.f.range ≤ M.dp := by rw [M.envelope.divided]; exact le_sup_left
  exact h ⟨_,rfl⟩

lemma dp_div (n : ℕ) : M.f M.ξ ^ n / n.factorial ∈ M.dp := by
  rw [M.envelope.divided]
  exact (Subring.closure_le (t := M.f.range ⊔ Subring.closure _) |>.mp le_sup_right)
    ⟨n,rfl⟩

lemma dp_le (S : Subring M.D)
    (hf : ∀ a, M.f a ∈ S) (hd : ∀ n : ℕ, M.f M.ξ ^ n / n.factorial ∈ S) :
    M.dp ≤ S := by
  rw [M.envelope.divided,sup_le_iff,Subring.closure_le]
  exact ⟨Set.range_subset_iff.mpr hf,Set.range_subset_iff.mpr hd⟩
private lemma e_dp {x} (hx : x ∈ M.dp) : M.e N x ∈ N.dp :=
  M.dp_le (N.dp.comap (M.e N).toRingHom)
    (fun c => by change M.e N _ ∈ N.dp; rw [e_f]; exact N.dp_f _)
    (fun n => by
      change M.e N _ ∈ N.dp
      rw [map_div₀,map_pow,e_ξ,map_natCast]
      exact N.dp_div n) hx

lemma dp_e (x) : M.e N x ∈ N.dp ↔ x ∈ M.dp :=
  ⟨fun h => by rw [← e_left M N x]; exact N.e_dp M h, M.e_dp N⟩

private lemma e_acris {x} (hx : x ∈ M.acris) : M.e N x ∈ N.acris := by
  rw [M.envelope.formula] at hx
  rw [N.envelope.formula]
  intro m
  obtain ⟨y,hy,h⟩ := hx m
  refine ⟨_,M.e_dp N hy,fun n => ?_⟩
  obtain ⟨z,hz,h⟩ := h n
  refine ⟨_,M.e_dp N hz,?_⟩
  simpa only [map_div₀,map_sub,map_pow,map_natCast,e_ξ] using (M.plus_e N _).mpr h

lemma acris_e (x) : M.e N x ∈ N.acris ↔ x ∈ M.acris :=
  ⟨fun h => by rw [← e_left M N x]; exact N.e_acris M h, M.e_acris N⟩

lemma cris_e (x) : M.e N x ∈ N.cris ↔ x ∈ M.cris := by
  rw [mem_cris,mem_cris]
  exact exists_congr fun n => by rw [← e_t M N, ← map_pow, ← map_mul, acris_e]

lemma acris_cris : M.acris ≤ M.cris := fun x hx =>
  (M.mem_cris x).mpr ⟨0, by simpa using hx⟩

@[expose] def fA : M.A →+* M.acris :=
  M.f.codRestrict _ (fun a => M.envelope.incl (M.dp_f a))

lemma val_fA (c) : (M.fA c).val = M.f c := rfl

lemma dp_clear {x} (hx : x ∈ M.dp) : ∃ n : ℕ, n ≠ 0 ∧ n * x ∈ M.f.range := by
  let S : Subring M.D := {
    carrier := {x | ∃ n : ℕ, n ≠ 0 ∧ n * x ∈ M.f.range}
    zero_mem' := ⟨1,one_ne_zero,by simp⟩
    one_mem' := ⟨1,one_ne_zero,by simp⟩
    neg_mem' := by
      rintro x ⟨n,hn,hx⟩
      exact ⟨n,hn, by rw [mul_neg]; exact M.f.range.neg_mem hx⟩
    add_mem' := by
      rintro x y ⟨n,hn,hx⟩ ⟨m,hm,hy⟩
      refine ⟨n*m,mul_ne_zero hn hm,?_⟩
      rw [Nat.cast_mul,mul_add,mul_assoc,mul_assoc,mul_left_comm _ _ x]
      exact M.f.range.add_mem
        (M.f.range.mul_mem (natCast_mem M.f.range _) hx)
        (M.f.range.mul_mem (natCast_mem M.f.range _) hy)
    mul_mem' := by
      rintro x y ⟨n,hn,hx⟩ ⟨m,hm,hy⟩
      refine ⟨n*m,mul_ne_zero hn hm,?_⟩
      rw [Nat.cast_mul,mul_mul_mul_comm]
      exact M.f.range.mul_mem hx hy
  }
  refine M.dp_le S (fun a => ⟨1,one_ne_zero, by rw [Nat.cast_one,one_mul]; exact ⟨_,rfl⟩⟩) ?_ hx
  intro n
  refine ⟨_, Nat.factorial_ne_zero n, ?_⟩
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), ← map_pow]
  exact ⟨_,rfl⟩

lemma extA {R : Type*} [CommRing R] [IsHausdorff (Ideal.span {(p : R)}) R]
    (g h : M.A →+* R)
    (he : ∀ c, Compatible p (fun n => M.leg n c) → g c = h c)
    (c) : g c = h c := by
  refine adic_eq (p : R) fun n => ?_
  induction n generalizing c with
  | zero => simp
  | succ n ih =>
    obtain ⟨d,hd,e,hd'⟩ := M.digit c
    rw [sub_eq_iff_eq_add.mp hd',map_add,map_add,map_mul,map_mul,map_natCast,map_natCast,
      he d hd,add_sub_add_right_eq_sub,← mul_sub,pow_succ']
    exact mul_dvd_mul_left _ (ih e)

lemma acris_approx (x : M.acris) (n : ℕ) :
    ∃ y : M.acris, y.val ∈ M.dp ∧ (p : M.acris)^n ∣ x-y := by
  obtain ⟨y,hy,h⟩ := M.envelope.density _ x.property n
  refine ⟨⟨y,M.envelope.incl hy⟩,hy,⟨_,h⟩,?_⟩
  apply M.acris.subtype_injective
  rw [map_mul,map_pow,map_natCast]
  exact (mul_div_cancel₀ _ (pow_ne_zero n M.p_ne)).symm

lemma extAcris {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    [IsHausdorff (Ideal.span {(p : R)}) R]
    (g h : M.acris →+* R)
    (he : ∀ c, Compatible p (fun n => M.leg n c) → g (M.fA c) = h (M.fA c))
    (x) : g x = h x := by
  have he' (c) : g (M.fA c) = h (M.fA c) :=
    M.extA (g.comp M.fA) (h.comp M.fA) he c
  refine adic_eq (p : R) fun n => ?_
  obtain ⟨y,hy,z,hz⟩ := M.acris_approx x n
  obtain ⟨m,hm,c,hc⟩ := M.dp_clear hy
  have hc' : M.fA c = m*y := by
    apply M.acris.subtype_injective
    rw [map_mul,map_natCast]
    exact hc
  specialize he' c
  rw [hc',map_mul,map_mul,map_natCast,map_natCast,
    mul_right_inj' (Nat.cast_ne_zero.mpr hm)] at he'
  rw [sub_eq_iff_eq_add.mp hz,map_add,map_add,map_mul,map_mul,map_pow,map_pow,
    map_natCast,map_natCast,he',add_sub_add_right_eq_sub,← mul_sub]
  exact dvd_mul_right _ _

private lemma existsφA : ∃ F : M.acris →+* M.acris, ∀ x : M.acris, M.φ x = F x := by
  obtain ⟨F,hF⟩ := M.φ_cris
  let i := M.acris.subtype.codRestrict _ (fun x => M.acris_cris x.property)
  let F' := M.cris.subtype.comp (F.comp i)
  have h (x : M.acris) : M.φ x = F' x := hF (i x)
  exact ⟨F'.codRestrict _ (fun x => by rw [←h]; exact M.φ_acris _ x.property), h⟩

private lemma e_φ_acris (x : M.acris) :
    M.e N (M.φ x) = N.φ (M.e N x) := by
  have := N.envelope.completion
  obtain ⟨F,hF⟩ := M.existsφA
  obtain ⟨G,hG⟩ := N.existsφA
  let r := ((M.e N).toRingHom.comp M.acris.subtype).codRestrict _
    (fun y => M.e_acris N y.property)
  have eqv (y : M.acris) : M.e N (M.φ y) = N.φ (M.e N y) ↔
      (r.comp F) y = (G.comp r) y := by
    rw [hF,show M.e N y = (r y).val from rfl, hG]
    change (r (F y)).val = (G (r y)).val ↔ r (F y) = G (r y)
    exact Subtype.val_injective.eq_iff
  rw [eqv]
  apply M.extAcris
  intro c hc
  rw [← eqv,val_fA,M.φ_f _ hc,map_pow,e_f,N.φ_f _ (M.compatible_a N hc)]

private lemma φ_shift (n : ℕ) {x : M.D} (hx : x ∈ M.cris) :
    M.φ (M.t^n*x) = (p*M.t)^n * M.φ x := by
  obtain ⟨F,hF⟩ := M.φ_cris
  let t : M.cris := ⟨M.t,M.acris_cris M.φ_t.1⟩
  let y : M.cris := ⟨x,hx⟩
  have h (z : M.cris) : M.φ (M.cris.subtype z) = M.cris.subtype (F z) := hF z
  rw [← M.φ_t.2]
  change M.φ (M.cris.subtype t ^ n * M.cris.subtype y) =
    M.φ (M.cris.subtype t) ^ n * M.φ (M.cris.subtype y)
  rw [← map_pow,← map_mul,h,h,h,map_mul,map_pow,map_mul,map_pow]

lemma e_φ : ∀ x ∈ M.cris, M.e N (M.φ x) = N.φ (M.e N x) := by
  intro x hx
  obtain ⟨n,h⟩ := (M.mem_cris _).mp hx
  have he := M.e_φ_acris N ⟨_,h⟩
  dsimp only at he
  rw [M.φ_shift n hx,map_mul,map_pow,map_mul,map_natCast,map_mul,map_pow,
    e_t,N.φ_shift n ((cris_e ..).mpr hx)] at he
  exact mul_left_cancel₀ (pow_ne_zero _ (mul_ne_zero N.p_ne N.t_ne)) he

/-- Any two solutions uniquely isomorphic. -/
theorem uniqueness : Nonempty (Iso M N) ∧ Subsingleton (Iso M N) := by
  constructor
  · exact ⟨{
      c := M.c N
      isometry := M.isometry_c N
      emb := M.c_emb N
      a := M.a N
      leg n x := (M.leg_a N n x).symm
      u := M.a_u N
      ξ := M.a_ξ N
      e := M.e N
      plus := M.plus_e N
      ι := M.e_ι N
      f := M.e_f N
      θ := M.θ_e N
      t := M.e_t N
      gal := M.gal_e N
      dp := M.dp_e N
      acris := M.acris_e N
      cris := M.cris_e N
      φ := M.e_φ N
    }⟩
  · refine ⟨fun i j => ?_⟩
    have hc := (Iso.c_eq M N i).trans (Iso.c_eq M N j).symm
    have ha := (Iso.a_eq M N i).trans (Iso.a_eq M N j).symm
    have he := (Iso.e_eq M N i).trans (Iso.e_eq M N j).symm
    cases i; cases j
    dsimp only at hc ha he
    cases hc; cases ha; cases he
    rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Fontaine
