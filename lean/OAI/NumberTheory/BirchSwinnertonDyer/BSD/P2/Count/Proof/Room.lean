module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Room
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.BalanceProof.Balance
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Tight


public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2


namespace Count.Proof

open Pole NumberField BalanceProof Filter

variable {F : Level} {k : ℕ} {w : ℝ}

private lemma encode_int (x : 𝓞 F) (i) :
    encode F k w (x : F) i = (RingOfIntegers.basis F).repr x i := by
  simp [encode,basis_repr_int]

private def liftWord (z : Word F k w) : 𝓞 F :=
  (RingOfIntegers.basis F).equivFun.symm fun i => (z i).val

private lemma repr_lift (z : Word F k w) (i) :
    (basis F).repr (liftWord z) i = (z i).val := by
  rw [basis_repr_int, ← Module.Basis.equivFun_apply, liftWord,
    LinearEquiv.apply_symm_apply, Int.cast_natCast]

private lemma decode_eq (z : Word F k w) : decode F k w z = (liftWord z : F) := by
  unfold decode
  congr 1
  rw [(basis F).ext_elem_iff]
  intro i
  rw [repr_lift, ← Module.Basis.equivFun_apply,LinearEquiv.apply_symm_apply]

private lemma coe_integral (x : 𝓞 F) : IsIntegral ℤ ((x : F) : Qbar) :=
  (isIntegral_algebraMap_iff (A := F) (B := Qbar)).mpr x.property

lemma decode_integral (z : Word F k w) : IsIntegral ℤ (decode F k w z) := by
  rw [decode_eq]
  exact coe_integral _

private lemma encode_decode_add (z z' : Word F k w) :
    encode F k w (decode F k w z + decode F k w z') = z + z' := by
  nth_rw 2 [← encode_decode F k w z, ← encode_decode F k w z']
  rw [decode_eq,decode_eq]
  funext i
  change encode F k w (((liftWord z + liftWord z' : 𝓞 F) : F) : Qbar) i = _
  rw [Pi.add_apply,encode_int (liftWord z + liftWord z'),encode_int,encode_int,
      map_add,Finsupp.add_apply,Int.cast_add]

private lemma integral_sub_decode {x : Qbar} (hm : x ∈ F.toIntermediateField)
    (hi : IsIntegral ℤ x) {z : Word F k w} (he : encode F k w x = z) :
    IsIntegral ℤ ((x - decode F k w z) / modulus k w) := by
  obtain ⟨x,rfl⟩ : ∃ y : 𝓞 F, ((y : F) : Qbar) = x :=
    ⟨⟨⟨x,hm⟩, (isIntegral_algebraMap_iff (A := F) (B := Qbar)).mp hi⟩, rfl⟩
  have he' := he.trans (encode_decode F k w z).symm
  rw [decode_eq] at he' ⊢
  let b := RingOfIntegers.basis F
  have hd (i) : (modulus k w : ℤ) ∣ b.repr (x - liftWord z) i := by
    rw [map_sub,Finsupp.sub_apply,← ZMod.intCast_zmod_eq_zero_iff_dvd,
        Int.cast_sub,sub_eq_zero,← encode_int,← encode_int,he']
  choose y hy using hd
  have h : x - liftWord z = modulus k w • b.equivFun.symm y := by
    apply b.ext_elem_iff.mpr
    intro i
    rw [hy,map_nsmul,Finsupp.smul_apply,← Module.Basis.equivFun_apply,
        LinearEquiv.apply_symm_apply,nsmul_eq_mul]
  have h' := congrArg ((algebraMap F Qbar).comp (algebraMap (𝓞 F) F)) h
  rw [map_sub,map_nsmul,nsmul_eq_mul] at h'
  change IsIntegral ℤ (((algebraMap F Qbar) x - algebraMap F Qbar (liftWord z)) / _)
  simp only [RingHom.comp_apply] at h'
  rw [h', mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne _))]
  exact coe_integral _

variable {σ : Scale} {c : Coords σ} {I : Index}

private def decodeList (c : Coords σ) (I : Index) (z : ∀ n, I n → tape c F w n) : Lists I c :=
  fun n i j => decode F _ w (z n i j)

private lemma decode_bound (z : ∀ n, I n → tape c F w n) :
    BB σ F (w • H) (decodeList c I z) where
  mem := Eventually.of_forall fun _ ij => by
    rw [decodeList,decode_eq]
    exact Subtype.property _
  outside := ⟨{.infinite ratInf}, Eventually.of_forall fun _ ij v hv =>
      AbsPlace.abs_le_one (fun he : v.IsArch => hv (Finset.mem_singleton.mpr (show v.base = .infinite ratInf from he))) (decode_integral _)⟩
  point v ε hε := by
    rw [Pole.smul_apply,H_inl]
    by_cases hv : v.IsArch
    · rw [_root_.ite_eq_left hv, mul_one]
      obtain ⟨u,hu⟩ := hv.res F
      let A := ∑ i, u.toInfinite (basis F i)
      filter_upwards [σ.mul_rad_le (lt_add_of_pos_right w hε) A] with n hn ij
      rw [decodeList,decode_eq,AbsPlace.abs_coe,hu]
      refine (u.norm_eq _).trans_le ((arch_bound _ _ (C := σ.rad n w) ?_).trans ?_)
      · intro i
        rw [repr_lift,Rat.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _)]
        exact (Nat.lt_ceil.mp (ZMod.val_lt (z n ij.1 ij.2 i))).le
      · rwa [mul_comm]
    · rw [_root_.ite_eq_right hv,mul_zero,zero_add]
      filter_upwards [σ.le_rad hε 1] with n hn ij
      exact (AbsPlace.abs_le_one hv (decode_integral _)).trans hn

private lemma killed {n} {x : Qbar} (hx : Exact σ F (w • H) n (x+x))
    (hi : IsIntegral ℤ (x / modulus (σ.k n) w)) :
    x = 0 := by
  by_contra hn
  have hm : (modulus (σ.k n) w : Qbar) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have hf : ((-Real.log 2) • H).Fits (x / modulus (σ.k n) w) := by
    intro v
    rw [Pole.smul_apply,H_inl]
    split
    · rename_i hv
      rw [mul_one, Real.exp_neg, Real.exp_log (by norm_num),map_div₀,hv.abs_natCast,
          div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos _)),← div_eq_inv_mul,
          le_div_iff₀' (by norm_num)]
      apply le_trans _ (rad_le_modulus ..)
      have h := hx.2 v
      rw [← two_mul,map_mul,show v.abs 2 = 2 by simpa using hv.abs_natCast 2,
          Pole.smul_apply,H_inl,_root_.ite_eq_left hv,mul_one] at h
      exact h
    · rename_i hv
      simpa using AbsPlace.abs_le_one hv hi
  have hw := hf.width_nonneg (div_ne_zero hn hm)
  rw [(isPin_H.smul _).pin_eq,width_smul,width_H,mul_one,neg_nonneg] at hw
  exact not_lt_of_ge hw (Real.log_pos (by norm_num))

private lemma negligible {x : Lists I c} (hx : BB σ F (w • H) x)
    (hi : ∀ᶠ n in σ.f, ∀ i j, IsIntegral ℤ (x n i j / modulus (σ.k n) w)) :
    cost σ x = 0 := by
  rw [cost_zero_iff_pairs]
  filter_upwards [(hx.add hx).pairs_exact c (Valid.H.smul _),
      (pairs_tendsto σ I).eventually hi] with r hr hi
  funext j
  specialize hr j
  rw [delta_add,Pi.add_apply] at hr
  apply sub_eq_zero.mp
  refine killed hr ?_
  rw [sub_div]
  exact (hi _ _).sub (hi _ _)

private lemma cost_decode {x : Lists I c} (hx : BB σ F (w • H) x)
    (hi : ∀ᶠ n in σ.f, ∀ i j, IsIntegral ℤ (x n i j))
    {z : ∀ n, I n → tape c F w n} (he : ∀ n i j, encode F (σ.k n) w (x n i j) = z n i j) :
    cost σ (x - decodeList c I z) = 0 := by
  refine negligible (hx.sub (decode_bound z)) ?_
  filter_upwards [hi,hx.mem] with n hi hm i j
  exact integral_sub_decode (hm (i,j)) (hi i j) (he n i j)

private lemma carry_decode (z z' : ∀ n, I n → tape c F w n) :
    cost σ (decodeList c I (z+z') - (decodeList c I z + decodeList c I z')) = 0 := by
  rw [← neg_sub,cost_neg]
  exact cost_decode ((decode_bound z).add (decode_bound z'))
    (Eventually.of_forall fun _ _ _ => (decode_integral _).add (decode_integral _))
    (fun _ _ _ => encode_decode_add ..)

private lemma cover_decode {x : Lists I c} (hx : BB σ F (w • H) x) :
    ∃ z : ∀ n, I n → tape c F w n, cost σ (x - decodeList c I z) = 0 := by
  obtain ⟨g,hg,hi⟩ := pairs_center (hx.pairs_exact c (Valid.H.smul _))
  have hy : BB σ F (w • H) (center g x) := hx.sub (hx.reindex g)
  let z : ∀ n, I n → tape c F w n :=
    fun n i j => encode F _ w (center g x n i j)
  have hc : cost σ (center g x - decodeList c I z) = 0 := by
    refine cost_decode hy ?_ (fun _ _ _ => rfl)
    filter_upwards [hi] with n hi i j
    apply integral_of_abs
    intro v hv
    simpa [center,H_inl,hv] using (hi i j).2 v
  exact ⟨z, le_antisymm (by
    simpa [hc,cost_sub_center hg] using cost_add_le σ (x - center g x)
      (center g x - decodeList c I z)) zero_le⟩

private lemma cost_scale (a : ℕ → Qbar) {x y : Lists I c} (h : cost σ x = 0)
    (he : ∀ n i j, y n i j = a n * x n i j) : cost σ y = 0 := by
  rw [show y = _ from funext fun n => funext fun i => funext (he n i)]
  exact le_antisymm ((cost_map_le σ x (fun n z j => a n * z j)).trans h.le) zero_le

theorem room_realization (c : Coords σ) {p : Pole}
    (hp : p.Valid F) (I : Index) : RoomRealization c F p I := by
  let q := p - p.width • H
  let a n := balance F q (σ.k n)
  have hb := balance_spec (hp.sub (Valid.H.smul p.width)) (by simp)
  have hd (z : ∀ n, I n → room c F p n) (n i j) :
      roomDecode c F p I z n i j = a n * decodeList c I (F := F) (w := p.width) z n i j :=
    rfl
  constructor
  · intro z
    have h := scale (scalarBound σ hb) (decode_bound (F := F) (w := p.width) z)
    rw [sub_add_cancel] at h
    exact h
  · intro z z'
    apply cost_scale a (carry_decode (F := F) (w := p.width) z z')
    intros
    simp only [Pi.sub_apply,Pi.add_apply,hd,mul_sub,mul_add]
  · intro x hx
    let y : Lists I c := fun n i j => (a n)⁻¹ * x n i j
    have hy : BB σ F (p.width • H) y := by
      have h := scale (scalarBound_inv σ hb) hx
      rw [neg_sub,sub_add_cancel] at h
      exact h
    obtain ⟨z,hz⟩ := cover_decode hy
    refine ⟨z, cost_scale a hz (fun n i j => ?_)⟩
    have hn : a n ≠ 0 := hb.nonzero _
    simp [hd,y,mul_sub,hn]
  · intro h x hx hi
    rw [h] at hx
    have he (z) : roomDecode c F p I z = decodeList c I (F := F) (w := p.width) z := by
      funext n i j
      rw [roomDecode,roomLift_uniform c F _ h]; rfl
    rw [he]
    exact cost_decode hx hi (fun _ _ _ => rfl)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Proof
