module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Mat.Cost

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory Filter

namespace BSD.H.Mat

open P2 P2.H

universe u

open Category BSD.SharedCat

variable {σ : Speed} {F : Level} {a b : ℕ → F} {r : Rate} {M N : Family F r}
  {A : Arith.{u}} {p q : Pole}

/-!
# The dyadic currency

We show matrices with budget supported over 2 act integral from the dyadic
lattice, by the row lemma.
-/

def two : Nat.Primes := ⟨2,Nat.prime_two⟩

def dyad : Pole := Pole.atBase (.finite (ratPlace two))

@[simp] lemma width_dyad : dyad.width = 1 := Pole.width_atBase _

lemma eff_dyad : Effective F dyad :=
  ⟨⟨Pole.isPin_atBase _,Pole.atLevel_atBase _ _⟩,Pole.atBase_nonneg _⟩

lemma down_dyad (v : IPlace F) : dyad.down F (.infinite v) = 0 := by
  rw [dyad,Pole.down_atBase,_root_.ite_eq_right]
  exact nofun

lemma finite_overTwo (F : Level) :
    Set.Finite {v : FPlace F | v.below ℚ = ratPlace two} :=
  Set.finite_coe_iff.mp (inferInstance : Finite {v : FPlace F // v.below ℚ = ratPlace two})

def overTwo (F : Level) : Finset (FPlace F) := (finite_overTwo F).toFinset

lemma mem_overTwo {v : FPlace F} : v ∈ overTwo F ↔ v.below ℚ = ratPlace two := by
  simp [overTwo]

lemma mass_overTwo (F : Level) : ∑ v ∈ overTwo F, F.mass (.finite v) = 1 := by
  have e : ∑ v ∈ overTwo F, (Cell.place F (.finite v)).pole = dyad := by
    classical
    apply Pole.ext'
    · intro x
      simp only [dyad,Pole.atBase_inl,Pole.sum_apply,Cell.pole_apply,Cell.inl_mem_place]
      rw [← x.below F]
      cases (x.res F) <;> simp [Place.below,mem_overTwo]
    · intro z
      simp [Pole.sum_apply,dyad]
  simpa using congrArg Pole.width e

def Input.dyadCoin (i : Input A F) : Shift A where
  weight := 1
  weight_pos := one_pos
  toFun t := ∑ v ∈ overTwo F, i.place v t
  map_add' _ _ h k := by simp [Shift.map_add _ h k,Finset.sum_add_distrib]
  of_nonpos' _ h := by simp [Shift.of_nonpos _ h]
  cost_apply' t := by rw [Depth.cost_sum]; simp [Shift.cost_apply',i.weight,← Finset.sum_mul,mass_overTwo]

lemma Input.cost_dyadCoin (i : Input A F) {t : ℝ} (h : 0 ≤ t) :
    (i.dyadCoin t).cost = t := by rw [Shift.cost_apply _ h]; exact one_mul _

variable {t : ℝ}

lemma Input.dyad_lands (i : Input A F) (h : Tag i.speed a)
    (k : SB i.speed (t • Pole.H - t • dyad) a) (r : Rate) :
    Lands (i.act (times r a)) (i.dyadCoin t) := by
  intro Z x y e
  change _ ≤ (∑ v ∈ overTwo F, i.place v t).down _
  rw [Depth.down_finset_sum,Finset.le_inf_iff]
  · intro v hv
    refine i.lands h r (fun s hs => k.deep ?_) x y e
    rw [Pole.down_sub,Pole.down_smul,Pole.down_smul,
      dyad,Pole.H,Pole.down_atBase,Pole.down_atBase]
    simp [Place.below,mem_overTwo.mp hv,hs]
  · exact fun v _ w _ ne => i.separated ne _ _

private lemma arch_size (M : Family F r) (t : ℝ) (n : ℕ) :
    ∃ z : ℝ, ∀ s, z ≤ s ↔ radial n t ≤ s ∧
      ∀ v : NumberField.InfinitePlace F, ∀ i j, v (M n i j) ≤ s := by
  let V := NumberField.InfinitePlace F
  let I := Fin (r.dim n)
  let g : V × I × I → ℝ := fun p => p.1 (M n p.2.1 p.2.2)
  let S := insert (radial n t) (Set.range g)
  exact ⟨sSup S, fun s => by
    rw [csSup_le_iff ((Set.finite_range g).insert _).bddAbove (Set.insert_nonempty ..)]
    simp only [Set.forall_mem_insert,Set.forall_mem_range,Prod.forall,g]
    rfl⟩

lemma arch_H (v : IPlace F) : Pole.H.down F (.infinite v) = 1 := by
  rw [Pole.H,Pole.down_atBase,_root_.ite_eq_left]
  exact congrArg Place.infinite (Subsingleton.elim _ _)

private lemma sb_of_dyad {j : ℕ → ℕ}
    (lower : ∀ n, radial n t ≤ (2:ℝ)^(j n))
    (upper : ∀ s > t, ∀ᶠ n in σ.u.toFilter, (2:ℝ)^(j n) ≤ radial n s) :
    SB σ (t • Pole.H - t • dyad) (F := F) (fun n => 2 ^ j n) := by
  classical
  have norm2 (v : FPlace F) : ‖(2 : v.Completion)‖ ≤ 1 := by
    simpa using IsUltrametricDist.norm_natCast_le_one v.Completion 2
  refine ⟨(.smul .H t : (t • Pole.H).Valid F).sub (eff_dyad.valid.smul t),
    ⟨Eventually.of_forall fun _ _ => Subtype.property _,?_,?_⟩⟩
  · intro x ε hε
    refine (upper (t+ε) (by linarith)).mono ?_
    intro n hn u
    change x.abs ((2^(j n) : F) : Qbar) ≤ radial n _
    rw [x.abs_coe,Pole.sub_apply,Pole.smul_apply,Pole.smul_apply,
      Pole.H,dyad,Pole.atBase_inl,Pole.atBase_inl,← x.below F]
    cases x.res F with
    | infinite v =>
      change ‖algebraMap F v.Completion _‖ ≤ _
      rw [v.norm_eq,map_pow,_root_.ite_eq_left,_root_.ite_eq_right]
      · have : v.toInfinite 2 = 2 := by simpa using v.toInfinite.map_natCast 2
        simpa [this]
      · exact nofun
      · exact congrArg Place.infinite (Subsingleton.elim _ _)
    | finite v =>
      change ‖algebraMap F v.Completion _‖ ≤ _
      rw [map_pow,map_ofNat,norm_pow, _root_.ite_eq_right (by exact nofun)]
      split
      · rename_i eq
        have hp : v.p = two := v.below_rat.symm.trans (Place.finite.inj eq)
        have : ‖(2 : v.Completion)‖ = (2:ℝ)⁻¹ := by
          simpa [two] using prime_norm v two hp
        rw [this,inv_pow,← one_div]
        apply (one_div_le_one_div_of_le (radial_pos ..) (lower n)).trans
        have e : (radial n t)⁻¹ = radial n (-t) := by simp [radial,Real.exp_neg]
        rw [one_div,e]
        exact radial_mono n (by linarith)
      · apply (pow_le_one₀ (norm_nonneg _) (norm2 v)).trans
        rw [← radial_zero n]
        exact radial_mono n (by linarith)
  · refine ⟨{.infinite ratInf},Eventually.of_forall fun n u x => ?_⟩
    change _ → x.abs ((2^(j n) : F) : Qbar) ≤ 1
    rw [Finset.mem_singleton,x.abs_coe,← x.below F,map_pow,map_ofNat,norm_pow]
    cases x.res F with
    | infinite => exact fun h => (h (congrArg Place.infinite (Subsingleton.elim ..))).elim
    | finite v => exact fun _ => pow_le_one₀ (norm_nonneg _) (norm2 v)

lemma exists_dyad_lead (h : MB σ (t • Pole.H) M) (ht : 0 ≤ t) :
    ∃ a, Den σ a ∧ SB σ (t • Pole.H - t • dyad) a ∧
      ∀ s > t, Lead σ a M s := by
  choose z hz using arch_size M t
  have lo n := (hz n (z n)).mp le_rfl
  have one n : 1 ≤ z n := by
    rw [← radial_zero n]
    exact (radial_mono n ht).trans (lo n).1
  choose k hk upper using fun n => exists_nat_pow_near (one n) (show (1:ℝ)<2 by norm_num)
  let j n := k n + 1
  have hj n : z n ≤ 2^(j n) := (upper n).le
  have small (s) (hs : t < s) :
      ∀ᶠ n in σ.u.toFilter, (2:ℝ)^(j n) ≤ radial n s := by
    obtain ⟨u,tu,us⟩ := exists_between hs
    have arch (v : IPlace F) : (t • Pole.H).down F (.infinite v) < u := by
      simpa [arch_H]
    refine ((h.arch arch).and (σ.scale.mul_rad_le us 2)).mono ?_
    intro n hn
    apply le_trans _ hn.2
    rw [show j n = k n + 1 from rfl,pow_succ']
    exact mul_le_mul_of_nonneg_left ((hk n).trans
      ((hz n _).mpr ⟨radial_mono n tu.le,hn.1⟩)) (by norm_num)
  have sb := sb_of_dyad (F := F) (fun n => (lo n).1.trans (hj n)) small
  refine ⟨_,⟨sb.tag (fun n => ?_),fun n => ?_⟩,sb,?_⟩
  · exact (show IsIntegral ℤ (2:F) by exact_mod_cast isIntegral_natCast (R := ℤ) (B:=F) 2).pow _
  · exact ⟨2^(j n), by positivity, by simp⟩
  · intro s hs
    refine (small s hs).mono fun n hn => ⟨⟨_,rfl⟩,fun v => ?_⟩
    rw [map_pow,show v 2 = 2 by simpa using v.map_natCast 2]
    exact ⟨(one n).trans (hj n),hn,fun a b => ((lo n).2 v a b).trans (hj n)⟩

namespace Input

variable (i : Input A F)

lemma rent_iso_den (h : Den i.speed a) (r : Rate) :
    IsIso (i.rent (times r a)) := by
  rw [i.rent_act (h.tag.times r)]; exact i.iso_den r h


private lemma carries_row (ht : 0 ≤ t) (e : Eligible i.speed M)
    (h : Den i.speed a) (s : SB i.speed (t • Pole.H - t • dyad) a)
    (l : ∀ x > t, Lead i.speed a M x) [IsIso (i.rent (times r a))] :
    Carries (i.dyadCoin t) 0 (inv (i.rent (times r a))) ∧
    Carries (i.dyadCoin t) 0 (i.rent M ≫ inv (i.rent (times r a))) := by
  refine carr_row (i.rank _) ?_ ?_
  · rw [i.rent_act (h.tag.times r)]
    exact i.dyad_lands h.tag s r
  · rw [i.cost_dyadCoin ht,i.rent_act (h.tag.times r),i.rent_act e]
    by_contra! lt
    obtain ⟨x,hx,kx⟩ := exists_between lt
    lift x to ℝ using (bot_lt_of_lt hx).ne'
    have xt : t < -x := by linarith [WithBot.coe_lt_coe.mp kx]
    have := i.price e h.tag (ht.trans_lt xt) (l _ xt)
    rw [neg_neg] at this
    exact hx.not_ge this

private lemma carries_zero' (h : MB i.speed 0 M) (e : Eligible i.speed M) :
    Carries 0 0 (i.rent M) := by
  rw [← zero_smul ℝ Pole.H] at h
  obtain ⟨a,d,s,l⟩ := exists_dyad_lead h le_rfl
  have := i.rent_iso_den d r
  obtain ⟨u,v⟩ := i.carries_row le_rfl e d s l
  rw [Shift.map_zero] at u v
  have := v.comp (carries_inv u rfl)
  rwa [IsIso.inv_inv,assoc,IsIso.inv_hom_id,comp_id] at this

private lemma clear (f : GenHom (i.obj r) (i.obj r))
    (he : ∀ {M : Family F r}, MB i.speed (t • Pole.H) M → Eligible i.speed M →
      Carries (i.dyadCoin t) 0 (i.rent M ≫ f))
    (h : MB i.speed (t • Pole.H) M) :
    Carries (i.dyadCoin t) 0 (i.rent M ≫ f) := by
  obtain ⟨d,s,w,e⟩ := h.small
  have := i.rent_iso_den w r
  have g := he (by simpa using (s.times r).mul h) e
  have k := carries_inv (i.carries_zero' (s.times r) (w.tag.times r)) rfl
  rw [i.rent_mul (s.times r).paid h.paid,i.rent_act (w.tag.times r),assoc,
    i.act_times_comm w.tag,← i.rent_act (w.tag.times r)] at g
  simpa using g.comp k

lemma carries_zero (h : MB i.speed 0 M) : Carries 0 0 (i.rent M) := by
  rw [← zero_smul ℝ Pole.H] at h
  simpa using i.clear (𝟙 _) (fun h e => by
    rw [zero_smul] at h
    simpa using i.carries_zero' h e) h

private lemma carries_arch (ht : 0 ≤ t) (h : MB i.speed (t • Pole.H) M)
    (k : SB i.speed (-(t • Pole.H - t • dyad)) b) :
    Carries (i.dyadCoin t) 0 (i.rent M ≫ i.rent (times r b)) := by
  refine i.clear _ ?_ h
  intro N g e
  obtain ⟨a,d,s,l⟩ := exists_dyad_lead g ht
  have := i.rent_iso_den d r
  have w := (i.carries_row ht e d s l).2
  have c := (k.times r).mul (s.times r)
  rw [neg_add_cancel] at c
  have := w.comp (i.carries_zero c)
  rwa [i.rent_mul (k.times r).paid (s.times r).paid, assoc, IsIso.inv_hom_id_assoc] at this

lemma carries_dyad (ht : 0 ≤ t) (h : MB i.speed (t • dyad) M) :
    Carries (i.dyadCoin t) 0 (i.rent M) := by
  have v : (t • Pole.H - t • dyad).Valid F :=
    (Pole.Valid.H.smul t).sub (eff_dyad.valid.smul t)
  obtain ⟨a,b,k,_⟩ := exists_balanced i.speed v (by simp)
  have m := (k.fore.times r).mul h
  rw [sub_add_cancel] at m
  have := i.carries_arch ht m k.back
  rwa [i.rent_mul (k.fore.times r).paid h.paid,assoc,(k.rent_cancel i r).2,comp_id] at this

lemma carries_change {s : ℝ} (hs : 0 ≤ s)
    (h : MB i.speed (t • dyad - s • dyad) M) :
    Carries (i.dyadCoin t) (i.dyadCoin s) (i.rent M) := by
  rcases le_or_gt s t with le | lt
  · rw [← sub_smul] at h
    have := (Carries.shift_iff (i.dyadCoin s)).mpr (i.carries_dyad (by linarith) h)
    rwa [zero_add,← Shift.map_add _ (by linarith) hs,sub_add_cancel] at this
  · rw [i.rent_congr h.paid (N := 0) (h.vanish (by simpa)), i.rent_zero]
    exact Carries.zero

end Input

end BSD.H.Mat

end OAI.NumberTheory.BirchSwinnertonDyer
