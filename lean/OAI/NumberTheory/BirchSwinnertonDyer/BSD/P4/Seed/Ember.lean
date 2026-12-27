module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Briar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Unison

/-!
# Clearing Teichmüller denominators
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Category P2 P3 SharedCat Common.Hodge
open scoped NNRat

section
variable {C D : Type*} [Category* C] [Category* D]

def Fuel {X Y : C} (a : X ⟶ X) (b : Y ⟶ Y) (t : X ⟶ Y) : Prop :=
  ∃ r, a ≫ r = t ∧ r ≫ b = t

namespace Fuel

variable {X Y : C} {a : X ⟶ X} {b : Y ⟶ Y} {t : X ⟶ Y}

lemma map (h : Fuel a b t) (F : C ⥤ D) :
    Fuel (F.map a) (F.map b) (F.map t) := by
  obtain ⟨r,h,k⟩ := h
  exact ⟨F.map r,by rw [← F.map_comp,h],by rw [← F.map_comp,k]⟩

lemma of_map (F : C ⥤ D) [F.Full] [F.Faithful] (h : Fuel (F.map a) (F.map b) (F.map t)) :
    Fuel a b t := by
  obtain ⟨r,h,k⟩ := h
  exact ⟨F.preimage r,F.map_injective (by simpa), F.map_injective (by simpa)⟩

lemma of_iso {X' Y' : C} {a' : X' ⟶ X'} {b' : Y' ⟶ Y'} {t' : X' ⟶ Y'}
    (u : X ⟶ X') (v : Y ⟶ Y') [IsIso v]
    (hu : a ≫ u = u ≫ a') (hv : b ≫ v = v ≫ b')
    (ht : t ≫ v = u ≫ t') (h : Fuel a' b' t') :
    Fuel a b t := by
  obtain ⟨r,h,k⟩ := h
  refine ⟨(u ≫ r) ≫ inv v,?_,?_⟩
  · rw [← assoc,IsIso.comp_inv_eq,← assoc,hu,assoc,h,ht]
  · rw [← cancel_mono v,assoc,hv,assoc,IsIso.inv_hom_id_assoc,assoc,k,ht]

end Fuel

variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {X : T ⥤ C} {a : Cut T}

lemma ignite (f : Sat X X (-a.val)) [IsIso f.asNat] {s t} (le : s ≤ t)
    (fee : s + a.val ≤ t) :
    Fuel (f.app s s (by simpa using a.2)) (f.app t t (by simpa using a.2)) (X.go le) := by
  have : IsIso (f.app t _ le_rfl) := by change IsIso (f.asNat.app t); infer_instance
  have m : s ≤ t + -a.val := by rwa [← sub_eq_add_neg, le_sub_iff_add_le]
  refine ⟨X.go m ≫ inv (f.app t _ le_rfl),?_,?_⟩
  · rw [← assoc,IsIso.comp_inv_eq, CategoryTheory.Functor.go, CategoryTheory.Functor.go,f.post,f.pre]
  · have q : t + -a.val ≤ t := by simpa using a.2
    rw [assoc,← f.post (x := t) le_rfl (homOfLE q),IsIso.inv_hom_id_assoc]
    exact X.go_go ..

end

variable {p : Nat.Primes}

/-- The loss bound for a tilt power. -/
def scorch (p : Nat.Primes) (r : ℚ≥0) := (r : ℝ) * Phase.period p


lemma scorch_nonneg (p) (r) : 0 ≤ scorch p r :=
  mul_nonneg (by positivity) (Phase.period_pos p).le

variable {R : Realization} [R.World]
variable {r : ℚ≥0} {D : Mist p}

/-- A modifier with the duration of a tilt power everywhere. -/
def Kindle (D : Mist p) (r : ℚ≥0) : Prop :=
  ∀ {R : Realization} [R.World] (w : Loom R p) (n : ℕ),
    Patch.NatDuration (w.humid n D) (STw.exp p () r)

namespace Loom
variable (w : Loom R p) (n : ℕ)

lemma lit_fuel (fire : Kindle D r)
    {A B : Pole} (le : A ≤ B)
    (fee : τ p A + (STw.exp p () r).1 ≤ τ p B) :
    Fuel ((w.pick n A).map (w.humid n D)) ((w.pick n B).map (w.humid n D)) (w.litUp n le) := by
  obtain ⟨g,h,e⟩ := fire w n
  rw [← e]
  exact (ignite g ((τ p).monotone le) fee).map (sections _ _)

lemma helm_fuel (fire : Kindle D r)
    {s t} (u : scorch p r ≤ s - t) :
    Fuel (w.helm n s D) (w.helm n t D) ((R.eye p n).map (w.pipe s t)) := by
  let a := scorch p r • Pole.atBase (.finite p)
  have hp := scorch_nonneg p r
  have le : t ≤ s := by linarith
  have h : Allows p a s t := by
    intro y hy
    simpa [a,Pole.atBase_inl,hy] using u
  obtain ⟨A,B,i,j,f⟩ := w.wind_fit h
  have v := (le_add_of_nonneg_right (smul_nonneg hp (Pole.atBase_nonneg _))).trans f

  have exp : (STw.exp p () r).1 ≤ τ p a := by
    have z := STw.exp_le_width p (i := ()) (x := r) (d := ⟨_,hp⟩) (by exact le_rfl)
    change (STw.exp p () r).1 ≤ (STw.width p () ⟨_,hp⟩).1 at z
    rw [STw.coe_width_ofTT] at z
    exact z
  suffices Fuel (w.tap n s D) (w.tap n t D) (w.pipeP n s t) from
    this.map (w.table n).read
  have := w.iso_flash n j
  exact Fuel.of_map (w.rep n) (Fuel.of_iso _ _ (w.tap_flash n i D) (w.tap_flash n j D)
    (w.pipeP_flash n le i j v)
    (w.lit_fuel n fire v ((add_le_add_right exp _).trans (cast_fee p f))))

end Loom


namespace Twig

open Wide.Band

variable (T : Twig R p) (n : ℕ)

lemma burns_sap (fire : Kindle D r) :
    Burns (T.sap n D) (scorch p r) where
  nn := scorch_nonneg p r
  fits := T.fits_sap n D
  split k _ _ h := ⟨_,(T.branch n).crop_comp_id (Set.Ico_subset_Ico le_rfl h)⟩
  trial {k l i j} hk hl u v := by
    rcases le_total k l with h | h
    · obtain ⟨d,hd,rfl⟩ := exists_nonneg_add_of_le h
      have : j = i+d := by linarith
      subst j
      obtain ⟨_,_,a⟩ := T.acts_sap n hd k D
      obtain ⟨_,_,b⟩ := T.acts_sap n hd i D
      obtain ⟨_,x,y⟩ := (T.w hd).helm_fuel n fire u.ge
      rw [a,b]
      exact ⟨⟨_,y⟩,⟨_,x⟩⟩
    · have z := (T.grove n).empty h
      exact ⟨⟨0,z.eq_of_src ..⟩,⟨0,z.eq_of_src ..⟩⟩


lemma light_sap (fire : Kindle D r) :
    IsUnit (T.sap n D) ∧ Loss (Ring.inverse (M₀ := End _) (T.sap n D)) (scorch p r) := by
  obtain ⟨g,h,a,b⟩ := (T.burns_sap n fire).burns
  let u : (End (T.grove n))ˣ := ⟨_,g,b,a⟩
  refine ⟨⟨u,rfl⟩,?_⟩
  change Loss (Ring.inverse (M₀ := End _) (u : End (T.grove n))) _
  rw [Ring.inverse_unit]
  exact h

lemma unit_sap (fire : Kindle D r) : IsUnit (T.sap n D) :=
  (T.light_sap n fire).1

lemma commute_sap (x y) : Commute (T.sap n x) (T.sap n y) :=
  (Commute.all _ _).map _

/-- Laurent action with given numerator and denominator. -/
def frac (x D : Mist p) : End (T.grove n) :=
  Ring.inverse (T.sap n D) * T.sap n x

lemma loss_frac (fire : Kindle D r) (x) : Loss (T.frac n x D) (scorch p r) := by
  simpa only [add_zero, frac] using (T.light_sap n fire).2.mul (T.loss_sap n x)

lemma mul_frac (fire : Kindle D r) (x) :
    T.sap n D * T.frac n x D = T.sap n x := by
  rw [frac,← mul_assoc,Ring.mul_inverse_cancel _ (T.unit_sap n fire),one_mul]

lemma frac_mul (fire : Kindle D r) (x) :
    T.frac n x D * T.sap n D = T.sap n x := by
  rw [frac,mul_assoc,T.commute_sap n x D |>.eq,
    ← mul_assoc,Ring.inverse_mul_cancel _ (T.unit_sap n fire),one_mul]


lemma through_frac (fire : Kindle D r) {f : End (T.grove n)}
    (h : ∀ b, Commute f (T.sap n b)) (x) : Commute f (T.frac n x D) := by
  apply (T.unit_sap n fire).mul_left_inj.mp
  rw [mul_assoc,T.frac_mul n fire,mul_assoc,(h D).eq,← mul_assoc,T.frac_mul n fire]
  exact h x

variable {n} {m : ℕ}

lemma shed_frac (fire : Kindle D r) (le : m ≤ n) (x) :
    T.frac n x D ≫ T.shed le = T.shed le ≫ T.frac m x D := by
  have : Mono (T.sap m D) := by
    obtain ⟨g,_,a,b⟩ := (T.burns_sap m fire).burns
    have : IsIso (T.sap m D) := ⟨g,a,b⟩
    infer_instance
  apply (cancel_mono (T.sap m D)).mp
  have f j : T.frac j x D ≫ T.sap j D = T.sap j x := T.mul_frac j fire x
  rw [assoc,assoc,f,← T.shed_sap,← assoc,f,T.shed_sap]

end Twig


open _root_.MeasureTheory MeasureTheory Filter

lemma kindle (h : ∀ θ, ∃ g : Gp p, D θ = g • AInf.zPow p r) : Kindle D r := by
  let b := D.map AInf.red
  have hw (θ) : AInf.teich (b θ) = D θ ∧ Tilt.v (b θ).val = (r : ℝ) := by
    obtain ⟨g,hg⟩ := h θ
    dsimp [b]
    rw [hg,AInf.zPow,← AInf.teich_smul,AInf.red_teich]
    refine ⟨rfl,Eq.trans ?_ (v_pFlatPow p r)⟩
    rw [TiltInt.coe_smul]
    exact (valp_eq_valp_iff p).mpr ((isometry_smul _ g).norm_map_of_map_zero (smul_zero _) _)
  have hn (θ) : b θ ≠ 0 := fun e => by simpa [e] using (hw θ).2
  have hx : (Duration.valuationCut b).val = Duration.exponent p (r : NNReal) := by
    refine Lp.ext ((Duration.valuationCut_ae b).trans (EventuallyEq.trans ?_
      (Duration.exponent_ae _ _).symm))
    exact Eventually.of_forall fun θ => by
      dsimp
      rw [Duration.exponentOf, (hw θ).2]
      rfl
  have hc : STw.dur () (Duration.valuationCut b) = STw.exp p () r :=
    congrArg (STw.dur ()) (Subtype.ext hx)
  intro R _ w n
  have t := (w.table n).teich_duration_slot 1 () b hn ((w.moored n).live 1)
  have eq : b.map (WInt.teich p n) = Mist.red p n D := by
    ext θ
    rw [SimpleFunc.map_apply,Mist.red_apply,← (hw θ).1,WInt.map_teich]
  rw [hc,eq] at t
  exact t



namespace Twig
open Wide.Band
variable (T : Twig R p)

lemma hear_through {k : ℕ} {K : Skin p} {I : NonemptyInterval ℝ} {b z}
    (fire : Kindle D r)
    {a} {c : ℝ} {f : R.OSat T.dir a} (pay : Pays p a c) (ha : 0 ≤ a) (hc : scorch p r ≤ c)
    (hf : (R.ops T.dir).Plays (PGood p) f.motion I z)
    (onK : On K k I) (chime : Chime K k b D z)
    {s t d} (hd : 0 ≤ d) (big : d + scorch p r ≤ Phase.period p * p.val^k / p.val)
    (u : c ≤ s - t) :
    Acts (T.frac 1 (coin K * b) D)
      (show (T.grove 1).B s (s+d) ⟶ (T.grove 1).B t (t+d) from
        (T.w hd).scan 1 s t f ≫ (T.w hd).helm 1 t (coin K)) := by
  have hp := scorch_nonneg p r
  have hl : t ≤ s := by linarith
  have h : 0 ≤ d + scorch p r := by linarith
  have eq := (T.w h).helm_chime (pay.allows u) ha hl hf big onK chime
  let m := coin K
  let F := T.sweep 1 f pay
  let g := T.sap 1
  have base :
      Hom.Allows (g (m*D) * F - g (m*b)) s (t + (d + scorch p r)) :=
    (((T.acts_sap 1 h t (m*D)).mul (T.acts_sweep_w 1 h f pay u)).match_iff
      ((T.acts_sap 1 h t (m*b)).pre hl (by gcongr))).mp eq

  have e :
      Hom.Allows (g m * F - T.frac 1 (m*b) D) s (t+d) := by
    have e' : Hom.Allows
        (Ring.inverse (g D) * (g (m*D) * F - g (m*b))) s (t+d) :=
      base.comp ((T.light_sap 1 fire).2 (by linarith))
    rw [mul_sub,mul_comm m D,map_mul,mul_assoc (g D),← mul_assoc,
      Ring.inverse_mul_cancel _ (T.unit_sap 1 fire),one_mul] at e'
    exact e'
  have out := (T.loss_frac 1 fire (m*b)).acts (hc.trans u) (show scorch p r ≤ s+d-(t+d) by linarith)
  rw [(((T.acts_sap 1 hd t m).mul (T.acts_sweep_w 1 hd f pay u)).match_iff out).mpr e]
  exact out

end Twig
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed
