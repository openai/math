module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Tag
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Rational
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Spokes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Results

/-!
# Vertical integrality at tags
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open Auto

open E

variable {q : Nat.Primes} {U V : Level}

lemma normal_of_int [U.compact.Normal] (k : Khat) :
    includeG k ∈ Subgroup.normalizer U.sub :=
  U.top_le_normalizer (by rw [Level.sub_top]; exact ⟨_,rfl⟩)

lemma tag_mul_right [U.compact.Normal] {k l : Khat}
    (e : tag q U k = tag q U l) (g : Khat) :
    tag q U (k*g) = tag q U (l*g) :=
  Widget.ext (fun f => by rw [←tag_deck (normal_of_int g),e,tag_deck])

def cuspStab (q : Nat.Primes) (U : Level) [U.compact.Normal] : Subgroup Khat where
  carrier := {k | tag q U k = tag q U 1}
  one_mem' := rfl
  mul_mem' {k l} hk hl := (tag_mul_right hk l).trans (by rw [one_mul]; exact hl)
  inv_mem' {k} hk := by
    change tag q U k⁻¹ = tag q U 1
    simpa using (tag_mul_right hk k⁻¹).symm

section

variable [U.compact.Normal]

lemma compact_stabilizes : U.compact ≤ cuspStab q U := by
  intro k hk
  exact Eq.symm (tag_same (by rw [map_one,inv_one,one_mul]; exact hk))

lemma cuspStab_mono [V.compact.Normal] (h : U ≤ V) : cuspStab q U ≤ cuspStab q V := by
  intro k hk
  change tag q U k = tag q U 1 at hk
  exact Widget.ext fun f => by rw [←tag_pull h,hk,tag_pull]

lemma upper_int_stabilizes (b : ℤ) : Khat.upper b ∈ cuspStab q U := by
  obtain ⟨n,w⟩ := Width.common U
  have hn := (w 1).pos
  have : NeZero n := ⟨hn.ne'⟩
  have pow : (spin n b : ℂ) ^ n = 1 := by
    simpa using spin_pow 1 n one_pos (b := b) (by simp)
  have r : ‖atPlace q (spin n b)‖ = 1 := by
    apply pow_left_inj₀ (norm_nonneg _) zero_le_one hn.ne' |>.mp
    rw [← norm_pow, ← map_pow,pow,map_one,norm_one,one_pow]
  refine Widget.ext fun f => ?_
  rw [tag_apply (w _),tag_apply (w _),
    ← DiskFrac.norm_rotate _ r ((w 1).disk q f)]
  congr 1
  apply Width.equal_disk
  rw [show includeG (Khat.upper b) = ratG (GQ.upper b) * includeG 1 by
      rw [map_one,mul_one,rat_upper_int],eval_rat,GQ.inv_upper,GF.F.mer_slash,
      DiskFrac.complexLaur_rotate]
  exact ((w 1).disk_q q f).upper _

lemma upper_stabilizes (x : Rhat) : Khat.upper x ∈ cuspStab q U := by
  obtain ⟨n,hn,h⟩ := U.exists_principal_le
  have : NeZero n := ⟨hn⟩
  let b : ℤ := (Rhat.reduce n x).val
  rw [← (cuspStab q U).mul_mem_cancel_left
      ((cuspStab q U).inv_mem (upper_int_stabilizes b))]
  apply compact_stabilizes
  apply Level.compact_mono h
  simp [Level.mem_principal,b,← GL2.upper_add]

lemma upper_here (l : Nat.Primes) (x : ℤ_[l]) :
    hereHat l (GL2.upper x) ∈ cuspStab q U := by
  have e : hereHat l (GL2.upper x) = Khat.upper (Pi.single l x) := by
    funext p
    rcases eq_or_ne p l with rfl|h <;> simp [*]
  rw [e]
  exact upper_stabilizes _

/-- Stabilizers of the standard tags surject (mod the smaller curve's deck kernel). -/
lemma cuspStab_lift [V.compact.Normal] (h : U ≤ V) {k : Khat} (hk : k ∈ cuspStab q V) :
    ∃ g ∈ V.compact, g * k ∈ cuspStab q U := by
  have hn : V.sub ≤ Subgroup.normalizer U.sub :=
    (Level.sub_mono le_top).trans U.top_le_normalizer
  have hi : tag q V k⁻¹ = tag q V 1 := (cuspStab q V).inv_mem hk
  obtain ⟨a,ha,e⟩ := widget_deck h hn (tag q U k⁻¹) (tag q U 1)
    (fun f => by rw [tag_pull,tag_pull,hi])
  obtain ⟨g,rfl⟩ := V.le_range ha
  have eq : tag q U (1*g) = tag q U k⁻¹ :=
    Widget.ext fun f => by rw [←e,←tag_deck (hn ha)]; rfl
  refine ⟨g,ha, ?_⟩
  change tag q U (g*k) = tag q U 1
  simpa using tag_mul_right eq k

end

lemma cuspStab_good (s : Stage q) {k : Khat} (hk : k.det = 1) :
    k ∈ cuspStab q s.G := by
  refine Widget.ext fun f => ?_
  simpa only [tag_deck, one_mul] using
    pins_good s.good hk (s.normalG k) _ (tag_gauss _ _ 1) f

private lemma det_here {l : Nat.Primes} {g : GL2 ℤ_[l]} (hg : g.det = 1) :
    (hereHat l g).det = 1 := by
  funext p
  rcases eq_or_ne p l with rfl|h <;> simp [*]

section

variable [U.compact.Normal]

lemma project_away {l : Nat.Primes} (hl : l ≠ q) (g : GL2 ℤ_[l]) (hg : g.det = 1) :
    ∃ k ∈ cuspStab q U, k l = g := by
  obtain ⟨s,hs⟩ := Stage.cofinal (U := U.update q ⊤) (q := q) (by simp)
  have le : s.G l ≤ U l := by simpa [hl] using hs l
  obtain ⟨n,hn,h⟩ := (U ⊓ s.G).exists_principal_le
  have : NeZero n := ⟨hn⟩
  obtain ⟨a,ha,k⟩ := cuspStab_lift (h.trans inf_le_right) (cuspStab_good s (det_here hg))
  have hj : hereHat l (a l) ∈ cuspStab q U := by
    apply compact_stabilizes
    rw [hereHat_mem]
    exact le (Level.mem_compact.mp ha l)
  refine ⟨_,(cuspStab q U).mul_mem ((cuspStab q U).inv_mem hj)
    (cuspStab_mono (h.trans inf_le_left) k), by simp⟩

lemma here_away {l : Nat.Primes} (hl : l ≠ q) (g : GL2 ℤ_[l]) (hg : g.det = 1) :
    hereHat l g ∈ cuspStab q U := by
  refine GL2.mem_of_unipotents (U := (cuspStab q U).comap (hereHat l))
    (upper_here l) ?_ g hg
  obtain ⟨k,hk,e⟩ := project_away (U := U) hl
    (GL2.swap * GL2.diag (-1) 1) (by simp)
  intro x
  change hereHat l (GL2.lower x) ∈ cuspStab q U
  rw [← (cuspStab q U).mul_mem_cancel_right hk]
  have eq : hereHat l (GL2.lower x) * k =
      k * hereHat l (GL2.upper (-x)) := by
    funext p
    rcases eq_or_ne p l with rfl|hp
    · rw [Pi.mul_apply,Pi.mul_apply,hereHat_self,hereHat_self,e]
      symm
      rw [mul_assoc,GL2.diag_upper,← mul_assoc,GL2.swap_upper,mul_assoc]
      simp
    · simp [hp]
  rw [eq]
  exact (cuspStab q U).mul_mem hk (upper_here _ _)

private lemma stabilize_except {k : Khat} {S : Set Nat.Primes} (hs : S.Finite)
    (h : ∀ l, k l ∈ (U l).sub ∨ (l ∈ S ∧ l ≠ q ∧ (k l).det = 1)) :
    k ∈ cuspStab q U := by
  induction S, hs using Set.Finite.induction_on generalizing k with
  | empty => exact compact_stabilizes (Level.mem_compact.mpr (by simpa using h))
  | @insert l S _ _ ih =>
    have a : hereHat l (k l) ∈ cuspStab q U := by
      rcases h l with hl|⟨_,ne,hd⟩
      · exact compact_stabilizes (by simpa)
      · exact here_away ne _ hd
    rw [← (cuspStab q U).mul_mem_cancel_left ((cuspStab q U).inv_mem a)]
    apply ih
    intro p
    rcases eq_or_ne p l with rfl|hp
    · simp
    · simpa [hp] using h p

lemma stabilize {k : Khat} (hd : k.det = 1) (hq : k q ∈ (U q).sub) :
    k ∈ cuspStab q U := by
  have hs : {l | U l ≠ ⊤}.Finite := U.full
  apply stabilize_except hs
  intro l
  rcases eq_or_ne l q with rfl|ne
  · exact Or.inl hq
  rcases eq_or_ne (U l) ⊤ with e|e
  · simp [e]
  · exact Or.inr ⟨e, ne, congrFun hd l⟩

end

open GF CongruenceSubgroup
open scoped MatrixGroups LaurentSeries

/-! ## Bounds with arbitrary embedding -/

open Cardinal in
lemma cover_embedding (i : ℂ →+* Cp q) {S : Set ℂ} (hs : S.Countable) :
    ∃ σ : ℂ ≃+* ℂ, ∀ z ∈ S, atPlace q (σ z) = i z := by
  let L := IntermediateField.adjoin ℚ S
  have : Countable L := mk_le_aleph0_iff.mp
    ((IntermediateField.cardinalMk_adjoin_le ℚ S).trans
      (max_le (max_le (by simp) (mk_le_aleph0_iff.mpr hs)) le_rfl))
  let ι := algebraMap L ℂ
  obtain ⟨σ,e⟩ := exists_complex_equiv_ext ι
    ((atPlace q).symm.toRingHom.comp (i.comp ι)) ι.injective (RingHom.injective _)
  refine ⟨σ, fun z hz => ?_⟩
  apply (atPlace q).symm.injective
  rw [RingEquiv.symm_apply_apply]
  exact e ⟨z,IntermediateField.subset_adjoin _ _ hz⟩

lemma tag_disk {k : Khat} {f : E U} {d : ℕ} {z : DiskFrac q}
    (h : (eval (includeG k) f).mer.HasQ d (DiskFrac.complexLaur z)) :
    tag q U k f = ‖z‖ := by
  obtain ⟨n,w⟩ := Width.common U
  have : NeZero n := ⟨(w k).pos.ne'⟩
  have : NeZero d := ⟨h.pos.ne'⟩
  rw [tag_apply (w k), ←DiskFrac.norm_dilate d, ←DiskFrac.norm_dilate n z]
  congr 1
  apply DiskFrac.complexLaur_injective
  rw [DiskFrac.complexLaur_dilate, DiskFrac.complexLaur_dilate]
  exact expansions ((w k).disk_q q f) h

variable {f : GF.F} {d : ℕ} {s : ℂ⸨X⸩}

lemma bound_tag (hf : f.Hol) (hs : f.mer.HasQ d s)
    (i : ℂ →+* Cp q) (σ : ℂ ≃+* ℂ) (e : ∀ n, atPlace q (σ (s.coeff n)) = i (s.coeff n))
    {k : Khat} {g : E U} (hg : eval (includeG k) g = f) (r : ℝ) :
    (∀ n, ‖i (s.coeff n)‖ ≤ r) ↔ tag q U ((D σ)⁻¹*k) (gal U σ g) ≤ r := by
  have h := GF.F.q_gal σ hs
  have t := tidy_q q (hf.gal σ) h
  obtain ⟨z,hz⟩ := t.frac
  rw [←hz] at t h
  rw [tag_disk (z := z) (d := d)
      (by rw [eval_gal_int,mul_inv_cancel_left,hg]; exact h),
      DiskFrac.norm_le_tidy t,hz]
  simp only [GF.coeffMap_coeff,e]

lemma tag_gamma {N : ℕ} [NeZero N] (k : Khat)
    {γ : SL(2,ℤ)} (hγ : γ ∈ Γ(q.val ^ N.factorization q.val)) :
    tag q (Level.principal N) (k * (Khat.int γ)⁻¹) =
    tag q (Level.principal N) k := by
  have a := (Level.int_mem_principal _ _).mpr hγ
  rw [rat_int] at a
  change Khat.int γ ∈ (Level.principal _).compact at a
  have b := Level.mem_compact.mp a q
  rw [Level.principal_apply, LocalLevel.mem_ball,Nat.factorization_pow,
      Finsupp.smul_apply, q.prop.factorization_self,smul_eq_mul,mul_one] at b
  have ht : k * (Khat.int γ)⁻¹ * k⁻¹ ∈ cuspStab q (Level.principal N) :=
    stabilize (by simp) (by rw [Level.principal_apply,LocalLevel.mem_ball]; simp [b])
  change tag _ _ _ = tag _ _ _ at ht
  simpa using tag_mul_right ht k

theorem bounded (hf : f.Hol) (hs : f.mer.HasQ d s) (i : ℂ →+* Cp q) :
    ∃ C : ℝ, ∀ n, ‖i (s.coeff n)‖ ≤ C := by
  obtain ⟨σ,e⟩ := cover_embedding i (Set.countable_range s.coeff)
  obtain ⟨N,hN,hl⟩ := f.level
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨g,hg,_⟩ := realize hl
  exact ⟨_,(bound_tag hf hs i σ (fun n => e _ ⟨n,rfl⟩) hg _).mpr le_rfl⟩

theorem transfer_bound (hf : f.Hol) (hs : f.mer.HasQ d s) (i : ℂ →+* Cp q)
    {r : ℝ} (h : ∀ n, ‖i (s.coeff n)‖ ≤ r)
    {N : ℕ} (hN : N ≠ 0) (hl : f.Level N)
    {γ : SL(2,ℤ)} (hγ : γ ∈ Γ(q.val ^ N.factorization q.val))
    {d' : ℕ} {s' : ℂ⸨X⸩} (hs' : (GF.F.slash (GQ.int γ) f).mer.HasQ d' s') :
    ∀ n, ‖i (s'.coeff n)‖ ≤ r := by
  obtain ⟨σ,e⟩ := cover_embedding i
    ((Set.countable_range s.coeff).union (Set.countable_range s'.coeff))
  have : NeZero N := ⟨hN⟩
  obtain ⟨g,hg,_⟩ := realize hl
  have e' : eval (includeG ((Khat.int γ)⁻¹)) g = GF.F.slash (GQ.int γ) f := by
    rw [←hg,eval_slash,mul_one]
  rw [bound_tag (hf.slash _) hs' i σ (fun n => e _ (Or.inr ⟨n,rfl⟩)) e', tag_gamma _ hγ]
  simpa only [mul_one] using
    (bound_tag hf hs i σ (fun n => e _ (Or.inl ⟨n,rfl⟩)) hg _).mp h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
