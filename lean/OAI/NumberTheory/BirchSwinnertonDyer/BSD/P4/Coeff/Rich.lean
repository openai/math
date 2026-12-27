module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Voucher
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Promotion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CoeffGeo
public import OAI.NumberTheory.BirchSwinnertonDyer.Sum
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.North
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Polaris.Cart.CartImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Tickets
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Travel.Postmark
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.HighOn.Activation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Admit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.VoucherAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RealizationGm


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Common TruncPath CategoryTheory
open scoped _root_.Matrix Analytic Pointwise
variable {A B C : Coeff}

/-! ## If a parcel realizes an integral quotient, it realizes archFil -/

@[expose] public def Parcel.leak (w : Parcel A) : Submodule ℂ (A.ι → ℂ) :=
  (w.F (cx w.X w.b)).map (w.label.read ℂ)

/-- Integral and archimedean filtration-zero surjectivity. -/
@[expose] public def Parcel.Quotient (w : Parcel A) : Prop :=
  Function.Surjective w.label.z ∧ w.leak = A.archFil

private def attainable (V : Submodule ℂ (A.ι → ℂ)) : AddSubgroup (A.ι → ℤ) where
  carrier := {x | ∃ w : Parcel A, w.Into V ∧ w.value w.arc = x}
  add_mem' := by
    rintro _ _ ⟨w, h, rfl⟩ ⟨z, k, rfl⟩
    obtain ⟨p, v, hp, -⟩ := Polaris.Cart.exists_add h k
    exact ⟨p, hp, v⟩
  zero_mem' := by
    obtain ⟨p, h, hp⟩ := Ticket.zero (V := V) (p := 𝟙 A)
    exact ⟨p, h, by simpa using hp p.arc⟩
  neg_mem' := by
    rintro _ ⟨w, h, rfl⟩
    obtain ⟨p, hp, v, -⟩ := Parcel.exists_push h (W := V)
      (IsEquivariant.one A).neg.isKEquivariant (by intro x hx; simp [Matrix.neg_mulVec, hx])
    exact ⟨p, hp, by simpa [Matrix.neg_mulVec] using v⟩

public theorem Parcel.quotient {w : Parcel A} (h : w.Into A.archFil)
    (s : Function.Surjective w.label.z) : w.Quotient := by
  refine ⟨s, le_antisymm ?_ (Customs.archFil_le ?_)⟩
  · rintro _ ⟨x, hx, rfl⟩; exact h hx
  · intro v
    have hv : v ∈ attainable w.leak := by
      obtain ⟨x, rfl⟩ := s v
      induction x with
      | cls q => exact ⟨{w with arc := q}, fun x hx => ⟨x, hx, rfl⟩, rfl⟩
      | zero => rw [map_zero]; exact AddSubgroup.zero_mem _
      | add _ _ hp hq => rw [map_add]; exact add_mem hp hq
      | smul _ _ hx => rw [map_smul]; exact AddSubgroup.zsmul_mem _ hx _
    obtain ⟨z, hz, e⟩ := hv
    exact ⟨z, e, hz⟩

variable {d e : ℕ} {S T : Set (A.ι → ℤ)}

/-- Claimed range on genuine paths; controls depth and leak.
See `Gift.exists_distinct`: distinct endpoints possible. -/
@[expose] public def Gift (A : Coeff) (d : ℕ) (S : Set (A.ι → ℤ)) : Prop :=
  ∃ w : Parcel A, Set.range w.value = S ∧ w.Into A.archFil ∧ w.d = d

/-- A parcel giving a single-path presentation even of every vector. -/
@[expose] public def Rich (A : Coeff) (d : ℕ) : Prop :=
  A.Gift d Set.univ

namespace Gift

private lemma together (s : A.Gift d S) (t : A.Gift e T) :
    ∃ w : Parcel A, Set.range w.value = S + T ∧ w.Into A.archFil ∧
      w.d = d + e ∧ w.a ≠ w.b := by
  obtain ⟨r, rfl, hr, rfl⟩ := s
  obtain ⟨z, rfl, hz, rfl⟩ := t
  obtain ⟨w, -, hw, ran, dist, dep⟩ := Polaris.Cart.exists_add hr hz
  refine ⟨w, ?_, hw, dep, dist⟩
  rw [ran]
  ext; constructor
  · rintro ⟨⟨p, q⟩, rfl⟩; exact Set.add_mem_add (Set.mem_range_self _) (Set.mem_range_self _)
  · rintro ⟨_, ⟨p, rfl⟩, _, ⟨q, rfl⟩, rfl⟩; exact ⟨(p, q), rfl⟩

public lemma add (s : A.Gift d S) (t : A.Gift e T) : A.Gift (d+e) (S+T) := by
  obtain ⟨w, r, h, e, -⟩ := together s t
  exact ⟨w, r, h, e⟩

lemma nonempty (s : A.Gift d S) : S.Nonempty := by
  obtain ⟨w, rfl, -⟩ := s
  exact ⟨_, Set.mem_range_self w.arc⟩

private lemma via_push (w : Parcel A) {V} (h : w.Into V)
    {f} (hf : A.IsKEquivariant B f)
    (le : ∀ x ∈ V, f.castInt ℂ *ᵥ x ∈ B.archFil) :
    B.Gift w.d (f.mulVec '' Set.range w.value) := by
  obtain ⟨z, hz, -, e, dep⟩ := Parcel.exists_push_full h hf le
  exact ⟨z, e, hz, dep⟩

private lemma flat (v : A.ι → ℤ)
    (hg : ∀ (ℓ : Nat.Primes) (g : GalAbs ℚ), g ∈ gaussSub →
      A.actQ ℓ g *ᵥ (fun i => (v i : ℚ_[ℓ])) = fun i => (v i : ℚ_[ℓ]))
    (hv : (fun i => (v i : ℂ)) ∈ A.archFil) : A.Gift 0 {v} := by
  obtain ⟨z, hz, val, dep⟩ := Parcel.exists_flat_full v hg hv
  refine ⟨z, ?_, hz, dep⟩
  refine le_antisymm ?_ (Set.singleton_subset_iff.mpr ⟨z.arc, val _⟩)
  rintro _ ⟨p, rfl⟩; exact val p

public lemma push (s : A.Gift d S) {f} (hf : A.IsKEquivariant B f)
    (ha : A.IsPrimary) (hb : B.IsPrimary) : B.Gift d (f.mulVec '' S) := by
  obtain ⟨w, rfl, h, rfl⟩ := s
  exact via_push w h hf fun _ => hf.archFil ha hb

lemma zero : A.Gift 0 0 :=
  flat 0 (by intro ℓ g _; simp only [Pi.zero_apply, Int.cast_zero]; exact Matrix.mulVec_zero _) (by
    simp only [Pi.zero_apply, Int.cast_zero]; exact A.archFil.zero_mem)

public lemma exists_distinct (s : A.Gift d S) :
    ∃ w : Parcel A, Set.range w.value = S ∧ w.Into A.archFil ∧ w.d = d ∧ w.a ≠ w.b := by
  simpa using together s zero

lemma trivial (ht : A.KTrivial) (y : A.ι → ℤ) : A.Gift 0 {y} := by
  apply flat
  · intro ℓ g hg; rw [ht.actQ_one ℓ g hg, Matrix.one_mulVec]
  · have h : A.archFil = ⊤ := Primary.arch_top ⟨_, ht.isPrimary⟩ ht.drWeights
    rw [h]
    trivial

/-- In particular take L the projection of a marking with rank-one quotient. -/
public lemma marking {L : (A.ι → ℤ) →ₗ[ℤ] ℤ} (s : A.Gift d {x | L x = 1}) :
    ∃ w : Parcel A, w.Quotient ∧ Set.range w.value = {x | L x = 1} ∧
      (∀ x, L (w.label.z x) = aug x) ∧ w.d = d ∧ w.a ≠ w.b := by
  obtain ⟨w, r, h, dep, dist⟩ := s.exists_distinct
  have v (p) : L (w.value p) = 1 := r.le (Set.mem_range_self p)
  refine ⟨w, Parcel.quotient h ?_, r, ?_, dep, dist⟩
  · intro x
    obtain ⟨q, hq⟩ : x + (1 - L x) • w.value w.arc ∈ Set.range w.value := by
      rw [r, Set.mem_ofPred, map_add, map_smul, v, smul_eq_mul, mul_one]; abel
    refine ⟨cls _ _ q - (1 - L x) • cls _ _ w.arc, ?_⟩
    rw [map_sub, map_smul]; exact sub_eq_iff_eq_add.mpr hq
  · intro x
    induction x with
    | cls p => rw [aug_cls]; exact v p
    | _ => simp_all only [map_add, map_zero, map_smul]

end Gift

namespace Rich

lemma gift (s : A.Rich d) : A.Gift d Set.univ := s

public lemma of_ki (s : A.Rich d) (ha : A.IsPrimary) (hb : B.IsPrimary) (f : A.KIso B) :
    B.Rich d := by
  have h := s.gift.push f.isKEquivariant ha hb
  have hf : Function.Surjective f.matrix.val.mulVec := fun x => ⟨f.matrix.inv *ᵥ x, by simp⟩
  rwa [Set.image_univ, Set.range_eq_univ.mpr hf] at h

public lemma quotient (s : A.Rich d) :
    ∃ w : Parcel A, w.Quotient ∧ Function.Surjective w.value ∧ w.d = d ∧ w.a ≠ w.b := by
  obtain ⟨w, r, h, dep, dist⟩ := s.gift.exists_distinct
  have v := Set.range_eq_univ.mp r
  refine ⟨w, Parcel.quotient h ?_, v, dep, dist⟩
  intro x; obtain ⟨p, hp⟩ := v x
  exact ⟨cls _ _ p, hp⟩

public lemma sum (s : A.Rich d) (t : B.Rich e) (ha : A.IsPrimary) (hb : B.IsPrimary) :
    (A.sum B).Rich (d+e) := by
  have h := ha.sum hb
  have g := (s.gift.push (inl A B).isEquivariant.isKEquivariant ha h).add
    (t.gift.push (inr A B).isEquivariant.isKEquivariant hb h)
  rw [Set.image_univ, Set.image_univ] at g
  unfold Rich
  suffices Set.range (inl A B).matrix.mulVec + Set.range (inr A B).matrix.mulVec = Set.univ by rwa [← this]
  refine Set.eq_univ_of_forall fun x =>
    ⟨_, ⟨(fst A B).matrix *ᵥ x, rfl⟩, _, ⟨(snd A B).matrix *ᵥ x, rfl⟩, ?_⟩
  beta_reduce
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.add_mulVec,
    ← comp_matrix, ← comp_matrix, ← add_matrix,
    fst_inl_add_snd_inr, id_matrix, Matrix.one_mulVec]

/-! ## Extensions -/

variable {i : A ⟶ B} {p : B ⟶ C}

private lemma fill (s : A.Rich d) (ha : A.IsPrimary) (hb : B.IsPrimary)
    (spl : Matrix.Splitting i.matrix p.matrix)
    {U} (g : B.Gift e U) {v} (hg : ∀ x ∈ U, p.matrix *ᵥ x = v) :
    B.Gift (d+e) {x | p.matrix *ᵥ x = v} := by
  have h := (s.gift.push i.isEquivariant.isKEquivariant ha hb).add g
  rw [Set.image_univ] at h
  suffices Set.range i.matrix.mulVec + U = {x | p.matrix *ᵥ x = v} by rwa [← this]
  ext x
  rw [Set.mem_ofPred]
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, y, hy, rfl⟩
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, spl.zero,
      Matrix.zero_mulVec, zero_add, hg y hy]
  · intro hx
    obtain ⟨y, hy⟩ := g.nonempty
    exact ⟨x-y, (spl.exact_iff _).mp (by rw [Matrix.mulVec_sub, hx, hg y hy, sub_self]),
      y, hy, sub_add_cancel ..⟩

/-- Depth control for the split markings: same depth as for the kernel.
Here split even just after Gaussian restriction. -/
public theorem split (s : A.Rich d) (ha : A.IsPrimary) (hb : B.IsPrimary)
    (hc : C.KTrivial) (spl : Matrix.Splitting i.matrix p.matrix)
    (he : C.IsKEquivariant B spl.s) (v : C.ι → ℤ) :
    B.Gift d {x | p.matrix *ᵥ x = v} := by
  apply s.fill ha hb spl ((Gift.trivial hc v).push he hc.isPrimary hb)
  rintro _ ⟨_, rfl, rfl⟩; simp

/-- For all markings backed by a stamp. -/
public theorem stamp (s : A.Rich d) (ha : A.IsPrimary) (h : Stamp i p)
    (v : C.ι → ℤ) : ∃ e, B.Gift e {x | p.matrix *ᵥ x = v} := by
  obtain ⟨c⟩ := vouch_iff.mp h.vouch
  have hb := h.isPrimary ha
  have le : c.F ≤ B.archFil :=
    (Primary.arch_coupon ⟨A, ha⟩ ⟨B, hb⟩ ⟨C, h.isPrimary_right⟩ i p h.split h.kTrivial c).ge.trans'
      le_sup_left
  obtain ⟨w, hw, hv⟩ := c.ticket v
  have g : B.Gift w.d (Set.range w.value) := ⟨w, rfl, hw.mono le, rfl⟩
  refine ⟨_, s.fill ha hb h.split.some g ?_⟩
  rintro _ ⟨q, rfl⟩; exact hv q

/-! ## Depth control on kernels -/

public lemma semi (Y : GS ℚ) [Y.IsSplitSemiAV] : Y.cof.Rich 1 := by
  let M := Y.emptyMotive
  obtain ⟨D, -⟩ := Travel.has_post M (M.proj 0)
  obtain ⟨p, -⟩ := D.attained 0 rfl
  refine (show M.cof.Rich 1 from ⟨D.parcel p, ?_, ?_, rfl⟩)
  · refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨q, h⟩ := D.attained x (funext fun i => Fin.elim0 i)
    exact ⟨q, (D.label_cls q).trans h⟩
  · rw [M.archFil]
    intro x hx
    exact (D.per_label x).trans ((Travel.mem_shade ..).mp hx)

public lemma oneTate : tate.Rich 1 :=
  (semi (GS.Gm ℚ)).of_ki (GS.cof_primary _) isPrimary_tate (.ofIso GS.Gm.cofIso.symm)

private lemma twistVec (x : A.ι → ℤ) (n : ℤ) :
    A.tensorTateIso.hom.matrix *ᵥ (fun j => x j.1 * n) = n • x := by
  ext i
  change ∑ j : (A.tensor tate).ι, (1 : Matrix (A.tensor tate).ι _ ℤ) (i, ()) j * (x j.1 * n) = n * x i
  simp [Matrix.one_apply, mul_comm]

private lemma multiples (w : Parcel A) :
    ∃ S, A.twist.Gift (w.d+1) S ∧ ∀ p (n : ℤ), n • w.value p ∈ S := by
  obtain ⟨t, rt, ht, dt⟩ := oneTate.gift
  have ht' : t.Into ⊥ := ht.mono (Primary.arch_bot Primary.tate DRWeights.tate).le
  obtain ⟨z, -, hz, rz, -, dz⟩ := Polaris.Cart.exists_tensor w ht'
  have g := Gift.via_push z hz A.tensorTateIso.hom.isEquivariant.isKEquivariant (by simp)
  rw [dz, dt, rz] at g
  refine ⟨_, g, fun p n => ?_⟩
  obtain ⟨q, hq⟩ := Set.range_eq_univ.mp rt (fun _ => n)
  refine ⟨_, ⟨(p, q), rfl⟩, ?_⟩
  dsimp only
  rw [hq]; exact twistVec ..

public lemma twist (s : A.Rich d) : A.twist.Rich (d+1) := by
  obtain ⟨w, r, -, rfl⟩ := s.gift
  obtain ⟨S, g, h⟩ := multiples w
  unfold Rich
  suffices S = Set.univ by rwa [← this]
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨p, rfl⟩ := Set.range_eq_univ.mp r x
  simpa using h p 1

public lemma shift (s : A.Rich d) (n : ℕ) : (A.shift n).Rich (d+n) := by
  induction n with
  | zero => exact s
  | succ _ ih => exact ih.twist

/-! ## General stickers -/

private lemma many (ha : A.IsPrimary) (I : Finset A.ι) :
    ∃ d S, A.twist.Gift d S ∧ ∀ x : A.twist.ι → ℤ,
      ∑ i ∈ I, x i • (Pi.single i (1:ℤ) : A.twist.ι → ℤ) ∈ S := by
  induction I using Finset.induction_on with
  | empty => exact ⟨_, _, Gift.zero, by simp⟩
  | @insert i I hi ih =>
    obtain ⟨_, _, g, h⟩ := ih
    obtain ⟨w, hw, -⟩ := (Primary.candidate ⟨A, ha⟩).customs (Pi.single i 1)
    obtain ⟨_, f, k⟩ := multiples w
    refine ⟨_, _, f.add g, fun x => ?_⟩
    rw [Finset.sum_insert hi]
    refine Set.add_mem_add ?_ (h x)
    rw [← hw]
    exact k _ _

public lemma twist_primary (ha : A.IsPrimary) : ∃ d, A.twist.Rich d := by
  obtain ⟨d, S, g, h⟩ := many ha Finset.univ
  refine ⟨d, ?_⟩
  unfold Rich
  suffices S = Set.univ by rwa [← this]
  apply Set.eq_univ_of_forall
  intro x
  rw [show x = ∑ i, x i • (Pi.single i (1:ℤ) : A.twist.ι → ℤ) by
    ext; simp [Finset.sum_apply, Pi.single_apply]]
  exact h x

end Rich

public theorem Sticker.rich (h : A.Sticker) : ∃ d, A.Rich d := by
  have ha := h.isPrimary HighOn.enabled
  obtain ⟨B, _ | n, low, hn, ⟨f⟩⟩ := h
  · exact absurd hn (lt_irrefl _)
  have hb (m) := low.shift m HighOn.enabled
  obtain ⟨d, s⟩ := Rich.twist_primary (hb n)
  exact ⟨_, s.of_ki (hb (n+1)) ha (.ofIso f)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff
