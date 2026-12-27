module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Voucher
public import OAI.NumberTheory.BirchSwinnertonDyer.Sum
public import OAI.NumberTheory.BirchSwinnertonDyer.Matrix.MatrixSplitting
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Coefficient
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SemiAV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Parcel.Cart
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Travel.Postmark
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Symbol.Backed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RealizationGm

/-!
# Tickets and customs lemmas

Realizing coefficient vectors by individual parcels, with control of
the test leak into a given subspace. Sometimes we only specify the
image of the vector in a quotient, but also want the **whole label**
constant there on genuine paths; these are "tickets".

Uses the geometry in Cart and Travel. Includes proofs for API.

-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Common TruncPath
open scoped Analytic _root_.Matrix

variable {A B C : Coeff}
variable {V : Submodule ℂ (A.ι → ℂ)} {W : Submodule ℂ (B.ι → ℂ)}

lemma IsKEquivariant.p_adic {f : Matrix B.ι A.ι ℤ} (h : A.IsKEquivariant B f)
    (ℓ : Nat.Primes) (g : GalAbs ℚ) (hg : g ∈ gaussSub) :
    B.actQ ℓ g * f.castInt _ = f.castInt _ * A.actQ ℓ g := by
  have he : f.castInt ℚ_[ℓ] =
      (f.castInt ℤ_[ℓ]).map (algebraMap _ _) := by ext; simp
  rw [he, actQ_apply, actQ_apply, ← Matrix.map_mul, ← Matrix.map_mul, h ℓ g hg]

lemma KTrivial.actQ_one (h : A.KTrivial)
    (ℓ : Nat.Primes) (g : GalAbs ℚ) (hg : g ∈ gaussSub) :
    A.actQ ℓ g = 1 := by
  rw [actQ_apply, h ℓ g hg, Matrix.map_one _ (map_zero _) (map_one _)]

namespace Parcel
section

variable {X : Type} [TopologicalSpace X] {a b : X} {d : ℕ} {m n : Type}

lemma read_mul [Fintype m] {L : Label d a b m} {K : Label d a b n}
    {f : Matrix n m ℤ}
    (h : ∀ t, f *ᵥ L.z (cls ℤ d t) = K.z (cls ℤ d t))
    (R : Type*) [CommRing R] (x) :
    f.castInt R *ᵥ L.read R x = K.read R x := by
  induction x using P.inductionOn with
  | cls t =>
    rw [funext (L.read_cls R t), funext (K.read_cls R t), ← h]
    exact funext fun i => ((Int.castRingHom R).map_mulVec f _ i).symm
  | zero => simp
  | add _ _ ih jh => rw [map_add, map_add, Matrix.mulVec_add, ih, jh]
  | smul _ _ ih => rw [map_smul, map_smul, Matrix.mulVec_smul, ih]

@[expose] def flat (v : m → ℤ) : Label d a b m :=
  ⟨aug.smulRight v⟩

lemma flat_cls (v : m → ℤ) (t : Arc a b) :
    (flat v).z (cls ℤ d t) = v := by simp [flat]

lemma flat_read (v : m → ℤ) (R : Type*) [CommRing R] (x : P R d a b) :
    (flat v).read R x = aug x • (fun i => (v i : R)) := by
  induction x with
  | cls t => rw [funext ((flat v).read_cls R t), flat_cls, aug_cls, one_smul]
  | zero => simp
  | add _ _ ih jh => rw [map_add, ih, jh, map_add, add_smul]
  | smul _ _ ih => rw [map_smul, ih, map_smul, smul_assoc]
end

lemma project {w : Parcel A} {f : Matrix B.ι A.ι ℤ} {v : B.ι → ℤ}
    (h : ∀ t, f *ᵥ w.value t = v)
    (R : Type*) [CommRing R] (x) :
    f.castInt R *ᵥ w.label.read R x = aug x • (fun i => (v i : R)) :=
  (read_mul (fun t => (h t).trans (flat_cls (d:=w.d) v t).symm) R x).trans
    (flat_read v R x)

theorem exists_push_full {w : Parcel A} (hw : w.Into V) {f : Matrix B.ι A.ι ℤ}
    (hf : A.IsKEquivariant B f) (le : ∀ x ∈ V, f.castInt ℂ *ᵥ x ∈ W) :
    ∃ z : Parcel B, z.Into W ∧ z.value z.arc = f *ᵥ w.value w.arc ∧
      Set.range z.value = f.mulVec '' Set.range w.value ∧ z.d = w.d := by
  let K : Label w.d _ _ B.ι := ⟨f.toLin'.comp w.label.z⟩
  have h (t) : f *ᵥ w.label.z (cls ℤ _ t) = K.z (cls ℤ _ t) := rfl
  refine ⟨{ w with
    label := K
    gal := fun ℓ g hg x => by
      rw [← read_mul h, ← read_mul h, w.gal ℓ g hg, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, hf.p_adic ℓ g hg]}, ?_, rfl, Set.range_comp f.mulVec w.value, rfl⟩
  intro x hx
  change K.read ℂ x ∈ W
  rw [← read_mul h]
  exact le _ (hw hx)

theorem exists_push {w : Parcel A} (hw : w.Into V) {f : Matrix B.ι A.ι ℤ}
    (hf : A.IsKEquivariant B f) (le : ∀ x ∈ V, f.castInt ℂ *ᵥ x ∈ W) :
    ∃ z : Parcel B, z.Into W ∧ z.value z.arc = f *ᵥ w.value w.arc ∧
      ∀ t, ∃ t', z.value t = f *ᵥ w.value t' := by
  obtain ⟨z, hz, hv, e, -⟩ := exists_push_full hw hf le
  refine ⟨z, hz, hv, fun t => ?_⟩
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := e.le (Set.mem_range_self t)
  exact ⟨a, ha.symm⟩

theorem exists_flat_full (v : A.ι → ℤ)
    (hg : ∀ (ℓ : Nat.Primes) (g : GalAbs ℚ), g ∈ gaussSub →
      A.actQ ℓ g *ᵥ (fun i => (v i : ℚ_[ℓ])) = fun i => (v i : ℚ_[ℓ]))
    (hv : (fun i => (v i : ℂ)) ∈ V) :
    ∃ z : Parcel A, z.Into V ∧ (∀ t, z.value t = v) ∧ z.d = 0 := by
  obtain ⟨X, _, ⟨a⟩⟩ := Symbol.example_curve
  obtain ⟨p⟩ : Nonempty (RatArc X a a) := Symbol.rat_arc
  refine ⟨{
    X := X
    a := a
    b := a
    arc := p
    d := 0
    F := fun _ => ⊤
    good := goodFil_top ..
    label := flat v
    gal := fun ℓ g h x => by
      rw [flat_read, flat_read, Symbol.galQ_aug, Matrix.mulVec_smul, hg ℓ g h]},
    ?_, flat_cls v, rfl⟩
  intro x _
  change (flat v).read ℂ x ∈ V
  rw [flat_read]
  exact V.smul_mem _ hv

theorem exists_flat (v : A.ι → ℤ)
    (hg : ∀ (ℓ : Nat.Primes) (g : GalAbs ℚ), g ∈ gaussSub →
      A.actQ ℓ g *ᵥ (fun i => (v i : ℚ_[ℓ])) = fun i => (v i : ℚ_[ℓ]))
    (hv : (fun i => (v i : ℂ)) ∈ V) :
    ∃ z : Parcel A, z.Into V ∧ ∀ t, z.value t = v := by
  obtain ⟨z, hz, e, -⟩ := exists_flat_full v hg hv
  exact ⟨z, hz, e⟩

end Parcel

/-- Lift a quotient vector by parcel, constant on genuine paths in that quotient. -/
@[expose] def Ticket (V : Submodule ℂ (A.ι → ℂ)) (p : A ⟶ C) (y : C.ι → ℤ) : Prop :=
  ∃ w : Parcel A, w.Into V ∧ ∀ t, p.matrix *ᵥ w.value t = y

namespace Ticket
variable {p : A ⟶ C} {y y' : C.ι → ℤ}

lemma push (t : Ticket V p y) {f : Matrix B.ι A.ι ℤ}
    (hf : A.IsKEquivariant B f) (le : ∀ x ∈ V, f.castInt ℂ *ᵥ x ∈ W)
    {D : Coeff} {q : B ⟶ D} {z : D.ι → ℤ}
    (comm : ∀ v, p.matrix *ᵥ v = y → q.matrix *ᵥ (f *ᵥ v) = z) : Ticket W q z := by
  obtain ⟨_, hw, h⟩ := t
  obtain ⟨r, hr, -, g⟩ := Parcel.exists_push hw hf le
  refine ⟨r, hr, fun a => ?_⟩
  obtain ⟨b, e⟩ := g a
  rw [e]
  exact comm _ (h b)

lemma add (t : Ticket V p y) (t' : Ticket V p y') : Ticket V p (y+y') := by
  obtain ⟨_, hw, h⟩ := t
  obtain ⟨_, hw', h'⟩ := t'
  obtain ⟨r, -, hr, g⟩ := Parcel.exists_add hw hw'
  refine ⟨r, hr, fun a => ?_⟩
  obtain ⟨b, c, e⟩ := g a
  rw [e, Matrix.mulVec_add, h, h']

lemma neg (t : Ticket V p y) : Ticket V p (-y) := by
  apply t.push (IsEquivariant.one A).neg.isKEquivariant
  · intro x h
    simp [Matrix.neg_mulVec, h]
  · intro x h
    simp [Matrix.neg_mulVec, Matrix.mulVec_neg, h]

lemma zero : Ticket V p 0 := by
  obtain ⟨r, hr, g⟩ := Parcel.exists_flat (V:=V) 0
    (by
      intro ℓ g _
      simp only [Pi.zero_apply, Int.cast_zero]
      exact Matrix.mulVec_zero _) (by
      simp only [Pi.zero_apply, Int.cast_zero]; exact V.zero_mem)
  exact ⟨r, hr, fun a => by rw [g, Matrix.mulVec_zero]⟩

@[expose] def subgroup (V : Submodule ℂ (A.ι → ℂ)) (p : A ⟶ C) :
    AddSubgroup (C.ι → ℤ) where
  carrier := {y | Ticket V p y}
  zero_mem' := zero
  add_mem' := add
  neg_mem' := neg
end Ticket

lemma Coupon.ticket {i : A ⟶ B} {p : B ⟶ C} (c : Coupon i p) (y : C.ι → ℤ) :
    Ticket c.F p y := by
  let G := Ticket.subgroup c.F p
  have h (j : C.ι) : Pi.single j (1 : ℤ) ∈ G :=
    ⟨c.parcel j, c.into j, fun a => by rw [Parcel.value, c.lift, aug_cls]⟩
  change y ∈ G
  rw [show y = ∑ j, y j • (Pi.single j (1:ℤ) : C.ι → ℤ) from by
    ext; simp [Finset.sum_apply, Pi.single_apply]]
  exact G.sum_mem fun _ _ => G.zsmul_mem (h _) _

theorem Customs.of_ki_proof (h : A.Customs V) (e : KIso A B)
    (le : ∀ x ∈ V, e.matrix.val.castInt ℂ *ᵥ x ∈ W) :
    B.Customs W := by
  intro y
  obtain ⟨r, hr, hw⟩ := h (e.matrix.inv *ᵥ y)
  obtain ⟨z, hz, zval, -⟩ := Parcel.exists_push hw e.isKEquivariant le
  exact ⟨z, by simp [zval, hr], hz⟩

theorem cof_customs_proof {Y : GS ℚ} [Y.IsSemiAV] {s : Shape} (M : OneMotive Y s) :
    M.cof.Customs (LinearMap.ker M.per) := by
  intro x
  obtain ⟨r, hr, -, hw⟩ := Travel.low M x
  exact ⟨r, hr, fun _ h => hw _ h⟩

private lemma tate_customs : tate.Customs ⊥ := by
  apply (cof_customs_proof (GS.Gm ℚ).emptyMotive).of_ki_proof (.ofIso GS.Gm.cofIso.symm)
  intro x hx
  change (GS.Gm ℚ).per x = 0 at hx
  have hd := GS.Gm.dlog_cofIso (GS.Gm.cofIso.inv.matrix.castInt ℂ *ᵥ x)
  rw [Matrix.mulVec_mulVec, ← Matrix.castInt_mul, iso_hom_mul_inv,
    Matrix.castInt_one, Matrix.one_mulVec, hx, map_zero] at hd
  rw [Submodule.mem_bot]
  exact funext fun () => (mul_eq_zero.mp hd.symm).resolve_right Complex.two_pi_I_ne_zero

theorem Customs.twist_proof (h : A.Customs V) : A.twist.Customs ⊥ := by
  have t : (A.tensor tate).Customs ⊥ := by
    intro x
    obtain ⟨r, hr, -⟩ := h fun i => x (i, ())
    obtain ⟨s, hs, g⟩ := tate_customs fun _ => 1
    obtain ⟨w, hw, hw'⟩ := Parcel.exists_tensor r g
    refine ⟨w, ?_, hw'⟩
    rw [hw, hr, hs]
    exact funext fun _ => mul_one _
  exact t.of_ki_proof (.ofIso A.tensorTateIso) (by simp)

theorem Customs.sum_proof (h : A.Customs V) (k : B.Customs W)
    {U : Submodule ℂ ((A.sum B).ι → ℂ)}
    (left : ∀ x ∈ V, (inl A B).matrix.castInt ℂ *ᵥ x ∈ U)
    (right : ∀ x ∈ W, (inr A B).matrix.castInt ℂ *ᵥ x ∈ U) :
    (A.sum B).Customs U := by
  intro y
  obtain ⟨r, hr, gr⟩ := h ((fst A B).matrix *ᵥ y)
  obtain ⟨s, hs, gs⟩ := k ((snd A B).matrix *ᵥ y)
  obtain ⟨a, ga, ha, -⟩ := Parcel.exists_push gr
    (inl A B).isEquivariant.isKEquivariant left
  obtain ⟨b, gb, hb, -⟩ := Parcel.exists_push gs
    (inr A B).isEquivariant.isKEquivariant right
  obtain ⟨w, hw, gw, -⟩ := Parcel.exists_add ga gb
  refine ⟨w, ?_, gw⟩
  rw [hw, ha, hb, hr, hs, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    ← Matrix.add_mulVec, ← comp_matrix, ← comp_matrix, ← add_matrix,
    fst_inl_add_snd_inr, id_matrix, Matrix.one_mulVec]

theorem Coupon.customs_proof {i : A ⟶ B} {p : B ⟶ C}
    (c : Coupon i p) (spl : Matrix.Splitting i.matrix p.matrix)
    (h : A.Customs V) (le : c.F ≤ W) (sub : ∀ x ∈ V, i.matrix.castInt ℂ *ᵥ x ∈ W) :
    B.Customs W := by
  intro y
  obtain ⟨r, gr, hr⟩ := c.ticket (p.matrix *ᵥ y)
  obtain ⟨x, hx⟩ := (spl.exact_iff (y - r.value r.arc)).mp (by
    rw [Matrix.mulVec_sub, hr, sub_self])
  obtain ⟨s, hs, gs⟩ := h x
  obtain ⟨a, ga, ha, -⟩ := Parcel.exists_push gs i.isEquivariant.isKEquivariant sub
  obtain ⟨w, hw, gw, -⟩ := Parcel.exists_add ga (gr.mono le)
  exact ⟨w, by rw [hw, ha, hs, hx, sub_add_cancel], gw⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff
