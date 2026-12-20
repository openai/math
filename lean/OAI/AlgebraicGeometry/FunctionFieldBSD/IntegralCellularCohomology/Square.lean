module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LeadingCoefficient.DetSquare

/-!
# Length computation with a four-term cellular presentation

0 → H1 → X → Y → H2 → 0 with operators. If the two cells X,Y have
integral matrix coordinates with controlled loss of precision for
the twisted inverses, the square calculation `Index.len_square`
gives the difference of twisted fixed lengths on H1 and H2.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.IntegralCell

open Function Index

variable {ℓ : ℕ}

section

variable {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]

private lemma left {i : X →+ Y} {d : Y →+ Z}
    (inj : Injective i) (ex : Exact i d) {f : X →+ X} {g : Y →+ Y}
    (comm : ∀ x, i (f x) = g (i x)) :
    len ℓ f.ker = len ℓ ↥(g.ker ⊓ d.ker) := by
  have e (x) : g (i x) = 0 ↔ x ∈ f.ker := by
    rw [← comm, ← map_zero i, inj.eq_iff]
    rfl
  refine len_bijective ℓ (f := fun x => ⟨i x, (e x).2 x.2, (ex _).mpr ⟨_, rfl⟩⟩)
    ⟨fun _ _ h => Subtype.ext (inj (congrArg Subtype.val h)), ?_⟩
  rintro ⟨y, hy, dy⟩
  obtain ⟨x, rfl⟩ := (ex y).mp dy
  exact ⟨⟨x, (e x).mp hy⟩, rfl⟩

private lemma right [Fact ℓ.Prime] [Finite Y]
    {d : X →+ Y} {q : Y →+ Z} (ex : Exact d q) (surj : Surjective q)
    {f : Y →+ Y} {g : Z →+ Z} (comm : ∀ y, q (f y) = g (q y)) :
    len ℓ g.ker = len ℓ (Y ⧸ (f.range ⊔ d.range)) := by
  have e : d.range = q.ker := SetLike.ext fun y => (ex y).symm
  rw [e]
  have map : (f.range ⊔ q.ker).map q = g.range := by
    rw [AddSubgroup.map_sup, show q.ker.map q = ⊥ by simp, sup_bot_eq,
        ← AddMonoidHom.range_comp, show q.comp f = g.comp q from AddMonoidHom.ext comm]
    exact SetLike.coe_injective (surj.range_comp g)
  have h := len_map ℓ q (f.range ⊔ q.ker)
  rw [map, inf_of_le_right le_sup_right] at h
  have ep : len ℓ q.range = len ℓ Z := len_range_surj _ surj
  have := len_ker_add_range ℓ q
  have := len_subgroup ℓ (f.range ⊔ q.ker)
  have := Finite.of_surjective _ surj
  have := len_ker_add_range ℓ g
  omega

def fixator (z : ℕ) (f : X →+ X) : X →+ X :=
  .id _ - z • f

lemma fixator_comm {f : X →+ X} {g : Y →+ Y} (z : ℕ)
    (h : X →+ Y) (e : ∀ x, h (f x) = g (h x)) (x) :
    h (fixator z f x) = fixator z g (h x) := by
  simp [fixator, e]

lemma fixator_len {f : X →+ X} {g : Y →+ Y} (z : ℕ)
    (e : X ≃+ Y) (h : ∀ x, e (f x) = g (e x)) :
    len ℓ (fixator z f).ker = len ℓ (fixator z g).ker := by
  apply len_congr
  refine e.toEquiv.subtypeEquiv (fun x => ?_)
  have comm : e (fixator z f x) = fixator z g (e x) :=
    fixator_comm _ e.toAddMonoidHom h x
  change fixator z f x = 0 ↔ fixator z g (e x) = 0
  rw [← comm, map_eq_zero_iff _ e.injective]

end

variable [Fact ℓ.Prime] {n : ℕ}
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def pencil (z : ℕ) (F : Matrix ι ι ℤ_[ℓ]) : Matrix ι ι ℤ_[ℓ] :=
  1 - z • F

private lemma red_pencil (z : ℕ) (F : Matrix ι ι ℤ_[ℓ]) :
    redMat n (pencil z F) = fixator z (redMat n F) := by
  let red : Matrix ι ι ℤ_[ℓ] →+* Matrix ι ι (ZMod (ℓ^n)) :=
    (PadicInt.toZModPow n).mapMatrix
  change (Matrix.toLin' (red (1 - z • F))).toAddMonoidHom = _
  rw [map_sub, map_nsmul, map_one, map_sub, map_nsmul, Matrix.toLin'_one]
  rfl

theorem len_cells
    {H1 H2 X Y : Type*}
    [AddCommGroup H1] [AddCommGroup H2] [AddCommGroup X] [AddCommGroup Y]
    {i : H1 →+ X} {d : X →+ Y} {q : Y →+ H2}
    {h : H1 →+ H1} {f : X →+ X} {g : Y →+ Y} {k : H2 →+ H2}
    (inj : Injective i) (idl : Exact i d) (idr : Exact d q) (surj : Surjective q)
    (ci : ∀ a, i (h a) = f (i a)) (cd : ∀ x, d (f x) = g (d x)) (cq : ∀ y, q (g y) = k (q y))
    (s : X ≃+ (ι → ZMod (ℓ^n))) (t : Y ≃+ (κ → ZMod (ℓ^n)))
    (F : Matrix ι ι ℤ_[ℓ]) (G : Matrix κ κ ℤ_[ℓ])
    (cs : ∀ x, s (f x) = redMat n F (s x))
    (ct : ∀ y, t (g y) = redMat n G (t y))
    {z : ℕ} (cf : InvCost (pencil z F) (n/2)) (cg : InvCost (pencil z G) (n/2)) :
    len ℓ (fixator z h).ker - len ℓ (fixator z k).ker =
      ((pencil z F).det.valuation : ℤ) - (pencil z G).det.valuation := by
  let i' := s.toAddMonoidHom.comp i
  let d' := t.toAddMonoidHom.comp (d.comp s.symm.toAddMonoidHom)
  let q' := q.comp t.symm.toAddMonoidHom
  have d's x : d' (s x) = t (d x) := by simp [d']
  have q't y : q' (t y) = q y := by simp [q']
  have exl : Exact i' d' :=
    idl.of_ladder_addEquiv_of_exact (.refl _) s t rfl (AddMonoidHom.ext d's)
  have exr : Exact d' q' :=
    idr.of_ladder_addEquiv_of_exact s t (.refl _) (AddMonoidHom.ext d's) (AddMonoidHom.ext q't)
  have cc1 (x) : i' (h x) = redMat n F (i' x) := by simp [i', ci, cs]
  have cc2 (x) : d' (redMat n F x) = redMat n G (d' x) := by
    obtain ⟨x, rfl⟩ := s.surjective x
    rw [← cs, d's, d's, cd, ct]
  have cc3 (x) : q' (redMat n G x) = k (q' x) := by
    obtain ⟨x, rfl⟩ := t.surjective x
    rw [← ct, q't, q't, cq]
  rw [left (s.injective.comp inj) exl (fixator_comm z i' cc1),
    right exr (surj.comp t.symm.surjective) (fixator_comm z q' cc3),
    ← red_pencil, ← red_pencil]
  refine len_square _ _ _ _ ?_ cf cg
  rw [red_pencil, red_pencil]
  exact fixator_comm z d' cc2

end OAI.AlgebraicGeometry.FunctionFieldBSD.IntegralCell
