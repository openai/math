module
public import OAI.NumberTheory.BSD.RADCOM.EC.Unary.Grid
public import OAI.NumberTheory.BSD.RADCOM.EC.Unary.Cube
public import OAI.NumberTheory.BSD.RADCOM.EC.Unary.Sections

/-! Positive descent on products. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.UnaryAux
open CategoryTheory AG AG.Space Function

section Fibers

variable [UnaryCover]

lemma fibers_curve (E : Curve) (F : Type) [Field F] [IsAlgClosed F] [E.Smooth F]
    {n : ℤ} (hn : (n:F) ≠ 0) : Fibers (E.X F) 1 n := by
  intro y
  obtain ⟨y,rfl⟩ := (E.project F).surjective y
  let e := Equiv.subtypeEquiv (E.project F).toEquiv
    (p := fun x => n • x = y) (q := fun x => n • x = E.project F y) (fun x => by
      change _ ↔ n • E.project F x = _
      rw [← map_zsmul, EmbeddingLike.apply_eq_iff_eq])
  rw [pow_one]
  exact (congrArg (fun t : ℕ => (t : ℤ)) (Nat.card_congr e.symm)).trans
    (UnaryCover.card E F hn y)

lemma fibers_pi {ι : Type} [Finite ι] (E : ι → Curve) (F : Type) [Field F] [IsAlgClosed F]
    [∀ i, (E i).Smooth F] {n : ℤ} (hn : (n:F) ≠ 0) :
    Fibers (pi fun i => (E i).X F) (Nat.card ι) n := by
  intro y
  let e : {x // n • x = y} ≃ (∀ i, {x // n • x = y i}) := {
    toFun z i := ⟨z.val i, congrFun z.property i⟩
    invFun w := ⟨fun i => (w i).val, funext fun i => (w i).property⟩
    left_inv _ := rfl
    right_inv _ := rfl
  }
  let := Fintype.ofFinite ι
  rw [Nat.card_congr e, Nat.card_pi, Nat.cast_prod]
  simp_rw [fun i => fibers_curve (E i) F hn (y i)]
  simp [Nat.card_eq_fintype_card]

end Fibers

section Samples

variable [UnaryCover] [UnaryStable] [Unary] [CubeLaw]
variable {E : Curve} {F : Type} [Field F] [IsAlgClosed F] [E.Smooth F]

lemma curve_samples (hx : Detect (E.X F))
    {L : Line (E.X F)} {d : ℕ} {a : E.Point F} (hL : L.HasDiv d a) (hd : 0 < d)
    {n : ℤ} (hn : (n:F) ≠ 0) :
    ∃ x : Fin d → E.X F (.self F),
      Surjective (ev L (fun j => n • x j)) ∧
      Injective (ev (L.pull (n • 𝟙 _))
        (fun z : {z // ∃ j, n • z = n • x j} => z.val)) := by
  have hd' : (0:ℤ) < d := by exact_mod_cast hd
  have hn' : n ≠ 0 := by rintro rfl; simp at hn
  let K : AddSubgroup (E.Point F) := (AddMonoidHom.mk' (n • ·) (smul_add n)).ker
  have hk : (Nat.card K : ℤ) = n^2 := UnaryCover.card E F hn 0
  obtain ⟨y,-,hi⟩ := UnaryStable.stable (hL.pull_int n)
    (mul_pos hd' (sq_pos_of_ne_zero hn')) K (Fin d) (by rw [hk, Nat.card_fin])
  let x : Fin d → E.X F (.self F) := fun i => (y i).toProj
  have hz : Injective (ev (L.pull (n • 𝟙 _))
      (fun z : {z // ∃ j, n • z = n • x j} => z.val)) := by
    intro s t e
    apply hi.injective
    funext i
    exact congrFun e ⟨_,i.1, by
      have he : n • i.2.val = 0 := i.2.property
      change n • E.project F (y i.1 + i.2.val) = n • E.project F (y i.1)
      rw [← map_zsmul, smul_add, he, add_zero, map_zsmul]⟩
  refine ⟨x, ?_, hz⟩
  have := hL.finite
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [hL.finrank_pos hd', Module.finrank_pi]; simp)).mp
  intro s t e
  have he : L.Γpull (n • 𝟙 _) s = L.Γpull (n • 𝟙 _) t := by
    apply hz
    funext z
    change s.val (n • z.val) = t.val (n • z.val)
    obtain ⟨j,hj⟩ := z.property
    rw [hj]
    exact congrFun e j
  apply Subtype.ext
  apply hx.line s.property t.property
  intro z
  obtain ⟨w,rfl⟩ := (fibers_curve E F hn).surjective hn z
  exact congrArg (fun v => v.val w) he

end Samples

variable [UnaryCover] [UnaryStable] [Unary] [CubeLaw]
variable {ι : Type} [Fintype ι] (E : ι → Curve) (F : Type) [Field F]
variable [IsAlgClosed F] [∀ i, (E i).Smooth F]

lemma theta_descends
    (hx : ∀ i, Detect ((E i).X F))
    (hx' : Detect (pi fun i => (E i).X F))
    {n : ℤ} (hn : (n:F) ≠ 0) {d : ℕ} (hd : 0 < d) :
    Descends n (d • box (fun i => (E i).theta F)) := by
  choose x hs hi using fun i => curve_samples (hx i)
    (Line.HasDiv.nsmul_theta d) hd hn
  rw [nsmul_box]
  refine descends_box_of_samples _ x _ hx' ?_ hs hi
  intro i p
  rw [Line.pull_nsmul, Curve.theta_pt, smul_zero]

end OAI.NumberTheory.BSD.RADCOM.UnaryAux
