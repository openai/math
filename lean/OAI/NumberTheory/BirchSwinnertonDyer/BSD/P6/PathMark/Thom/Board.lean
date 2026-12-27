module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.PB
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Hom.Homotopy

/-!
# Stripping off a common PB summand
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom
open Common Plate M

variable {B X Y K : Obj} {n : ℕ}

theorem null_ι {u : X ⟶ᵈ Y} (v : Dia.ConeView u K) : u.m ≫ᵐ v.ι.m = 0 := by
  rw [← Dia.Hom.m_post]
  apply Dia.Hom.m_null _ _ v.inl_deg
  rw [v.inl_δ]
  simp

private theorem complement
    {x : Fin n → M X B} {y : Fin (n+1) → M Y B}
    {a : Fin n → M B X} {b : Fin (n+1) → M B Y}
    (p : PB x a) (q : PB y b)
    (u : M X Y)
    (h : ∀ i : Fin n, u ≫ᵐ y i.castSucc = x i)
    {c : M Y B} (k : u ≫ᵐ c = 0) (w : b (Fin.last n) ≫ᵐ c = M.id B) :
    ∃ r, u ≫ᵐ r = M.id X ∧ c ≫ᵐ b (Fin.last n) + r ≫ᵐ u = M.id Y := by
  let r := ∑ i : Fin n, y i.castSucc ≫ᵐ a i
  have rx : ∀ i, r ≫ᵐ x i = y i.castSucc := p.lift _
  refine ⟨r,p.coext (fun i => by rw [assoc,rx,h,id_comp]),?_⟩
  let e := M.id Y - r ≫ᵐ u
  have t : (e ≫ᵐ y (Fin.last n)) ≫ᵐ b (Fin.last n) = e := by
    have d := q.sum_right e
    rw [Fin.sum_univ_castSucc, Finset.sum_eq_zero (fun i _ => ?_), zero_add] at d
    · rwa [assoc]
    · dsimp only [e]; rw [← assoc, sub_comp,id_comp,assoc,h,rx,sub_self,zero_comp]
  have f : c = e ≫ᵐ y (Fin.last n) :=
    calc
      _ = e ≫ᵐ c := by simp [e,k]
      _ = ((e ≫ᵐ y (Fin.last n)) ≫ᵐ b (Fin.last n)) ≫ᵐ c := by rw [t]
      _ = _ := by rw [assoc,w,comp_id]
  rw [f,t]
  exact sub_add_cancel _ _

/-- Attach a top PB summand, then take cone to isolate it.
`c` is the corrected projective top power relative to the smaller bundle. -/
theorem attach
    {x : Fin n → M X B} {y : Fin (n+1) → M Y B}
    {a : Fin n → M B X} {b : Fin (n+1) → M B Y}
    (p : PB x a) (q : PB y b)
    {u : X ⟶ᵈ Y} (v : Dia.ConeView u K)
    (h : ∀ i : Fin n, u.m ≫ᵐ y i.castSucc = x i)
    {c : M Y B} (k : u.m ≫ᵐ c = 0) (w : b (Fin.last n) ≫ᵐ c = M.id B)
    {d e} (top : (b (Fin.last n)).Pure d e) :
    let τ := b (Fin.last n) ≫ᵐ v.ι.m
    τ.IsIso ∧ v.ι.m ≫ᵐ τ.inv = c := by
  intro τ
  obtain ⟨r,ur,t⟩ := complement p q _ h k w
  have surj : Function.Surjective u.BQ := by
    intro x
    use r.pull x
    rw [← pull_m, ← pull_comp, ur, pull_id]
  have inj : Function.Injective v.ι.BQ :=
    (injective_iff_map_eq_zero _).mpr fun x hx => by
      obtain ⟨y,rfl⟩ := (v.lesBQ.right x).mp hx
      exact (v.lesBQ.middle y).mpr (surj y)
  have eτ : v.ι.m = c ≫ᵐ τ := by
    rw [← id_comp v.ι.m, ← t, add_comp, assoc,assoc,null_ι,comp_zero,add_zero]
  have iso : τ.IsIso := by
    apply (top.comp v.ι.pure_m).isIso
    constructor
    · intro x y hxy
      apply inj
      rw [← pull_m, ← pull_m, eτ,pull_comp c,pull_comp c]
      exact congrArg c.pull hxy
    · intro x
      have z : u.BQ (c.pull x) = 0 := by rw [← pull_m,← pull_comp,k,pull_zero]; rfl
      obtain ⟨y,hy⟩ := (v.lesBQ.left _).mp z
      use y
      rw [pull_comp,pull_m,hy,← pull_comp,w,pull_id]
  refine ⟨iso,?_⟩
  rw [eτ,assoc,iso.hom_inv,comp_id]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom
