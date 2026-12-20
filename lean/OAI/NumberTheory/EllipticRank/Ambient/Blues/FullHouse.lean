module
public import OAI.NumberTheory.RankCircuits.HX.Factor

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits NSA HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {X Y Z : C.Obj}

/-- A relation R agrees with a mask T on generating samples; compare vertical and total sizes. -/
lemma sold_out {R T : (X ×ₕ Y).Sub} {sample : X.El ⊤ → Prop}
    (zero : sample 0)
    (gen : ∀ U : X.Sub, (∀ a, sample a → a ∈ₕ U) → U = ⊤)
    (agree : ∀ {a : X.El ⊤} {b}, sample a → a.pair b ∈ₕ R → a.pair b ∈ₕ T)
    (fee : T.vert.dim + X.dim ≤ R.dim) :
    R = T := by
  have v : R.vert ≤ T.vert := by
    rw [Sub.le_iff]
    exact fun _ h => Sub.mem_vert.mpr (agree zero (Sub.mem_vert.mp h))
  have dom : R.dom = ⊤ :=
    Sub.eq_of_le_of_dim_ge le_top (by
      rw [Sub.dim_top]
      linarith only [fee,R.dim_vert_add_dom,Sub.dim_mono v])
  let S := R ⊓ T
  have sd : S.dom = ⊤ := by
    refine gen _ fun a h => ?_
    have : a ∈ₕ R.dom := by rw [dom]; simp
    obtain ⟨b,m⟩ := Sub.mem_dom.mp this
    exact Sub.mem_dom.mpr ⟨b,Sub.mem_inf.mpr ⟨m,agree h m⟩⟩

  have sv : R.vert ≤ S.vert := by
    rw [Sub.le_iff]
    exact fun _ h => Sub.mem_vert.mpr (Sub.mem_inf.mpr
      ⟨Sub.mem_vert.mp h, Sub.mem_vert.mp (v h)⟩)
  have rs : S = R := Sub.eq_of_le_of_dim_ge inf_le_left (by
    rw [←S.dim_vert_add_dom,←R.dim_vert_add_dom,sd,dom]
    exact add_le_add (Sub.dim_mono sv) le_rfl)
  apply Sub.eq_of_le_of_dim_ge (rs.symm.le.trans inf_le_right)
  rw [←T.dim_vert_add_dom]
  exact (add_le_add le_rfl T.dom.dim_le).trans fee

lemma mask_fee {R T : (X ×ₕ Y).Sub} (f : Y ⟶ₕ Z) (epi : f.Surjective)
    (vert : T.vert = f.ker) (dim : X.dim + Y.dim - Z.dim ≤ R.dim) :
    T.vert.dim + X.dim ≤ R.dim := by
  rw [vert]
  have d := f.dim_ker_add_range
  rw [epi.range,Sub.dim_top] at d
  linarith only [d,dim]
